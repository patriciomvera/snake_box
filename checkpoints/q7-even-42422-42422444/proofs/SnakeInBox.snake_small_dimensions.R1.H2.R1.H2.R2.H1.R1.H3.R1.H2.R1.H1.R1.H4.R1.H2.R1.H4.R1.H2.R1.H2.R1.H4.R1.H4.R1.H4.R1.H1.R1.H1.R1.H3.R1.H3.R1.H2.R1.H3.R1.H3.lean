import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1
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
private def s25141 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 6863008534118911098904) (lf 155653) (lf 155653)) (node (lf 3691405347) (lf 1080963973643862070) (lf 3691405347) (lf 3691405347)) (node (lf 794653) (lf 74773770731528) (lf 794653) (lf 794653)) (node (lf 3457325) (lf 855780690384781354) (lf 3457325) (lf 3457325))) (node (node (lf 12147990677) (lf 8486276978811053899804) (lf 12147990677) (lf 12147990677)) (node (lf 12752224443) (lf 1035933474257207360) (lf 12752224443) (lf 12752224443)) (node (lf 1108012517094375590) (lf 936853181466918924) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3408241) (lf 891820485338775620) (lf 3408241) (lf 3408241))) (node (node (lf 10738704532) (lf 8634058096983858167836) (lf 10738704532) (lf 10738704532)) (node (lf 43435608825923) (lf 1080990361923141708) (lf 43435608825923) (lf 43435608825923)) (node (lf 974947) (lf 720658410730946582) (lf 974947) (lf 974947)) (lf 117659287601196)) (node (node (lf 12416589991) (lf 8855256909476329340980) (lf 12416589991) (lf 12416589991)) (node (lf 53331750412365) (lf 792708304429334536) (lf 53331750412365) (lf 53331750412365)) (node (lf 3227907) (lf 855785095008075808) (lf 3227907) (lf 3227907)) (lf 16107044940))) (node (node (node (lf 73735) (lf 8043645190834743672856) (lf 73735) (lf 73735)) (node (lf 828761849185206420) (lf 8486529194683838267446) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 6510288929) (lf 936831191234035724) (lf 6510288929) (lf 6510288929)) (node (lf 3473723) (lf 108858631045162) (lf 3473723) (lf 3473723))) (node (node (lf 14362787991) (lf 7379517370382741323804) (lf 14362787991) (lf 14362787991)) (node (lf 35738356244527) (lf 8634085138372831739968) (lf 35738356244527) (lf 35738356244527)) (node (lf 58830516477995) (lf 675621312932266004) (lf 58830516477995) (lf 58830516477995)) (lf 3539321)) (node (node (lf 53328528793625) (lf 819749695282135084) (lf 53328528793625) (lf 53328528793625)) (node (lf 1646665) (lf 8634085152666482901082) (lf 1646665) (lf 1646665)) (node (lf 7986798679) (lf 101165136805910) (lf 7986798679) (lf 7986798679)) (lf 128654940913716)) (node (node (lf 58827831877675) (lf 8043681235024925491252) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839151171) (lf 7305649318299359805448) (lf 5839151171) (lf 5839151171)) (node (lf 3326217) (lf 747687703063347236) (lf 3326217) (lf 3326217)) (lf 136354072559706))) (node (node (node (lf 9887797112474236461060) (lf 1053925882802569240) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 105015642742935) (lf 1008908577555447866) (lf 105015642742935) (lf 105015642742935)) (node (lf 15772459235) (lf 87966836064268) (lf 15772459235) (lf 15772459235)) (node (lf 3211591) (lf 891809490222497840) (lf 3211591) (lf 3211591))) (node (node (lf 88520954929301) (lf 8855274910680699322396) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028272) (lf 8634058121173113978952) (lf 175926223028272) (lf 175926223028272)) (node (lf 1080994218402152620) (lf 7010483405318030360596) (lf 1080994218402152620) (lf 1080994218402152620)) (lf 981868287690473479)) (node (node (lf 123156108116120) (lf 7896107278036934131756) (lf 123156108116120) (lf 123156108116120)) (node (lf 114912455614601) (lf 9150621013826612281444) (lf 114912455614601) (lf 114912455614601)) (node (lf 206716307161176) (lf 87965896540186) (lf 206716307161176) (lf 206716307161176)) (lf 117660227125306)) (node (node (lf 103365905588388) (lf 8412697181293080428596) (lf 103365905588388) (lf 103365905588388)) (node (lf 103367511432038939215151174) (lf 855758700152176648) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3162391) (lf 891813892295540772) (lf 3162391) (lf 3162391)) (lf 6641530511643681980440))) (node (node (node (lf 5436088337) (lf 8486529178191163850776) (lf 5436088337) (lf 5436088337)) (node (lf 106115288703129) (lf 8634085135074296856634) (lf 106115288703129) (lf 106115288703129)) (node (lf 129757741613220) (lf 6979665932) (lf 129757741613220) (lf 129757741613220)) (node (lf 3342687) (lf 114361557975114) (lf 3342687) (lf 3342687))) (node (node (lf 50031738724379) (lf 963856087936237596) (lf 50031738724379) (lf 50031738724379)) (node (lf 9445602264933327044768) (lf 1008926169741606988) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 131957436268774) (lf 855785094202769428) (lf 131957436268774) (lf 131957436268774)) (lf 10469605404)) (node (node (lf 12148121765) (lf 8412697176895033917484) (lf 12148121765) (lf 12148121765)) (node (lf 44535388872717) (lf 1071931485486940168) (lf 44535388872717) (lf 44535388872717)) (node (lf 140753998954686) (lf 12348637210) (lf 140753998954686) (lf 140753998954686)) (lf 1080969471201902599)) (node (node (lf 35737416605713) (lf 864791189114060854) (lf 35737416605713) (lf 35737416605713)) (node (lf 66526963769369) (lf 101164197412872) (lf 66526963769369) (lf 66526963769369)) (node (lf 3227941) (lf 91264431505446) (lf 3227941) (lf 3227941)) (lf 8043555118842196099096)))) (node (node (node (node (lf 548899) (lf 8043600154838469885976) (lf 548899) (lf 548899)) (node (lf 12550856883) (lf 8486466144289054965814) (lf 12550856883) (lf 12550856883)) (node (lf 53332690034775) (lf 747678904554258444) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244337) (lf 96764002959402) (lf 3244337) (lf 3244337))) (node (node (lf 47830433718291) (lf 6862999529118679597084) (lf 47830433718291) (lf 47830433718291)) (node (lf 12685107381) (lf 8265105220901695832128) (lf 12685107381) (lf 12685107381)) (node (lf 57731273498697) (lf 108858631045132) (lf 57731273498697) (lf 57731273498697)) (node (lf 3539313) (lf 108858631192646) (lf 3539313) (lf 3539313))) (node (node (lf 2214846491) (lf 8634085118581622439964) (lf 2214846491) (lf 2214846491)) (node (lf 56630687899719) (lf 8412697199984778100822) (lf 56630687899719) (lf 56630687899719)) (node (lf 679987) (lf 738672808166719510) (lf 679987) (lf 679987)) (lf 126455380754476)) (node (node (lf 11879620745) (lf 8486340042399976734772) (lf 11879620745) (lf 11879620745)) (node (lf 62128917192781) (lf 74771756957704) (lf 62128917192781) (lf 62128917192781)) (node (lf 3318163) (lf 7305766425083811184672) (lf 3318163) (lf 3318163)) (lf 125358687682646))) (node (node (node (lf 1122313) (lf 8633941001194523066392) (lf 1122313) (lf 1122313)) (node (lf 34638307680295) (lf 9150639002936354357302) (lf 34638307680295) (lf 34638307680295)) (node (lf 141302345375905) (lf 91262015455244) (lf 141302345375905) (lf 141302345375905)) (node (lf 3244351) (lf 122052099522602) (lf 3244351) (lf 3244351))) (node (node (lf 48929945346069) (lf 8264961085922410414108) (lf 48929945346069) (lf 48929945346069)) (node (lf 34638576148527) (lf 8855464081656258527296) (lf 34638576148527) (lf 34638576148527)) (node (lf 1630361895557480490) (lf 81366679240724) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 3383707)) (node (node (lf 53330676293661) (lf 7896044227642150830124) (lf 53330676293661) (lf 53330676293661)) (node (lf 57730333745223) (lf 8634103167064992415834) (lf 57730333745223) (lf 57730333745223)) (node (lf 16712130791) (lf 855766399552307222) (lf 16712130791) (lf 16712130791)) (lf 105565330604086)) (node (node (lf 10994736874783114616866) (lf 981883680853688372) (lf 10994736874783114616866) (lf 10994736874783114616866)) (node (lf 1794259) (lf 747672307753074696) (lf 1794259) (lf 1794259)) (node (lf 3260685) (lf 882795691481841700) (lf 3260685) (lf 3260685)) (lf 131956428636256))) (node (node (node (lf 385041) (lf 8412679151501408124952) (lf 385041) (lf 385041)) (node (lf 9076653869361651925142) (lf 1080966172667117626) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 55531981545509) (lf 90165859352588) (lf 55531981545509) (lf 55531981545509)) (node (lf 3457353) (lf 96764003172400) (lf 3457353) (lf 3457353))) (node (node (lf 101715631349911) (lf 8043645193033766928412) (lf 101715631349911) (lf 101715631349911)) (node (lf 106115691389105) (lf 8486529204579442917448) (lf 106115691389105) (lf 106115691389105)) (node (lf 62129856929839) (lf 738671705568083988) (lf 62129856929839) (lf 62129856929839)) (lf 126454038577176)) (node (node (lf 2617548835) (lf 1008900880974053420) (lf 2617548835) (lf 2617548835)) (node (lf 114362699776136) (lf 9150666050922397696102) (lf 114362699776136) (lf 114362699776136)) (node (lf 140754200477880) (lf 90164919828506) (lf 140754200477880) (lf 140754200477880)) (lf 126456320278586)) (node (node (lf 129754989961380) (lf 8412724202890844700724) (lf 129754989961380) (lf 129754989961380)) (node (lf 122609976533143) (lf 999873890375516168) (lf 122609976533143) (lf 122609976533143)) (node (lf 3490073) (lf 7305766427282834440228) (lf 3490073) (lf 3490073)) (lf 7379400274593406222360))) (node (node (node (lf 1812127763) (lf 8855473066865280729112) (lf 1812127763) (lf 1812127763)) (node (lf 16711688377) (lf 8855464078357723643962) (lf 16711688377) (lf 16711688377)) (node (lf 61029942616103) (lf 96761989693452) (lf 61029942616103) (lf 61029942616103)) (node (lf 3539301) (lf 114361558040656) (lf 3539301) (lf 3539301))) (node (node (lf 10404369013426501148690) (lf 1035913683047907356) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 5570601027) (lf 1080983764853276748) (lf 5570601027) (lf 5570601027)) (node (lf 1657386792662138960) (lf 882786895791685652) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 125354795368476)) (node (node (lf 125356406571173) (lf 9150566939844758159404) (lf 125356406571173) (lf 125356406571173)) (node (lf 5436465223) (lf 828743704423596040) (lf 5436465223) (lf 5436465223)) (node (lf 2105569) (lf 104458571202586) (lf 2105569) (lf 2105569)) (lf 117661166649416)) (node (node (lf 11216124826914795126800) (lf 8855301946572114755638) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 6107586587) (lf 7305793433487435923464) (lf 6107586587) (lf 6107586587)) (node (lf 3227943) (lf 855785095410728998) (lf 3227943) (lf 3227943)) (lf 8633850929201975492632)))) (node (node (node (node (lf 2483101701) (lf 8633895965198249279512) (lf 2483101701) (lf 2483101701)) (node (lf 169328347856916) (lf 8412697182392592056374) (lf 169328347856916) (lf 169328347856916)) (node (lf 12913148743045081579550) (lf 891794094777597964) (lf 12913148743045081579550) (lf 12913148743045081579550)) (node (lf 3424565) (lf 12348637226) (lf 3424565) (lf 3424565))) (node (node (lf 84022336846697872777953286) (lf 7896017197248293535772) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12953559213) (lf 8855401031261475225664) (lf 12953559213) (lf 12953559213)) (node (lf 66528037642341) (lf 6979928076) (lf 66528037642341) (lf 66528037642341)) (node (lf 3539315) (lf 6980042826) (lf 3539315) (lf 3539315))) (node (node (lf 4228112411) (lf 8634103132980131954716) (lf 4228112411) (lf 4228112411)) (node (lf 98530627489893313900199942) (lf 8855446079352376918102) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 2023603) (lf 82468338483222) (lf 2023603) (lf 2023603)) (lf 100067638165556)) (node (node (lf 96768164659336) (lf 7896071253637961613364) (lf 96768164659336) (lf 96768164659336)) (node (lf 101553901350691461298454544) (lf 7010483398720960593928) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3514795) (lf 87966836408352) (lf 3514795) (lf 3514795)) (lf 136353804124246))) (node (node (node (lf 9740205143286557491204) (lf 8043681219631762702360) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11437512784544503578662) (lf 8043645209526441345082) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 140752589553824) (lf 104457765601292) (lf 140752589553824) (lf 140752589553824)) (node (lf 3375425) (lf 855785096081817648) (lf 3375425) (lf 3375425))) (node (node (lf 18143619751945) (lf 8855256896282189807644) (lf 18143619751945) (lf 18143619751945)) (node (lf 11732412989545260630046) (lf 981894675969966152) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 15839617250) (lf 891794094777647124) (lf 15839617250) (lf 15839617250)) (lf 94568200896536)) (node (node (lf 53330676293649) (lf 7379562415175108132908) (lf 53330676293649) (lf 53330676293649)) (node (lf 48933166948361) (lf 8855491117547673960538) (lf 48933166948361) (lf 48933166948361)) (node (lf 2023639) (lf 82469278269462) (lf 2023639) (lf 2023639)) (lf 123157516910646)) (node (node (lf 26941055131685) (lf 1053941275965358132) (lf 26941055131685) (lf 26941055131685)) (node (lf 1720468) (lf 7231871349203642138632) (lf 1720468) (lf 1720468)) (node (lf 3211535) (lf 90166933143588) (lf 3211535) (lf 3211535)) (lf 136354743648356))) (node (node (node (lf 9961593105864873607174) (lf 8265123213309972791320) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 106115288719541) (lf 8634040099078023069754) (lf 106115288719541) (lf 106115288719541)) (node (lf 1603336999258325028) (lf 91264431472652) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3342673) (lf 104465953275966) (lf 3342673) (lf 3342673))) (node (node (lf 101715094446217) (lf 8633941003393546321948) (lf 101715094446217) (lf 101715094446217)) (node (lf 106115557171361) (lf 9150620998433449492552) (lf 106115557171361) (lf 106115557171361)) (node (lf 61030076833839) (lf 792714901499232276) (lf 61030076833839) (lf 61030076833839)) (lf 136349643374616)) (node (node (lf 29140078338083) (lf 8043744281021662281772) (lf 29140078338083) (lf 29140078338083)) (node (lf 12175256455500821782594) (lf 747672307484426248) (lf 12175256455500821782594) (lf 12175256455500821782594)) (node (lf 1941693) (lf 96760244813850) (lf 1941693) (lf 1941693)) (lf 109964048269376)) (node (node (lf 4228259887) (lf 8486529193584326639668) (lf 4228259887) (lf 4228259887)) (node (lf 1108003719927611542) (lf 7305703361494888349704) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3277083) (lf 90165859663908) (lf 3277083) (lf 3277083)) (lf 8264843990133075312664))) (node (node (node (lf 15944596496403) (lf 6715389547731715719196) (lf 15944596496403) (lf 15944596496403)) (node (lf 1531963) (lf 7896107289032050409536) (lf 1531963) (lf 1531963)) (node (lf 108203214782563847118798918) (lf 104465953177612) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (node (lf 3391851) (lf 130854232637544) (lf 3391851) (lf 3391851))) (node (node (lf 2214830107) (lf 8265105201110486532124) (lf 2214830107) (lf 2214830107)) (node (lf 55530236715075) (lf 1053965465221333068) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192107217) (lf 720658405899059222) (lf 132507192107217) (lf 132507192107217)) (lf 131951865233436)) (node (node (lf 10847144907794593103878) (lf 8486529189186280128556) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 6375989323) (lf 828744803935240200) (lf 6375989323) (lf 6375989323)) (node (lf 17249018049) (lf 5906186266) (lf 17249018049) (lf 17249018049)) (lf 128656283091016)) (node (node (lf 132504104607917) (lf 8633977046484216512566) (lf 132504104607917) (lf 132504104607917)) (node (lf 14899962066) (lf 891787497976676360) (lf 14899962066) (lf 14899962066)) (node (lf 3162411) (lf 855775193632063526) (lf 3162411) (lf 3162411)) (lf 7379508360984463310872)))) (node (node (node (node (lf 4630618117) (lf 8486340027006813945880) (lf 4630618117) (lf 4630618117)) (node (lf 103916265447573) (lf 8412724203990356328502) (lf 103916265447573) (lf 103916265447573)) (node (lf 14967070935) (lf 82466190835724) (lf 14967070935) (lf 14967070935)) (node (lf 3522871) (lf 104458571202602) (lf 3522871) (lf 3522871))) (node (node (lf 12215058583) (lf 8486313007608072929308) (lf 12215058583) (lf 12215058583)) (node (lf 12684992669) (lf 8634058116775067467840) (lf 12684992669) (lf 12684992669)) (node (lf 13282196226605860044872) (lf 5903633724897170210836) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 3424633)) (node (node (lf 1318945) (lf 8855491083462813499420) (lf 1318945) (lf 1318945)) (node (lf 15436677319) (lf 8855473100950141190230) (lf 15436677319) (lf 15436677319)) (node (lf 135255098540210) (lf 792716004769005590) (lf 135255098540210) (lf 135255098540210)) (lf 12080218164)) (node (node (lf 32438747504683) (lf 8486367063997741006900) (lf 32438747504683) (lf 32438747504683)) (node (lf 16107839688) (lf 738665108498317320) (lf 16107839688) (lf 16107839688)) (node (lf 3211529) (lf 87967910264864) (lf 3211529) (lf 3211529)) (lf 125358956118106))) (node (node (node (lf 42333143965709) (lf 963853888912982040) (lf 42333143965709) (lf 42333143965709)) (node (lf 105015777091735) (lf 8043681238323460374586) (lf 105015777091735) (lf 105015777091735)) (node (lf 6778806339) (lf 87963749056524) (lf 6778806339) (lf 6778806339)) (node (lf 3547567) (lf 101166881767472) (lf 3547567) (lf 3547567))) (node (node (lf 10330573015638421454868) (lf 8043618171436002656284) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 12819325111) (lf 8265105225299742343240) (lf 12819325111) (lf 12819325111)) (node (lf 15906726061) (lf 6125039689778361270292) (lf 15906726061) (lf 15906726061)) (lf 105563317338136)) (node (node (lf 123705863938201) (lf 8412580083304722071596) (lf 123705863938201) (lf 123705863938201)) (node (lf 57730333745161) (lf 9150612004428334268512) (lf 57730333745161) (lf 57730333745161)) (node (lf 16577650871) (lf 87963749056538) (lf 16577650871) (lf 16577650871)) (lf 131953610063926)) (node (node (lf 1351106279510458404) (lf 8412679166894570913844) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 48934106587159) (lf 8191102041038283653128) (lf 48934106587159) (lf 48934106587159)) (node (lf 3326223) (lf 792723699337134116) (lf 3326223) (lf 3326223)) (lf 131957099724906))) (node (node (node (lf 5435957261) (lf 8412724187497681911832) (lf 5435957261) (lf 5435957261)) (node (lf 136902151184567) (lf 8634058113476532584506) (lf 136902151184567) (lf 136902151184567)) (node (lf 129757741859012) (lf 107756703268876) (lf 129757741859012) (lf 129757741859012)) (node (lf 3342685) (lf 107764488405060) (lf 3342685) (lf 3342685))) (node (node (lf 828750302635278472) (lf 8043681221830785957916) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 7121298999747529801888) (lf 1026938369496236108) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 132507192090855) (lf 81369766379540) (lf 132507192090855) (lf 132507192090855)) (lf 100066027552796)) (node (node (lf 55528357404677) (lf 8634040091381441675308) (lf 55528357404677) (lf 55528357404677)) (node (lf 5167996997) (lf 855758700151930888) (lf 5167996997) (lf 5167996997)) (node (lf 16577847519) (lf 96761989693466) (lf 16577847519) (lf 16577847519)) (lf 125357211287616)) (node (node (lf 4228243495) (lf 8412553067204515938358) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882121) (lf 891813890416492552) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211553) (lf 792724797103882278) (lf 3211553) (lf 3211553)) (lf 8855139800492854706200))) (node (node (node (lf 10182728842672787832836) (lf 7895981168451274506268) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1414162721943142426) (lf 963875879145537600) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 131407143297191) (lf 114361557975052) (lf 131407143297191) (lf 131407143297191)) (node (lf 3244399) (lf 104459510825022) (lf 3244399) (lf 3244399))) (node (node (lf 18143888187405) (lf 8855401011470265925660) (lf 18143888187405) (lf 18143888187405)) (node (lf 11953832472922519257092) (lf 1053967664244621388) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1153054011731837104) (lf 82468338352150) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 102266124582956)) (node (node (lf 15436529831) (lf 819754093328646196) (lf 15436529831) (lf 15436529831)) (node (lf 7449862223) (lf 720650709317664776) (lf 7449862223) (lf 7449862223)) (node (lf 3162371) (lf 747685504040091680) (lf 3162371) (lf 3162371)) (lf 15033172044)) (node (node (lf 3691421747) (lf 1008906378532192310) (lf 3691421747) (lf 3691421747)) (node (lf 794715) (lf 936823494653067272) (lf 794715) (lf 794715)) (node (lf 3309867) (lf 91266445033510) (lf 3309867) (lf 3309867)) (lf 8264952076524132401176))))) (node (node (node (node (node (lf 286725) (lf 7379517368183718068248) (lf 286725) (lf 286725)) (node (lf 3691405331) (lf 8043744286519220420662) (lf 3691405331) (lf 3691405331)) (node (lf 630813) (lf 675621309442588684) (lf 630813) (lf 630813)) (node (lf 3522861) (lf 891809487940616234) (lf 3522861) (lf 3522861))) (node (node (lf 98966516727957) (lf 8633850931400998748188) (lf 98966516727957) (lf 98966516727957)) (node (lf 12617998514) (lf 1053947873035124800) (lf 12617998514) (lf 12617998514)) (node (lf 1108016365720617126) (lf 107757106135052) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3441009) (lf 107759119564868) (lf 3441009) (lf 3441009))) (node (node (lf 103364831715476) (lf 9150566931048665137180) (lf 103364831715476) (lf 103364831715476)) (node (lf 56629748359235) (lf 1117019159478976588) (lf 56629748359235) (lf 56629748359235)) (node (lf 974899) (lf 738672805079711766) (lf 974899) (lf 974899)) (lf 119858310889516)) (node (node (lf 11879637129) (lf 837768491838160948) (lf 11879637129) (lf 11879637129)) (node (lf 62127843434573) (lf 101164196773896) (lf 62127843434573) (lf 62127843434573)) (node (lf 3252619) (lf 101165807779872) (lf 3252619) (lf 3252619)) (lf 16643981388))) (node (node (node (lf 188423) (lf 8265006119719660945432) (lf 188423) (lf 188423)) (node (lf 846776247694688404) (lf 8634103147273783115830) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 6510223393) (lf 82470351585292) (lf 6510223393) (lf 6510223393)) (node (lf 3522875) (lf 1071965570347876394) (lf 3522875) (lf 3522875))) (node (node (lf 1253401) (lf 819740899189112860) (lf 1253401) (lf 1253401)) (node (lf 35738356244511) (lf 8855446067257749012544) (lf 35738356244511) (lf 35738356244511)) (node (lf 1630363545429098570) (lf 720657306387431444) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 3187075)) (node (node (lf 18143888220177) (lf 8043600165833586163756) (lf 18143888220177) (lf 18143888220177)) (node (lf 44535120453701) (lf 8855446081551400173658) (lf 44535120453701) (lf 44535120453701)) (node (lf 7986798647) (lf 101165136936982) (lf 7986798647) (lf 7986798647)) (lf 131953475846196)) (node (node (lf 58827831894059) (lf 8265042163909842763828) (lf 58827831894059) (lf 58827831894059)) (node (lf 5839151123) (lf 738665110645800968) (lf 5839151123) (lf 5839151123)) (node (lf 3178765) (lf 792723697592254500) (lf 3178765) (lf 3178765)) (lf 1026943867054456839))) (node (node (node (lf 9887797121270329483268) (lf 1080947480969445400) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 135802505322647) (lf 1026922976333365306) (lf 135802505322647) (lf 135802505322647)) (node (lf 15772475619) (lf 90162772344844) (lf 15772475619) (lf 15772475619)) (node (lf 3227975) (lf 8781541988576371720240) (lf 3227975) (lf 3227975))) (node (node (lf 84122774184073) (lf 7379562406379015110684) (lf 84122774184073) (lf 84122774184073)) (node (lf 175926223028256) (lf 9150566955237920948296) (lf 175926223028256) (lf 175926223028256)) (node (lf 1957999) (lf 7305631310497920057364) (lf 1957999) (lf 1957999)) (lf 119856968712216)) (node (node (lf 123158188531868) (lf 8043681230626878980140) (lf 123158188531868) (lf 123158188531868)) (node (lf 114912455598217) (lf 8855491123045232099428) (lf 114912455598217) (lf 114912455598217)) (node (lf 206716307046488) (lf 87966836064282) (lf 206716307046488) (lf 206716307046488)) (lf 119859250413626)) (node (node (lf 1062952877965025444) (lf 8486484157588052852788) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 103367511432038939215151126) (lf 882780298319052808) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3227927) (lf 101166076215332) (lf 3227927) (lf 3227927)) (lf 6715317487938654404632))) (node (node (node (lf 5436219409) (lf 8634103130781108699160) (lf 5436219409) (lf 5436219409)) (node (lf 12416622745) (lf 8855446063959214129210) (lf 12416622745) (lf 12416622745)) (node (lf 1892455) (lf 130849266024460) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 12348751946) (lf 3391845) (lf 3391845))) (node (node (lf 32437673615379) (lf 981870486714155036) (lf 32437673615379) (lf 32437673615379)) (node (lf 9445602263833815416992) (lf 1026940568519524428) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1974385) (lf 891813891221798932) (lf 1974385) (lf 1974385)) (lf 117658213859356)) (node (node (lf 15369347237) (lf 8486484153190006341676) (lf 15369347237) (lf 15369347237)) (node (lf 5436448781) (lf 666607513386516488) (lf 5436448781) (lf 5436448781)) (node (lf 140753462083774) (lf 12348751898) (lf 140753462083774) (lf 140753462083774)) (lf 131954281152576)) (node (node (lf 62126769446957) (lf 8043645207327418089526) (lf 62126769446957) (lf 62126769446957)) (node (lf 66526426767385) (lf 1071957875511640072) (lf 66526426767385) (lf 66526426767385)) (node (lf 3260709) (lf 1071947978161602598) (lf 3260709) (lf 3260709)) (lf 8264916047727113371672)))) (node (node (node (node (lf 9518817198302440767492) (lf 8264961083723387158552) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 102266796671155) (lf 8634040096878999814198) (lf 102266796671155) (lf 102266796671155)) (node (lf 53332690034767) (lf 81366679191564) (lf 53332690034767) (lf 53332690034767)) (node (lf 3309873) (lf 1071953475719790634) (lf 3309873) (lf 3309873))) (node (node (lf 47830836387863) (lf 7084360458003596869660) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107373) (lf 8412679173491640680512) (lf 12685107373) (lf 12685107373)) (node (lf 66528037642343) (lf 114354578604044) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359091) (lf 1071965570348154950) (lf 3359091) (lf 3359091))) (node (node (lf 2214846487) (lf 8855446047466539712540) (lf 2214846487) (lf 2214846487)) (node (lf 47834057990211) (lf 8634058128869695373398) (lf 47834057990211) (lf 47834057990211)) (node (lf 1666396739890462770) (lf 7010510428015306260502) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 128654404042796)) (node (node (lf 12416491657) (lf 8855274923874838855732) (lf 12416491657) (lf 12416491657)) (node (lf 62128917192777) (lf 6125039683181291503624) (lf 62128917192777) (lf 62128917192777)) (node (lf 3326211) (lf 855771895097180192) (lf 3326211) (lf 3326211)) (lf 126458199326806))) (node (node (node (lf 9739988966106397196292) (lf 8855301930079440338968) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 30239992635415) (lf 7379562422871689527354) (lf 30239992635415) (lf 30239992635415)) (node (lf 140752589668560) (lf 2818785292) (lf 140752589668560) (lf 140752589668560)) (node (lf 3277119) (lf 6979928106) (lf 3277119) (lf 3277119))) (node (node (lf 18143619768329) (lf 8412535038512355262492) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638576148511) (lf 8634112159970596012096) (lf 34638576148511) (lf 34638576148511)) (node (lf 130857723322594) (lf 792714901499101204) (lf 130857723322594) (lf 130857723322594)) (lf 622599)) (node (node (lf 35736342700049) (lf 8043618180232095678508) (lf 35736342700049) (lf 35736342700049)) (node (lf 48933166964745) (lf 8855464095949909688410) (lf 48933166964745) (lf 48933166964745)) (node (lf 16712130775) (lf 882787995303313430) (lf 16712130775) (lf 16712130775)) (lf 12214435894)) (node (node (lf 10994736881380318609451) (lf 1008905279020564532) (lf 10994736881380318609451) (lf 10994736881380318609451)) (node (lf 14698602707) (lf 6494001586253917896712) (lf 14698602707) (lf 14698602707)) (node (lf 3293453) (lf 891802890870800420) (lf 3293453) (lf 3293453)) (lf 136354475212896))) (node (node (node (lf 647185) (lf 8486466127796380549144) (lf 647185) (lf 647185)) (node (lf 9076626847213796245654) (lf 8043744288718243676218) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 57731139018789) (lf 90166933094412) (lf 57731139018789) (lf 57731139018789)) (node (lf 3195211) (lf 1071953475720003632) (lf 3195211) (lf 3195211))) (node (node (lf 101715094462601) (lf 8265006121918684200988) (lf 101715094462601) (lf 101715094462601)) (node (lf 106115691389089) (lf 8855464086054305038408) (lf 106115691389089) (lf 106115691389089)) (node (lf 62129856897103) (lf 738671707715567636) (lf 62129856897103) (lf 62129856897103)) (lf 1053925882802143239)) (node (node (lf 2885984291) (lf 1026915279751970860) (lf 2885984291) (lf 2885984291)) (node (lf 58829174317131) (lf 74768535617544) (lf 58829174317131) (lf 58829174317131)) (node (lf 17181909176) (lf 91262283989018) (lf 17181909176) (lf 17181909176)) (lf 128655343566906)) (node (node (lf 1062952877965025444) (lf 8486511179185817124916) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1108007568553951430) (lf 1071931485487185928) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3162395) (lf 855774094120435748) (lf 3162395) (lf 3162395)) (lf 702645109854011416))) (node (node (node (lf 5570256915) (lf 8855491081263790243864) (lf 5570256915) (lf 5570256915)) (node (lf 136902151184537) (lf 8634112156672061128762) (lf 136902151184537) (lf 136902151184537)) (node (lf 57731273252903) (lf 96762929217548) (lf 57731273252903) (lf 57731273252903)) (node (lf 3457383) (lf 114361558171728) (lf 3457383) (lf 3457383))) (node (node (lf 1286173) (lf 1053928081825824796) (lf 1286173) (lf 1286173)) (node (lf 5033746499) (lf 1117012562409111628) (lf 5033746499) (lf 5033746499)) (node (lf 1657386792662138928) (lf 891794095046443028) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 126454307012636)) (node (node (lf 1368103) (lf 8412724198492798189612) (lf 1368103) (lf 1368103)) (node (lf 6376005711) (lf 7305577260705321746440) (lf 6376005711) (lf 6376005711)) (node (lf 2105537) (lf 107757106135066) (lf 2105537) (lf 2105537)) (lf 119860189937736)) (node (node (lf 11216124835161333678096) (lf 900819986133090358) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 6107521051) (lf 882780298721918984) (lf 6107521051) (lf 6107521051)) (node (lf 3260711) (lf 101166210433062) (lf 3260711) (lf 3260711)) (lf 8855211858086892765208)))) (node (node (node (node (lf 4630585349) (lf 8855256894083166552088) (lf 4630585349) (lf 4630585349)) (node (lf 1387137825643986964) (lf 8634058111277509328950) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123710025195735) (lf 81368826675212) (lf 123710025195735) (lf 123710025195735)) (node (lf 3473717) (lf 12348751914) (lf 3473717) (lf 3473717))) (node (node (lf 84023517438318590189256710) (lf 8043591149838238384156) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12953559197) (lf 8265123235300205346880) (lf 12953559197) (lf 12953559197)) (node (lf 62129454227529) (lf 130849266286604) (lf 62129454227529) (lf 62129454227529)) (node (lf 3252619) (lf 130849266401354) (lf 3252619) (lf 3252619))) (node (node (lf 6375596059) (lf 8855464061865049227292) (lf 6375596059) (lf 6375596059)) (node (lf 98531217785703672605851654) (lf 8486529212276024311894) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1859795) (lf 82469278007318) (lf 1859795) (lf 1859795)) (lf 102266661453876)) (node (node (lf 101166211170440) (lf 8043645206227906461748) (lf 101166211170440) (lf 101166211170440)) (node (lf 101553901350691461164236816) (lf 7305631303900850290696) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3547567) (lf 999887084515311648) (lf 3547567) (lf 3547567)) (lf 1008926169741606919))) (node (node (node (lf 9740205143287027277830) (lf 8265042148516679974936) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 11437512784544503578646) (lf 8486367067296275890234) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1859683) (lf 108856348983308) (lf 1859683) (lf 1859683)) (node (lf 3408193) (lf 891813893100847152) (lf 3408193) (lf 3408193))) (node (node (lf 48930482233365) (lf 7084387479601361141788) (lf 48930482233365) (lf 48930482233365)) (node (lf 106115691405495) (lf 1008916274136842312) (lf 106115691405495) (lf 106115691405495)) (node (lf 15973834978) (lf 81368826724372) (lf 15973834978) (lf 15973834978)) (lf 98966247473176)) (node (node (lf 87045020344130017658339344) (lf 864785691555921964) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 57729259970569) (lf 9150639022727563657306) (lf 57729259970569) (lf 57729259970569)) (node (lf 2023607) (lf 82470352011286) (lf 2023607) (lf 2023607)) (lf 125356540198966)) (node (node (lf 26941055131661) (lf 1080962874132234292) (lf 26941055131661) (lf 26941055131661)) (node (lf 14094467220) (lf 7305658325498614562824) (lf 14094467220) (lf 14094467220)) (node (lf 3244303) (lf 1071946878649974820) (lf 3244303) (lf 3244303)) (lf 128658296356966))) (node (node (node (lf 1140957193) (lf 8412697165899917639704) (lf 1140957193) (lf 1140957193)) (node (lf 12416639157) (lf 8265123232001670463546) (lf 12416639157) (lf 12416639157)) (node (lf 1603338648727093284) (lf 96760244813836) (lf 1603338648727093284) (lf 1603338648727093284)) (node (lf 3277139) (lf 104465953521726) (lf 3277139) (lf 3277139))) (node (node (lf 101715631349897) (lf 8855301932278463594524) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557105825) (lf 9150666034429723279432) (lf 106115557105825) (lf 106115557105825)) (node (lf 13503521126143666798638) (lf 101165002211348) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 94568469331996)) (node (node (lf 55528357404707) (lf 8265105209906579554348) (lf 55528357404707) (lf 55528357404707)) (node (lf 44535388921925) (lf 74769609359368) (lf 44535388921925) (lf 44535388921925)) (node (lf 17181802684) (lf 104457765732378) (lf 17181802684) (lf 17181802684)) (lf 12885524544)) (node (node (lf 3154468903) (lf 837769591349788726) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 792708306174345224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3293467) (lf 90166933405732) (lf 3293467) (lf 3293467)) (lf 8412417942723020161048))) (node (node (node (lf 29138736029715) (lf 6862963500321660567580) (lf 29138736029715) (lf 29138736029715)) (node (lf 34638576050203) (lf 8043681241621995257920) (lf 34638576050203) (lf 34638576050203)) (node (lf 108203214782563847118798886) (lf 107764488110092) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (node (lf 3441003) (lf 882809985535868990) (lf 3441003) (lf 3441003))) (node (node (lf 15944730714125) (lf 8412679153700431380508) (lf 15944730714125) (lf 15944730714125)) (node (lf 55530505150531) (lf 1080987063388209228) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507191877809) (lf 738672804676976662) (lf 132507191877809) (lf 132507191877809)) (lf 136349911810076)) (node (node (lf 10847144912193109417990) (lf 8634103141776224976940) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7449731147) (lf 7010438362724686807048) (lf 7449731147) (lf 7449731147)) (node (lf 17248952545) (lf 6979928090) (lf 17248952545) (lf 17248952545)) (lf 136352864600136)) (node (node (lf 16174817457) (lf 8855337975369133785142) (lf 16174817457) (lf 16174817457)) (node (lf 1818843) (lf 891787498916200456) (lf 1818843) (lf 1818843)) (node (lf 3195179) (lf 936839987327483942) (lf 3195179) (lf 3195179)) (lf 810731500911099928)))) (node (node (node (node (lf 2483200005) (lf 8633913979596758794264) (lf 2483200005) (lf 2483200005)) (node (lf 101716973625493) (lf 8486511180285328752694) (lf 101716973625493) (lf 101716973625493)) (node (lf 123160269373654) (lf 101165136265228) (lf 123160269373654) (lf 123160269373654)) (node (lf 3359035) (lf 107759119401002) (lf 3359035) (lf 3359035))) (node (node (lf 14362542231) (lf 8855247889082935050268) (lf 14362542231) (lf 14362542231)) (node (lf 7084401006900703232156) (lf 8855419045659984740416) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 13282196226605860028488) (lf 675621310784782356) (lf 13282196226605860028488) (lf 13282196226605860028488)) (lf 3449251)) (node (node (lf 18144022470681) (lf 810742496027377708) (lf 18144022470681) (lf 18144022470681)) (node (lf 126458200129735) (lf 8855491115348650704982) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121147495) (lf 8781442895090918227990) (lf 8121147495) (lf 8121147495)) (lf 119858847760436)) (node (node (lf 58827026571307) (lf 8855301945472603127860) (lf 58827026571307) (lf 58827026571307)) (node (lf 16107962577) (lf 6493992579054663139336) (lf 16107962577) (lf 16107962577)) (node (lf 3227913) (lf 747687700915863588) (lf 3227913) (lf 3227913)) (lf 126458467762266))) (node (node (node (lf 42333143932933) (lf 981868287690899480) (lf 42333143932933) (lf 42333143932933)) (node (lf 135802505339063) (lf 8265042167208377647162) (lf 135802505339063) (lf 135802505339063)) (node (lf 7181492323) (lf 855771894291628044) (lf 7181492323) (lf 7181492323)) (node (lf 3195205) (lf 7305766433879904206896) (lf 3195205) (lf 3195205))) (node (node (lf 10330573011789929414664) (lf 8264979100320919928860) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 105565935583414) (lf 8634040106774604464200) (lf 105565935583414) (lf 105565935583414)) (node (lf 16175177957) (lf 720657307058569236) (lf 16175177957) (lf 16175177957)) (lf 109961363914776)) (node (node (lf 123708011454621) (lf 8486367059599694495788) (lf 123708011454621) (lf 123708011454621)) (node (lf 99135754527527676485877828) (lf 8634112177562782056544) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2039929) (lf 792721498568917018) (lf 2039929) (lf 2039929)) (lf 136351656640566)) (node (node (lf 1351106279510458380) (lf 8486466143189543338036) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 52232775720983) (lf 8781397851398063046664) (lf 52232775720983) (lf 52232775720983)) (node (lf 3358995) (lf 792723700276658212) (lf 3358995) (lf 3358995)) (lf 136355146301546))) (node (node (node (lf 2214731785) (lf 8486511163792654336024) (lf 2214731785) (lf 2214731785)) (node (lf 12416639129) (lf 8855419042361449857082) (lf 12416639129) (lf 12416639129)) (node (lf 129757741858980) (lf 108856349114380) (lf 129757741858980) (lf 129757741858980)) (node (lf 3162463) (lf 108863999787078) (lf 3162463) (lf 3162463))) (node (node (lf 828750302635262088) (lf 8265042150715703230492) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9445602264933595545776) (lf 1035945568885194828) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 16175194347) (lf 828759098391920660) (lf 16175194347) (lf 16175194347)) (lf 102265050841116)) (node (node (lf 55528894275589) (lf 8855401020266358947884) (lf 55528894275589) (lf 55528894275589)) (node (lf 42336231399437) (lf 891787497707765768) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040845503) (lf 1071953475719790618) (lf 16040845503) (lf 16040845503)) (lf 1035933474257108999)) (node (node (lf 7449600047) (lf 8633913996089433210934) (lf 7449600047) (lf 7449600047)) (node (lf 48934106505241) (lf 101164197167112) (lf 48934106505241) (lf 48934106505241)) (node (lf 3244321) (lf 101166210170918) (lf 3244321) (lf 3244321)) (lf 7084324427007554584600))) (node (node (node (lf 99516339658901) (lf 8043555121041219354652) (lf 99516339658901) (lf 99516339658901)) (node (lf 105016045559987) (lf 981890277923455040) (lf 105016045559987) (lf 105016045559987)) (node (lf 1108016365720846534) (lf 12348751884) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3285391) (lf 104460584566846) (lf 3285391) (lf 3285391))) (node (node (lf 2214830101) (lf 8265123215508996046876) (lf 2214830101) (lf 2214830101)) (node (lf 97926681079912863791333380) (lf 1080989262411497548) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1085498367919390896) (lf 720658406570197014) (lf 1085498367919390896) (lf 1085498367919390896)) (lf 105564659515436)) (node (node (lf 11879637157) (lf 7896026217641687826484) (lf 11879637157) (lf 11879637157)) (node (lf 100949364644900102929465414) (lf 738665108095582216) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 3187075) (lf 87965896622112) (lf 3187075) (lf 3187075)) (lf 15301640268)) (node (node (lf 3959857203) (lf 1026920777310109750) (lf 3959857203) (lf 3959857203)) (node (lf 745549) (lf 74772696875016) (lf 745549) (lf 745549)) (node (lf 3375405) (lf 1071947978161864742) (lf 3375405) (lf 3375405)) (lf 8412526029114077249560))))) (node (node (node (node (node (lf 548869) (lf 819738700165857304) (lf 548869) (lf 548869)) (node (lf 12282405043) (lf 8265105215404137693238) (lf 12282405043) (lf 12282405043)) (node (lf 1567305452923486236) (lf 81365605449740) (lf 1567305452923486236) (lf 1567305452923486236)) (node (lf 3178801) (lf 96761989693482) (lf 3178801) (lf 3178801))) (node (node (lf 1237015) (lf 8855211860285916020764) (lf 1237015) (lf 1237015)) (node (lf 12752216242) (lf 1080969471202000960) (lf 12752216242) (lf 12752216242)) (node (lf 62129454243941) (lf 1071964470836232204) (lf 62129454243941) (lf 62129454243941)) (node (lf 3457393) (lf 936857579513528390) (lf 3457393) (lf 3457393))) (node (node (lf 12617777309) (lf 8412724189696705167388) (lf 12617777309) (lf 12617777309)) (node (lf 47834058006599) (lf 1117024657037197388) (lf 47834058006599) (lf 47834058006599)) (node (lf 811091) (lf 828752501456273430) (lf 811091) (lf 811091)) (lf 123156845821996)) (node (node (lf 12416508041) (lf 8043618184630142189620) (lf 12416508041) (lf 12416508041)) (node (lf 62127843434569) (lf 855758700152045576) (lf 62127843434569) (lf 62127843434569)) (node (lf 3260675) (lf 101165807894560) (lf 3260675) (lf 3260675)) (lf 981902372551442439))) (node (node (node (lf 319495) (lf 8412580072309605793816) (lf 319495) (lf 319495)) (node (lf 846777897163456660) (lf 8855464076158700388406) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 141302345490641) (lf 87963077918732) (lf 141302345490641) (lf 141302345490641)) (node (lf 3162431) (lf 114354578604074) (lf 3162431) (lf 3162431))) (node (node (lf 18143619768341) (lf 7896026204447548293148) (lf 18143619768341) (lf 18143619768341)) (node (lf 35738356211759) (lf 8486529200181396406336) (lf 35738356211759) (lf 35738356211759)) (node (lf 1630363545429098538) (lf 738671705165348884) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 3219847)) (node (node (lf 35736342732825) (lf 8264961094718503436332) (lf 35736342732825) (lf 35736342732825)) (node (lf 57729259987013) (lf 9150593986731289870426) (lf 57729259987013) (lf 57729259987013)) (node (lf 7986667575) (lf 7305766419586253045782) (lf 7986667575) (lf 7986667575)) (lf 136351522422836)) (node (node (lf 58827831861283) (lf 9150485879449511854132) (lf 58827831861283) (lf 58827831861283)) (node (lf 12470404365078690807826) (lf 8191093033839028895752) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 3195149) (lf 101166075953188) (lf 3195149) (lf 3195149)) (lf 125359358771296))) (node (node (node (lf 9887797121271134814221) (lf 8043744270026546003992) (lf 9887797121271134814221) (lf 9887797121271134814221)) (node (lf 7010591510958326464662) (lf 1035930175722324026) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 128658297356515) (lf 855774093314916364) (lf 128658297356515) (lf 128658297356515)) (node (lf 3260743) (lf 936845484885622832) (lf 3260743) (lf 3260743))) (node (node (lf 101715094462613) (lf 864776895462899740) (lf 101715094462613) (lf 101715094462613)) (node (lf 175926222913568) (lf 8412724213885960978504) (lf 175926222913568) (lf 175926222913568)) (node (lf 62129856929895) (lf 720657309206052884) (lf 62129856929895) (lf 62129856929895)) (lf 123155503644696)) (node (node (lf 123158188531864) (lf 963864884029259820) (lf 123158188531864) (lf 123158188531864)) (node (lf 110514207752328) (lf 9150666049822886068324) (lf 110514207752328) (lf 110514207752328)) (node (lf 17181909238) (lf 90162772344858) (lf 17181909238) (lf 17181909238)) (lf 123157785346106)) (node (node (lf 129754184655012) (lf 8634058110177997701172) (lf 129754184655012) (lf 129754184655012)) (node (lf 103367511405016791359471638) (lf 891787497708011528) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3277079) (lf 101166076330020) (lf 3277079) (lf 3277079)) (lf 6862891440528599253016))) (node (node (node (lf 1812111379) (lf 8855464059666025971736) (lf 1812111379) (lf 1812111379)) (node (lf 16711622837) (lf 8486529196882861523002) (lf 16711622837) (lf 16711622837)) (node (lf 57731273482279) (lf 855780690384781324) (lf 57731273482279) (lf 57731273482279)) (node (lf 3424613) (lf 122058139484234) (lf 3424613) (lf 3424613))) (node (node (lf 10404224882845128286226) (lf 1008892084881031196) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 4765294659) (lf 1035947767908483148) (lf 4765294659) (lf 4765294659)) (node (lf 62129856913457) (lf 101165002473492) (lf 62129856913457) (lf 62129856913457)) (lf 119857237147676)) (node (node (lf 15369412773) (lf 8634058105779951190060) (lf 15369412773) (lf 15369412773)) (node (lf 5167947789) (lf 5903624711100845686792) (lf 5167947789) (lf 5167947789)) (node (lf 2105593) (lf 12348882970) (lf 2105593) (lf 2105593)) (lf 136352327729216)) (node (node (lf 62126769446929) (lf 8412580088802280210486) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 7305766411889671651336) (lf 1794139) (lf 1794139)) (node (lf 3162407) (lf 792724798848761894) (lf 3162407) (lf 3162407)) (lf 8412490000317058220056)))) (node (node (node (node (lf 872488965) (lf 8412535036313332006936) (lf 872488965) (lf 872488965)) (node (lf 1482805) (lf 8855401025763917086774) (lf 1482805) (lf 1482805)) (node (lf 52232909938767) (lf 101165002031116) (lf 52232909938767) (lf 52232909938767)) (node (lf 3375413) (lf 104465953177642) (lf 3375413) (lf 3375413))) (node (node (lf 47832447000599) (lf 7379508363183486566428) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 8486466149786613104704) (lf 12685107357) (lf 12685107357)) (node (lf 62129454243913) (lf 5906186252) (lf 62129454243913) (lf 62129454243913)) (node (lf 3391859) (lf 114355115524170) (lf 3391859) (lf 3391859))) (node (node (lf 4228128799) (lf 9150593952646429409308) (lf 4228128799) (lf 4228128799)) (node (lf 56630151012419) (lf 8412724221582542372950) (lf 56630151012419) (lf 56630151012419)) (node (lf 2023651) (lf 747680006481952790) (lf 2023651) (lf 2023651)) (lf 131952938975276)) (node (node (lf 12416589961) (lf 7379562419573154644020) (lf 12416589961) (lf 12416589961)) (node (lf 62127843385361) (lf 720650709988802568) (lf 62127843385361) (lf 62127843385361)) (node (lf 3449251) (lf 891800692116209696) (lf 3449251) (lf 3449251)) (lf 128657222615126))) (node (node (node (lf 79791760533807327459983364) (lf 900803493458673688) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 34638307581975) (lf 864793388137316410) (lf 34638307581975) (lf 34638307581975)) (node (lf 140752589668512) (lf 96760244682764) (lf 140752589668512) (lf 140752589668512)) (node (lf 3309887) (lf 130849266286634) (lf 3309887) (lf 3309887))) (node (node (lf 48930482233367) (lf 8486322014807327686684) (lf 48930482233367) (lf 48930482233367)) (node (lf 96111964126363120197550110) (lf 8855473088855513284672) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130857723322594) (lf 101165002080276) (lf 130857723322594) (lf 130857723322594)) (lf 16643981319)) (node (node (lf 53328528744465) (lf 8633913990591875072044) (lf 53328528744465) (lf 53328528744465)) (node (lf 57729259986953) (lf 9150612001129799385178) (lf 57729259986953) (lf 57729259986953)) (node (lf 16712130743) (lf 7674728322658879438870) (lf 16712130743) (lf 16712130743)) (lf 117659958689846)) (node (node (lf 10994736881380318601250) (lf 1026919677798481972) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 14161584277) (lf 828753600028393480) (lf 14161584277) (lf 14161584277)) (node (lf 3326221) (lf 90164919877668) (lf 3326221) (lf 3326221)) (lf 126459138850916))) (node (node (node (lf 385055) (lf 8634040080386325397528) (lf 385055) (lf 385055)) (node (lf 9076653869361651826838) (lf 8265105217603160948794) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1603338648727339076) (lf 91262283989004) (lf 1603338648727339076) (lf 1603338648727339076)) (node (lf 3342667) (lf 96764003287088) (lf 3342667) (lf 3342667))) (node (node (lf 88520954912905) (lf 8412580074508629049372) (lf 88520954912905) (lf 88520954912905)) (node (lf 106115691323553) (lf 9150611991234194735176) (lf 106115691323553) (lf 106115691323553)) (node (lf 62129856897071) (lf 747678904822841364) (lf 62129856897071) (lf 62129856897071)) (lf 128653061865496)) (node (node (lf 2886000675) (lf 1035922479140929580) (lf 2886000675) (lf 2886000675)) (node (lf 58829979623499) (lf 720650709317550088) (lf 58829979623499) (lf 58829979623499)) (node (lf 2105581) (lf 855775192826560538) (lf 2105581) (lf 2105581)) (lf 131953878499386)) (node (node (lf 3288719403) (lf 8634085131775761973300) (lf 3288719403) (lf 3288719403)) (node (lf 999917328870719638) (lf 828759097586614280) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195163) (lf 891802891139465252) (lf 3195163) (lf 3195163)) (lf 7895909108658213191704))) (node (node (node (lf 82814444134824463330082835) (lf 9150638986443679940632) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 16711622809) (lf 8855491099955487916090) (lf 16711622809) (lf 16711622809)) (node (lf 56631493189671) (lf 96764002959372) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342697) (lf 12348883032) (lf 3342697) (lf 3342697))) (node (node (lf 18143888236565) (lf 1080949679992700956) (lf 18143888236565) (lf 18143888236565)) (node (lf 1613893) (lf 1026943867054456908) (lf 1613893) (lf 1613893)) (node (lf 1657386792661942320) (lf 936830091722833940) (lf 1657386792661942320) (lf 1657386792661942320)) (lf 1053928081825431559)) (node (node (lf 56628540203047) (lf 8486511174787770613804) (lf 56628540203047) (lf 56628540203047)) (node (lf 7449747535) (lf 666607516607741960) (lf 7449747535) (lf 7449747535)) (node (lf 17249018097) (lf 108856617779226) (lf 17249018097) (lf 17249018097)) (lf 123158724870216)) (node (node (lf 12953460909) (lf 7896107283534492270646) (lf 12953460909) (lf 12953460909)) (node (lf 52232909840411) (lf 882780299661443080) (lf 52232909840411) (lf 52232909840411)) (node (lf 3309863) (lf 101166210678822) (lf 3309863) (lf 3309863)) (lf 9150359763266782461976)))) (node (node (node (node (lf 1409392645) (lf 837753098675372056) (lf 1409392645) (lf 1409392645)) (node (lf 169328347742228) (lf 8855419040162426601526) (lf 169328347742228) (lf 169328347742228)) (node (lf 15101321435) (lf 81369766199308) (lf 15101321435) (lf 15101321435)) (node (lf 3522869) (lf 12348882986) (lf 3522869) (lf 3522869))) (node (node (lf 84023517546408279781031942) (lf 8264952078723155656732) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12685058221) (lf 8412697187890150195264) (lf 12685058221) (lf 12685058221)) (node (lf 66527500738633) (lf 6980042764) (lf 66527500738633) (lf 66527500738633)) (lf 3375481)) (node (node (lf 6375596055) (lf 8634112140179386712092) (lf 6375596055) (lf 6375596055)) (node (lf 127008023060679) (lf 8634103164865969160278) (lf 127008023060679) (lf 127008023060679)) (node (lf 1859763) (lf 7010555464011580047382) (lf 1859763) (lf 1859763)) (lf 105565196386356)) (node (node (lf 101166882275464) (lf 8265006135112823734324) (lf 101166882275464) (lf 101166882275464)) (node (lf 132506252353737) (lf 720650712136286216) (lf 132506252353737) (lf 132506252353737)) (node (lf 3383707) (lf 87967910150176) (lf 3383707) (lf 3383707)) (lf 123159932829786))) (node (node (node (lf 13490135177) (lf 8412616101106624823320) (lf 13490135177) (lf 13490135177)) (node (lf 11437512780695877238806) (lf 8855301948771138011194) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6913040483) (lf 4966268940) (lf 6913040483) (lf 6913040483)) (node (lf 3440961) (lf 101166881521712) (lf 3440961) (lf 3440961))) (node (node (lf 48929945329673) (lf 837755297698627612) (lf 48929945329673) (lf 48929945329673)) (node (lf 12953575611) (lf 1053952271081635912) (lf 12953575611) (lf 12953575611)) (node (lf 16175177963) (lf 81369766248468) (lf 16175177963) (lf 16175177963)) (lf 100065759117336)) (node (node (lf 87046200935750735069642768) (lf 7896071249239915102252) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 48933703852041) (lf 8486529217773582450784) (lf 48933703852041) (lf 48933703852041)) (node (lf 16577781975) (lf 82470352125974) (lf 16577781975) (lf 16577781975)) (lf 126456051843126)) (node (node (lf 24741897609229) (lf 8043744285419708792884) (lf 24741897609229) (lf 24741897609229)) (node (lf 1605780) (lf 747672309900558344) (lf 1605780) (lf 1605780)) (node (lf 3260687) (lf 828759099465662500) (lf 3260687) (lf 3260687)) (lf 131956831289446))) (node (node (node (lf 2214731789) (lf 8486484142194890063896) (lf 2214731789) (lf 2214731789)) (node (lf 101717107974297) (lf 8412697184591615311930) (lf 101717107974297) (lf 101717107974297)) (node (lf 125909316706469) (lf 12348375052) (lf 125909316706469) (lf 125909316706469)) (node (lf 3359063) (lf 107764488159300) (lf 3359063) (lf 3359063))) (node (node (lf 720660063086346376) (lf 900805692481929244) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 106115288670369) (lf 981902372551442508) (lf 106115288670369) (lf 106115288670369)) (node (lf 13503521126143398363182) (lf 855765297221943316) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 810733698323546119)) (node (node (lf 55528894275619) (lf 8412679162496524402732) (lf 55528894275619) (lf 55528894275619)) (node (lf 5436448843) (lf 792708304429219848) (lf 5436448843) (lf 5436448843)) (node (lf 17248936159) (lf 4966400026) (lf 17248936159) (lf 17248936159)) (lf 981890277923356679)) (node (node (lf 4228243499) (lf 8043618185729653817398) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769431) (lf 8191147077034557440008) (lf 66526963769431) (lf 66526963769431)) (node (lf 3326235) (lf 1071946878650236964) (lf 3326235) (lf 3326235)) (lf 8486204919017992585240))) (node (node (node (lf 29139004465171) (lf 7084324429206577840156) (lf 29139004465171) (lf 29139004465171)) (node (lf 1414164371814629418) (lf 8265042170506912530496) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 108203214755541699262988326) (lf 108863999754252) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (node (lf 3457387) (lf 891817184790626366) (lf 3457387) (lf 3457387))) (node (node (lf 1946378261) (lf 8486466129995403804700) (lf 1946378261) (lf 1946378261)) (node (lf 55530505183301) (lf 1117015860944044108) (lf 55530505183301) (lf 55530505183301)) (node (lf 132507057660081) (lf 82466190868502) (lf 132507057660081) (lf 132507057660081)) (lf 98967589650476)) (node (node (lf 88859811120685952352403462) (lf 8855464070661142249516) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 6375989319) (lf 7305586267904576503816) (lf 6375989319) (lf 6375989319)) (node (lf 17248952513) (lf 6980042778) (lf 17248952513) (lf 17248952513)) (lf 14362001484)) (node (node (lf 131954281685164) (lf 963870381587398710) (lf 131954281685164) (lf 131954281685164)) (node (lf 1794258) (lf 8191246156226359771144) (lf 1794258) (lf 1794258)) (node (lf 3244331) (lf 91265371291686) (lf 3244331) (lf 3244331)) (lf 7896017195049270280216)))) (node (node (node (node (lf 4630683653) (lf 864774696439644184) (lf 4630683653) (lf 4630683653)) (node (lf 846777897163571364) (lf 8634085132875273601078) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 1843297) (lf 882787994900283404) (lf 1843297) (lf 1843297)) (node (lf 3391803) (lf 108856617779242) (lf 3391803) (lf 3391803))) (node (node (lf 117659959230615) (lf 6863008536317934354460) (lf 117659959230615) (lf 117659959230615)) (node (lf 1564735) (lf 9150566950839874437184) (lf 1564735) (lf 1564735)) (node (lf 1925227) (lf 828744804740546580) (lf 1925227) (lf 1925227)) (lf 3473785)) (node (node (lf 35736342749213) (lf 8043591158634331406380) (lf 35736342749213) (lf 35736342749213)) (node (lf 126458200129735) (lf 9150639020528540401750) (lf 126458200129735) (lf 126458200129735)) (node (lf 8121147479) (lf 855785094336987158) (lf 8121147479) (lf 8121147479)) (lf 123157382692916)) (node (node (lf 32438613270563) (lf 900818886621462580) (lf 32438613270563) (lf 32438613270563)) (node (lf 1728595) (lf 7010501413119470108680) (lf 1728595) (lf 1728595)) (node (lf 3260681) (lf 828753601907441700) (lf 3260681) (lf 3260681)) (lf 128657491050586))) (node (node (node (lf 42334217805837) (lf 1026904284635693080) (lf 42334217805837) (lf 42334217805837)) (node (lf 135802102669463) (lf 963872580610654266) (lf 135802102669463) (lf 135802102669463)) (node (lf 7181459523) (lf 891800691847462924) (lf 7181459523) (lf 7181459523)) (node (lf 3342661) (lf 855780691190202416) (lf 3342661) (lf 3342661))) (node (node (lf 10330573015638421454856) (lf 8486340029205837201436) (lf 10330573015638421454856) (lf 10330573015638421454856)) (node (lf 1581121) (lf 8855401035659521736776) (lf 1581121) (lf 1581121)) (node (lf 16175177901) (lf 6493974571253223391252) (lf 16175177901) (lf 16175177901)) (lf 10201169944)) (node (node (lf 123708011454617) (lf 8855301941074556616748) (lf 123708011454617) (lf 123708011454617)) (node (lf 114912455614661) (lf 9150621011627589025888) (lf 114912455614661) (lf 114912455614661)) (node (lf 1693419988264484952) (lf 855771894291628058) (lf 1693419988264484952) (lf 1693419988264484952)) (lf 105565599039546)) (node (node (lf 1351104630041640972) (lf 8855401024664405458996) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 48934106488855) (lf 792708304429465608) (lf 48934106488855) (lf 48934106488855)) (node (lf 3195157) (lf 792723701350400036) (lf 3195157) (lf 3195157)) (lf 136355548954736))) (node (node (node (lf 3288473609) (lf 8634085116382599184408) (lf 3288473609) (lf 3288473609)) (node (lf 16711622839) (lf 9150566947541339553850) (lf 16711622839) (lf 16711622839)) (node (lf 125909249589412) (lf 4966400012) (lf 125909249589412) (lf 125909249589412)) (node (lf 3244383) (lf 108863999901766) (lf 3244383) (lf 3244383))) (node (node (lf 32437673631771) (lf 8486403079600620503068) (lf 32437673631771) (lf 32437673631771)) (node (lf 9445602264933595545760) (lf 1053959967663112268) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16175194343) (lf 7010555462912068419604) (lf 16175194343) (lf 16175194343)) (lf 105563585773596)) (node (node (lf 10773132750418740527108) (lf 9150548925446248644652) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 5167996941) (lf 74771756843016) (lf 5167996941) (lf 5167996941)) (node (lf 140753999085790) (lf 104465953177626) (lf 140753999085790) (lf 140753999085790)) (lf 126456722931776)) (node (node (lf 1450033) (lf 8855274924974350483510) (lf 1450033) (lf 1450033)) (node (lf 66526426882073) (lf 101164197281800) (lf 66526426882073) (lf 66526426882073)) (node (lf 3277089) (lf 855775192826593318) (lf 3277089) (lf 3277089)) (lf 774702703892070424))) (node (node (node (lf 10537345173) (lf 8264916049926136627228) (lf 10537345173) (lf 10537345173)) (node (lf 104466222637234) (lf 1008911876090331200) (lf 104466222637234) (lf 104466222637234)) (node (lf 1108016365720846502) (lf 12348882956) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3309935) (lf 1071961172301398078) (lf 3309935) (lf 3309935))) (node (node (lf 2214830093) (lf 8412697168098940895260) (lf 2214830093) (lf 2214830093)) (node (lf 15369576645) (lf 1117018059967332428) (lf 15369576645) (lf 15369576645)) (node (lf 1153054011731607728) (lf 828750302432985110) (lf 1153054011731607728) (lf 1153054011731607728)) (lf 109962706092076)) (node (node (lf 12416508069) (lf 8264961099116549947444) (lf 12416508069) (lf 12416508069)) (node (lf 1712209) (lf 747672307484540936) (lf 1712209) (lf 1712209)) (node (lf 3195139) (lf 87966836146208) (lf 3195139) (lf 3195139)) (lf 15435874380)) (node (node (lf 3557187603) (lf 1035927976699068470) (lf 3557187603) (lf 3557187603)) (node (lf 745501) (lf 999873890375778312) (lf 745501) (lf 745501)) (node (lf 3391789) (lf 91266445148198) (lf 3391789) (lf 3391789)) (lf 8486313005409049673752))))) (node (node (node (node (node (lf 286739) (lf 7896026202248525037592) (lf 286739) (lf 286739)) (node (lf 12550840499) (lf 8412679167994082541622) (lf 12550840499) (lf 12550840499)) (node (lf 1826911) (lf 738671705165299724) (lf 1826911) (lf 1826911)) (node (lf 3211569) (lf 96762929217578) (lf 3211569) (lf 3211569))) (node (node (lf 30238247673875) (lf 6715425576528734748700) (lf 30238247673875) (lf 30238247673875)) (node (lf 12953559227) (lf 8043744292016778559552) (lf 12953559227) (lf 12953559227)) (node (lf 66527500755045) (lf 108856617779212) (lf 66527500755045) (lf 66527500755045)) (node (lf 3482023) (lf 108858631077958) (lf 3482023) (lf 3482023))) (node (node (lf 12617752724) (lf 8486511165991677591580) (lf 12617752724) (lf 12617752724)) (node (lf 56630151028807) (lf 8265123247394833252438) (lf 56630151028807) (lf 56630151028807)) (node (lf 811059) (lf 738672807227195414) (lf 811059) (lf 811059)) (lf 125355869110316)) (node (node (lf 12416589989) (lf 8412553066105004310580) (lf 12416589989) (lf 12416589989)) (node (lf 62127843418185) (lf 891787497707880456) (lf 62127843418185) (lf 62127843418185)) (node (lf 3293443) (lf 101165808025632) (lf 3293443) (lf 3293443)) (lf 119861129461846))) (node (node (node (lf 581639) (lf 8486367048604578218008) (lf 581639) (lf 581639)) (node (lf 1499191) (lf 8634112154473037873206) (lf 1499191) (lf 1499191)) (node (lf 123710025113761) (lf 90162369609740) (lf 123710025113761) (lf 123710025113761)) (node (lf 3211583) (lf 5906186282) (lf 3211583) (lf 3211583))) (node (node (lf 13745439023113) (lf 8043600157037493141532) (lf 13745439023113) (lf 13745439023113)) (node (lf 35738356211743) (lf 8634103152771341254720) (lf 35738356211743) (lf 35738356211743)) (node (lf 1630363545428901930) (lf 747678904554307604) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 3416479)) (node (node (lf 53328528777241) (lf 837764093791649836) (lf 53328528777241) (lf 53328528777241)) (node (lf 40136939708425) (lf 8486529214475047567450) (lf 40136939708425) (lf 40136939708425)) (node (lf 2040055) (lf 855766397539041302) (lf 2040055) (lf 2040055)) (lf 102266795671606)) (node (node (lf 10994520702001000833058) (lf 963869282075770932) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1761491) (lf 8781388844198808289288) (lf 1761491) (lf 1761491)) (node (lf 3244301) (lf 855774093314965540) (lf 3244301) (lf 3244301)) (lf 128657893703776))) (node (node (node (lf 253969) (lf 8265105198911463276568) (lf 253969) (lf 253969)) (node (lf 9076653869361651925158) (lf 1053944574500241466) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1876069) (lf 90164919828492) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 96762929430576) (lf 3293511) (lf 3293511))) (node (node (lf 88520954929289) (lf 7896071240443822080028) (lf 88520954929289) (lf 88520954929289)) (node (lf 106115691421857) (lf 8634085142770878251080) (lf 106115691421857) (lf 106115691421857)) (node (lf 62129856929871) (lf 720657310145576980) (lf 62129856929871) (lf 62129856929871)) (lf 125354526933016)) (node (node (lf 1008911880453062808) (lf 981879282807177260) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 114362699792520) (lf 8855491124144743727206) (lf 114362699792520) (lf 114362699792520)) (node (lf 140754200477880) (lf 792723697592205338) (lf 140754200477880) (lf 140754200477880)) (lf 125356808634426)) (node (node (lf 129754989985965) (lf 8855419039062914973748) (lf 129754989985965) (lf 129754989985965)) (node (lf 103367511432038939215052822) (lf 74771757088776) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3293463) (lf 101166076461092) (lf 3293463) (lf 3293463)) (lf 7084252369413516525592))) (node (node (node (lf 5570207763) (lf 8634112137980363456536) (lf 5570207763) (lf 5570207763)) (node (lf 12953526425) (lf 8634103149472806371386) (lf 12953526425) (lf 12953526425)) (node (lf 61029942616135) (lf 882802288551657484) (lf 61029942616135) (lf 61029942616135)) (node (lf 3457381) (lf 12348883018) (lf 3457381) (lf 3457381))) (node (node (lf 10404368998033204142098) (lf 1026906483658948636) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 5033730115) (lf 1053962166686400588) (lf 5033730115) (lf 5033730115)) (node (lf 62129454063665) (lf 855765298027413524) (lf 62129454063665) (lf 62129454063665)) (lf 123155772080156)) (node (node (lf 125906229502117) (lf 8855419034664868462636) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436465227) (lf 6124985639985762959368) (lf 5436465227) (lf 5436465227)) (node (lf 2105585) (lf 891817184522125338) (lf 2105585) (lf 2105585)) (lf 13422395464)) (node (node (lf 11215908654132681342992) (lf 8633941017687197483062) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6376087635) (lf 855758700957646856) (lf 6376087635) (lf 6376087635)) (node (lf 3211559) (lf 8781442903887011250214) (lf 3211559) (lf 3211559)) (lf 8486276976612030644248)))) (node (node (node (node (lf 1409359877) (lf 8486322012608304431128) (lf 1409359877) (lf 1409359877)) (node (lf 169328347856932) (lf 8265123229802647207990) (lf 169328347856932) (lf 169328347856932)) (node (lf 12913153249393756454942) (lf 855765297221763084) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3391797) (lf 108863999754282) (lf 3391797) (lf 3391797))) (node (node (lf 47832447049751) (lf 810733699934355484) (lf 47832447049751) (lf 47832447049751)) (node (lf 12953559221) (lf 8634040102376557953088) (lf 12953559221) (lf 12953559221)) (node (lf 66527500755017) (lf 122052099522572) (lf 66527500755017) (lf 66527500755017)) (node (lf 3424627) (lf 114356189265994) (lf 3424627) (lf 3424627))) (node (node (lf 2080595991) (lf 8486529180390187106332) (lf 2080595991) (lf 2080595991)) (node (lf 56630687948871) (lf 8634085150467459645526) (lf 56630687948871) (lf 56630687948871)) (node (lf 2023635) (lf 792716001010860054) (lf 2023635) (lf 2023635)) (lf 136350985551916)) (node (node (lf 101166882275492) (lf 864790089602433076) (lf 101166882275492) (lf 101166882275492)) (node (lf 101553901283135817486237712) (lf 828750301493461000) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3482023) (lf 891800693055733792) (lf 3482023) (lf 3482023)) (lf 131955757547606))) (node (node (node (lf 9740205138888510980100) (lf 7896107267041817853976) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 65424633159703) (lf 7896071256936496496698) (lf 65424633159703) (lf 65424633159703)) (node (lf 1153045214564843680) (lf 12348243980) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3350935) (lf 6980042794) (lf 3350935) (lf 3350935))) (node (node (lf 48929945346057) (lf 8633895967397272535068) (lf 48929945346057) (lf 48929945346057)) (node (lf 11732417495893935505438) (lf 963880277192048712) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 15973843179) (lf 855765297221812244) (lf 15973843179) (lf 15973843179)) (lf 85772107743256)) (node (node (lf 53330676293657) (lf 8855274919476792344620) (lf 53330676293657) (lf 53330676293657)) (node (lf 44535120437257) (lf 9150621008329054142554) (lf 44535120437257) (lf 44535120437257)) (node (lf 2023655) (lf 936831191234461718) (lf 2023655) (lf 2023655)) (lf 119858981978166)) (node (node (lf 1417261) (lf 1035926877187440692) (lf 1417261) (lf 1417261)) (node (lf 1720516) (lf 7010510420318724866056) (lf 1720516) (lf 1720516)) (node (lf 3162383) (lf 90165859401764) (lf 3162383) (lf 3162383)) (lf 131956697071716))) (node (node (node (lf 647215) (lf 8855401009271242670104) (lf 647215) (lf 647215)) (node (lf 9076653868811560468630) (lf 8412679170193105797178) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1603338648727339044) (lf 855775192826560524) (lf 1603338648727339044) (lf 1603338648727339044)) (node (lf 3440975) (lf 891817192172601406) (lf 3440975) (lf 3440975))) (node (node (lf 101715631349909) (lf 8486367050803601473564) (lf 101715631349909) (lf 101715631349909)) (node (lf 141300197744801) (lf 8855473093253559795784) (lf 141300197744801) (lf 141300197744801)) (node (lf 61030076833871) (lf 747678906970325012) (lf 61030076833871) (lf 61030076833871)) (lf 131951596797976)) (node (node (lf 1351717) (lf 1053936877918847020) (lf 1351717) (lf 1351717)) (node (lf 58829979639883) (lf 738665108095467528) (lf 58829979639883) (lf 58829979639883)) (node (lf 2105533) (lf 91264431472666) (lf 2105533) (lf 2105533)) (lf 136351925076026)) (node (node (lf 3288719399) (lf 8855446060660679245876) (lf 3288719399) (lf 3288719399)) (node (lf 1108007568553951382) (lf 7010555456314998652936) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244315) (lf 936838887815856164) (lf 3244315) (lf 3244315)) (lf 8043483061248158040088))) (node (node (node (lf 1220629) (lf 6641602571436743295004) (lf 1220629) (lf 1220629)) (node (lf 9150449853405433594008) (lf 900825483691229248) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 61029808136231) (lf 1071953475719790604) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359083) (lf 130854232637528) (lf 3359083) (lf 3359083))) (node (node (lf 18143888236557) (lf 8043744272225569259548) (lf 18143888236557) (lf 18143888236557)) (node (lf 42336097181763) (lf 1035951066443415628) (lf 42336097181763) (lf 42336097181763)) (node (lf 1657386792259289136) (lf 81369766641684) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 128653330300956)) (node (node (lf 10846928735012479320070) (lf 9150593961442522431532) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 5302214727) (lf 6124994647185017716744) (lf 5302214727) (lf 5302214727)) (node (lf 17249018081) (lf 114354578604058) (lf 17249018081) (lf 17249018081)) (lf 125357748158536)) (node (node (lf 16174686381) (lf 8265042165009354391606) (lf 16174686381) (lf 16174686381)) (node (lf 14899962066) (lf 8781532959386884407304) (lf 14899962066) (lf 14899962066)) (node (lf 3326247) (lf 7305766428382346068006) (lf 3326247) (lf 3326247)) (lf 6715425574329711493144)))) (node (node (node (node (lf 2483134469) (lf 8043618169236979400728) (lf 2483134469) (lf 2483134469)) (node (lf 99517816152213) (lf 9150566945342316298294) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321431) (lf 82465117093900) (lf 15101321431) (lf 15101321431)) (node (lf 3359031) (lf 891817184522125354) (lf 3359031) (lf 3359031))) (node (node (lf 118209782161559) (lf 8412526031313100505116) (lf 118209782161559) (lf 118209782161559)) (node (lf 12685058205) (lf 8486484164185122619456) (lf 12685058205) (lf 12685058205)) (node (lf 66528037642313) (lf 675621309711040532) (lf 66528037642313) (lf 66528037642313)) (lf 3408249)) (node (node (lf 6375858207) (lf 8855473069064303984668) (lf 6375858207) (lf 6375858207)) (node (lf 14362935495) (lf 8634112172065223917654) (lf 14362935495) (lf 14362935495)) (node (lf 1728691) (lf 792716002755739670) (lf 1728691) (lf 1728691)) (lf 109963242962996)) (node (node (lf 101166882259080) (lf 8412580087702768582708) (lf 101166882259080) (lf 101166882259080)) (node (lf 15034097864) (lf 6125057697579801018376) (lf 15034097864) (lf 15034097864)) (node (lf 3178761) (lf 1071944679626981408) (lf 3178761) (lf 3178761)) (lf 1026940568519524359))) (node (node (node (lf 13423018121) (lf 8633977029991542095896) (lf 13423018121) (lf 13423018121)) (node (lf 101717107957911) (lf 7896107285733515526202) (lf 101717107957911) (lf 101717107957911)) (node (lf 7181475939) (lf 5905793036) (lf 7181475939) (lf 7181475939)) (node (lf 3522881) (lf 101166881636400) (lf 3522881) (lf 3522881))) (node (node (lf 48930482233353) (lf 7896044218846057807900) (lf 48930482233353) (lf 48930482233353)) (node (lf 12953575607) (lf 1080973869248512072) (lf 12953575607) (lf 12953575607)) (node (lf 15906726117) (lf 6051252713483388846100) (lf 15906726117) (lf 15906726117)) (lf 102264782405656)) (node (node (lf 106113677893785) (lf 8043645201829859950636) (lf 106113677893785) (lf 106113677893785)) (node (lf 57729796874249) (lf 8855464099248444571744) (lf 57729796874249) (lf 57729796874249)) (node (lf 16577781943) (lf 738678302235164698) (lf 16577781943) (lf 16577781943)) (lf 128655075131446)) (node (node (lf 26941055082509) (lf 8265105214304626065460) (lf 26941055082509) (lf 26941055082509)) (node (lf 1761367) (lf 747672310840082440) (lf 1761367) (lf 1761367)) (node (lf 3293455) (lf 7010555471708161441828) (lf 3293455) (lf 3293455)) (lf 136354877866086))) (node (node (node (lf 3288473613) (lf 8634058094784834912280) (lf 3288473613) (lf 3288473613)) (node (lf 12953526455) (lf 8486484160886587736122) (lf 12953526455) (lf 12953526455)) (node (lf 130307497435301) (lf 104457765732364) (lf 130307497435301) (lf 130307497435301)) (node (lf 3178845) (lf 936856486981271620) (lf 3178845) (lf 3178845))) (node (node (lf 828746454143238280) (lf 7896107269240841109532) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 141300197630113) (lf 1008923970718318668) (lf 141300197630113) (lf 141300197630113)) (node (lf 13503516619794991923246) (lf 81368826855444) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 98966515908636)) (node (node (lf 55528894341157) (lf 8486466138791496826924) (lf 55528894341157) (lf 55528894341157)) (node (lf 44535388921869) (lf 101164196659208) (lf 44535388921869) (lf 44535388921869)) (node (lf 17248936127) (lf 855780690384781338) (lf 17248936127) (lf 17248936127)) (lf 119859653066816)) (node (node (lf 7449468971) (lf 8264979114614571089974) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348761) (lf 8781442887394336833544) (lf 53332287348761) (lf 53332287348761)) (node (lf 3178785) (lf 90166933520420) (lf 3178785) (lf 3178785)) (lf 8633778871607937433624))) (node (node (node (lf 29139004497941) (lf 774704902915325980) (lf 29139004497941) (lf 29139004497941)) (node (lf 1414164371814629402) (lf 8633977051981774651456) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 131407143526599) (lf 12348637196) (lf 131407143526599) (lf 131407143526599)) (node (lf 3539307) (lf 936853181467017278) (lf 3539307) (lf 3539307))) (node (node (lf 1946378253) (lf 8634040082585348653084) (lf 1946378253) (lf 1946378253)) (node (lf 55530236715013) (lf 1035953265466703948) (lf 55530236715013) (lf 55530236715013)) (node (lf 1153054011731837136) (lf 101165136298006) (lf 1153054011731837136) (lf 1153054011731837136)) (lf 100067101294636)) (node (node (lf 15503646887) (lf 8634112148975479734316) (lf 15503646887) (lf 15503646887)) (node (lf 7449731143) (lf 675614715862499336) (lf 7449731143) (lf 7449731143)) (node (lf 17248821441) (lf 738678304785334304) (lf 17248821441) (lf 17248821441)) (lf 14630469708)) (node (node (lf 1466419) (lf 981884780365316150) (lf 1466419) (lf 1466419)) (node (lf 14899962066) (lf 8781541966586139164680) (lf 14899962066) (lf 14899962066)) (node (lf 3260715) (lf 999890383050194982) (lf 3260715) (lf 3260715)) (lf 8043591147639215128600)))) (node (node (node (node (lf 4630814725) (lf 7896071238244798824472) (lf 4630814725) (lf 4630814725)) (node (lf 846777897163571348) (lf 8855446061760190873654) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 6510288977) (lf 82468338319372) (lf 6510288977) (lf 6510288977)) (node (lf 3440955) (lf 936857579513495594) (lf 3440955) (lf 3440955))) (node (node (lf 117659959230615) (lf 7084369465202851627036) (lf 117659959230615) (lf 117659959230615)) (node (lf 35738356244535) (lf 8412724209487914467392) (lf 35738356244535) (lf 35738356244535)) (node (lf 61030076604459) (lf 7010438369321756573716) (lf 61030076604459) (lf 61030076604459)) (lf 3506553)) (node (node (lf 35736342749209) (lf 8486313016404165951532) (lf 35736342749209) (lf 35736342749209)) (node (lf 15436792007) (lf 8412724223781565628506) (lf 15436792007) (lf 15436792007)) (node (lf 8121147447) (lf 101165136691222) (lf 8121147447) (lf 8121147447)) (lf 125356405981236)) (node (node (lf 58826892337187) (lf 7896107282434980642868) (lf 58826892337187) (lf 58826892337187)) (node (lf 6107619411) (lf 7231862342004387381256) (lf 6107619411) (lf 6107619411)) (node (lf 3293449) (lf 7010510435711887654948) (lf 3293449) (lf 3293449)) (lf 131956025983066))) (node (node (node (lf 9887652997286160605188) (lf 1035911484024651800) (lf 9887652997286160605188) (lf 9887652997286160605188)) (node (lf 105015642841239) (lf 981886979388571706) (lf 105015642841239) (lf 105015642841239)) (node (lf 15504023779) (lf 87965896540172) (lf 15504023779) (lf 15504023779)) (node (lf 3162439) (lf 891809488209231920) (lf 3162439) (lf 3162439))) (node (node (lf 10330573015638421438472) (lf 8633913981795782049820) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 35738356162593) (lf 8265123239698251857992) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906676909) (lf 828750302298767380) (lf 15906676909) (lf 15906676909)) (lf 117657945423896)) (node (node (lf 105563922071704) (lf 900814488574951468) (lf 105563922071704) (lf 105563922071704)) (node (lf 110514274869385) (lf 8855473108646722584676) (lf 110514274869385) (lf 110514274869385)) (node (lf 206716307161192) (lf 891800691847462938) (lf 206716307161192) (lf 206716307161192)) (lf 12482871354)) (node (node (lf 1351106279510409228) (lf 8265123228703135580212) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 52232641372183) (lf 101164196904968) (lf 52232641372183) (lf 52232641372183)) (node (lf 3277077) (lf 855785095276511268) (lf 3277077) (lf 3277077)) (lf 6346382606463792283672))) (node (node (node (lf 3288604689) (lf 8855446045267516456984) (lf 3288604689) (lf 3288604689)) (node (lf 12953526453) (lf 8412724206189379584058) (lf 12953526453) (lf 12953526453)) (node (lf 1062975421309026468) (lf 5905924108) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3318163) (lf 108864000032838) (lf 3318163) (lf 3318163))) (node (node (lf 50029725442067) (lf 8633977032190565351452) (lf 50029725442067) (lf 50029725442067)) (node (lf 9445602264933595480224) (lf 1080981565829988428) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943847) (lf 792714903244111892) (lf 16040943847) (lf 16040943847)) (lf 109961632350236)) (node (node (lf 10773348923200854310916) (lf 8265123224305089069100) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5436448837) (lf 999873890375270408) (lf 5436448837) (lf 5436448837)) (node (lf 140753999085758) (lf 108863999754266) (lf 140753999085758) (lf 140753999085758)) (lf 128655746220096)) (node (node (lf 62126769446959) (lf 7379562420672666271798) (lf 62126769446959) (lf 62126769446959)) (node (lf 66526963769417) (lf 999900281473581064) (lf 66526963769417) (lf 66526963769417)) (node (lf 3195173) (lf 891803990382428198) (lf 3195173) (lf 3195173)) (lf 7895981166252251250712))) (node (node (node (lf 12147957909) (lf 8412490002516081475612) (lf 12147957909) (lf 12147957909)) (node (lf 104466222637234) (lf 1026926274868248640) (lf 104466222637234) (lf 104466222637234)) (node (lf 1071983720075411622) (lf 104458571202572) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3342703) (lf 891820484265033796) (lf 3342703) (lf 3342703))) (node (node (lf 103914654638229) (lf 8486484144393913319452) (lf 103914654638229) (lf 103914654638229)) (node (lf 15302459589) (lf 1053968763756265548) (lf 15302459589) (lf 15302459589)) (node (lf 1153054011597390000) (lf 720658408717680662) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 11543347244)) (node (node (lf 11208532105) (lf 8412535051706494795828) (lf 11208532105) (lf 11208532105)) (node (lf 44535523156041) (lf 74769609474056) (lf 44535523156041) (lf 44535523156041)) (node (lf 3219847) (lf 792721500313878560) (lf 3219847) (lf 3219847)) (lf 15704342604)) (node (node (lf 3959873587) (lf 1053942375476985910) (lf 3959873587) (lf 3959873587)) (node (lf 794701) (lf 1071931485487448072) (lf 794701) (lf 794701)) (node (lf 3440941) (lf 101166881308714) (lf 3440941) (lf 3440941)) (lf 8855247886883911794712))))))
set_option maxRecDepth 524288 in
private def p25141 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x343462881d104e6008402e811100d200340d981ab0bea17cc2fc86930d4a197c2cd85c30b62189c2d5803f01d603bc0798d79199e033c7b88df71f2a0af40a384271bea37cc057833500593e560e882ae9ee3017401081d100a210347c680929e4708b47b88cf882eb0bbc79182ef022205d46f28de1176a343462881d104e600840d981ab0bea1a4c2e180911f1b02bc6fa4175822200940ec8f8d17a6381468b8c6904e605340348053001a06b42fa85f30d261a942c085c30bd216c4005809502ea0144186c30d076e118c18f8e3e9f1b07640128f8d04e6053477fc1ad0bea1a4c2f48efe9f1b07640888f951a213d76206805085df37c471e8d691c322f9c6938c7f004a073c0a6805d021e01a400681b303523c942fa85f30bf2118c34986a50cbe16042cd85b10c0e16ac005802f00a207a402182ef06020e147398e751d6239da790cf8d1e423c8e6a78d59186a355401281d903663c8a790cf8d02223d7408881d91e42381468b8273029a01a40748f678ba206b2790c1d902223c840348f671f2b2f1c02e8f939e1a3e460578e269ecf0764012811104e63d9a790c1d9004a344460f82731dfe06cc79081aa9f1f159c2b14f8d9f1a353c1168cf89f1b04447b88f5d9bca37846868c5103a209cc03481b301d206ac2e8cf5d0ba13dc6088802503b208b468b8b771a22307c02e8273029a00340d981ad0bea17cc34986a50b3616c4303802f00a207a419084e3070a0e64697462d8cbe18b2170c1d9004a04447b882e11dfd3d9e77f80e91ece17b2314c1d9022209cc77f82b105c317a4349862885b30b842a782d89f1737ac1168d1e8c9b18bc32645cb8d46172a0b8c6930d4a17842f4860702be05c47c4c48503d13e1e18a83d09e773cec0d64f85804a05c22dac5b500a13dae0128f6a8b7f19ec2df463f8c7e165a344c6890c7218dc1624f8381d604fa325c0510c9616c27c0c1d31dfd3dfe320864b8d4a192a7bec22d1e193dee0d6800701c93de600680429eef3ccc2fa400580ba0dbc00245eb8bd601422dcc5b900a116be02885af0d46165c0174f75804202ac0494005865a00840024f738b5e0142780cf0102e13db67b680508d1b1a9c346850a9edf00847b74f7184e60ab2304cf330c1100ce01080329edf00440154f1b8156016c0e78f0d80423c6c32f85ed02de001c0018f0c9e3700842cf85c71e353db62da862b8cf618aa7b5c069021e09cc11680e50122182c2e74f0580160144782857c9ed3197c2fc4f678cbe174a7b2c5b100a13d8e7a982c482673cd40994f619e66169a048c06901213d7e13981a68c3b1a9c30e4f5d8cf617da7adc1a91eb300fc7abc5f90cbe16aa7aac13d08613d4e34c86349ea3182c2fa46998d361a627a7c5b700a13b1e0fd82108be317c476381e69e9b08447a5c06f07613c8e0a686319e463bfa30dc2c10c62186a7a4c17b048d3d1e32a820e9e8b07ec1074f43890e3a8a7a0c23901313cfe06982cb027d3b8e0fd8ee29e7b06a479dc0511e0a17ca79cc6a30be13cde34985e89e6b176c799c6930b353ca60128f2883d718140f54ee3841e3b8c13b4f318d52186a797c20f1e5b195429f4f2b8be63c5c0f44f29801e00aa779cef30a7d169635285a49df73bec0f44f2785da0eba792c025029a3c74791c1a91e43179c321c6a50be516ce0128f1c8b07220444c8157121d15ee2d98050800b01442d785b30af6160c2cb8643000a00ba78fc6930c853c760a681709e3700ac00080909e3300fc0f385a51e2f1a94303460b8d26170a2c4c5890c15001600283128b831a8c2e0457f804615fa78ac67b0ba13c2678485e49e27043c0484f118d461792787c6a50b9918fe351863e9e0b1a942d845d78bae04d22f5cf050b6d15fe03480510b5e16c42d9857b0afe160c2eb85cd0b8604d40738409012517162e2867b0bd53c36048802b1e171704784c6a30b2d3c1e35285bc9e0b05bc781c5890bd919c635386709e0317b402885890b6d3bfe0a6816e9dfb079c77dc0510c0a1a8c2d7468584ba151a2c7c58f0d0918662b384dd0abd164e2c986189dc73b8c30d4ef9812e092a76cced90c353bde0fd8ef58a823bce10886558d2e183e353860e8b1b1a642c686350581165632a85950d2a1502778c205043d3bbe03782109ddb15b42a246318b2a18c2775c3a701020ec2774c2c3046618c430bc6a90c2d3b9e1d38ee580fa0ec276ec2891db9184630882c30b1a18d2771c6a90c193b761318edc9dc307e41084edf806a0d1a76ec20700fe087a76dc08d04651a3e4b583ff12951726347850a8b2316442e44ed98d521a5276bc6a90ca93b5634d86109da714941eb808d07853b460f2812b05893b3e2b785449d9b0ad413f4ecb842e020a764c0c101052c167648b05090a12445814b05960a121c5804ec995fa2bec2458af69d8f1a8c3024ec585160a0a312c6a30c493b0e2b58ec18522154a75fc0cd006d3af633d85c49d770a24103821c9d73031c09f465b8d46196a75bc5270a913ad616981f49d6710a42a94425884a154a1e6c3cf079a14d4758c33d06313abe1a083189d5b0d0c01b4eab86820c5a754c51f07c21502753c2990aa53a9614985529d4714fc2278ea18d2e198e35386629d3f14741ee85409d3b147c2a04e9b8a82140c1074e9983c613ba74bc1ff053e09d274ac3090675) (q (ReplayFast.packedGroup 6 0xebc70e8eb11c491a6e7b285a51e1e1a6a351c00d00ae1a8c2cb85990b96169434d46a38c0200aa302c0eb01e63d0466b4095812a015c0e78017029206dc0b785e71e221694302803f03ce03ac15e8eb880a338641228d11044e04440348051178e015c0e78f928d3701041fd80e680a3073c0c580511b5909362e8814d039e00b4113824d186a06cc349c1a90bea3cdc7c0424d829a073c12681ad035209cc0d98c7e8c4f06b432186268d2314e4123468b80ca19d2343c1d504e6053433ec1ad049b17d479b816e848b0914288824c8ba300b41138d4f1be237846f2827303aa044462885d10366015c0d585f71ed218ac2d582ad057a0afc6bc8deb019e19f45da800d1f0600fa33ecc5100ae37840d98d4f1e46062c75c8da101d6052c33e467f8bb200aa2d8c1150b6115fe089857e8be307342f8467d83aa3dea33dc0251e0119d60ea8efe8c530094314466f82163dd2336c10b1e3519ae0e98f24805f0084017402b804200aa018c021006105be012816e8627009c1894311804e0c420b9c02502e5024e01180928b931a6c2e446658d3619922fec6a70bf9160634985808bc31a4c2f046398d463dca2bcc6a30af118de31c86368c4718e431146158c721852301c6390c05199e34386748cc31a1c33546498d0e192232fc6870ccd16ee35485ba80db1aa4036462f8d5219ba2c5c62f0b151966317867e8caf18bc33646538c5e1982328c62f0ca118f6317863c8c9f197c33e43a58cf60e922eec67b0bb915f6352857c8c771a9431d45df8d4a177a285c6910a1516ee345850a880b195c202458b8cb210121d2c65307490dee327837a80db16ec036400b8b16002a2c3c587001516162c2800a8b031604005457d8afa002a2bcc579001504ce02d802102650ab6139811103aa0ab27c0c0251f013c4e03480231e253d0610d80cf01053c760848f1c8bf314ac2a44175818a3d02065c5690aa500b601680cb1be238f46b48e19039e05340ba8d8b00be31fc0d980ef035217e432f85ab007e003400b85ed17cd17c62f881a89ebb02dc73c45f380be019405880ed001e17ca0bace19029a35a471e81cf1e52339c63f8057036600540798f5a819700b406581751ab23794702811103b209cc0a681ad0bf2197c2e98e350b3635fc78e8cdf0b6f031404c459b819202620bac1d10b3605d46a78c351aaa35040d9814d1eb905d608885b7004a05d45e38c5d1af6017400682bf01de35c4099c133005505d60ba80988b6f07446f08bb51af23144139805d01de00340d985b68b37166c6aa8c5d1bc22f1c7948cd70c0203cc02e800f00ca17ca2cdcf2903a23e7c6598d4f171230d40a681b3035217d4349859b1ee2028c04c4f9f9e52074408882730ba205340d685f50d26026405180c91f3d3e8e5b680f316b917466288ccf0366019407981ab0ba20392794c0c101313c7603280ed01c935c605b8e268c0302d471345f39e5216f62cc86a50b7a01e2181c6870c0105d60a681d1022209cc18181ad0be61a943138d71018a05d46c14d7184e604440e88fa28bd302dc6b8430383a2053413981ad0bea1a4c2f4859b0b0200940328eff01da2e5402e800f1e3a002c017846306060c8418c8d8c9f4705d46624fa1816e37d27cfc59b17b633947b8c05d1e51176605a8df4819700b40658d591bca38140ec814d18d217946bf805501de3dec0da8db9031638d2065c02d0bb23dc470880cb01313e760c58dac8adf15bc7cdc52b0a8905c601285f502e217ca7b8c1d1029a17947b88c351a8206cc7aec1a90be61a943038f5c9ee305340e88f7118ee360c02b81b301de3dea7ccc1b318ed3e5e7cb80ef01da304a7cbcc3f01e633127b8c14d1ee206cc0d88f958316311a7b8c0cb03a209cc0d685f30d4a181c2fa86930bc23d7461f80571ee23dee13981ad0bf2197c2d58eff000200fa7aec1d11eb93dc60758c3f01e63314041820d043635dc00b815c9ecf360c0768ce49ebb017c15f81e69eb306a42f985f90d4a197c30385ab03ce00fc15e8f829e2f06cc0d88c469dff04441398eab9ece03922eccde11a9e17946bc82bf00be09cc0e88eab1bd517362ee85d90cf61a942fb85cd1ef53aae0c58da1029606c42f881ac8c633c5c2f945e5818e02622dbcf59035500b601685b71be238f470c8c7f0bca17b66e5818b1ca117960e7814d036606a42f986a50c0e17d434985e100ae005c79281e902be121473d45b78b6e35646f28e051a2e044413981d9029a171e11681ad0be61a9431382b08b6f074479186311aaa344462e811100d208b402880959b5a062c708405180ae00940a481b7002e05bc2f685e50cbe1a8c2db85870b56171c30280510016010c04a81e906160e0c1db8e1d1d563892318c1d1029a18c467c8c1f04e606b42fa85f30d261a942f085e90c0e347c0d98057029a00940c58d07002e3c740f4815f090a34ca318c22d029a00940e88eff186a06cc3184eff845a053401281d104e63bfa791c1d11bc2353c6868c51022209cc0348057036606ac2f985f90d4a197c30385d301ca03ac07780f31af2333c06681e7057a04fa048c111004a08b40484f219b42176e0c58dea8b87043c02e859b0d26176c1fc81348b6317d42f986930d4a170c2d88f5d01250bbe7b682b082eb0afc157402d85de3c840ba8f8b1e4637946f08bb51a9e) (ReplayFast.packedGroup 6 0x18045ae8f95029a073c0d881a902e23242300c05f01de0ee60d98f5a83d3176c0e7802d03d2355461a8d41029a06cc02b81a90bea3ccc1dc8b89001a00ac0518dcc8773062c79f8d4901d61a8a0f4c5db005a03d462e8d7b03d22f1c1dc8f911a2205d42cdc60119ad0ee60f48bc700ae073c1dc8d11077708e42cd43b9801a00ac2cc8f070b2e17041658025021e01a40498639077238943378cd7019e05142138e27077638a2337c0f300f107a602b81cf03163cfc6d680eb029206dc00b803f0b4e16ac2f08f370b12057c7c281e9090a38aa2edcd4f0bb637822e4c20f0c1e18cc160430d80d2074c0a680250056165c2e08f110c7215e4049830d0b65119605880ab19be05d468b43b986da0dac716855b1c510dee01283390066165c2e08f110c7219bc2d983bb077a0ee423484650b920dea698c0b7015634c22e1c05f0b863e4c19b83351d21170e02f8e8f1d1a170c19c80329f27170c0194cef816e33ba7c1c46b0cd5175e31c85d69ef702cc7314bff815a2fea205c1090bea17dc321860b1e2a17747b280e7026a0f94205841d17fa156c20d8bff076e0ddc0498bf107922dda7bcc5bf0b093dde258844102d103de067813e81eb176c0a681cd01ea017407b8c3f036600340d48f690b563de4201803e9eeb304c05a8c8c9ee700ac0068c769ee305347888f391eb305bc0d68eff844e103613882ba81ef03d402e85db029a073401680f7081a028c0678c770366003477f440d829a37342068c771e8305d46c8cc1f191f02bc646440d829a373402e81cd18ee00941658175027e307c075810f00d2324467680330b2e17042e58f110c72024c07385b3081a11a4647855b192533b619c8c8c81ef03d42ed8ced014603dc6c84f2187920c7a07bc0a3039a032407b81b31826307c64680651ee2043c2cb85c11e22024c2d983b7077a118c18f8c8681ef05340e6866b0352118c2fa8f3301ed33b601680f50bb605346e68c1319da089c7c08f030b3e3dc463b80a70472307a676c5db029a03d40168dcd19da31da6e6c05d039a06cc0068f589b2305340e68c7719ca06cc7b88f77035133b6165813f020e153c14b8f2504dd33ae67f80af1b2133a605a8d908be33c247c041c5815e33ba07bc05d1ee200cc07b8cef066a0cac6768eb119d503de02e8f710056004c67440f58bb6073401680f501ee30fc5ca81b300ae373207bc0a301ee018c02b8b5d19163ab46418c77029a07340c58f17188e06a400f85f50bc2057c2258c9081ef028c0a68025039a3c845ae81b30cd606a42f88f010bea190c7b482bd1e6e16ac0b781c5044e03dc7948bdb17462ddc10d810f04de3d942658bff0aae3c9629385449e43028c79080371e4a39841a08f991e571fac3354f259f32053478084e71ccd3c860c58f3f01d63c6e35380369b9f322c3518dce8fd7399c2358e5a8fb710740a241e599ca347c0548e6281eb176c01680f500ae30fc5ae81e5031631da0f2c05700c6322c0a681cd03823c5c0d485f51e6e05bc1138c7705963cfc06981450fb63c6c0f28ebf072a1faa785c4d317fd03d62ed81cd005a03d461f8b950366373607b8dcc81eb053401281cd01ea2d740d9866b0352118c2fa8f690c163cdc2d5816f044e07147948b77021e01a40498f4f076e0c3c18f8bf0838b2d747d181c516d903d607a80cd1e16062c79080ff1f321ac435286cc9e4303347904f0b819a3afc0a68f0b057a04fc07586a69e2710d475146a7829a3c5c78081cd035219ac35386a3192205c4273801f19163ab464140f59e26062c07a4f23872a13fa07acc77036605340e680f49e43053409f82bd1f3217c2789c14d039a3c2c15e8f17035217d479b816f044e3c4c78dc107051a0aea789c14d1e2e3c0479f814d1e1607340f180f583523da42d580f49e1719fc2f881b3188d03d66728c7701ea071600a803e838307142a881c09e03073479581a89b9b35dc0c58d828d533e042e28f128d4f374c273846b1b9e0d046e640f581ea33922edc5db1af2017c01686a7176a31440d980ef001a00fc2d38deb1e661aa40158ccf015605d46864df5866a37d22e1c069015604242cb85cb0b86039a77fc1a91eee00aa354c05f01da02c4032800f0b7b16f401546a78bb635e402f81cd18a206cc07786a31e411a9625c81c68d47005c0a58f5a8cff06c40a585f08bb700b4628805703661a8c6d086a5199e03cc00a803f0b4e3ccc2ed867f17691a966f58c510d4636841658175019e062c6868bb5001a015c0d9813f01d600fc2d38f331f1a00aa351c0570366073407bc017029606a47b485ab01ed1a6e0158f0b1e251a462b28eb68ba315a429884170ab9152e30b860c849b15b42a540518bc217d2016c02d0ba201446ac8e051c7a05340ea817384e604ce113867c812b03cc34540518ba201441268e191c2231746bd82bf1aaa03bc0888095178e00346b88132812b31746bd82bf1aaa03bc7ce81cf00ae005c0db8f1880a300b42e8824d1aaa31740288e19044e02545e381731c211816348809a82e7003402b81731e06167c0178e27067238aa07bc0f7007d05ce11b823d0192003402b8111039e0094113816f02e6001c0a48dad0c0a1a8c66b821b01360e9c28c869b0192026c1d386a5035e05a422a83ae8d4b118c0068057007e169c2d58f330b1200bc0f48307070a))) (q (ReplayFast.packedGroup 6 0x5340128033035a09cc63f800d0056165c2cc859d1e2218e42d28f070bba3e042d982270af2339c7948d8b01de010409a841d070239dc1cd84f31cfa11a473d403383a600942fa86431e663cdc7b2802b006616cc0068321060e118c18c8c868af301943374393829a0b841138c771e520c2e04a8ce48357074c0a681ab1a4e09cc0d685f51e6600ac0068c1e8357074c0d58f0d045a3944034830b030e372a185c1d31e1a08b40a6802500223dbc2cb85c11e2218e42bc80930b660edc1858463063e39d2061c04d005a030c1c984f48cff2ddc5ed81750be62db413880651d550e4e0e9814d072619fc351cb7717b60eee0ba85f316da09c40d685f71e2a3c741dd8b948cff2f6c0e98b5d08ca2e54312c0ef03d2061c5d144658592173407580f71f450e4e232839303a6063431280ef1b050e4e0e982cd031a0e4c75c80eb0c4b07a40c48dc287270b340e9860103d217341c9460181d603cc09f80cd19c917ce1648239057517b625a84db095d1796084810f19fd17860e9814d004a15ec7a78f371ed23d622e6c2cd03a6053408780691d5609c415d82270d51030e01680c309eb08bc5c4438385aa3582117c18d1ac1030e02681d3029a00b427a822f009e030c2f08be7172a09cc33a83830b9a00042d185888bc3074c0f48189031a370a1c9c1891a0d030e0e9814d01d603bc7cb8b951b1609cc0d685f50c1617840488cff018606240418d77041a005c0da815c845f074c0a680c1045e2f9c13980951ed606b45b68b770bea16f4794422f83a607a42f681d3029a09cc0d685f51e6e176c11785e48183074c0a680eb01e60e4c5f38fa304e606b42fa85f70c1618ac04882ad16ee030409f43938726074c0a68273035a17d42fb8f370c56176c75c82d5055a33922edc18d0b873e2c7c045bd9e6e08ba2d3ce51029a19d40328ce489eb00b45ae8465831a31da1c9c18d1ca10e460e9818d1b86399c72a844b003e01420d5c111021e349a027c1110212362a026c02d1a9e03d45da8c5103560e4c0268d790212014c00685a6809b00b46a78de101ea2ed462881ab0726014c00682cd09ea1194026804f03ae37ec01585970b3216842e585a50ca200fc0d7819903ea039427184f300d237cc6868df501821f6c1c84465805a378407a8c5108ca06aa27acd4f176a0e4c029800d199e0194232804d09ea00aa232cd4f08ca2ed22d5c00d005513d62cb85990b9616940728199007d11961c9805303d236840c38dea872703ac07780f31af2333c166813f019e37aa0d5c0f5176a31440298de11a9e37c40d5846486f30e5c1cc84f51d6506ae6a78de101ea2ed46288053001a00b401580ef1af203cc66780eb1be2044413981d500a600842cb85a11e72189431c8651035606bc01e82ad03ea138c6fc83931be613cc6fd83791bee109c0a14393866e0e4c20e8142855b0af416a82ad044e3ca47c544658706165c0158001000619d21c1c27303aa172c79c8383000e06b2205c1871b410e0e139811101c90d0e14c84bd039103d607a8dea80a3052c0d4805102bd0c3622184b081eb0634016c02d01ea38d2117c2271f0103d601680f51c2105c622084b081eb00b46b0822f0146176c0a681cf02e206cc0d48f690b56015c012802d01ea042407786011e9e0ee4022801917b639547568e6107063c02117c02d1ac2176c0a681cf02e206cc0d48f690b5617dc2ee8057004a00b407a810901de180409a8f4f0772011400c841d070239545ed8e6106860e5a0b8c02d18ed02de05b8e62816b3cd409a402d805a05c46f28d591c0a31a405a8d7f021201542058bd308ca00341178cdf02ea0c3468b422f88ca08ba205cc691bca074c6ac8d7f01de01540f4818b1b7107a60da86a2816b38146ac8c6903d22f4c029800d016a337c0ba8d17021e0c340578e46816b08bc05a8e46877300340298f5a845f03cc032800d00a616f20f4ce0503a631a40c58f3f01a636e407581b50d4601647228ead076a3afc1a08e490cd611ac71f4171805a176c0e781e900be08bc6aa8c35029a06cc0d485f51e660ee4659817519f205c45c4800d015600aa0b8c05f1aaa05340e78c35036606a40c58d49002e05c46b943b980be03e400a83b8845f102c1178c5d0b8602c40558cd702ea34422e1c00d01de042402f85a7805616642ce85a50bba162602083ff02690dee0fd8274845f073c0a6822f001a1802117c5f3182605d464681cf00be042460f80690cda08ac11780ab19220dec1be80f10b85102e02f840b18ba2f1c077818b0b12005c6d64589839e062c7158dad029206dc01f85a70b56178479b858902be3e247c2440b8212017c0e7814d08161a9c0008dcd0cfe322a6e6c6a7015a2fec000814d0212017c0e7867f8cfe06cc07781a90bee3da478a85ab01ce0fec02246a7829a073c3008b5d039e0534300867f9f2a028c02f814f0cfe049478d440b80be04642058dcd1916373c0ba80d1183e00dc077818b0d4d322e5ae8b77002a05d45b6440b829a017c08c81cf004a37342058c8b1b9e03440c580371e2e3c6c1a0866b01de321c2358c909b9f073c7cb8e271f2a00540c58cca881701a402f8b5d036603bc20581a89917053402f81cf03163c5c7808c8b01de1a8c6e784e71ba5322e6458c4703623c042738c909c4f06c4351801b182537360a6805f039e) (q (ReplayFast.packedGroup 6 0x41c14c828d1d6a0aec27982430ab908be33a8e78838b074c04a80f5059a31dc0068f710b2e00bc73083371ccd038e0718d1e81eb02542bc40e3814e339204ac1d301460b5404a813f01d6041c14685f3030e364407a822e812b074c0a6809519ce31fc07980cf830e033a04ac0f501c603740758187012903d605381c480a30244016805101ea2e545c48bdb03a618945ae40f7972a04245b680f7014a19fc11c4393987e35dc6ca8d8d036a3e0a1c8cce51ef6360a07ac02d031a35840168091031a062407a4369991a07a46e842e19ca2398472d8369006503d60e980f4845f07a468340f598ee360c6e180ef03d1014604881d3029a003c051802d00a203d417081358122003c051802d0312063475f8ead068204d41c9840b072235240da8c34826b028c1668145072a07d40d78f2a81eb074c0a680a3026a2e245b680f501d608e41668145084e2fec5fe80a9022619fa07acbdb01ba03d209ac22f014604d4075818d0b4e0b340a28569084e041c14c828d1d6a0aec279844b8a66157209ac18d08c90146016809103a6053400780a3026a0144170cb8905c204fc0758b5d03d22e8c0c38bda85c30b345f382ad84e6189c15640518122074c01681891d7e0b846a48d73186a005c0da80510cd6112c2358d6b067e35b2170c02d031a003c05181890122074c17080eb18ee07a46e14589882e10aa205c1d30b110b8675f818d03120b84205839285c3074c0a6827305c206b415e85f51d723cdc2e1439383a631fc6e58e7b002e06d4028866b089611ac739833f1ce90b861c98f8b05c104d6016800f012204d46b0802d001e028c04881350b3a15e416681450ad2041c2a882991d6a13dc2ad84db07e61e741fd877e8b3b028c232c57908170b3409f4135826a0b5e0c68b88826b0b540e9814d014606345b6813f01d608e41dd80f596ee02a45fd40cf98fe07a46e540958cea025403281e91825024600780f5176a02447d08d78812303d45da809100a63142048cdeb005a003c07a8bb50bb2333c62880cf01d604d46f88175012104d60ea81e90815033e06e80919f1a3432024c297043900ce0ea82731e75003e019800f00922f1c026c05318b900c6196846b00623c247c2404b845a02442e2816e809300b4027800f8066012c0298c350066012c029805b009201340168c3f001e04d463f8c77059a05d40678c1f027e03ac2e64135829a09cc0d685f50c163cdc0488133183d003e6098065026a31fc166800f1ee2165c0188ced192104d60a682730cea06b407585f50c16024407180dd0269031e7c58e5081830b5c1698552809700b427a8033009a00b4060804b018e2d7402a8b9517b605d42328b76818f0634063818d059a03340c4813f028a03ac2b485cd0b3a026c20b842b1d5a16ae1d383ae8b3b012463b8dc31a66016400b81b51cc20144756844b1a55134e2b3855280970534024804b1f462d7402a8b950b9a1a8a025c18d0096031a206c05518ed031e63b80551b05012e0c6814d00960124166840d018e3ae40c4810705320a3475a82bb09c6089c7c085e70bde190c32c81a909a6167464981b51ba9167626d86cc881b0b3463b86010b9a347a061c04b009217d433c81a9035e07d427184f31e150306019804d005a030420680c316ba01545ca40c3831a05340248273035a17d479b80490b66118c6c180610fd63abc73040c1818200b4026803301862f6c02480cd0312162463f8dcb1cf6016400b81b500a239dc2258ead1ce516260a68273035a17d479b85db02673e041138f2881870534024818d17ce030c13981331e51103663f80551b150306026802d018210342d345799ca2053409a440d809a053401680c10703063411ccbe70d162db2061c14d17ce2ddc13980911ea206b2060c0c31ece030c0608c768187030c0c680f796da03b45ca40c381d603740c68be716ee08b43544033805a00cc06183811c220b246aa823919ae05d4688810f00d23174006802b0d36165c11385cb01ee103407240f7859203ac07780f71af508e61648d55001e00ac2cb85cb18ba03cc11c85791a2108e603282c9047217cc1388f1d01ca35ec08980c91c52051420b809e8af3003c01585970b960194087869b1dfe03921c0c0331c2200cc02680c3005a355470c838118b911be07580f301de335c6bd80c505aa04fa1c0c00d00561664783811103b23df468881871b5a0e0411385790b6e335a1c0c1491ede3c240b7430b840a0872061c033005a2f1c027c18d1c2100ce026802d018600cc0278c35001a074c0a6802b0b2e3ce41c0404f809e044c08481d30616179461f8d93001a00ac2cb8f110b66118c2ad8d9708de3c846c6404f8616013c7b9859d0bba16642d28c771b06003407785888617013c0e982cd1ee2165c7b9404f8592061c0e9804f1ee2165a027cf6f005600346234033818601340278d69006616ac18585968b5716ac61a450b884e0512019c0c3009e00b40268c3503a605340198381835206d46a481871ac10c2e0e9814d1e223ce47c082ab035906ae2988569082e158209ac30b18ed025662380951995038e60f80951941037616a80c9027d013e061804d03a6053401681ab026a04440278c7f001a00ac2cb85991e223ce47838f81035a089c06e80e31e5201e467343078a16164c1194135805a013406181ab03a6) (ReplayFast.packedGroup 6 0x1c9403b8c05194a06d465442ab81d6099c0c3825f0da2020c3928077180a32ac0d98ca880731cec0ff870f0b9a0aa415582670e1e169c368870f052203ac35682bd030e05840e380830e4a12e403b87bb0f0630146598cab00720d2c77e45cd84ee187c76a81ed0382053c7a2825f0e49032604c80c904ce17322eec1c10e1d173606485cd0bba02842f585bd0be71bcc2f2c3fd0f41021604282328b4f07b40e0426b8ad61582064c26b0bba173404c80a10576169c064826d0de5169e2d386f307fa17ac3d045c3852a17ca2d3c5650bf1032606480c50b4d09ae2e180a10132177431c85e50b9a0ff413546598b1e13a21c4c7bd0f5619643dd878307360d341c48d6e8cb312e4761463f897a071a310c1a104f212942f4c6670c4109ae36c86f3053e1b742f4826a8c7317ac050426b84d617e22f2c7a10e5e179414f85f904d61d5a318cc2b1a7203e46544627801a01461b780508c4b03843ce4601886e124422745f382c207222d3c5a30b4d177605085dd02e9164e28f85928b47168c66080f31875169e2d38d3c8b2708cc2a085930d41177605085eb0b9a170c04c80851e52180414e82bb0ad6171c2ee83fd0be51776037872f0bba01fc38d4601814217ac2e686010dca06ac20087948c0302842e683fd035617ce1fc86e68bcb0a7c2f245eb87560fd22f4c56b0db917962b587568b9b173404c45e1852604dc08245dd8a3e07fc108854b8a9608ca2edc139020917663ab83fb0ea5170e04c85c30db6173677380a08b8f105c21645c585fa16aa2e1c0a1074e0fd42e0c3fd0e8516f629585b78ae215222d3ccaf01f230c22d1c0ed01de303a2cfc0f3188116760e68f4e8b370b0c31986350c1e1a6474d4589892a124456745878916123c2438aca8af3124422985459d4214fa27ac43708a112ae06184a488df13ac232c58f0d3910a60718e9c881b06cc01f8f57034d102e087806901c90eee2b2854487733d8401f401d803a01e21c9c57d0b310e460a581b5034d0e0e0e681e70c62069a1c0c205052e087a13ec29d04f90dfe76a863485670acc104827c86f310d4227421d82c20872130c07f04c2087a1b5c56d0a8d0da61d7851308b10c061d483ae85c312d42a942d7897613fa156c5450a1a116a121c615041d08f6103828284770ea41d9423987520ec2117c57503e613e20f4c2fd076907962b98552838b15cc1ca843082eb0e9c1d84173840a08820b8c441095505be09d82dc826b1a5c2a040f787520fba07ac28b0aa5038e7a982c281bb020411140cf83c606ea061c6990ce502de0f682da812b10dc254409186e618e2028c2eb065a0c4c027c63f005d013627984e0808f026c12d80a080670eac20983ee805b12dc0b8400f805a003c0198de1009e2f1c0238d711af5011e708804f178e0134028804f178e355462e800d012234440ba80dd1e5211bc70c80ff044e07640c38dad029205bc02385e71e0616942cf8041005e0c841bf83791c4902460278f91178d0146027859b178d011e01281d9022217aa019c00f012200cc023805b00a630fc63b8c3503a605347ba8c8f183e05d4794817318fd011e01684f500a200cc048800f005a02dc04a804717b600cc048800f014600b40c48037068210341c94047808e074c0a6818d172a04ac0618b7702ea2f9c13981ad0bee18ac15740c3831a2ffa04ac1d3029a03dc0c6839080a3025402880b7026a2f6a04ac0511ac20144048800f014600b405b81e5047215e2028c09103a6053401682d7012a01447948175031a089c07a8be680a300b404881d3029a003c04a8051031a0eea04ac0b70066011c04881d3029a003c051802d05aa025409a8b7700d2033c09f80eb1d5609c406185bd0575033e0e9814d17ce09cc2e340b7806600b405b8e6100b231da05bc18d17f201645ae4095812a02dc054818d17f502de0c68b76812b06345b64051829a028c16a813f01d60e02019c00f00a200cc04a85e91a810256007809100a200cc0718095019e05d405b8d8281c7028c0678099044e1a1c07140f584e619f2071cf5d1b15033e6988cea812b02540588ce8812b33bc66240338122074c00780a3005a00cc1c18d61027e03ac0c38c3503d23522019c02d00a202440e9814d001e028c04a8033019e038c0a284270852071407a8d1f1e52089c121855d09e607d40d78692838b028c09f80eb02ea0714057818706d1038e016800f0122014404a80cf006608bc0a680a3027e03ac0718d1f1e52089c3438e50845f074c0a680a3027e051407584270852038c0e28f29047a1582071c069015e08ba067c1d3029a0b340714033805a003c0488051012a028c01982cd028a15a406780f51a3e162404d4133888a146207ac0af1cc5033e04a82cd014604fc07581d302ea071408785e1012a0b340e980a3027e05140758175038a043c0a680691d5609c415d823b0ad202bc067855d044e00947a08f711f0200341dc85a30b2e3c0c2c381af008200bc18081f506420dfc74284dd0631033e2ad8e8d06da3a4a019c0a301ea033c051813f01d639440a68025022200cc33a80691cc20b8468f836b01360f2473240cf83a604fc07580cf03a605341398675035a01a42fa8f370266071660f81e9030e341a07ac1d3029a038e16a82ad1ca1025605181c5012a038c07a8239859a04fc0a284270852)))) (q (q (ReplayFast.packedGroup 6 0x2db6565809082cf12fc0b381c8959707b43edc16103811b6e0b082248123024456587450b2e1b6c1fe87da95970fe43edc5cd0e850aa670a8c7d036638e2048c00f055215dc75b82a90b2e0244007870f0fb61bca3f5c3fd0de51f6e3c1803d0b9a1f6c3d042a981220aa41c447db81c230ba3d4c29d0c3314bc30c47a7853a157a2b8c1b718a915262a48c2106a630722a4c35706b634b2228c5290a8d0aa62938571001e1522048c0c9001e024415484510e631c44397c5cd0c011c861d384170a620f3a388c5cd0daf1b941fd86e08d9b04f417146b5806a0362345c4c30ac511462cb84510e61139625d855288a3147c2cb82930b9a1e540828107026e01bc040871d1d8e18543508451005a1e9c0d08e11069a1de2228c71d0f4a05a427281570f5236942ba81a10aa612d43d342a988020aa422885e108021a1e2e6867488a31734228867587f21b92228c5cd0526041c037808107f21b0c38d80391d510d2e26c84f88123173438183fd07f21b4c2cb870480731a5c3078ec6801f03241348039001e024422886f70b9a1c0c1a5859707f21c121a5c5cd0e06097c37a82670d621b4c1a5807701c2325c04681750e0111460f684508c03100c1fe877688a307c414881c7038212e425f814f0c021ce43d787b90a3e07fc21b825f0e463d14309860d0cbe16ec2288667873a3c9a300c14f04ce097c33384e50d2e198c3078f450e42180438f46678a02147c38887331e8a1244227864f8cbe184a272c53f0922122c24b86c70f5a1dbc74f84e50f110246007826900721c9c37c851f03e21d3404886970a7e12440f687470c4b058c0e04091801e1be413480390e4e024436d860f0c4907c614881f10c7d1896133825f0d6e1c4c30fc1f900ee08421a5c26704be020a048c59706961d140a7809100de086c38981f9042618543508ea904ce1ada048c291020d003e13480390192003c04887268b2f0a4c34544e5874e05ae29a8f868123147c133825f0d6e1c4c0fc809101061b6c03b82110c1a3b5c2e6874302ea1d041ee808d073e0f0c64d8ca107da2b2a048c71303f21adc149810502761d1475486970c1e19fc108400f84d200e4064826704be003c149810505aa0b2c09d816b09ca024430f44e58e620aa62e681eb87f21cba048c26704be0a4c08282d5059604ec0b581eb0552024427281b7183208b462644e59a1e08b46ec409182f2061404842a99c0206dc62b409188c60444154809118ba30646298c6116a6008c002805d18b611e463184e509a9024623181b7002e343c5de8e091c0a008c02980511c0611e4705809109aa165c24b802e89ab0dcc26a864f1e9d07ae133825f0526041416a82cb027605ac15e86251b4e1a1c6818c431b5a368c08882a902f2061401180571b62118c5cc80051b5611e46d984e5012207aa312c6250cce18547a283ff0e31199e3508ea907fe1af2312c1af02d200b40be8293020a04ec16587790b9a199a0b5c1af0342189413986a902d61a8a312c1a1035e1a9c31c816b82d200b439b87210d9a1e9c7a286551d51003e12f8267035e09a401c80c90106003c16a82cb02d618940d086b50cea1a9c31c817d02d21fac016803d0efd19d604180e104e619d460781b319b91ad60d081af0e221ad439b8077005a2b2c0b4873304e6055c351462585960b5404186250e221ad403b8c0b007a1caa312c0830c3e03843ed8675181606dc31246758b9a1b0c03b871a8c4b19d466a8cc9045a05f4666461f985633d46a88d53045a06dc6a5817d1a8905ae36c86d703fe05ac31282791856354430f81b7159f3b547a24625835e068435386ef0c7200b40b4416b8d5e05040d586e307ba023468981a104e61bbc01686d7035e05a437481570d46369a007c26704be020c13480390192189436c86d70d5e147c0ff8acf16da068413986ef005a1ba40ab8f450c1a185430b86a1046608c4754808d02d61b9c371800f00660fac3724b6d8d5e020c5b68cbb193602b466c4b6d8d5e2db467d80a91af92db605280b31a252b3e567802d0dde068467a8ca9014a34e2567c6d7035e05a43748157194a34dc0528cf28c4b099c12f8083035e032431881a10c4a2b2c5678c17184a029436686b3005a05a43638157184d1896133825f01c2173438d80e1010618c40d081af0c4a1b0c016807702d21e640ab8cb701de301a567c1b3036a03e469d81871a6d2b2e60281b3036a32ac0c38ca48fd7305c614822d18611f6e62980f319a11aa60da81b118c91a9e0da81b118591a8e62281b31b6d1a6e21b844e8d2710541f946318c621a4c07780f319751a4e3188c0b01da30e2312c6250ddd1a2e09d81048ccf1cc43ca86670f4d1a1e6d38d03045a366a33fc06f020d19d633a867d0596327a33ecc97180603bc64c4675993609cc64b44a98a4a3b6a01cc74f007212a4379866f81c217e2333c1a1069a3864688822d1bc112a6149810502760e263d583f90bf10aae21b81a1069a12a201cc0390de60a4c12f872507120d2c38782ab0c72055c3d8802d0f76068461581b71aa118e66138d450366351a1c4c25f0e4a0a4c39d81ff029e061c7718f45053a15ac30682df1e6204ec13c83890e1e05a40d0802d0f750e2614981c7097a0e242fcc7a10b9b0ea41fa434b85260704155c2d5020900e601c82ab01d6099c12f86d10106) (q (ReplayFast.packedGroup 6 0x26ae4d587f907ba26da16ec2dd030e0b7a4d5c3e107aa1fd24aec9ab07fe0fe44d447ed8b9a36aa1ebc7ed07ae25726d5cdab051a29f415a82809b570af41468dab108d20be1f083d507be20ba423c145020920ce41983dd07c62ae2419c83307b2211a6e1c07d020d36de2a6845a9b670e2c74c4dab80fa0a340834da183c60b026cdc51d0a3e28126cbc54d0abd36561468d269b2712ec2694d918a6e05dc21f847c9aff0e742848d7e8cb31a741c384970cb136361ce83ae9b170c5c2404d8387c63b9c42e4d7f9dde0eca6bec14f1e5d35ee03e81e89af3283c1fd89f89aef0a742b14c2d9d461a5c2838c2c9ae7140c1214b2196420ffc1fc8ae696432c841fd8af09a5b35cc2008d2c9ae72c841fe89089ae301f41da4af595ea24226b7c4c309f135b65758b2588022bd61ff88ea95d72bc4201890895770f541ef8aba937f0ffc1fc8ae2921b24341fd83f915e9243659283ff15d5240e4818b2507fa2432481c3f90802240a4d5c9ab07f626fa6b5cd6b112a0ff44df4d6b87f210044494a7d9ad629f41fd8a929ad70fe41ff8a7a9ad32bb41fd8b1e9ab323241fc88ca9aab0f645864d53875e353e17685449a973a8429e4d4980de3b826a3c3ff120d32be12d8cae932b222c20089949a87100c2008af49a77350477048e79a760ffc20088e69a8301bc11c4d3f9a7a29f420188ca9a7b0ffc20088c49a772bb420189049a7334e44d58403112934e61ff8401111d34de4d68403112d34ce28884808b1b163429f4d3184120a122a2c54517f134b61fc8900826b07e43468134995f05dc6574d2784120a0a68bc309091e0f6468b40c38186128a68bc5410d3a19842384d1382ae344621a851b1e85343e0fc85230b7534360f982da8a5714ac7764d07887e33ee29b8cfa99e733cc74e456d8ada1a12681c129024a1fe267ac51b19e933fe0fc820e99fb0e5427b436586ca06f2657c537195d33ee0bb848099f3130c14e8f8e99eb121c29f4cf383f23d1a664c129024a2162562ccc9119920d641a8ac507c6216241ac3df07c220d2677c1290fad33b61ef83d9161d33ae14f842899d305dc1234ce79ec6150266fc573085533760bb847e993710ec28d8c9a9953146c654868299b3122c6024cd7892e14f266acf470a85332e0f68cca8b2b1654162437f86fe0b12568c31515a1036605080d899a30c2423841cb83da072a667c615042131066208e9c999b058c2304ccb82c6072a664c1271049309609787c081ab00d406a41d1890a3092000c1d10001305e1f08c16998b015c78c4c13890e304a351c6a90d45012e0ec804a998314541424c8f8972070a021c01700850cc60128c8e86570cac1984589890e162265dc5731e4532de0ea8f5e88ef14c423b4261851e0982659c48506f132ae1438ecc84ab15ac6554171896e05c20b3c29502cd01ee03d82549817159c6054caf8412091a655c2b7000d32a60618540994b14542404ca1888212dc22d4b4189de11942a1427f840e0a2413f4ad18a620eac20c83ca959b15a42b0459f9cce39c424f8e1481db03b42cf8d429593124c246849716810f2629c83c90495161e242849309222b421dccacd0b0e2b22015c00d00a60ee4015444b88960aea64fc069021e3c12609c51b086a304c29f4c9b987e14fa64cc5e71f0930de2c685428b3b069c7b4859c81db03e40768c36992701bc1da45959ea6150a1e0c1e3058902d628e85950781016e085805b0169323e0a6857c991b0bb411d4c8b8a1e0ec2634c513076502d605580b50055010e0db80428673068474b43338156330a198c3311cfe0ce4740433186620ccc744432b864e0cb41958e828723074c1c8464f82ae085432784528b67074c2d946078bbe181a62ac2bb17c9313614881ca988b147c621cf2d1dc1310634b860f1dc130fe2dd8694987b10fc22d44838aea303a23fc4830a1a11fa61dce0f036638ca619cc331a7e03cc61e4c3381f203b46194c358a12140c1e0464b8c960d42618cf7f06a130b6307820e807300e42a14b4d985a2d340798b78985b03e40768b4a98530974348463b8976116217dc2fb0c7616622dbc4bf1d8514b629682590b6d309e25f85528b9307e42e44c2584860de21ddc52707752dc61368690814b02945b84c21984202ac0588c9c984332fc0538cfc983b0a340814c19887e12022e9c10f02223ba22d4c28b04fd103647983d5120900fe22184b2800f14cc2af400184e606cc01f80e50002001c206403f8ba63c547b485a91ebe000c01f44fd822e076c158440d839a103208ac023022a3d3a27dc4fb0a9a13f260bc12f0b8f038c2a14477882e17440d5856902ea171c390842b1e5208fc1d383cb075e3ac423b851885670a1c1594c138d2e198c2264c0f850e154a605c4dd180f14bc2ae4c058a3614f2601c3a70a7214625ffc5771d812fee18f83448d0b14b43424bf9886e11325e9c539079d095612a838084d714cc15b826a97470bd424a844c8cab12445d1865f089e1404283853f0caa084a5d1c6130d3a084c281853e972b10fc22c4b778a720f2a341c4c50876128a332c6650d051c9e29485b68e2702443898b7703e21d34148800f03da058c0e387470a9a1244242874f08a21d22389c72701220a445bb814f03da05840b181c70e261d1c25c81f90e9610dc2278243848619a25bbc5a70121) (ReplayFast.packedGroup 6 0x70a03ac1fd00ea08427abc1f101213cb628f8f2d19fd141e283820e9ea718043714f518a3e038a7a3c13701b511ce30e84729e870fd420d4f4183f6068413c44ab8876131424584aa9e7f10dc79dcf3b0a7d3cde34b8f370d2936d60f18db49e6705dc26f84431e653cee34b86951e73151479bc2ed18093cd61258c0301353cce297847c9e5715ac14882b7016d01ae035833099d3081467447a78582130c3d34f2982ae1402792c4df08f531360b184bf18993c8e0b184bf08b5199633284529d1f12ec27b4dc3831e064401a826e99a312346684cc7801a16ba303c0210046009c5ba41e780ba07340a580110362079c303815c9987154408246098c123dba65cc3a71d1d32d61fd88e0991f110c647430b84a60c2a17dce4f08d637a2173cead02fe062c04c83af0a1e370a009c01305ce0d6c17d802f80a600ba30dce97053e186a658c177031d329e17a844c8a1314241e24c1199623042604cca71811305660a8cb501de331a658ccc301de32c2653cca701de32e2232c46509dd3c863d8870f02ae1c92662c00d198921ee1fd887a9e3b01a40734f1b852604125efc3ed17bd3c665fa83ed17e1182630481e6992f07fc13b4b63992e02ac5b14383829606c41c14f1783a60cc2789c8a707f6228a6b9c9070faa04bc4674c99993204bc09487cc9933207c09388c6985b12ec11740258046009411a43318662326223ac48708e9089603f82248a0330b42808d72985b30b429f4f118a363c4a786c3f9128d3c2e03781749b6f144428a8db70a8d3c2614482229e0f154422d4349872a0d22780c08107013bfe21f82fd08b916e614785b88c9b094477845b984a20c2a1a8c1b51b490116175836f004e043c2dc8f650c9a190c2d28351034e038402245af804216ba167c36f05d60c42163c2cf058e154a77ec4db09593be60b481909deb147477b4eef85fa12fc5ca44b7810605d2239c29f096d05b60b68472896f07ec13b446588ca14fa220c441096e0bf422c4ea183f616ea602c60f03f635fc2dd437986f23a846024ee98a5e12021c9c393005d3b6e0ff829f04613b4e26d81709d9f0bf431d4c69897e31a422f4ecd897212b26d7c2fd1729332e1488cca991f12d46d745d3897e33322d8c28b191d010e02b8042809f04242e94009804616c2001c00300120dbc196804f06213b0e70387ec86ff0dfc763442f8ad210ba10ec29504393b0601a83989d7301fc1d84eb78976116a071c0e30a7d398e0fd8bed80ee3bd2419c40313fd10be20a842e86570cac5f688331801397629b81771b1531ee0d0837a8003015c0004bdd97ba39b463d8e631cba189e02986268edb1db41ef83e10d751db636283e30ed93ad60c0824e9d63145428682489d5f144c1d74eab8f063aa61fd87a09d473a4c3b4c3dd07c61da2749c6bd07f61b0a747c539012e0f42746c53709012e3e083807d108d2da603e8139020125be14b8104837306840dc43d787ae25ba052cc21171e02945b44e07851a07926ffc07d047136ee0d882c09b7336e452983fb148136e61fc83ff147d36be26c84ac9b4f3d140d8837a9b4b311c6dc81b31b5915c66ff85711b4931ae3518e0118ae06dc6d34c499892381c63581b51b7531266248c5f836206dc62f4c49989206cc6d74e37834209d2709c09b04951846308820e8cdb36646008e4d1a6a19b46fe46058c0a0912419c32517e50e5e1cb84fe800b0734002462f8c5e1292417c82f1065371671b8dc50362384a737c081044939a629c8ef89cb7025c1224dc38a2e091a6b1c3871d2934860fd81f913ad1ad60b181c88ca312e425845d589722ffa1edc95112860f6c3f044f1812e096c35a440b823210c21c7cd4f07690d9e7468e5b0a2e0ebc17f84f11cb61fb428b83b100fa14ec749820904de0a3407582710642398c71484e3072a07147348f2906ce358c63d8d21081601641ab85d50ca20e3a5d1c09907a1279e4f38829011a2a3a4d0c9a107f6267258ec437174528a64e383fb136521b61fd89c489e33a4c1468e8f05021fb42b4828d0aa611dc15c8ea31cb6144427880a11b86156c1378d211cde398c709849f14522c74046886c9d4715a479244f18ad210ac278855c9d3710dc2514b4989122d22749c28d04790d1e1ca83469d1f0a343f68e298ad238a2746c5970fd93a160468d209d07147c2a24e8185da304a73fc49309dd0fc620a83f099a313146684e7d8a523b3a73dc85907ba2c3273cc3d507c2212273bc3ff135939d614e85929ae735cc22749cb9826272a739c4070ac534362ba8d0c8487090c27a4e7183c63a6421182c49ccb0bb41da4e5b851a0a0a6fbc5391bed33662488cd88b3b07342ce41358a3e04d2728c53d1d421a6a393c2690e4d39261ff89469bd7078c6f54e45886e129271fcd7f0d191a2634484ee8ccb199427746538ca6002a71ac12f0fc938ae13286909c5313042a94de58a3a37921e1c4070785389e1c58b409c4b14bc2af4e1182ca1172204c39f08123b4a6fdc1e309d537e624b8e989bef096c77c4581829616042fa81a69beb12ec61e4df38976118206dc26701b537ae09782c499b3078c2c644ab895614fa61fc51b087630fc66c43cd9e520f326f2c43b098a345a6ecc081020d37561ef87f09ba70f544cf4dd1887613142524dcf8a3e14744bd4dcd87fe26c26d5c3ff1365))) (q (ReplayFast.packedGroup 6 0x36d43b243bd8a5e302c26e847b08fe144c0c184fb072a0f447a142cf87761ec416787b7006a1dcc24987bd0c32159c29784dd08f611fc28a818302fe13e40e0855105060ede04882ba864b0704635870e8627144465242e7850a330469942cf891200d43b942af8c623024608846b0b66126432b85ee80ab0154021424588021bca0eac6f30227100c3c140559852015415787bd0c321edc2f687bb00961d3c089818303de0752089cc2900961d3c15787bd0ace17b43dd80550c321edc16787b109121dcc01a81130e1e12f40e084ff02fe0b9c122411398520abc3de80550c321edc3c1804b0e9e17b43dd82cf0342044c188c17f0ae10b3e0c6818b030a07040eac1d503421c3a157c055009630a43a787b10a6612143db813109da1eec0c6818b04a6095c0e08f210eca1c3c0d081e31b45015661487b10a6601543db817708fe3a3426e855b0a2614543de83f709261e843b98035055e092c5bb809a855f06340c5825303823c8438781c38c720fac6d24055856e012c3d8874f0eca122424287730f7a00d42f686d10f7601540ea81a10e1e12f40f781c10386071c65d818b0e4a0a643d581450de6020c0978077197d07563c181139ec2039670e846b1bc101560c2818302fe070438781a10ae1012e15c8d308087012c02180e518521ec4244848500a9039661487b680ab1dcc3de83470711012e021804b0a4e0152062c77d07f61e6a02ac17900aa03145d48bb50a522eec1b782eb08ce075c26b87ad0f6619e42f68f1f0f6a124c189405580aa03162358f5e80ab05e45be805516de0264072806516ce03145d640e582f201545b780a1076e03241388b7d176a03942ad8bb907da044c18840e582f201545b780c9047a0a0414283750aa214540b484b1172e13847768f2080ab05e41928bb90ab601541de8bb680ab2ea45be8baf04e607540878069176a0dbc5a88027077e0c8416786410c8a3c7c7878ebd0c5615ec0728093055e015407580a3057a04fc5c543bf877e0ca45db43bf87761dca188cbb505d60dbc5be80e90622173a192cb7d021e2ed4175836f077e0fb4208865d06233c7c1888321064a0bfc5d8452782f2149c29887b701421e44235846716de2eec1df8559177114a65d4849f177509a6175836f064a0d6c6188312849f0cc47ab42438a6e13b2021c463009614bc09880430c3209a41dd87b10f761ef4249824f09da090c1a8c56b016e0cc404840b7852202da121c7b1041a1d941a88375048513b60bb84810a2a091a127c1310f761ec410686190a5e118c007876506a20dd4121822702ee096c24086d10a2a093c04d81ab0f5605140978b8d16f22e443148b8a84871d3c013873b03f2032414f8b5917ce2e145b98bc106de0bac03481a5062619042be8019002e090a1bac28b05010d463b287bd03ea1c3c0b48f2103c62e6a007c257001e0cc6143828084db074c0a68017066109a630c852f07761ec43dd872504fe09a4565825f19d20242134c7bd0926118c3b2826904a60972134c27f0e9e009c39d80c9053e2d645f38b8516e62f041b782eb00d206840d283130e1e19040b0857d002e2e7212ec20502ee08740fa8194808704c402186910f762efc5ed825d093e2f8a12ec04317b62e0c348855b07e62f7c3d0423d851208f2021c3bb0085016638687b903421d32021c13108c6012c3d887bb086e0974261855b09ba1ef4249804317122d745e384a317fa19c408983750d0209a45da81d3029a19ec02b805909d909a60be818106a21772021c1310f7609742ad83f30f42118c1b782eb0626190432385a51e0609a42d9834d04da0fb45af8bb902fa06045d2804317a909b65be8b4b02fa06045bd8043170109a65bf8bc907da09b212ec47f02fa06040e0870f04ba09a424f837196a62e640db8bbc84d32d845eb81b7174d09765ae8351178d04c629784431e49012e0258131170e2f141b8852f04ba15542ad84dd17ca09a43de82730aa21d3c60780f50eca07d438781e317a10e461398be486e33c645c3426d87e61e82134cb87178a2f9414082730e9d09765e28bf117ee11ec24f84430f7504c63488529178a1c9c136826504ba09a40c0817d02622f440e08ba103621ac2134c463170e2f145d98481029a16cc28a85e70c8609a45d08169035e3b1465b8c5484d32f140a68b8716b606d41c88cb704e23152098c25d04da02645ba8bc5030205f45e881c1174206c437b808d0e0215bc09881451725012e7af8f650d2214ac399872b091209a4136825d013205e45ba8bb308d22fdc0258131172605141a382fe826302b45f9404b978a05340e9809916ea2e1c5ad8bf10d76012c35c834717ca0514362855b17262fd409880ef06e215fa395c72b0d211cce3488be90e5709b412e86c7013205e43998b75176608b4046846917ca1cac3c44be98d221214136825d01321b3c0bc873916ea2ecc116808d08d22f943c7872b97ee155c7cd452b96b62fc45f4835b0ef612143c0826d04ba14ac04c86bd0e561dd40468b749ecb2fc43d884850f7a17b43dd8f638f063d861a685f89e330fcc78c87a09ebf0eec3db4f5d83de07026acc2931b25333e5fc85450cd2140c6674d4b892a1474529cd4b17f122ee45d8a53080222e245dc3fd07f222ea549cd5908020ff45494f5b87fe100c45d4f59851607220e1c29502c2) (q (ReplayFast.packedGroup 6 0x14c006832d00060e4a058c029038e029c0588cf0838f2d8c65141a39ace11ac6a6418d86de014c66341838a4a02342a540e5873e343a042c523046208cc2358332808700846ee8d4d189e37c46858def1b3e052c029800d00d20cb41758392807700ec6148042808b060c23484671bbd010e02180e50c4a011401d802d0f761edc38781a3055e1d3c0d081c7031a12ec2b384ff010a096c0c58ead08c10abe025803a8347010c07286250e1e00b43dd803b00961d3c0d082af034605f45df42af830a0c42134c56709f1063602287b7008600b43dd84e10f7a13140c1c18d1c450396022803b008600b4072852d056607cc0f687bb0f6e1d3c27087bd0e1e06842628bcb1c46060c0c6c46b1bc50396072804300760634022818f03de1c3c3db802d0f7605ec0c481c70342012c3a740e5808600ec0c68045031e07bc387802d0f7612ec3db845b0a260fd43d08783069a03940d0874f1d861faa072cbc7030603920c7c18d0f6e07d43de84bf02c6123423082fd0ee50636342856d0a9a153c35a81f481a7082476240859bb611ac70740458076341c021403b808600ec022843f1e46021406881f51bea05ec16740d1856a0cc2042c43f010a3c8c0484085887e0aec791861903e9011601d8043005a05e4022808501a206341db80d3030e063c18381c704d206d437b86f907221bea134cba108d62e5a0e3cbc508d62ea20c7c3b70e921cd43ae87b30e12068414f8bc0831b010c042803b01a207d425d8ec3047a01140bc80d3030e06345b88083027e063c3ae86eb0d922d340928b64831f0c1c0e3846b178a2e840c78b6a838f2ea45cb8b67031f06d45a686d2831b010c042803b01a207d425d80d3030e116c28980e987ea3b0c2f940d3808600ec02281790d221edc5d6846b17b1034601d83d1049d021602184bf007600b46658f2302c607bc28a850d03921384762854f0576157a022c045097e332c7918163031a145428681c91d8a153c2a380d0808b06240c6804503ea12ec22d85130a1a02141b580d1857605e439d87650e9e1edc14f82fa810b12ec761869104d101161e883508077010c01d804505ce021415a82e701d208f414e83bb02f21cec392870f0f6e148c0fc80d1029e062c67f860d0c2e08c42358c3b18e903466e1818f0ee600dc06880d31892040419486f3034f30cc60840e9897e071a042c0430076011417382af047a09c40bc829d005a18940c8814f07761cec392870f0f6e148c0fc8cff034e18340f08617010a069c074830796b611ac5a841a797a211ac5d540e98c0e03a4233846b17522ed45be8b6f177606cc0e6836f021e13842718efa81d3181c5f88bc5170e2ecc5ba81d3029a06cc08780690e16069c2ce85f7069e3c5407442e7857631341db42af808a05e401d829d008608f415a87290e2a1d740fc85230c4a064437d814f041e183430b823108d62f145ad81b317a1011601d8043008a0b3c31283b7055e0edc15a87650df61a440be81a2855f10fc0bf818508b615441418db7056a1d92022c043087e00ec297847b0902156c02281850d220fcc7554045808600ec15e843f0a5e11ec26e84810c4a156c15d823d053a0114348817d07e6068c136c6ff07f61c0a0d1c37103462d3c0d88b54834706cc0da8b9a808b1cec39287bd0e1e078c5de8b55036a172201dc043005a0c1c15783bb0d5a1cec3dd876504da0b9c064874f064a0a7c5c28bc116b22f9c5e78b73034606840d2805706de0bac0878069008a16d4782834d1e2a00ec07342e785020dd417385510e1e30f40be8bbf16ae06cc5e6426d8eca1cec3db817907221d3c14282810a2e09b21c8c325053e11ac5d74325978a0e445c342af87760aba189c35d1c310c1e1988c4d01210abe01687bb0e76093c3b286250e1e0abc0bc817f187a37d42a887bd0502078c3a7829f03423802157c24f0e760abc3db82cf887e3ba2157c765055e0c1c14f874f050a0a0428a8f06855f00b43dd843b0eca053c0b2872519fe0c1c306829f1a1e1d3c1ce828104db0a34134c3f50be5093e007835080ab379c2358e428087010c02a83bb0f621cec167803704d21edc0bc84850f7a09b4157824f0eca0c1c14f874f047a0dd41f6430785f6062c19242af8f7a0abc15d81f1076d0abe3de823d055e05a425e81c78516071a157c23d0e4a0c84368818f1b860b2c14381050de6020c03b82ae84db0eec3d882690f6e12143de8179059e026439d818903e607bc0c6876504da0bec15d823d1e4237042358d9c84db0a7c3a7823d1e4234141168d9c84d30b3c04c83bb0da21cec231830704d207740c48183031a0c4c0638351050a1d943a7829f0c36393c68e8c711bd236fc175808704d909a61dd87b1059e0c1c30c87bd08c6026439d83bd035e0dd40e0874f029e062c0bf816103fe031c1a887250eca083c14f86131c9e35746388e0d1bd2197c1f5826909ea19aa1dec73b0e1e0ef43a780910eca0a7c0f18e011c62062c35143bd8e1e08f4198826f02d20efa183c099006e0ef4183818306260f4415d8ec503e90f4615a81ed01210c1e01b8099077a1ef43d881310f7610dc297829d0da21cec1e8847f062612042ad851307ee0f4c3d08791073e14940468411056a1c4c0ff830688230aec11e8ec507db05a46e143d1830a05fc0e0870f076e08f415a83bf9e42) (ReplayFast.packedGroup 6 0xa3c02185b904a20294166817b0c0902962bb82b705b5021e24880858f320ff437440558f3e0ff4378405380061c34248870680a30b2c007400380060eec1c4404583de05a201dc54d0a9e0722018c16103e9000e00180310ade39f418f40318f061734754402b8ae613742e884f7072a0c5a002c4b90619000e001802b008a0e24001823d0076001401580450e9e094c102821d0e1e1edc0148051005a05943dd8197009206840ee86f3006200f43c14051800a1edc01d80290f62121424480870f79011612986908057000c11e802b1c561d3a015c003008600ac7158764808708f45b6402b800a05e4001823d019200ec15e82bb005638ac39d829f0346011413186d100a2010c2358d25011a02ac3c88d8903560512028c00304c600ec014816504361ec424284890f7a1dcc1a381450202168c37940458e76000c11e82bd057600140bc80c9014e031a015c003057a00140bc803b00521edc1328193032a058412681f4800b000c7158463000608f401d80290e9e001439d802b08fe011402a80910e1e0edc3b2829f007e1eec0d08c57001a014c70c80511c2d01560b0821d03020702022c5110a2a11ea015c03b0052000c002873b047a1d3c231820d005606bc565829502c2059c3b282bb038207243d8829f03de12e43de87bb0f06124c02a8045034a0c4a02acf6318fd0116029800d005e16642ef815d1b9201446e5402b81921cec3a7802101221c3c1db8765053e13743de81f503c6355c7008e3b18ca38f468a819d03320dbc1758053001a327a002c23d0e9e094c1028177043a11fc746819503261c3c2618433088607740a787bb0372068431785fa80070eec00180050eca095c0158537056e13b2015c03b077600ac3878725000600143b282b30e9e07ec12b80290f6e01140f98197029e05a40168c2d0f76130c21d81a1056e18842528d0d0ce619dc1498ed50c061bcc10980f3037901161dd87b700561c3c00180050eca0acc3a787bd090a1ec401687bb09c213140d08e2d18c60d743c1402b800600ec1dd80050eca095c01481ed03e231340ca87bd0f6205dc24287b6800b00ec1dd8029000a00ac0f784bd0c7e18942a782990f6213e437984dd0f6e12243b983471a8500ae0028003005605dc26e847e805700ec1dd870f000a138c00187b7010a111c016802b014a1eec0ee804b0e9e0684022803109e6015419683371c3d021601d83bb000a00a43d88f2102d212243b98347015e0eec38780850e9e06846a28dad014f0fac2fc40a587761edc3878005088e00b425d87bb005607740bd818108b6144c05281a101d21d3a052c00509c600ec0188055065a383a02ac00d093600bc32b85a0806310ec0dd8c5b0bf6119c317402b80760eec3db802d0f7610ec00284bb057a000c392802900961d3c0d082690986129429985670ce619dc27f8ed50c460dec14e82a30542158401582bf1e8a053c0db81971872096c285402b9c0a380c629832d0319001615e800300760eec01080290f7a001438781f503c600ac3db84850f6200b43dd84e1098a392c7218e0b1ab631bc02a836f05d606840cd819f00a6003464f874f1a360904698402b8a6e05dc60c8ef8800b0eec3de82bd000600143d884850f6e05dc746851307ea3aaa002c4bf02c6189461e818e80070eec0018005005600c4379828d014900c61dd811280570eec002876500621ef4392873b0e9e0aec14f802b014e0774160866f08e618ca053c29f0e4a07e4053866f1aad029e0f1870f0382053c77180f10c2100ae01d83bb000a1d9439d874f053e0aec01887bd0006028c39286f3014e02c40f184e70e1e00ac64082990bb60e6a058ce010b923194354802a814f07d414c80a58bb62e3a018c3bb000a1d9405380310e9e1cec0f7870f014a0684057c5ed0f7502960ee861a806300ec1dd80a703de1c3c00180a3014a0a3437985ed0f76021434987830f4200f41a68c7718ba321c0c081870336067c6288c47002200c2053c03b0776029c00285510a9e02bc145870f051a1bcc27c80b10ab617b41f987bb010a1e8465d87830ee600f41a6832d190d02c6142851707ea1792057c5510e4a1cec3b2874f05760a7c05781c10532053c379866f1dc502be14f87250e1e31ac0a78f7719fe1eec30681a11e623a5a053c3bb000a1d9439d87250c7e1c3c052874f05760a7c635814f02d233fc016860d0f763cc463d40a580760eec2f687bb000600a438780850bb61a4c37987830f4200f41a68c87065a021e1a38772810b1eac3f68244800b000c1dd85e103a9000e01d83bb0e4a1cec0fc802100521b4404c80a70de6020c03b8ee10c1a185c052824f000a0b2c0438c9d19c6303467280690005001614e8c210162069c318867d010a0b247cb810f0156001465e40a581060264137813f0149029e01d83bb0e761b4404c80af0eca09bc0538105051a1d3c15d829f1b0202ac68e40a784de1d9439d86d1013205140c181c7051a03fc3a7829f1a3a029c67041c785021d3c14f8d1d011a06ac3c841838e4a1cec368809903f20a7415d828d020e01bc390821103061e42057c0eb0076026401482bd049e0a4c08282cb059a06540bc8463015e383c7198c75039a06cc66240af80760eec0578d1f0c4e306a057c6d1005202bc5ee4087804233dc6b08c2f1abe021c001c08d05d6))))) (q (q (q (ReplayFast.packedGroup 6 0xdc628e8d1686d7304c47f436985761862093c369024e04bc468436999de20a21b3c07f02e90d760ef84cd09d50d4625e8ea6869f0a7c19b4347811a09a2045c08b1b9a273219bc1ff09510c4e0bb84e081170c4c045433388de14fa198c323064908c618a85350461022e4d883fb01ee2712044c08b01123c12196c3dd1d090bee0ba83a705f60eba194c4bd17fd0c9621a848908e10c4e4d8841510d90c4628d8c1305da33d434b8c050d290c1e26f84b285f710ac1e6842c85d7053478b4241856e0902173c3a705bf0bfc1d742db83fe1a32169c1570cc6183c283844e817b008c01080bc859f0bb46a542cd90620fec41641b7890e146c79740198a9234aa00bc00d002e00645cf41b3836e06cc6d442cb85761582164c1a11ba10af625285e904e90ace25a84b903e906be0d78ac9056612542478b3e85672b245a2844715922d22157c4b91eb10a8e26d855e85430a7c0928f5084e704942e341038532040a136c31519b909a62a180b90b221a7a128ce531c2a09cc6b2424d852a05841854245843a1e52120c28f040a16e41288f4905b508c61d383ca843b11dc28e8786836b06d46368c4b036231820b7c577052605ba10dc1cd03663bea109c1f917d9071e262848d09d1070e261817081bb0a5c06e41bd897e058c61e41bb85260b7a0dac1bb1c1206d46de41bb836e06cc6d841af877216242c38ad2834f081c78441a587fa2b8a0d1c531074e0f3a0cfcd3d1045067621a84748337214c1fd883c833316fc2f1419593ea100c452418f93d6100c450402b897610fc26e852f005611ea001c003031e0f94053807d033100c60c98031032906660cc810081c3038437d418f831e000c03e85cd0319063e2e6818f0006180437281998272031a0c7c5cd0202063630086e4808b040437880590c61000e022800300a5060e74e8ed91d2d038636e875f0eae1d4c070873c81db12f42e140e1834200f462e8c2b069a03843a540538b9a18040ae896f0dad000e0228053000617340e280c6814f180436b40038006021e04385cd0ed5021e1fd87668007014c10680450006123c24a808700de17340418105051a031c23b8ea3014e0fec3a18ef50f0d029e39f8ef50ee902963bd83fb0f31021e080872f0dd61ba4357843f1bea0f8c0a78cf30db239742f586d680a70834022800300a6125c04380a503061c4407680a68307330c2e680b10ece05e61fd876a81630bf41b440a78106305438840a58b9a05e2043c00300a6122c24b8491041a011404386c707c20f743d284770f11021e2e680870106330c082854f018e3a4c21883dd07320bf45ca85ab0f15021e0f481750ed21aea029c5cd0305011605285cd02ba01142e681190006021c09f80a700de041c14c81830922125c02980b10eb207a43a8405380de014c0f486fc8163078c05841838f3e0fec3c040a7808a1734053817982f20fec001879f09221e620bcc0030f0212443bd40a78006011404385cd0232029c0bc83fb0ea61e04245877d087e3c8c0fa86ff03c60f0431983eb0c1e3544353821482f3000c3ab879f0eee125c245876b0f3610fc79181f50e06078c1ae835905fa319a053c0a7010e01142e6800303061d5c3cf849709161dac3cd843f05fa3c8c2d581f504da1e1c0f181788307029c043804500060fec3a98781092e122c3b3877d087e3c8c17e81f50dfe16ac0f1877502f30f7472340a78b9a3a4a043c0e90276021c05380a50106011400181e902f2125c35d80770dbd05e636780770de1029e05280e90276020c2e6802d00a232b46698ce5014e0b34169828119c209cc0a0c7430e7e0d343a540a7981a3394669802d19b618940d9870b0e060d3437f4087814a03a409d8083008a173404386cf0f3e1bc403b8051195a038406880a6810f03a409d85cd010e000a074c5cd018d01162e68045018f031c3bc83f90eed031e1fd83ff0f2901162e68119000603a409f814103ba011407f85d901630b1431a8699018d01160c1828101d204fc05280b1028201141a1810700de07742e6811904da05740bc83fb0ea60dfc39f418381d204fc052814103ca12d405880450686173408c8003053a11dc749826d02ba060c1fd877b0ea61dd40ab83dd0b35060e00181790f0e0f741b3415d8e360fec38c414181d204fc05880a5028205a414c863e828303a409f80b1014a173408c80030a76050407f815d04de349c0e0826d02f20fec3bd871902ae070a0bcc0030eae1c6c3cc8743090e055c0fd879b0f5218420aec1c10b9a000c749826d1b8a0f740ae83fb08ee1dd20aec4770f0d0506074813f0162041c2a88cbb02270bfc1da40e9814a04ec04180e9195603ce28b83b081d307c404880e90aa2095c15b8d0c81d307cc05280b103e205a465d803704ae065a058c4bb016207c407980e9012103ce2b98331050e0b3475984fe81d312ec2b9826b084e030416b40b1827e12ec06580ff0b9a000c0588697018f3a4c0ba80c707f63a7c3ba40c79d3e1e1a058c13f0976032c14c80ff1c0e00b405285cd0232000c307861d1d2605d405883fb0eae1d0c38d87030f0e14741ee8f4518be339a058c0030ea61cfc37f87770eea1c643bf81a10a3a0f747a08f4519ce0fac0db8c5c814b029409f80af852e3762053c0030e8e12443a640a580860814021828f0c9a02940408140814b) (q (ReplayFast.packedGroup 6 0x1efa035c463048e1a144738d3f0b9a147c00185430d2a185c34b861d1a5a36e472884371db60dec0c1801f05b605340e982e900d5091e00185430d2e198c34288e71a7e2fe45928af510ba0a8453042318a6e08140bb8253048e092c04d826d0ab608c239ac09f0659179e6ff85d9937e35a22ddc5d910b101ce03980d48afb39e473d43a190b210043e940a1827202820ecc73511e50526349808481ab185c04684a9046a05240ec8f850bce15f421e83a10b75028605080d48e97100c42141cb851e05840e547339162246444288d306722302394c4030e521cca3a4c5cd0109069620181a48e8f1a4c02a473b8aee3d5239ac40315b11cce48b848712251cbe1fc88e48e572bec20189128b4b281c1ee880c85230a440f685a48e53122c248862a8e4f147428f8a068e43147428f8a0c8e2f07e44ee47118e22185435085410e27147c28d8a208e233d1467f89d88c4f11dc0e28627027d1b6e28d86da8e1b1f9c1f0896c8e0f3b9c29ac5350dd30c541d38ba2868b062c1a246858d0a1ba237ec12510151ba645183ff11511b7e53f840311991b762018d468db7147428f8a0888272bfc36d89fc85f7104c17d46db929a2a0432e8a448c87190c3ea46d788062bfa369c8ad080627f2368c40114351b362e6852a8d932a141fd8a9a8d8f2a1420188d28d732d0c512897514d2197455446ad9402100c45846a98fda0dfa353c88f07f6224a351c40307fa27da342c401080627e233ec9fb07f6284233dc40314fd19e62008a9e8cef22ac2008a188cdf19bc3e946258c4a297a33aca1907fe27ea339c51f042619be201883c8cd722ac20189fa8cbb06840c1413b82761fb232cc2fd08b902d61cf80b48caf147428d89ba8c9b10fc6c546478a661622322cadb080623d2321c403107d19062bb8ea48c7f0594185445d9d5e117231cc3fd08062b92311c29b03c904a66b981250252216a1e8c3d10c4518ce44c8403135d18c6467862f88062a02315c90f08062bda313c395063e3b7a2d8c1ef0b6118961ff8a428c47241c2018aee87a310041e846218ab610aa30dcabb158d18461d485188c0f0f741f18a3688df07bc237460591e2100c56b460387fa2c1a2fdc3fd10a117462e88a9e8bf339dc4e445ef8bde2c441ee885e8bdf0f841ea884e8bd336ac4e745e587fa2caa2f1c8cd07fa2a522efc03500fa3d1a2eec3ff15f517661ff883c8ba30ffc53f45cf862a32e22e5cab50806237a2e4c1f91af916fe33385ba8b4b099c2d245b59a9205d22d9c14f01b908be26c822e885b15cc21641bb8aee04ec0dd45a58aee1b322d1c1e30cd516862018aae8b3b130c7c7459b8d2a14f22bdc28d0bb514ae295857a862310d4188411380fe044a2ccc0031e511626270855e8b0f15a420a8390818f031c2b78693018e14ac2b8457f824a0f022bdc8d907f623522b8c8d507f61a4c46c456f8ade100c2008ab28adf236c1ff88d4832300dc0c8436191860d6e2018a6e85bf0b7c1ad835706a631ca1adce5506c231da16fcc791cc20d6c72b4179856e0eda063c0c707520b7a063c0c70b2e05e22b6c9a50fe20f744cf455985da155e6bf813482f30eec0bc454799263b1a0bcc17900061dcc3b78b8f015e1c5c14c85468a97374c4d1454987fe26720c9c03703250e0604083808a8f3ca437e43ed8532041a0bcc7670d2605e21bac2b903550c5e08c83ec82630c5c09842e18ace0b82161c3ef06e9039e0d082bc809f07fc1bd829f0b26013c161806901e2039c2e5840488230a7c2e4425f84be0a3c0f68161082109062998240882310440cb8ebf05c514b61ff8abe8a57100c1fe8ab085030a2c140452980de069a1f7c4150a260fba293c2b9195d148e26f8c068a2301fc11c44198972154a1e7c419079d142e2b98cfc8a0f196466b44fb8876334227bc4911e510d1e1ee834689eb01bc1ce83b0899b133411144d78102135a079c08101e60372276c0f3044513ae2b984e489cf13146fd449b8916126a26bc0dd099b145c1d944b3897e3a9a255c29f1b763a5a252c3dd024a0d1a24dc51b0935128e7a58ee0893713141994499897e0bf4666448985da0c02242c5691c49120626284e888f710d4242844c850312e476282810a2a154c2ab8ecc84c301fc079826088eb04ac673805d017d0fde26283f709d10006077800088e70fec57d446f897a32ea15fcd011a520afc68c446b88d6106a00cc5490032307c1b08d2e88d715a42af43838aa2349a031c51b098a33d42348f1106661a741c1858f00c613a2234c51b0955119e1f183d9109d06a60a681d30351104614a86da86ff0dfc476840115e50fde1a984a28703094c1c043ed86fa10ba1f2c489086a329a1e9c533082a2b321e6c3fd138d0f2e1e584770bd60a64481854f1f350c6618c8cb8879717ac14c83cb080219d21e5c3d3079607ec78584770bd60a640018ef3048a0ff41e643d388ee17ac14c82951ad50f461ff88e8879b0fec47243cb8bd60a2c14c847711750efe0b18f5c877b0ef446483fb11890ef61fe840314f50ee61fe889e835f06bc7364391827e10b21c4cf5b1482100445a437f87fe100c485437b853e325a093c12715422424092885c860f217c41581290fb1067622183068223146c0ce40db827a036a000c11100010a8e2b382a2805f095c795400d801a00ba1bac4b51df9) (ReplayFast.packedGroup 6 0x204c1848d1704e6398c0928bed00ee30d426784fd09a202e423a862d0229155e25f80030a7a1a5430b86970c1e155c35486430c3e1d2a321c8f911a61f641a7864311811aa64cd889b0ffe0a844c586438516032a2abc4bf02c6000c29e86950c7e155c6798c410c8a01cc321463f893607740e04557800626643fe85571131172e36d80030a7a022c39b8003188201bc1d6852918d20bb431f85cb10d6084c48c45cb8d3a19246b185ca8c7f210410988ea8c13059c11545ef897e032a2acc91110c6187c045422b8a76000c11583688aaf15a415080f5131114a648a807710cd149e67982ed0892155a1d6c8f700ee2132115c0c704c21b6c001853d0d3a198411583ad09f728945108a2307e2281a1d6c0c70db6000c29e869d0b1e198434b86630e6e0cae5fc8b1d1402071c4fe4241875a33245628a9e8457058404e80c704c21b6c001853d0d2e198c27d8e6d1a6a090421b8bf905da0ebc1ce868d063608ac19581851bf90906001809d1a6a031c36d853d04820234433830906363a2227dc00309f6135a290caa907e22a2a27dc6db0a7a1a7433081d90e560fc431544d7800624444318aa7162a0a840928a67066314a41a341c7898a0cc40e3447f87ca2a0a235c003168e21ac48c8b1b182604941768467868e118e03784cc87270f9442042418d2e198c58b83e515b9086e2b582408113008c044402180420e4a02bc0570435084e28f821288730f646a5405d80ba18221f8c52109f501ce00d861703f20094039432f865e3a621e4c23916410bc6178843908990ee61fd8856875b23343e9812f12090e0629d836984de39b2167c2cb08021bf2165c8a9025e1f0a15fc9951a06309444a428f8ad21daa13cc97f163a25e2136c5430d2e183c33184370ab22fe2134c86f11161dac44d42639cca2fe2130c03104bf14ec125c26f000639b2112c07711ee23441a788be80d70bb40354207911e035e1fe89a8806b0f8c06b4031806200d4131829502c208920e5c00307fa215c5858a13068e049454c4035847a00d20a2c84108061f5a07ec3fd117d01ae5908bf90bb1010e19b88ea8077145c1f84035806200d401d81cb0a9a097a01dc03102c200ec26b81bd049a00d406380430d8a01aa021c031037a00ec0b084d7049a00d4063869304da029430082f50dc100ee01881bd05fe00d60188acb006203b4018824d02c214bc3748003006a135c01d85cd0fb60b2c15d81dd08d6130c1dc83330a3a147c3964035806206f412682ed0b9a02bc13640318062059461e8551006a098c11240358062059461e85510c7e010c0188165187a154431f80351d7637d400185a303ea03f201ac52f0062059421f8e11006a081c0d383ad0a3100d601a852f0062059461e85510c7e000c2d1864d030203f604e83b70b9a02bc0da813f01c21bdc35882bf0e0100d6018843f05fa3842018c0350a6e05dc01880fd09ba11f42898eb881fb0814129853702ee092c26e8c0b08fe0f2404d4035808600d2079c4370d36329c0a7881d14f223140d3808d00de027413480fd1845035e1ec881e80f7229445788a305ea352a02cc53505cd01160a28052806b00c411e8368806303cc130805901e6035c0228031018e098c0bb82051cd201fc2888463076a1ee43d783d9059d00c61318177006a00c2022c52700f601fc0a1804480b303cc13080f301ae098c76e87630e721d3402c83b7053e3832079c0d701e6081429b825302ee092c04d83810bd60152078c0f104f108c61d18f0481e70a3c38280d701e61d6439080030a7e1a5c30e86930462119c1fe87770e65119e5988a9b142a296c32e89668463119c0578231018d03ce06b87050d52000c2f787210a7a1a5430b86970c3a198c35c87550de2100407987328eab217c5888aa3143e0d3c53146f1829e1a6c3dc46c3852e39ba1dcc6cf0ec61bc439c823d05421d32089c3fd0d85035e06b81130a5e0ee42d1820504a605dc70945a388ee03a21dcc28f047a035c08983b888c72da47a943b980061d7406b80c70a5e1d943b3869308c61ddc2d183b913c5168e2b485a307fa1f0c43888a50ed63a7a2d1c569043a248c3b5853c88c714bc06b875d0eca1a4c00180c70ece15a423187770b46147c29e86970d2a1dbc2f184371ca2294c17b875507fa231c459839f05b51d5628f8a87146220843aa81ff05b60e8c06a4777852e38a22d1c5a311a20ff454c45a38006147c29e86a10c6e1a5430b86970c3a168c3b5892c8edf147c29e86950c2e1a5c30e81d30ed621cc1fe892a8ed71a8431b869d0b1e078c3d38dfa8ecf0f641f18693015e1f341fe88448ecb031c36280af0b9a000c54988bb1a5a150c34b86950c3a185c0e986848ebb0d9c0218705847a02bc06b80c708ee1b1423b87050bd634b2382c477000617343428a931176197414f8705182e1ac2362c3df07c61b123acc2891c51142604685090951168e28f81d303060a7c76d85a30581035e05780d7051f0a3c26087518ad6154a371c33712020fec475433787fa100c57340d7847a035a12ec00305da1a14473851f0a8a35b206bc231006a098c03f80d704ba0322118c2310a6a0274001833706020edc0708601027e07d436c86e30d5e0afe04682be866f0bb42e6826d8006029430086ef1d061b62123c4011015074e32e837b053e33ac0788879066e))) (q (ReplayFast.packedGroup 6 0x1a5c07880bf0cf2198c5fc82ed06022a4a05fc8cb017e233446387c70812304c24488c881e301b405e814704c21b6c001853d0d2e198c07880f304823662079cbf904c61004176806f07fa0c0458384a510a103c636d800311ce14f434b866317f22c74176830101db1cbc47140bf91ea243c0948489087102f60a3800300f7049c6cc406d84c21b6c001853d0d2e198c03680bd017e01ec4ef89e5163a278203dc6db000614f405e807b080627f40638403100a10ec001840304e60a744fa86a306e210542ce40bf8db6000c29e869d0cc2031c27d86db0a7a1a74330858f0d2e198c19540bd8d2e198c5118a2713e20f944ff406d8172098403680bf018e02f4088867b0db6000c29e86970cc62c7440e853d0d2e198c5fc82ed163a10dc30e80f3145a0b6c1ce83b300de07fc4998a79034203c41a340bd818e000c36d853d0d2e1a7c2c886a10c6e04440a98403017a20f421d800304e60a742b98ad902b2069205ec0030db614f434b86950c2e1a7c2c886a10c6e04440a984030ce21874331869b05e20ff40e980bd0d2620ea05ec14f0876049413982c5017a0a9c1528229053a15cc0768929125605661b884150d1503b60d380ed1289054e2018af70806138c33886630d36253441f8117824a09cc16280bd054e0a940f081b1012a135472241118ae61b6c001853d0d2a3b5c30b81111186233446788c70f8e10dc184808d1a2e142413c83c682231b6c001853d0d2e044406380030a7a1a5c33181170fa62c743e541178876000c29e86951dae185c34b8663022e0f94479830906e2021420a8cf90a11045e21d841d11c20c2404683710a120f1c1e284cf054e0f9c207865b0809044633188dd121e2c7447440bf883a1b6c001853d0d3a163c33086970cc6031c08880bf0c5e14845fc8117038e20aa08bc43b0a7a1a5476b86170d3a163c33086970cc61a6c5fc82f105ee071c3b08a91127a0ff4184808d1a2e054c28483c7078a133c08b840f0746194a05fc0c70db6000c29e86950c2e1a742c786970c3a100c0e980bf02b208ac3f284e710c908ae001853d0d3a163c33086970cc62fe40e3884282b31b6c001853d0d2e0ff420180c70d4218dc34f85910d3a163c33086710cc6049413982c5017a0a9c152815915f61a8431b869d0cc20fc41e0895482b31a6c5fc82f1029e071c0ac822983c206c404a8e4506e6192a0acc92f0662256a05fc6db0a7a1a5430b86970c3a074c1fe86a10c6e1a7c2c8869d0b1e198c05f88690fce215474c8317078102fe09280bf12e20f0459f40bf8d362fe40a782ed017e01bc0d3823b14ad02fe1a380bf12ae0cbc58c41118db6000c29e86970ce2044443a88cd119e234c164806282231b6c001853d0d3a044406fc15901be1f620acc58f0cc213141f88dfb10f1037e21d80030a7a1a5476b861711f20c2404683710a120f1c26180de823b15a42b141118a7a1a8431b86951dae1a742c78881122e23d43ea890f1d3237ec0f1808d08720c8c26182c1078e037e14e85691ce501b613086db000614f434b866300da037c53b8aab08fe2a9a06fc6db000614f406f86970cc6044408e86db000614f434a8ed7054204940f28289018e29ac5338a5118260c24046834705da0f14037839d076504462a88111023b219c41b839310c5044600182a1024a09cc14e86d7023a0444063411d84fe299a088c003182634441f282ed029e119c56e40ed80de0d1a06fc6970cc6237c48a891107ca23aa036c0b904c21b6c001853d0d4218dc34b861d0cc6031c076806d01be15a415f40df81be21ac43387e910c632cc25580cb0512206a06fc003054204941158289125a0f04536406d8db6031c07680030a7a1a8431b869d0b1e198434b86630d2a15342a882bf045608c443588670fd21b2c426886303ba0d746598c131d32054c0ac8dfb07820c2417882c1029e0bb41be806106da046408e8111085e1334782822d0452215c03783a301be01b215fc6951dae185c34e8661151e20a45558aa713ce0c241e383250a1209e620384c31aed08c62a88003045621ac43387e9109a078c184831d1c8108ae09282c5045625cc1e08b42845703d40018c131a220bb40a784cd08d601bc0f1834712b103d65a381e312ed03b6001853d0d4218dc34a8ed70d3a163c34b866311a224643eb86ed122a23dc488888307820d7476884351a220c24046837105e2054c0ac811f078a132c11840b981720efc13086db000614f434b86630a7603b413780f5028e36140938241057e10dc5fc82ed060208941678a92844b363409a40f581da02e425e82610db6000c29e86970cc615cc07a80c7044a08ac1838279080611d4400880d0622203a23ac6db1cc6274a183c887115a22ac188889c8457022c45788111cc6276a112c0b9097a15cc07a80c701da098436d80030a7a1a5430b82251eba053c7288711130e26e44cb834f0ff50896001853d0d2a185c34b860f0cc6022c2ac8c410a5208941c9407b915601ec45040ed81da02e2097c4bd09a504a648388f50faa102447f4115897a0a540f240b984c214ec11581630c1209bc05c81471b0a049c08a863f060e17a409481250806084c4f0412991a604bc48541159ae604a431740b98c1208ac0b182610db6000c29e869f0b221a5476b85cb0aae1b4c21d863f13e627a44c088b1141a) (q (ReplayFast.packedGroup 6 0xc29e86970cc62fe4176830101df1a8c78940d5898a1a0c1aa84e880f7255419c8a4e80230044036c0030a7602bc1b440118006013c008802984c20bf45fd845d031639b2008c04f04c21b6c0018029002203bc07e86df0a7a1a5c3318bf905da1a6c00f869d0cc2035403d83210d3e16441da809d060201bc03680f107fa2082036c06d0f8d03f6463840314f103be0018261009e00a400886db01fa03bc04e8115080620f404e806c822b01b43e940ef8db614f434b866317f20bb434d801f0d3a198406a807b06421a7c2c883b5060201bc077811182261f3c1fd87ca81fb076429e80bb0d2d03ce44883fd136902ee3318bf905da0c047a94021996a23ba008c011009e098436d802101e602ec43140f384c21b6c0278011004200a405d87d718260bb41da830100de072a05dc09d000601b60468d348043000c29e86a10c6e23dc54780f30802189c5874011804214ec0018261009e00a4036801104de1b6c29e86970c1e01c439a87d30ce61fea038c9b911e6187c42440218a76000c130804f005201b4008826f0db614f434b860f0cc62fe429380210e6a018e3e084030fe5008600182610db614f434b860f0cc62fe42938021112210044db40218006098436d853d0d2e198c5fc82ed0876013c34e858f0ce211bc11289bd07ee269a008c6db0a7a1a7c2c8809d0022008403188cd104a023433c8161052a083408a84ed1a122aa403784690936079c05d406382c20a5419086db0a7a1a5c331869b17f20bb400f8063033e14f434e866101aa01ec34f85910d2a3b5c038846301e302341a380bb0236048c2d74071811a232c20488c9047601bc1a380bb025a04842d740638cc62fe4176843b0db604541d7839d05b6018c11e8a3480431b6c29e8697118e2a2c0108401151100863318bf905da10ec08a83af15220e7416d80628023058414a86db0a7a1a74330807b00e20354010866f013a14f434f8591011a0c842768d0900de0d1c05d811f025600442d740218db60082077c08d068e02ec08f812b0b5d035621d84cf061e11c2010c53d0d2e198c34d8bf9003e0bb421d8321075e0ed4180839d00de0b6c64d8203040208f4010881707fa1f12038c6db0a7a01c434b407b887613440b640718876198c36d81d917f20bb41d78301073a0b6c11e8a4b07fa22da036c06d011631041d6806f0a7609bc39a8239066e1f5a036c16109ae00a421a82610db6000c29e869718260bb41d78301073a0b6c11e80fd14b100a602782610db6000c3d9806d005218c429e86970cc619c434f85910d4218dc038862b0a7a1a5c331869b086e2fe400f82ed064214f434b83af076a0c041ce806f0d1a080c10080210faa0ff442a40218a7a1a7c2c886951dae02341a383c5017604ac172802080e3255c54688f510962c4c092869b0782045a036c6db0a7a1a5429d826f00e201b413687350ff901c647a89bb0426212a014c2610db6000c29e86970cc61a543d9804f0d3e164414a81610c8a01ec46788270eb62a9434d8bf905da007c014806f00e2088c0fb80d48053023405d802917f501ee00182610db614f434b86950c2e1ecc322816101de243c430807b024a0cc2077c161052a198c36d843717f20bb4266806f075e0e7411e82db1032129445e404f8a76013c12540bf87f62c22027c0af009d01b6430806d13a102f62b38350817326e458e89a680f72184589834f14c901ce4c8899907e2266a027c003009e0e02036ccf300e63102027c26100da013c03d80b90806278205cc6db000614f435086370d3a1984419840313d620144fa89fd080204941f8843b13f20b1435683710ae6077425d8d6e80f71b64027c003009e051c03d8d99192a03bc6ba407b809e15bc027814704c2000c3758d9906363a241848c9911e1013e027806d0172098436d80030a7a01ec05e835b04c21b6c00180bf0ae60c6c27282890806104c516893314f2068406fc3091c4102fe001853d0d3a198420186c715020fc453c40bd8d4218dc34e858f0006100c06f80bd017e24fc2738ab681bf0594001857309ca0a2406f88150cba1f7206fc2a1024a249c16281dd036902fe34b84030d2a185c34e86610c3a000c0e980bd017e037c41c83f11085037e139829d04fd02fe52483f1147902f641f812501bd01ee05f8570809f000c027814700f5013e078806d083a02f40278a7681e301b446f88eb017a0ffc48440df8d4218dc58083c1129902fe03680bd04c21b6c001853d0d2a3b5c30b869d0cc202fc46788c70f8e10ec1f883091a2e02344698509078e130c14e84071f1d02fe05c806d017a059413086db000614f437580bf0ae612ec230831b05da139414486950c2e1a7432486970c3a074c45a88b706123a541b18c88817f000c29e80df0d3902f60b282610db6000c29e86951dae185c05f80f102222a3c41489e70179044613086db000614f434a80bf083a013e0b282610db6000c29e86a10c6e1a5c30e840307fa013c088806f0b9a072a088c1a7148d03ce4ac884d0afe2c6a078c003162e219c555834f024a0cc453540bf9dae185c3eb891511ee023405ec309078e0f1428484070a0a0a741b884c3023901b6130806d017a02fc36884010cee0ff46098489141d02fe0638147114a22b444f82cb06120c6c6c740bd818e01b405e82610db6000c29e86951dae) (ReplayFast.packedGroup 6 0x173453e401180220074010881107ba0f8c50589f10b5614d42e282ed144e304c5114021803a00840a2801d0042147c001853f0d2e183c057808b10823b84037823907710086014802100220f8400e847715d500a6010801d0a3e000c1d380af0762022c0378c42804300441f083dd003a147c001853b161e027429f86970c1e008447b858707fa2c2a010c0af04de022c77080a91a45007600e8021002200a403388050b8a200c1ef83fb101600cc4044067803a00440148021100e0f6440182fd060220241fd8804805300740108003101a00a403387c308ee091a033c3a7015e05d41d780670fdd00a6010801d100e14744068003100a15141fd82ed00510086038801107c6007401080750b8a063a03ac3e307ba22944f682fd06020ff4501402180e200441f083e307ba007403a8477004101d61ee819480e3004400e83dd07c60f84038807508ee27b417e89f506020fec5014075940a17144f74071802202bc00e83dd07c60f84010847707ba000c2d2897b13ea0fec50182390602019e03782ed199d008650c8a0513de14d42d58e8114350076008801d004201c403385eb0221019e09482fd00cd01c6010801d0a3e004400180af025a14fc34b860f00e211dc0568ee100de08e403a40ad8fea0f643f84075859a0f6441c83fb108901c605781e905fa01bc1808ee102b1008600e80210006147c337854505da019e18081108043007400880af0006147c29f86970c1e00843fd883d1dc20fec037823910a5008628f800b02c10076008800307ba0f8c1f08075017602b40388477002200741ee83e300ea02ec00180ad0a3e14fc35086370d2e183c01089410c0e019c2d088d680cf02bc146899f1b263b8455e80b307810086008801d07ba01d405d80030a3e14fc35086370d2e183c0f482fd00de0ebc1808ee10a2618ec03380bf0042049420183c115bd02fe4a883fd10f1019e057806680e302fc2e28a3b15661fb403840bf905e293417e87ed0602180c47840bb80ea00441f083e307ba000c09384770a3e29c40f482fd00de0c04543853f0d2e183c7708991015e0ff4463407580ea11dc00880bf015e0f740ec8011017e02bc28f80030a7e1a5c1ee80ba80eb004405f80af07c20f7403a800311ce147c090407591e20ff412e8301160d019e09589a680c73b844cb401d803a0a5403a85ef00c6019c201883d00c6007428f8003024615140ff82ed07fa0c0411e881680cf018c00e80670a3e000c3e9812303fe08f43e24075803a059c03180670a3e00440018075074e354c1d040758afa1514176830100ea10042fd40758fa20f543e6406380c6007414a85ef00c611dc08e840300220f7456c80750006004405683dd003a147c2a282ed07fa0c0411e8a4a823b147c00180750a7e1a5c3318011015a018c1ee801d00ce054c2d582ed17f204720a9c23d116d01d600e81670006147c033801107ba01d429f86970cc6100c0a985ab05da2fe453f415380220f7400e851f00062a2c09181ff047a28ba03ac8c702422332031c01107c20f7400e80670006059c03140718806236a031c51f0c0a0484473401d80ce004403880628017147c29f86970c1e3b84796801b0d2a185c0fc8025086e15140aa801d0d1a01d420183fd05d2161400583a50c7a0f6417c406380c6147c001853f0d2e198c0fc8ef300de05d41da82ed17f219bc0f481298252100c41c83d9105904a63e683d90f9101c600883e307ba019c28f80030a7614fc34b860f00e204a42e286cc825312642b6861f11ad01c628f80030a7e1a5c307866300e216ac0ba82ed00de2fe4079cee11a6d01c628f853f0d2e183c038854505da0ed4180806f1dc203ca033c0af002204a40a9401d803614fc34b84370a8a0554346806705d23de400e41538a3e000c29f86970c1e0a64096815302da17bc3fd416d800605862a282ed060205663fb83fb0fe5054e14c81478cfe3b82096c51f0a7e1a5c331812d0ff226ac1ef83a70fe20ebc17e82ed17f21fea096c51f0a7e1a5c30786631dc201bc1da8175105e098c17e857c815b147c29f86950c2e07fc14f8233015a3d42094c0110a3e000c29f86970c1e0a6405f84bf01960f841f183dd0252268c2da8ab8825317140f48d49135502fe001801102520f7423b851f000602fc4dc89a70a8a0bb4180812b87f626d205fc51f0a7e1a5c30781f91dc2048c0378ad9047202fa094c3e10a3e14fc34b860f0cc604a41d38175075e01bc1768ee117f22722094c3e107ba147c29f86970c1e198c4d58b0d1dc201bc13141279512171453a41238a7e1a5c21b85450cce1a32090cd4f0b55047e16080610992131c08dc2a70bad01b630781f91c7d0046008806d0b9a03ba022c1eb1af100460088477008a35b40088eeb0006147c022853d0d2e183c00885b50115011609080030a3e011429e869d0b1e046c12f803100da004408f85c508ee0dfc2b783d11952139c24083550716252208fc01100da047a090c11b02ce097a022c11b04be004400184bb008a05d40f282191cd901161068044823f11dc2f58a928237097c00880031d3a1a5c331811b0b560bb45fc8748823b00cc042411b9dd6004208bcf2717f1045601b832717c103c634989c0809f0a5c6c9402986022022008c04f0022000c014401180221cdc008806d0cd601b400882610db6)))) (q (q (ReplayFast.packedGroup 6 0x47c02e40818886137c29784ad0576365a02ec11b00ba0a5c04086c30206087a08dc0f104a6002c2f680f104a602bc074823d0235047e07880af023711dc34980850016046c26f82bb0909046e36d83bd00e60154010811b01dd04760ff829f0b25046e14f8cd882230bb423d4107827e10c2081c217020d03f659e83ff160503ee26c850a81e71c3c0d0874e81572f846c380ab1a4503c6565821b047a024206bcd99180202ac69a40cd98b2320c24f8c84817f2f0c5f7849f17d502ee7458e87093e388205cc74107ba1ada059c7690d7e0f6435d40b195aa0ff447040ad8c7223a2054c07101da028620083fd15c102563f083fb0fb901f61f183d9109101ee2e683bc80e701cc201887a80e721dc1fe8946804300842018072804328fc1fe88b48037147410e83fd1969004629980208017002c008801b16d21a4c077407991520ff45074025829e140200dc00b00221a1403e82390089002e012801b001600445b485110dc50096005808b03f2000c28f8ef300de006c0088b690049006e005801b1ad900a61d58531079d009611c86e28037002c008807d0791002e0058477001600441b3851f000614fc34b860f0036002c1d384a31a7100862b3856080370044773800b8036004400580250052008403f823903d2019629583d91ea50096010801b0016004403f80af00c90086005851f0022000c03f838f0041007674d809503ae160200dc00b003a004407480030a3e01fc1da82ed0a8a0ec41ce85110042059c5b480250512006c28f853f0d2e060c16d84a11d21006e2e0801b00e70fec45c4025876a13b422b80ca804314440578084803722d432e88768017006c010800b002200945b4807300f2100c44883d9111901e64d383d9133901ce17e8063860201aa012c0250a9635ec69c402587be0f644db401b8006004400e800b0042006c039841d0a3e14fc34b860f1dc201bc796814f03f21a8431b80a304720ec403181e9073a326c02a852b00f20f6405f83c101f6009203cc1e9047214ac1ec81bd0c8901ce28f853f0d2e183c770806f00cb08e403881e900c901c620183fb07fe23ea032c06507be0f6456b4065955e0f54559401b803a00445b480030fda147c29f86970c1e3b840378f2d003607e434a86170c3a3b9411c839d1b72326c346837b1d2e3b6c21e806505d5009628f853f0d2a185c0fc80250d4218dc34e858f078237ec0f18e9900c21324263811b0b1901b6349806b80e21a9a010c0210b9a0572010c51f000614fc34b860f00223b84037802116d208e405340638762144c75b40218042017602e840108061de202ec6870dcd0086005801d0a3e000c29f86970c1e3b8403780110146111c07580210fda08e46dc403385322e3a010cf2d0a3e14fc34b860f1dc2006c0fc86950c2e187432e829f06f6060c11980690296057c0cc80788017007400180110066017401080ad0006004400e806300660174010841d0a3e14fc34b86630d2a028c2a2800b00ea0bb40fb81ff060201b476280b300d601c620180d680d7147c29f86a10c6e1a742c7886f0daa0f046fd81e3023e3a62010c51f0a7e1a5c30e807d014200841da80c705da0f642a2857b00f5017600180a300e6147c02e403380c6147c00e80030a7e1a5c307806b00e202c401980a900de3b8444b83fd01e102a628f853f04720ec4054850f0ad21dac43f83fd12c100ce019806a816301c40358011004202b669b80030a3e14fc34b860f1dc201bc05840a98bca244a010c07d004101c6035801100c6147c00e80030a7e1a5c30786630d2a10dc529807501520bb40fb83af076a0c04287807d00e23b1405640b3879a226a056c51f0a7e01542b482690ed60ff448e406b8006004403585e711cd023e153808f046501ae28f853f0d2e183c52985271a7201f403540718a3e14fc34b86630d2a294c03a826d05da07fc180806d91120ff44c240638a3e000c29f86970c1e0044031806d015a02cc28f80030a7e1a5c33180a30a8a002c17683b5060201c44d083d9017102b628f80030a7e1a5c30780ad016702c403780f2816308e404240ad8a3e000c29f86970cc6294c13682ed076a0c0403889a1163a081a054cee109ea04d2036c0630a3e000c29f869704ba239c69c843700d901ce039800b1a7101ce206840315da0f5456c40638a3e018a035c51f04da294c646895c80c700445b4805d800614fc34b86631bfe01ac6b8401d803a018c054805c80cf14bc01dc03b0a31017600e80fd0006004400e8063015a02c4039843f0162147c05180030a7e1a5c1b0806707b2143c7368d8b030206140be8e2f1c9a30046eb81cd03620172039c51f0a7e1a5c34e83610cc201cc07e81f907b202cc2018067150a2a041ce8c3e8167234c1f888ce81630bf418085d3075e02c428b855105060382056c0ad00c60074054c0110a22059c05440ad803a000c031851f0a7e1a5c30780670a263adc0a78cff0e29019e30783b100ce01bc2018ee11115019e1d8806f1dc2263a031c063003a004403f83b50a22147c03340a9847a0382033c2ed0006019a031c01d00c501d621b85bf089901c60e280cd0691018e001851f00c601bc11c83b505da019e2a285e280c7147c29f86970c1e018c770854511160bb41fe83011325007600e803396d20042014c2970bb5008609c8102803b) (q (ReplayFast.packedGroup 6 0x56429f8f330cad016623b856900861dac32b853e800b03a402c800509221d1a002c05500b602b428f853f0ad214bc033803700aa0012056c06701dd016e01880550016005c29d805b160a02fc29f86970d2a183c0668f290a02035c60989fd1a7602b206bc60f05da11246028d7f0d1a07e449082af13a503364d7806b0912304a02dc0170e5200c420183fb017e14fc34b860f00b60bb4609869311fd016e1da830100b501660018055001601642d880310199035626d850a819b015400582c300d60246794807280b30154005803100b20b0c0ce806b00420c44056405980aa002c2b9801700b207bc23780c705ea0244161840307f60daa048c4b50695016602a800b096a00c4311405580aa005c02c88e6807b00f41a68c9080b3169c001805500b2024402c80551e5203b2048c3ff012102c625a822e81230244794894881231004794887680b300c469c805580b2005c02a805904ae000c2dc826b005e10546e3809102ae01ca048c41500d5016600180b10aee005c02c8267027a1cec76080db01b201bc2d582fb05da021414880910c9e01ca048c03100d5016600b80cd0122016439380311a6e0214092866a819b024400b80cd01aa175402c8067049e1b8c00d82b5086e151429f8f3700410356794806700e5033601880910177019c0354091812200c400b85d50b9a02fc05d806a817f11dc36d40bb8a7e1a5c34a8663010a03bc37181f900e902c6194809081570ad41db4065806205a202dc06f0205015615b83d30109010e26f8484803302ec1ea83e11099005e00b81bd0156005c0938eff1bea05dc00c81f5032100e63b68477016500de1de80730ed6015200cc25b1bea07d4658401781d21964021847716d202cc00181271942010c2b484b3007202ac23b8b6902be00c42e685430a660354032869d0b1e1a5434b841d01d6162414e85c7186e0464058855b023600dc04d8cc30732117c21980d7002e00643b5811306be1bfa00cca29180a048200bc0cd017e005c0d9805b00321bfa06ac69d0b1e1a5c33886c9026a03d41fd80d5152d03d6516893305922a02032c2ed0072000c2a1869d0c921a5c30e80ab008632842e68031024e15a4259847702be14cc1cc8589053a019420585c681af1a5c30e860f0d2a022c07a851b01ae07ec7a2827504ee3a840d883e912c9035e496876b024102c62b484e10ab9019608f80b100ca31ec09a403988ee010c5b480b3008600c42758b6900063adc01b851308ee2da404d86930976381c0ae803901fe0ec201cc10100de00e406b86b6826b2a0c1fd8a98816302c449a411f823e28d2058c931026e24ca032c991026a2632021c5cd028a010c03286590161019602181450d26196403241598d2e183c0358ec70041046e28e851b0f15010e0ac80430006150c34e858f0d2e19c4016811b0141010e016869302b2051432c801b0085057e15c864682b3049c01880ab00960efc14d8d9282a71e341ec8770828b02ac2e28144823735b408d837e829733b430d414580620c6425b4137927a358c49d41359336263c6b18998825b0e7c750412b84b639b2094c13705c5049e32c8ca10156049c15b825503e6138429b817704ae064c72d864c824f02ac09381291961049e65080ab025215ac15b85330256049c2c4412b84d60adc16c85330ad6109c16b85888087010c02a412984ae02aa093c4bb0aea0e5a058c0710161041e0838ee71baa1fe2092cd411885048e14987508243296c1fd8a48823f28b45158a2f1ac628ca08ac51b0a3e286a076c87d08062522055c0ab0b6e0452058c0b107b214aa050c0a10b9a03b2050c5cd0141046e06a86dc822b02ac048c0d10121010e2958115008602b46f280b0822b100c1fd850711fe13144804107820e0f7c2a44107936e0f644d1410381de3b8403540fb924e100c43940f1896a03ea070c0e107ad019e1d483ef00cd0076179801c800b001400540e181c20f841ea87de81c31f8c1ee895281772c3c1ee885c8173397c08a8e5880ff2bf41ff8b38806302bc0184049861202ea018c5cd00921a44018405388ee2432024c0af009100c601885f2809300c413281d4806300c4078824d001612e42e14031817200c40b2825302e601fc05c820500620594129804901e2083402940b98062059407880ab9942002a018c03102363c04398407b82f613e2029c13f00a500c601880f100bb17b400540318236017410280310b46046c02e82050a6601ec780800301e2040c05c844501563cd205cc103023e03c403d805d02363c04299800306163aec2e6854f01720384270855d0836041c1be812102261a04338860100e61b8437786e505560212090c78f07ba1b3a089ce9909d21c2c2628708820703c403d805d02363c042998003040a040c70980ab827e026c0bf80ab0d5e1734089410381e201ec02e811b1e0214cc102830b0aa2153c257809b0492156c1c880e880f7017408d8f0100060814078807f1de208842a8814f047202141d88513096208e41da82ed08a6198c081868100f6180402a807309ce1bba08fc05d040a046c08f80318a6e05dc01884431e6a01fc778855106190106020858b0b59047e02e811b1e0204840a785cd023d048608d805d1e02173418580f10a9e14cc0018055077a01cc3b58542823f000c3a48379020718e4375405d847a) (ReplayFast.packedGroup 6 0x5c01e402b800200b420b8027077e12ec1dd80310ae60b5c27c84250ab600f4007800b00960a6a000c4bb0ae6000c008802b09f2156c000402b805a105c01383bf0976000c1dd803103e600f400b800b02f60624025800d05361092013c4bb000600ac18e83bb002200b42b984e31c0e12cc320843100e2005c00580391c2a399c6b28d8718fa397c7368109004e0dbc0a980570b3e013471c4039844e011c0c5818702fa096c01c866c80230eec036802d097615cc008842709fe000c060818702f60624006800b0f060354735400d844e39ac5f08e6d18fa385406f8335001900461dd8119005a12ec2b98cdf01ee01cc008829d058e01242618003014e381c0278299057600ac2998045018a146c03380e30ebd019e001851b0876038c37d873d0e2a07ec073404581ae1eec21d8044807b000c38786f30f761e0c01e87a0809312ec66f802d00e60044163806d072a0eec2b984f90006112c0c3807b1c0e09ec1c880490016019a024c0031bee3644095859f02a60122039c4bb1d6500460088139027a01cc01883bf1a620a6a039c011027a04e401680f70776002c2f9401189760044241826b1ead0046036816300e615cc2158395077600b401580110356002c038407380da12ec70382850a2e01ca036c4bb0ae60ab4036409b93260fec4c7406d80da105400b8eaa80db337c03680170136109c1f9409b827217ca036c57301e23adc286806d09e6109c2ae406d81e603c416a80311d6e09bc2b98e8f19be156c05d81ab0135011626185610e4a1eec3a7806d053a0112079c0f301e212ec2b984f3084e116c286855c81e715cc74785730c4203c425d845b03de145401680031c2a0a1400b806c81e315cc07880f31be60b5c756819681e715cc16884e481e3005c2b9813f0966000c0da870e8003394c6b28d871c2a38e40008c7c81df000c2a240ed8ca205a2006c5f100190386018808281bf000c6f640db83722b3c2ff40d981b2108c20f859481b32d04210868881af035c34980fc81af2cbc1fd8b028027004c63e40d59cce0d5c63e40cd82c6005a061c14f002d02fe00b80c68177143428a8eb51d6102c60018c8f015a14dc64780ad02ee02c426e847c816300c42898433075e0fd417683b100de113432f869d0cd2185429f850304220572056c019001502ae28a86508143000c29f4079927238d44b540739d960ec2038c31f00061edc3c8877300da037a024c31f00061eec3db879100921dca036c0f30f75019e2cf87ba808b07ec15e4037870e199200cc0310006019c01b806d003615ac0f680790b2e006409184b901a201141f088051082205428f8f3e808b111c03880ac8033006c2b581ed00f2165c09184b901a20ffc22380710a7e1a5c022801880e3366c08a86c50a6a031a022cd210cc6011428f853f00ea1a5200cc01b088e298405580a100310116331844713ae28741888f3f163a286c0228d9b15a2031a036c447006e006c03385970a763ca42f080e1074e0ebc1768c1305fe1c1c386403780ce006c2cb80370a3e14fc34b801b00ce165c03686630bc201cc4d583e1074e041c3ff807102220eba01bc97d0bc200da056ca411e7e2bc203cc29304ce04a2033c06703da01e4056850080cf150c34b807905a6006c03385971292173478640678a861a5c03c82d30036019c05885430d2e183c149814681630ffc49240ad829e070203cc06700f102ae0638d83029502863838311167501ce00d80730146177c083409187fe26a203cc5cd12b901ce22389ab0ff20e9c1f183af018e14d417689ca80e326ac29a87fc80db03447ab40678b2e006a031cf2d00f210041fc88a6803700c400d403b8a3e1724002401b8006009469c803b0016006c0318491090e12544d989af01e22672031c01b12f2147c002814f0a7e1a5c331805b80b6114a01dcd390006006c4bc851f000a053c01d89b30af2016e17680628077016c00d8005029e00ec34b86630d3602c4045405b8036033201dc9790a3e14f402d803b1339016e1ec8477134d016625a80d480ab07ec38b403b849e11bc055403787c21fba00dc4030006006c012c0250009006e69c8005029e344405d8898800b001400b88e7002e0524002c031006e02840028003003608240388f290a6600ec15c85a900e5006e02a8037000a000c038853308ee00ec036801b015a14fc1fe869700ce1a5202ac037000a000c02a80bf055e016c0488003123614cc15c82a300b226ca05fc037000a02fc25c8071018614cc01d8600818722d4188830d11d102fe0018071012314cc01d809080e314cc01d806a80cf23ac44788b5086e3ce202dc98f1e5224ca01bc03100b6001415c820900060ffc20183fb006e019c69c8f290b5221f2033c3fb07fe14cc00185690076087400386e300ce14fc261843706b2030a01bc005057214cc0018055055e0a8c01b8d391e5221f201bc5690076087401b853e80cf1b8c122854480b7001402d80670a660fec03680ad0b9a01c2056c0030d26087479f86e280b7001402d84b900ce14cc20183fb00da0c440568f330db902b6299803b061a23fa036c021071200ee1d483ef0075019e0368d3880b7000c00b805b1e521404056831107fe100c039887d00ce160a056c0031e5203ea02dcd3900b6304c03580670c65016e23b800500060bb41da806f0d26))) (q (q (ReplayFast.packedGroup 6 0x1e0a009c321088e0d0419e8be100263962012c43f002e341c18a80311cda02bc00e4011870e26a2000c025007e1e7c00080391ab21e7c0008011015100e600880d1007a0064039401180c6034401e8018800300e43cf80b70062004402c89c10002257202cc01100b229540008db880b3004402c806380021e6202cc01100b2053c00b807280b33d1430a86a101223d1430a86a1002207ec02c8ed3137d0166001800b0a7e335428d801d07c2171442985cf164d0046001803100b2261479485011256053c008405981d2000c0418f29043a14fc34b860f1e8a053c00280590686026201cc063007102de0638ab1000214b201cc04b007102ce1ff8b22815700040744039801617b40558017029e00c401c40ab8062012c02e8003012f271c4b38f291655018e04b80e88073000c4e38f2d1429009601c803f019a00e401f8063010603a40128097851615a420c807781a6002a012c799004a15a414c8419004e007410e83ed00de3bdc3a1402589220092031c077019a018c0394077810616dc001802f052200645088853188a01dc2cb88fc80c700bc00c403f87761e8201cc3bb0f42018c01c80830e0613dc01f84c3012e2a54001808e812f012c016800a807f012c27b800b093a025c54a8a11014e122c01f8b26814f147c0f184f70f2e09c4796858d188a14fc199846502a2076c153806f0d2e1a841b685fd0c6e0f0408c80611e9e3da40d680cf01f2307447e409782e2002a047c1e3012e0cca01cc3bb010600e4053808f12d22cb452e8a9d02ae07ec0f1841101b6074450b8b331e66035a053c3bb010600e404780a709ee2a5452a81fb000613dc039821d0ad214fc779876b00de322a053c9611256029c188819d12c5029e248809992ca251c21b83ff048a3cea047c659029e023c4b48a5d153a078c06d802d1665023e0a78099011e24aa04cc099005a28c40f18003001614cc06c82450e8a0a3c29f4099829e023e7a286150d4200b400185430b8a007201cc3bb01062b0c063894314e628e40f1808f029e036c56080030072025e06c8244811f0eec05f8ac280c7020c1dd80631586023c51c81fb018e2ac400b814f041e18541ff86a101230914050408f818e0eec561856b056a0a1c00b852b02760b72031c0d1011e018c048802d0f3a1d0c3818017029e000c79682930ad606842a984571c363d1470a861304ae0c0c1b289f6812319640168b33029e29740fd89691e8a036c30681dd1e6238dc14e81bb1219018e3d0808f002e053c00184e31e5a018c15b825504ae00b47298e150626359431480de80c7024430a86a100c6087429f40919e8a3cb44ea408f8f32000c3818f290f41020e018871a80ff024438e4073963e0ffc571403d84ae00f2032c3dd011a047200fc491003d01160328004807b07c40f982b7011d00a62ee8b36804f009c01483a7075e00b417f4027804e15941e58029184e0b9a013c5eb008a009c01e800b0ad612cc056847700a71e941ff877a807b17ac0294029804e01cc29a8175006201cc041803d004e00a404b801900fe17ac4864097812e12e404c80a71d4d02662d582fd0052025c2ea88e6812f0e9c01385ab05fa00a429880d1012d01fe2cb802988ee00a41e5812e805301cc01383cb00fe00a4423801a805300f40398027121a0264014407f807a16ac17e8031004e0e9c03f85f901560ffc3898b3714322cd40fc848b1e963bca055cb0513f63d2c62240a78972009c14084af019215540d14097826600c410540739dce17ac02240278166029c01380ab012e14e41e583a702660c5405b8073017102de05b809781560b9c04b80ab004e029c29c83a702d604ca05cc477108d02de070817481670b9c055c4bf0b56009c1e58c0308aa0722013c0270b55011623b80a8804f0114102802707960bfc0558105096d02ae01384f0808b0f2c25f86b4804f0f2c23b80ab0b6e0f2c23b80ab03e20e6c0228205014e0e9c01382ff076601bc0f881ed04ae070416f814f0f021e0c3bd86550e31009e2e68209040a0e9c0ba802717a608fc11b8074804f0e9c12a82b709c205ac0138ec881572e3c0a140a78156029a057c02d01d9029e0ba8031014e12e41e580af0392032c0c3817b171e39a404140af83da029e1e586a4811f000c12882a90df101d600182510282399a039c2b704ae090a036c0c707be01ca00fc0310e450076074869301d21cc45b4801d07f61af41ee8774803b023c07487310006087429f86970cc61a545b480a700ea03bc34d81f70b6614fc34b86630d36007c176869500ea10dc338806d07ba26d456a87851e520072036c6630d36007c17684370ce201b435986c11076007660281fd06b20072053cb0b07ba215a047c0e90e62000c5b4808f16120f74429408f843a14fc34b860f002e02bc0a780b303d201bc10a89b507ba1aca03dc383019501ce6aa80c680e30a6420c406d8d3600c40ab86b280cf00c413740578a06028201bc49305ea00da028c10f1e39013e19080b8809b12346b140498a4a023a023c0c31e89011612c85bc807b15947cd40398a7e1a742c781c31bf5009e297856b0abe00e4091856b0c32137c2e68027016e130201cc0511e3500ae0a78004804f165c2e2841a802302f400240018b9a0004008842c8003000400881c4800300b420b83bb004e0efc000802b030e) (ReplayFast.packedGroup 6 0x1a5c3318209000634442278501123e10cc437853707fa1844000402f96d203a2012c3fb000100661fd8693000100260048011805a0062004c00901d2006c5b48010804725e41698920802303a4349800107f6004200ac94d1e5226ba008c0e908ee027400480e908ee14ec0078067010e12540058d230262021c00484950a76003c074847700ce004460982ed010e0c6c027401195b620fc04689fc8013003c00485d1001e00244f28031132e07e401d800b010e1a4c23b8b6900022a2c4128035011a00445528e75008500461cf851f091e00bc2cd400980120044349867c802319d4004c00f0a76002c24e80870076147c07580150022009414f804100da15040c1811d19d61a5c34a86a10046042c30e86170c6e325c76d82c100d2073c0a681a900be06742fa85f71e7a182c78a80510092028c0498009060a02d2024c06700f202f40d740418076009c7738079106a10a2012c011002a189402c868e8023003c00585ed0062005401d80251dce028c043803b01d6147c03685410d3a163c34a86170d4218dc0088b0d0e3a1e8c59b81f9092e368474c83c100920a941c2838d0bad009600a80250b7500462e68010804b147c0078015106a150400580870bda1a742c7802515da2cdc1c38df8804b1a8431b83ff1bd62bea00ac03b006211dc5b4801513721acc0328025130d005628f800f010e11dc01d800b0ad201c45b4807d0a821a5430b8693000207e400a87e512aa0e7c254802f053a010c4b84015810e11dc007803b00162da403e8cf30a3e150435086370d2e187434a8693000212ac00a8025149e02041cf802f14c90096007853b010e11dc01d800b16d2019c3498001051a0b8404e83fb15b22bec04684971a450056349819a802700ec335401187f200061dd801101561e6400087a10026123c28d80310a7e1a5c33183e51352004c00087a10a36123c29f86970cc60f940c68011017a3ca44a34013831a00443d080bd0062000400984950162258c79489c28027004c0c680110f4202f4055803100de270454a8a1112c22c9c01f86190d2e1a8414e82b90c1e187431b82c11b4e2952009c0110f4201bc02e40118f42004c06680150f4201bc008800b007e1a5c33180310002022c4e08b1d13510056008879d0f321e84009818d004e000414c806f0022002c01f86970cc61a54001843717f22c741768ad50a3a30146938a3e802700440128053002600544b287a100de002c01f86970cc6000c4b084370002329c4a340158f4201bc005803f0d4218dc34e858f000613dc54a8b291b42139c0478e71053a2c9c2618485163d004e0298025002201bc031800100261c0c0f18756802706343d0806f001600fc34b860f1e8a01cc34e858f000603ac277849b00260e1c1c680151256258c4af83750019005630785fd037e085400a804080e71e84037800b007e1a8431b818d1532259452c8da1051a082413e406381861e82029c0250f4201bc008800b007e1a8431b869d0b1e000c0188993011624740748da109ce37ec14e89c309861212012c0250062271a012c0110f4201bc005803f0d2e183c001818d041a025c01287ed008e296a012c7a10006083404b80c300de1e84008800b007e1a5c307818d1e8a296c146807a80231e84018802d00222cac0128097092a0002012c011031a0a6425c8ae9019602ca008c0750f4200c40378001004a264c029891d01d2078c10e801108c9014e018818d053212e4065807e804b06343d0805300ea01bc7948025126e0a6401bc4b9019603a2012c7a100a601d4794818d006e00940ad815500c601cc0008321031a1e8410e8b690ad211dc29f87e112a20f6c4a386970d3a1a543508507070e0bd433186490b1e3b5c31b8e7f08f6113419d82f11da2077c4b1850506ee02241e1852281033ccc0404063853212e40e4405380ea1e84016803100de063454a89c10002018c52a8053053212e406585d880a725840f180531422147c14f858c80a714cc0098053163d018e01889c100de2a5424e87a104e20a044b080a7142214cc029806280eb01d43d040378f4200dc03ac497000100de0a787a1005a01bc01b80250a022a52012c7a1005a06347968501142200fc01286970c6a183c7a2820f14aa07dc14680d312c209f46d04037829e01bc0188993005a27043d089a9000200dc17a81e30af2247428e8027136901ce724895e80df003c3d04063800200fc35086370d3a163c00182271d3237ec1e08da11b660db41c681db021a0ac43c98f6c80c3012c01d801b0cd50176113805c8077000c01d82270062006c38f405985020062029c00f0d26087429f856909ee1dac54a402f9dae185c0fc80e5011a08d423683c48033002c007c019019a03440bc801901a21734016800f00e9006602c801900a6165c0174059805e0adc12b816f01d100be2e68045005e0162015c03f0d2e183c0158f4480b3006404240578c1e3d1469c400d80ae00fc34b860f002e053c006821500de07a2006c03100ae3bbc37a843f00ae3b3c3918daf0a9a003429b803f00061dac12b871480af10fc72e403f8006150c2d1801d1e66168c08d80a0807b04341b6806105dd00e62f6801c804b3b5434c8057041d004e00183df1c4d0036001843f19f6364423c80251cce004c7358039067e003201cc43f08b239642a6835308a2)) (q (ReplayFast.packedGroup 5 0x252a00ec02b000e17b40068009004a001c799801500da00fc34e8649010e009c1d483af05da00745768b37166a0134586401d802a00fc35086370d3a163c0018029003a39c4347402588ee17ac01340078b9a00940558025017a00340048d95000d00960008015014a003400480cd07f6003c01f86970c1e00c43a987810dfe1c643558047004900ae0078032803b003c00a85d0801b003400b40078002003c005803f0d2e19c430e801500620fec2ec8a43129626b457c8f4103f638dc0d083eb053a129c2618006802f00542e680a4801b003c00b844105fa1714001800b001a007418f83451cd9009e00a85d8804b089c001803f0d3a1a842c786371bf63a641e08da103b600f2011c01508e5007e00a80848037015c1c44015802a17340124015801e007c24880230036001401f814f0d2e198c34d877f003e12440118005029e006c01f86970cc6113c21986510029008e00a8299004600dc0564023803e124401f86970cc6008c28b81f7040a009c0158117011500ae01f86970c1e3d32013c015053212e40658b8e8047008c00a8299003e124401887190a02053c3bf81c905660702011c03f0d2e198c00f84910d36053c06e8719003e124401f86970cc62fe417680230e7e00fc34b860f0a8d008e00a80770502005200fc01f00461e0200fc01f000600540138a49147a02f428e8005007217b40a78e51148d008e00a8447017a018200fc01f004600ac00d4023802a02f43c0401f802a008c018801e8047005401887230d2602f4035401f8e3a1c8c20080bd111d00560078031004600540748043003e000c01f8f290d3a1a84391858f0c6e37ec6d084c3053a001e2b48006803f00540748035008600bc056801f02ae13dc6898055041e18543508b6908ee00ec0408e9f1631008e02080e900621a4c04d401f8086007c07480350a7600c45b4869308ee00ec0338001013e008a020c015008600bc0ab84f7146a07ec7a281b70c2a2ab4350803f010202b200ac0e9006a14ec5b4869308ee000400a803b00ce027c020401581d21a4c0008477006200bc001803f0d2e1a541fd80151236253c0228945086e1474096401581d21a4c000803f07f61a5c001802f010200c4017891b008a0c4400a40438006010c01885cd00020fec0ae82d30dfd011649382d31305010e34b803f0bda02b2017c0e9006a0a3429d802f00621a4c23b8d2700020274033803b0006008c794804187f6248419689448047373c29f869707f6008c19689a6807700c434986b30b32025201ac447008900be0178005005e006c001814f006200fc34b8663006a3ca402d4035829e00c4017801b007e) (ReplayFast.packedGroup 2 0x3a41dd80190f06000400b804b00210006000800f002a000c004800b0882004a001c003000a1a4c000801e800b00fc34b860f000200c4002806b008e0082002c69300070004002814f007e1a5c018801a8003001c016800d001214cc003803f0006003c00a801d0d2615a400080710bda0fec0118a7f0ed6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25141 : (runProg 6 (evenMask 217) (s25141,get4 s25141 0) p25141).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z410 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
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
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z611 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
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
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1766 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1776 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1777 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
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
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4457 := (m.poolC true [31, 55] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [30, 34, 36] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [30, 36, 39] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [30, 36, 54] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h69 h84 h102 h106 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := posOk (f:=f) (i:=69) ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mpr h69)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u69 (R u65 Z20 65) 69)
  have u67 := (R u69 (R u65 Z24 65) 69)
  have u73 := (R u69 (R u65 Z28 65) 69)
  have u81 := (R u69 (R u65 Z29 65) 69)
  have u97 := (R u69 (R u65 Z30 65) 69)
  have u5 := (R u69 Z194 69)
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u71 (R u69 Z318 69) 71)
  have u79 := (R u71 (R u69 Z324 69) 71)
  have u87 := (R u71 (R u69 Z325 69) 71)
  have u103 := (R u71 (R u69 Z326 69) 71)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u70 := (R u71 (R u69 (R u65 Z221 65) 69) 71)
  have u77 := (R u71 (R u69 (R u65 Z231 65) 69) 71)
  have u85 := (R u71 (R u69 (R u65 Z232 65) 69) 71)
  have u101 := (R u71 (R u69 (R u65 Z233 65) 69) 71)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s25141 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4799,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u57 Z1250 57),(R Z5461 u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z6879 u108 108) u116 116),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3531,(R Z7634 u85 85),Z3531,Z3531⟩⟩,⟨⟨(R u106 Z485 106),Z4932,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R (R (R Z1497 u77 77) u85 85) u125 125),(R Z5603 u102 102),(R (R (R Z1497 u77 77) u85 85) u125 125),(R (R (R Z1497 u77 77) u85 85) u125 125)⟩,⟨(R Z2663 u116 116),(R Z7004 u70 70),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3827,(R Z7801 u116 116),Z3827,Z3827⟩⟩,⟨⟨(R (R (R Z700 u70 70) u77 77) u110 110),Z5032,(R (R (R Z700 u70 70) u77 77) u110 110),(R (R (R Z700 u70 70) u77 77) u110 110)⟩,⟨Z1766,(R Z5744 u102 102),Z1766,Z1766⟩,⟨(R u57 Z2939 57),(R Z7200 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R u69 Z4220 69)⟩,⟨⟨(R u84 Z1001 84),Z5324,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z2032,(R Z6768 u77 77),Z2032,Z2032⟩,⟨Z3321,(R Z7444 u28 28),Z3321,Z3321⟩,(R (R u69 Z4544 69) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4830,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1338 u122 122),Z5494,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨(R u46 Z2467 46),(R Z6912 u70 70),(R u46 Z2467 46),(R u46 Z2467 46)⟩,⟨Z3594,(R (R Z7671 u85 85) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R (R (R Z545 u67 67) u73 73) u79 79),Z4954,(R (R (R Z545 u67 67) u73 73) u79 79),(R (R (R Z545 u67 67) u73 73) u79 79)⟩,⟨Z1555,Z5634,Z1555,Z1555⟩,⟨Z2738,(R Z7047 u101 101),Z2738,Z2738⟩,Z3864⟩,⟨⟨Z765,(R Z5211 u102 102),Z765,Z765⟩,⟨Z1818,Z5819,Z1818,Z1818⟩,⟨(R u57 Z3032 57),(R (R Z7253 u28 28) u108 108),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R u69 Z4300 69)⟩,⟨⟨Z1032,Z5355,Z1032,Z1032⟩,⟨(R u57 Z2097 57),Z6799,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3359,(R Z7495 u101 101),Z3359,Z3359⟩,(R u69 Z4644 69)⟩⟩,⟨⟨⟨(R Z269 u5 5),(R Z4855 u102 102),(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1384,(R Z5535 u102 102),Z1384,Z1384⟩,⟨(R u121 Z2538 121),(R (R Z6942 u70 70) u108 108),(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3644,(R Z7716 u116 116),Z3644,Z3644⟩⟩,⟨⟨Z573,Z4976,Z573,Z573⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5683,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2821 u102 102),Z7073,(R Z2821 u102 102),(R Z2821 u102 102)⟩,Z4017⟩,⟨⟨(R (R Z806 u72 72) u79 79),Z5249,(R (R Z806 u72 72) u79 79),(R (R Z806 u72 72) u79 79)⟩,⟨Z1851,Z5855,Z1851,Z1851⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7301 u77 77) u101 101),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,(R u69 Z4388 69)⟩,⟨⟨(R (R Z1123 u70 70) u85 85),Z5391,(R (R Z1123 u70 70) u85 85),(R (R Z1123 u70 70) u85 85)⟩,⟨Z2210,(R Z6820 u85 85),Z2210,Z2210⟩,⟨Z3422,(R Z7524 u28 28),Z3422,Z3422⟩,Z4735⟩⟩,⟨⟨⟨(R u7 Z343 7),Z4889,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1432,Z5568,Z1432,Z1432⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R (R Z6980 u70 70) u85 85) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,⟨Z3757,(R (R Z7754 u28 28) u101 101),Z3757,Z3757⟩⟩,⟨⟨Z609,(R Z5003 u102 102),Z609,Z609⟩,⟨Z1657,(R Z5725 u102 102),Z1657,Z1657⟩,⟨(R (R Z2874 u87 87) u103 103),(R Z7128 u28 28),(R (R Z2874 u87 87) u103 103),(R (R Z2874 u87 87) u103 103)⟩,(R (R u69 Z4080 69) u102 102)⟩,⟨⟨(R u84 Z901 84),Z5286,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1937,(R Z6730 u70 70),Z1937,Z1937⟩,⟨(R u127 (R Z3260 u125 125) 127),(R (R (R Z7356 u28 28) u77 77) u101 101),(R u127 (R Z3260 u125 125) 127),(R u127 (R Z3260 u125 125) 127)⟩,Z4457⟩,⟨⟨Z1196,(R Z5432 u102 102),Z1196,Z1196⟩,⟨Z2261,(R (R Z6846 u28 28) u116 116),Z2261,Z2261⟩,⟨Z3491,(R (R Z7572 u85 85) u101 101),Z3491,Z3491⟩,Z4776⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4805,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u121 Z1274 121),Z5476,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2402,(R Z6888 u70 70),Z2402,Z2402⟩,⟨Z3547,(R (R Z7641 u85 85) u116 116),Z3547,Z3547⟩⟩,⟨⟨Z497,Z4938,Z497,Z497⟩,⟨(R u126 Z1533 126),Z5618,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2669,(R (R Z7020 u70 70) u116 116),Z2669,Z2669⟩,⟨Z3832,(R (R Z7828 u108 108) u116 116),Z3832,Z3832⟩⟩,⟨⟨(R u7 Z707 7),Z5038,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1773,Z5790,Z1773,Z1773⟩,⟨(R u57 Z2947 57),(R Z7211 u108 108),(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R u69 Z4236 69)⟩,⟨⟨(R u84 Z1008 84),Z5335,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z2044,(R (R Z6773 u77 77) u101 101),Z2044,Z2044⟩,⟨Z3326,Z7454,Z3326,Z3326⟩,(R u69 Z4600 69)⟩⟩,⟨⟨⟨Z141,Z4834,Z141,Z141⟩,⟨Z1352,Z5504,Z1352,Z1352⟩,⟨Z2500,(R (R Z6919 u70 70) u77 77),Z2500,Z2500⟩,⟨Z3609,(R (R Z7675 u85 85) u101 101),Z3609,Z3609⟩⟩,⟨⟨Z550,Z4959,Z550,Z550⟩,⟨Z1564,Z5640,Z1564,Z1564⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z7056 u77 77) u85 85),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z3881⟩,⟨⟨Z774,Z5226,Z774,Z774⟩,⟨Z1826,Z5824,Z1826,Z1826⟩,⟨(R u121 Z3046 121),(R Z7263 u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R u69 Z4320 69)⟩,⟨⟨(R Z1046 u5 5),(R Z5365 u102 102),(R Z1046 u5 5),(R Z1046 u5 5)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6806 u85 85),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3376,(R Z7504 u85 85),Z3376,Z3376⟩,(R u69 Z4664 69)⟩⟩,⟨⟨⟨(R u7 Z305 7),Z4870,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1390,(R Z5539 u102 102),Z1390,Z1390⟩,⟨Z2570,(R (R Z6955 u70 70) u108 108),Z2570,Z2570⟩,⟨Z3656,(R (R Z7721 u101 101) u116 116),Z3656,Z3656⟩⟩,⟨⟨Z578,Z4983,Z578,Z578⟩,⟨Z1637,Z5693,Z1637,Z1637⟩,⟨Z2829,(R Z7083 u85 85),Z2829,Z2829⟩,(R u69 Z4032 69)⟩,⟨⟨(R u1 Z814 1),(R Z5261 u102 102),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R (R Z1870 u108 108) u116 116),Z5866,(R (R Z1870 u108 108) u116 116),(R (R Z1870 u108 108) u116 116)⟩,⟨(R (R Z3120 u108 108) u122 122),(R (R Z7314 u77 77) u101 101),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩,(R u69 Z4404 69)⟩,⟨⟨(R (R Z1127 u70 70) u85 85),Z5397,(R (R Z1127 u70 70) u85 85),(R (R Z1127 u70 70) u85 85)⟩,⟨Z2233,(R Z6826 u85 85),Z2233,Z2233⟩,⟨Z3437,Z7532,Z3437,Z3437⟩,Z4739⟩⟩,⟨⟨⟨(R u1 Z398 1),Z4895,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1438 84),Z5574,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2620,(R (R Z6986 u70 70) u101 101),Z2620,Z2620⟩,⟨Z3783,(R (R Z7759 u28 28) u108 108),Z3783,Z3783⟩⟩,⟨⟨(R Z625 u5 5),(R Z5007 u102 102),(R Z625 u5 5),(R Z625 u5 5)⟩,⟨(R u1 Z1668 1),(R Z5729 u102 102),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7146 u101 101),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R u69 Z4100 69)⟩,⟨⟨(R (R Z915 u66 66) u81 81),Z5290,(R (R Z915 u66 66) u81 81),(R (R Z915 u66 66) u81 81)⟩,⟨(R u7 Z1984 7),(R Z6738 u28 28),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u127 (R u126 Z3293 126) 127),(R (R Z7364 u77 77) u101 101),(R u127 (R u126 Z3293 126) 127),(R u127 (R u126 Z3293 126) 127)⟩,(R u69 Z4480 69)⟩,⟨⟨(R Z1205 u20 20),Z5440,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2302 46),Z6856,(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3501,(R Z7588 u28 28),Z3501,Z3501⟩,Z4780⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4809,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5482,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R Z2427 u63 63),(R Z6894 u70 70),(R Z2427 u63 63),(R Z2427 u63 63)⟩,⟨Z3566,(R (R (R Z7646 u28 28) u85 85) u101 101),Z3566,Z3566⟩⟩,⟨⟨Z514,Z4943,Z514,Z514⟩,⟨(R u126 Z1541 126),Z5622,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2677,(R (R (R Z7025 u70 70) u101 101) u116 116),Z2677,Z2677⟩,⟨Z3841,(R (R (R Z7838 u101 101) u108 108) u116 116),Z3841,Z3841⟩⟩,⟨⟨(R u7 Z719 7),Z5043,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1787,Z5799,Z1787,Z1787⟩,⟨(R u121 Z2957 121),(R (R Z7232 u85 85) u101 101),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R u69 Z4256 69)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),Z5343,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z2055,Z6784,Z2055,Z2055⟩,⟨Z3337,(R (R Z7475 u101 101) u108 108),Z3337,Z3337⟩,(R u69 Z4616 69)⟩⟩,⟨⟨⟨(R Z165 u20 20),Z4841,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z1363 u28 28),Z5513,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2506 u108 108) u110 110),(R (R Z6923 u70 70) u77 77),(R (R Z2506 u108 108) u110 110),(R (R Z2506 u108 108) u110 110)⟩,⟨Z3614,(R Z7688 u28 28),Z3614,Z3614⟩⟩,⟨⟨Z557,Z4963,Z557,Z557⟩,⟨(R Z1579 u63 63),(R Z5655 u102 102),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R (R (R Z2770 u85 85) u101 101) u125 125),(R Z7061 u77 77),(R (R (R Z2770 u85 85) u101 101) u125 125),(R (R (R Z2770 u85 85) u101 101) u125 125)⟩,(R u69 Z3984 69)⟩,⟨⟨Z778,Z5235,Z778,Z778⟩,⟨Z1833,Z5832,Z1833,Z1833⟩,⟨(R u127 (R u121 Z3056 121) 127),(R (R Z7279 u101 101) u108 108),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩,(R u69 Z4344 69)⟩,⟨⟨Z1077,(R Z5369 u102 102),Z1077,Z1077⟩,⟨(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),Z6810,(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2185 106) u108 108) u110 110) u122 122)⟩,⟨Z3384,(R (R Z7510 u85 85) u116 116),Z3384,Z3384⟩,(R u69 Z4688 69)⟩⟩,⟨⟨⟨(R u7 (R Z317 u5 5) 7),Z4876,(R u7 (R Z317 u5 5) 7),(R u7 (R Z317 u5 5) 7)⟩,⟨Z1421,Z5555,Z1421,Z1421⟩,⟨(R (R Z2585 u54 54) u58 58),(R (R Z6965 u70 70) u101 101),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3696,(R (R Z7735 u28 28) u101 101),Z3696,Z3696⟩⟩,⟨⟨Z586,Z4987,Z586,Z586⟩,⟨Z1644,Z5700,Z1644,Z1644⟩,⟨Z2838,(R Z7107 u85 85),Z2838,Z2838⟩,(R u69 Z4044 69)⟩,⟨⟨Z869,Z5277,Z869,Z869⟩,⟨(R Z1893 u5 5),(R Z6718 u70 70),(R Z1893 u5 5),(R Z1893 u5 5)⟩,⟨(R u126 Z3208 126),(R (R Z7332 u77 77) u85 85),(R u126 Z3208 126),(R u126 Z3208 126)⟩,(R u69 Z4424 69)⟩,⟨⟨(R u7 Z1137 7),Z5403,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2239 u108 108),Z6832,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3446,(R (R Z7553 u101 101) u108 108),Z3446,Z3446⟩,Z4744⟩⟩,⟨⟨⟨Z441,Z4922,Z441,Z441⟩,⟨Z1447,Z5589,Z1447,Z1447⟩,⟨Z2634,(R (R Z6992 u28 28) u70 70),Z2634,Z2634⟩,⟨Z3803,(R (R Z7768 u28 28) u116 116),Z3803,Z3803⟩⟩,⟨⟨(R u46 Z656 46),Z5022,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨Z1715,(R Z5734 u102 102),Z1715,Z1715⟩,⟨Z2907,(R Z7173 u77 77),Z2907,Z2907⟩,(R u69 Z4112 69)⟩,⟨⟨(R Z940 u20 20),Z5298,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u7 Z1992 7),(R Z6754 u28 28),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z3303 126),(R (R (R Z7384 u77 77) u101 101) u108 108),(R u126 Z3303 126),(R u126 Z3303 126)⟩,(R u69 Z4500 69)⟩,⟨⟨Z1223,Z5450,Z1223,Z1223⟩,⟨(R (R (R Z2344 u77 77) u110 110) u125 125),(R Z6863 u101 101),(R (R (R Z2344 u77 77) u110 110) u125 125),(R (R (R Z2344 u77 77) u110 110) u125 125)⟩,⟨Z3517,(R Z7599 u101 101),Z3517,Z3517⟩,Z4787⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4821,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1326,Z5488,Z1326,Z1326⟩,⟨(R u127 Z2439 127),(R (R Z6905 u70 70) u85 85),(R u127 Z2439 127),(R u127 Z2439 127)⟩,⟨Z3579,(R (R Z7654 u85 85) u101 101),Z3579,Z3579⟩⟩,⟨⟨(R (R (R Z540 u67 67) u73 73) u79 79),Z4947,(R (R (R Z540 u67 67) u73 73) u79 79),(R (R (R Z540 u67 67) u73 73) u79 79)⟩,⟨(R u126 Z1546 126),Z5628,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2691 u20 20),Z7038,(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z3860⟩,⟨⟨Z758,Z5051,Z758,Z758⟩,⟨(R (R (R Z1814 u67 67) u97 97) u103 103),Z5808,(R (R (R Z1814 u67 67) u97 97) u103 103),(R (R (R Z1814 u67 67) u97 97) u103 103)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7246 u116 116),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩,(R (R u69 Z4272 69) u102 102)⟩,⟨⟨Z1025,Z5347,Z1025,Z1025⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),(R Z6794 u85 85),(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨Z3352,(R (R Z7484 u108 108) u116 116),Z3352,Z3352⟩,(R u69 Z4628 69)⟩⟩,⟨⟨⟨Z262,(R Z4850 u102 102),Z262,Z262⟩,⟨Z1373,Z5524,Z1373,Z1373⟩,⟨(R u57 Z2515 57),(R (R Z6934 u70 70) u85 85),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3620,(R (R Z7695 u28 28) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R Z569 u28 28),Z4971,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨(R u127 Z1592 127),Z5673,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2807 126),Z7069,(R u126 Z2807 126),(R u126 Z2807 126)⟩,(R u69 Z4000 69)⟩,⟨⟨Z797,Z5241,Z797,Z797⟩,⟨Z1838,Z5841,Z1838,Z1838⟩,⟨(R u121 Z3060 121),(R (R Z7295 u77 77) u85 85),(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R u69 Z4360 69)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z5384,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2193,Z6815,Z2193,Z2193⟩,⟨Z3390,(R Z7516 u101 101),Z3390,Z3390⟩,(R u69 Z4712 69)⟩⟩,⟨⟨⟨(R u7 Z338 7),Z4883,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1427,Z5562,Z1427,Z1427⟩,⟨(R (R Z2607 u116 116) u122 122),(R (R Z6974 u70 70) u85 85),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,⟨Z3749,(R (R Z7746 u28 28) u116 116),Z3749,Z3749⟩⟩,⟨⟨(R Z597 u108 108),Z4994,(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1653,(R Z5719 u102 102),Z1653,Z1653⟩,⟨Z2852,(R (R Z7114 u85 85) u108 108),Z2852,Z2852⟩,(R u69 Z4064 69)⟩,⟨⟨Z883,Z5281,Z883,Z883⟩,⟨(R u46 Z1929 46),(R Z6722 u70 70),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u127 Z3254 127),(R (R Z7347 u77 77) u101 101),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R u69 Z4448 69)⟩,⟨⟨(R u7 Z1146 7),Z5425,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2250,(R Z6841 u28 28),Z2250,Z2250⟩,⟨Z3470,(R Z7567 u85 85),Z3470,Z3470⟩,Z4748⟩⟩,⟨⟨⟨(R Z462 u42 42),Z4928,(R Z462 u42 42),(R Z462 u42 42)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5599 u102 102),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2658,(R (R Z6996 u28 28) u70 70),Z2658,Z2658⟩,⟨Z3821,(R (R Z7783 u101 101) u108 108),Z3821,Z3821⟩⟩,⟨⟨Z663,Z5026,Z663,Z663⟩,⟨(R Z1734 u42 42),(R Z5739 u102 102),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R Z2926 u116 116),(R (R Z7182 u77 77) u101 101),(R Z2926 u116 116),(R Z2926 u116 116)⟩,(R u69 Z4200 69)⟩,⟨⟨(R (R (R Z969 u67 67) u81 81) u87 87),(R Z5316 u102 102),(R (R (R Z969 u67 67) u81 81) u87 87),(R (R (R Z969 u67 67) u81 81) u87 87)⟩,⟨(R u7 Z1997 7),(R Z6764 u77 77),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3317,(R Z7417 u101 101),Z3317,Z3317⟩,(R (R u69 Z4528 69) u102 102)⟩,⟨⟨(R u57 Z1239 57),(R Z5457 u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z6869 u101 101),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3524,(R (R Z7621 u101 101) u116 116),Z3524,Z3524⟩,Z4792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4801,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u57 Z1251 57),Z5473,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z6884 u70 70),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3534,(R Z7636 u85 85),Z3534,Z3534⟩⟩,⟨⟨(R (R Z487 u66 66) u73 73),Z4933,(R (R Z487 u66 66) u73 73),(R (R Z487 u66 66) u73 73)⟩,⟨(R (R (R Z1498 u77 77) u85 85) u125 125),(R Z5604 u102 102),(R (R (R Z1498 u77 77) u85 85) u125 125),(R (R (R Z1498 u77 77) u85 85) u125 125)⟩,⟨(R Z2664 u116 116),(R (R Z7010 u70 70) u101 101),(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3828,(R (R Z7813 u108 108) u116 116),Z3828,Z3828⟩⟩,⟨⟨(R (R Z701 u77 77) u110 110),Z5034,(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨Z1768,(R Z5745 u102 102),Z1768,Z1768⟩,⟨(R u57 Z2941 57),(R Z7203 u85 85),(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R u69 Z4224 69)⟩,⟨⟨(R u84 Z1002 84),(R Z5329 u102 102),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z2033,(R (R Z6769 u28 28) u77 77),Z2033,Z2033⟩,⟨Z3322,(R (R Z7447 u28 28) u101 101),Z3322,Z3322⟩,(R (R u69 Z4548 69) u102 102)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4831,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z1339 u122 122),Z5495,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R u46 Z2469 46),(R (R Z6915 u70 70) u116 116),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3596,(R Z7672 u85 85),Z3596,Z3596⟩⟩,⟨⟨Z546,(R Z4955 u102 102),Z546,Z546⟩,⟨Z1556,Z5635,Z1556,Z1556⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7053 u77 77),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z3866⟩,⟨⟨Z769,Z5214,Z769,Z769⟩,⟨Z1819,Z5820,Z1819,Z1819⟩,⟨(R u57 Z3033 57),(R (R Z7255 u28 28) u116 116),(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R u69 Z4304 69)⟩,⟨⟨Z1038,Z5356,Z1038,Z1038⟩,⟨(R u57 Z2099 57),(R Z6800 u101 101),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3372,(R Z7501 u85 85),Z3372,Z3372⟩,Z4649⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z4856 u102 102),(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1386,(R Z5536 u102 102),Z1386,Z1386⟩,⟨(R u121 Z2544 121),(R (R Z6947 u70 70) u85 85),(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3645,Z7717,Z3645,Z3645⟩⟩,⟨⟨Z574,Z4979,Z574,Z574⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5685,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2825,Z7075,Z2825,Z2825⟩,(R u69 Z4020 69)⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z5250,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1857,Z5857,Z1857,Z1857⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R Z7303 u77 77) u108 108),(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩,(R u69 Z4392 69)⟩,⟨⟨(R Z1124 u85 85),Z5392,(R Z1124 u85 85),(R Z1124 u85 85)⟩,⟨Z2212,(R Z6821 u85 85),Z2212,Z2212⟩,⟨Z3425,(R (R Z7525 u28 28) u101 101),Z3425,Z3425⟩,Z4736⟩⟩,⟨⟨⟨(R u7 Z344 7),Z4890,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1434 84),Z5569,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2613,(R (R Z6981 u70 70) u85 85),Z2613,Z2613⟩,⟨Z3776,(R (R (R Z7755 u28 28) u101 101) u108 108),Z3776,Z3776⟩⟩,⟨⟨Z611,(R Z5004 u102 102),Z611,Z611⟩,⟨Z1658,(R Z5726 u102 102),Z1658,Z1658⟩,⟨Z2878,(R Z7130 u28 28),Z2878,Z2878⟩,(R u69 Z4088 69)⟩,⟨⟨(R u84 Z903 84),Z5287,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u46 Z1939 46),(R Z6732 u77 77),(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u127 (R Z3261 u125 125) 127),(R (R (R Z7358 u28 28) u77 77) u108 108),(R u127 (R Z3261 u125 125) 127),(R u127 (R Z3261 u125 125) 127)⟩,(R u69 Z4460 69)⟩,⟨⟨Z1197,Z5435,Z1197,Z1197⟩,⟨Z2262,(R Z6847 u28 28),Z2262,Z2262⟩,⟨Z3493,(R Z7577 u85 85),Z3493,Z3493⟩,Z4777⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R (R Z1282 u73 73) u81 81),Z5477,(R (R Z1282 u73 73) u81 81),(R (R Z1282 u73 73) u81 81)⟩,⟨Z2403,(R (R Z6889 u70 70) u85 85),Z2403,Z2403⟩,⟨Z3550,(R Z7642 u85 85),Z3550,Z3550⟩⟩,⟨⟨Z500,Z4939,Z500,Z500⟩,⟨(R u126 Z1535 126),Z5619,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2671,(R (R Z7022 u70 70) u101 101),Z2671,Z2671⟩,⟨Z3833,(R Z7832 u116 116),Z3833,Z3833⟩⟩,⟨⟨(R u7 Z710 7),Z5039,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1776,Z5792,Z1776,Z1776⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7218,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,(R u69 Z4240 69)⟩,⟨⟨(R u84 Z1010 84),Z5337,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z2047,Z6780,Z2047,Z2047⟩,⟨Z3327,(R Z7455 u101 101),Z3327,Z3327⟩,(R u69 Z4604 69)⟩⟩,⟨⟨⟨(R Z162 u20 20),Z4835,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1355,Z5509,Z1355,Z1355⟩,⟨(R (R Z2501 u108 108) u110 110),(R (R (R Z6920 u70 70) u77 77) u85 85),(R (R Z2501 u108 108) u110 110),(R (R Z2501 u108 108) u110 110)⟩,⟨Z3610,(R (R (R Z7676 u85 85) u101 101) u116 116),Z3610,Z3610⟩⟩,⟨⟨Z551,Z4960,Z551,Z551⟩,⟨Z1565,Z5643,Z1565,Z1565⟩,⟨(R (R Z2766 u101 101) u125 125),(R Z7057 u77 77),(R (R Z2766 u101 101) u125 125),(R (R Z2766 u101 101) u125 125)⟩,(R (R u69 Z3930 69) u102 102)⟩,⟨⟨Z775,Z5227,Z775,Z775⟩,⟨Z1827,Z5825,Z1827,Z1827⟩,⟨(R u121 Z3047 121),(R Z7266 u101 101),(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R u69 Z4328 69) u102 102)⟩,⟨⟨(R Z1047 u5 5),(R Z5366 u102 102),(R Z1047 u5 5),(R Z1047 u5 5)⟩,⟨(R u121 Z2121 121),Z6807,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3378,(R Z7505 u85 85),Z3378,Z3378⟩,(R u69 Z4668 69)⟩⟩,⟨⟨⟨(R u7 Z306 7),Z4871,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1391,Z5551,Z1391,Z1391⟩,⟨Z2576,(R (R Z6957 u70 70) u116 116),Z2576,Z2576⟩,⟨Z3663,(R Z7722 u101 101),Z3663,Z3663⟩⟩,⟨⟨Z580,Z4984,Z580,Z580⟩,⟨Z1638,Z5695,Z1638,Z1638⟩,⟨Z2831,(R Z7089 u101 101),Z2831,Z2831⟩,Z4033⟩,⟨⟨(R u1 Z817 1),(R Z5262 u102 102),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1874,(R (R Z6715 u70 70) u77 77),Z1874,Z1874⟩,⟨(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R Z7320 u77 77) u85 85),(R (R (R Z3123 u108 108) u116 116) u122 122),(R (R (R Z3123 u108 108) u116 116) u122 122)⟩,(R u69 Z4408 69)⟩,⟨⟨(R Z1128 u70 70),Z5398,(R Z1128 u70 70),(R Z1128 u70 70)⟩,⟨(R Z2236 u108 108),(R Z6828 u85 85),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3441,(R Z7533 u101 101),Z3441,Z3441⟩,(R Z4740 u102 102)⟩⟩,⟨⟨⟨(R u1 Z405 1),Z4898,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1439,Z5577,Z1439,Z1439⟩,⟨Z2623,(R (R Z6988 u70 70) u108 108),Z2623,Z2623⟩,⟨Z3789,(R (R Z7761 u28 28) u116 116),Z3789,Z3789⟩⟩,⟨⟨Z652,(R Z5008 u102 102),Z652,Z652⟩,⟨(R u1 Z1672 1),(R Z5730 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7152 u101 101),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R u69 Z4104 69)⟩,⟨⟨Z917,Z5292,Z917,Z917⟩,⟨(R u7 Z1986 7),Z6741,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u127 (R u126 Z3294 126) 127),(R (R Z7371 u77 77) u101 101),(R u127 (R u126 Z3294 126) 127),(R u127 (R u126 Z3294 126) 127)⟩,(R u69 Z4484 69)⟩,⟨⟨(R Z1207 u20 20),(R Z5443 u102 102),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u46 Z2304 46),(R Z6857 u101 101),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3503,(R (R Z7591 u28 28) u101 101),Z3503,Z3503⟩,Z4781⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4810,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5484,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2428,(R (R Z6895 u70 70) u101 101),Z2428,Z2428⟩,⟨Z3568,(R (R (R Z7648 u28 28) u85 85) u108 108),Z3568,Z3568⟩⟩,⟨⟨Z515,Z4944,Z515,Z515⟩,⟨(R u126 Z1542 126),Z5625,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2678,(R (R Z7026 u70 70) u101 101),Z2678,Z2678⟩,⟨Z3854,(R (R Z7839 u101 101) u108 108),Z3854,Z3854⟩⟩,⟨⟨(R u7 Z720 7),Z5044,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1788,Z5802,Z1788,Z1788⟩,⟨(R u121 Z2961 121),(R (R Z7234 u85 85) u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩,(R u69 Z4260 69)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),Z5344,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z2056,Z6786,Z2056,Z2056⟩,⟨Z3339,(R Z7476 u101 101),Z3339,Z3339⟩,Z4621⟩⟩,⟨⟨⟨(R Z166 u20 20),Z4842,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨(R Z1364 u28 28),Z5516,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2507,(R (R Z6925 u70 70) u77 77),Z2507,Z2507⟩,⟨Z3615,(R Z7690 u28 28),Z3615,Z3615⟩⟩,⟨⟨Z559,Z4966,Z559,Z559⟩,⟨Z1580,(R Z5656 u102 102),Z1580,Z1580⟩,⟨(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R Z7062 u77 77) u101 101),(R (R (R Z2771 u85 85) u101 101) u125 125),(R (R (R Z2771 u85 85) u101 101) u125 125)⟩,(R u69 Z3988 69)⟩,⟨⟨Z779,(R Z5236 u102 102),Z779,Z779⟩,⟨Z1834,Z5833,Z1834,Z1834⟩,⟨(R u127 (R u121 Z3057 121) 127),(R (R Z7281 u101 101) u116 116),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩,(R u69 Z4348 69)⟩,⟨⟨Z1079,(R Z5370 u102 102),Z1079,Z1079⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6811,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3385,(R Z7511 u85 85),Z3385,Z3385⟩,(R u69 Z4696 69)⟩⟩,⟨⟨⟨(R u7 Z335 7),Z4877,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1422 84),Z5559,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R (R Z2586 u54 54) u58 58),(R (R Z6971 u70 70) u85 85),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩,⟨Z3703,(R (R Z7739 u28 28) u116 116),Z3703,Z3703⟩⟩,⟨⟨Z589,Z4988,Z589,Z589⟩,⟨Z1646,Z5705,Z1646,Z1646⟩,⟨(R Z2849 u63 63),(R (R Z7108 u28 28) u85 85),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R u69 Z4056 69)⟩,⟨⟨Z871,Z5278,Z871,Z871⟩,⟨Z1925,(R (R Z6719 u70 70) u85 85),Z1925,Z1925⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R (R Z7334 u77 77) u85 85),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩,(R (R u69 Z4428 69) u102 102)⟩,⟨⟨(R u7 Z1141 7),(R Z5420 u102 102),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,(R Z6833 u101 101),Z2241,Z2241⟩,⟨Z3447,(R (R Z7555 u101 101) u116 116),Z3447,Z3447⟩,Z4745⟩⟩,⟨⟨⟨Z443,Z4923,Z443,Z443⟩,⟨Z1461,Z5590,Z1461,Z1461⟩,⟨Z2635,(R (R Z6993 u28 28) u70 70),Z2635,Z2635⟩,⟨Z3805,(R Z7770 u101 101),Z3805,Z3805⟩⟩,⟨⟨Z657,Z5023,Z657,Z657⟩,⟨Z1718,(R Z5735 u102 102),Z1718,Z1718⟩,⟨Z2914,(R Z7174 u77 77),Z2914,Z2914⟩,(R u69 Z4116 69)⟩,⟨⟨(R Z942 u20 20),Z5299,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u7 Z1993 7),Z6755,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 Z3304 126),(R (R (R Z7386 u77 77) u101 101) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩,(R u69 Z4508 69)⟩,⟨⟨(R u84 Z1226 84),Z5451,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R Z6865 u108 108),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2345 u77 77) u101 101) u110 110) u125 125)⟩,⟨Z3519,(R Z7618 u101 101),Z3519,Z3519⟩,(R Z4788 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4822,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1328,Z5489,Z1328,Z1328⟩,⟨(R (R Z2449 u79 79) u103 103),(R (R Z6907 u28 28) u70 70),(R (R Z2449 u79 79) u103 103),(R (R Z2449 u79 79) u103 103)⟩,⟨Z3589,(R (R Z7665 u85 85) u116 116),Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z541 u67 67) u73 73) u79 79),Z4949,(R (R (R Z541 u67 67) u73 73) u79 79),(R (R (R Z541 u67 67) u73 73) u79 79)⟩,⟨Z1547,Z5629,Z1547,Z1547⟩,⟨(R Z2692 u20 20),(R Z7041 u85 85),(R Z2692 u20 20),(R Z2692 u20 20)⟩,Z3861⟩,⟨⟨Z759,(R Z5197 u102 102),Z759,Z759⟩,⟨(R (R Z1815 u67 67) u97 97),Z5811,(R (R Z1815 u67 67) u97 97),(R (R Z1815 u67 67) u97 97)⟩,⟨(R u57 Z3020 57),Z7247,(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R u69 Z4284 69)⟩,⟨⟨Z1027,Z5349,Z1027,Z1027⟩,⟨(R (R (R Z2080 u72 72) u102 102) u103 103),Z6795,(R (R (R Z2080 u72 72) u102 102) u103 103),(R (R (R Z2080 u72 72) u102 102) u103 103)⟩,⟨Z3353,(R Z7489 u85 85),Z3353,Z3353⟩,(R u69 Z4632 69)⟩⟩,⟨⟨⟨Z265,(R Z4851 u102 102),Z265,Z265⟩,⟨Z1374,Z5525,Z1374,Z1374⟩,⟨(R u57 Z2518 57),(R Z6937 u70 70),(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3633,Z7698,Z3633,Z3633⟩⟩,⟨⟨(R Z570 u28 28),Z4972,(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R (R Z1600 u79 79) u87 87),Z5676,(R (R Z1600 u79 79) u87 87),(R (R Z1600 u79 79) u87 87)⟩,⟨(R u126 Z2809 126),(R Z7070 u85 85),(R u126 Z2809 126),(R u126 Z2809 126)⟩,(R u69 Z4004 69)⟩,⟨⟨Z800,Z5242,Z800,Z800⟩,⟨Z1839,Z5843,Z1839,Z1839⟩,⟨Z3071,(R Z7296 u77 77),Z3071,Z3071⟩,(R u69 Z4364 69)⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z5385,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2196,Z6817,Z2196,Z2196⟩,⟨Z3401,(R Z7518 u108 108),Z3401,Z3401⟩,(R u69 Z4716 69)⟩⟩,⟨⟨⟨(R u7 Z339 7),Z4884,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1428 84),Z5563,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z6975 u70 70) u85 85),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,⟨Z3750,(R (R Z7748 u28 28) u101 101),Z3750,Z3750⟩⟩,⟨⟨(R Z598 u108 108),Z4995,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1654,(R Z5720 u102 102),Z1654,Z1654⟩,⟨(R u127 Z2853 127),(R Z7118 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩,(R u69 Z4068 69)⟩,⟨⟨Z884,Z5282,Z884,Z884⟩,⟨Z1931,(R Z6724 u70 70),Z1931,Z1931⟩,⟨(R u127 Z3257 127),(R Z7352 u77 77),(R u127 Z3257 127),(R u127 Z3257 127)⟩,Z4449⟩,⟨⟨(R u7 Z1149 7),Z5427,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2251,(R (R Z6842 u28 28) u101 101),Z2251,Z2251⟩,⟨Z3471,(R (R Z7568 u28 28) u85 85),Z3471,Z3471⟩,Z4771⟩⟩,⟨⟨⟨Z478,Z4929,Z478,Z478⟩,⟨Z1474,(R Z5600 u102 102),Z1474,Z1474⟩,⟨(R Z2660 u116 116),(R (R (R Z6997 u28 28) u70 70) u108 108),(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3823,(R (R Z7785 u101 101) u116 116),Z3823,Z3823⟩⟩,⟨⟨(R u46 Z665 46),Z5029,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1735,(R Z5740 u102 102),Z1735,Z1735⟩,⟨(R Z2927 u116 116),(R Z7190 u85 85),(R Z2927 u116 116),(R Z2927 u116 116)⟩,(R u69 Z4204 69)⟩,⟨⟨(R u84 Z997 84),Z5318,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1998,(R Z6765 u77 77),Z1998,Z1998⟩,⟨Z3318,(R (R Z7428 u85 85) u101 101),Z3318,Z3318⟩,(R (R u69 Z4532 69) u102 102)⟩,⟨⟨(R u57 Z1242 57),(R Z5458 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z6870 u101 101) u108 108),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3527,(R Z7622 u101 101),Z3527,Z3527⟩,Z4793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4802 u102 102),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 Z1265 121),Z5474,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R (R Z6885 u70 70) u77 77),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩,⟨Z3545,(R (R Z7637 u85 85) u101 101),Z3545,Z3545⟩⟩,⟨⟨Z493,Z4934,Z493,Z493⟩,⟨(R (R (R Z1499 u77 77) u85 85) u125 125),(R Z5605 u102 102),(R (R (R Z1499 u77 77) u85 85) u125 125),(R (R (R Z1499 u77 77) u85 85) u125 125)⟩,⟨Z2667,(R Z7015 u70 70),Z2667,Z2667⟩,⟨Z3829,(R Z7818 u101 101),Z3829,Z3829⟩⟩,⟨⟨(R (R (R Z702 u70 70) u77 77) u110 110),Z5036,(R (R (R Z702 u70 70) u77 77) u110 110),(R (R (R Z702 u70 70) u77 77) u110 110)⟩,⟨Z1770,(R Z5750 u102 102),Z1770,Z1770⟩,⟨(R u57 Z2945 57),(R Z7205 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R u69 Z4228 69)⟩,⟨⟨(R u84 Z1004 84),Z5332,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2036,(R Z6770 u77 77),Z2036,Z2036⟩,⟨Z3323,(R (R Z7449 u28 28) u108 108),Z3323,Z3323⟩,Z4589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4832,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R Z1340 u122 122),Z5496,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨Z2488,(R (R Z6917 u70 70) u77 77),Z2488,Z2488⟩,⟨Z3606,(R (R Z7673 u85 85) u101 101),Z3606,Z3606⟩⟩,⟨⟨Z547,Z4957,Z547,Z547⟩,⟨Z1558,Z5638,Z1558,Z1558⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7054 u77 77),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z3868⟩,⟨⟨Z770,Z5215,Z770,Z770⟩,⟨Z1821,Z5821,Z1821,Z1821⟩,⟨(R u57 Z3034 57),Z7258,(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R u69 Z4308 69)⟩,⟨⟨Z1041,Z5361,Z1041,Z1041⟩,⟨(R Z2105 u42 42),Z6803,(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨Z3373,(R (R Z7502 u28 28) u85 85),Z3373,Z3373⟩,(R u69 Z4652 69)⟩⟩,⟨⟨⟨(R Z271 u5 5),Z4868,(R Z271 u5 5),(R Z271 u5 5)⟩,⟨Z1388,(R Z5537 u102 102),Z1388,Z1388⟩,⟨(R (R Z2556 u81 81) u97 97),(R Z6950 u70 70),(R (R Z2556 u81 81) u97 97),(R (R Z2556 u81 81) u97 97)⟩,⟨Z3647,(R Z7718 u101 101),Z3647,Z3647⟩⟩,⟨⟨Z575,(R Z4980 u102 102),Z575,Z575⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5687,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2826,(R Z7076 u101 101),Z2826,Z2826⟩,(R u69 Z4024 69)⟩,⟨⟨(R (R Z809 u72 72) u79 79),(R Z5259 u102 102),(R (R Z809 u72 72) u79 79),(R (R Z809 u72 72) u79 79)⟩,⟨(R (R Z1868 u108 108) u116 116),Z5860,(R (R Z1868 u108 108) u116 116),(R (R Z1868 u108 108) u116 116)⟩,⟨(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R Z7308 u77 77) u85 85),(R (R (R Z3118 u108 108) u116 116) u122 122),(R (R (R Z3118 u108 108) u116 116) u122 122)⟩,(R u69 Z4396 69)⟩,⟨⟨(R (R Z1125 u70 70) u85 85),Z5393,(R (R Z1125 u70 70) u85 85),(R (R Z1125 u70 70) u85 85)⟩,⟨Z2213,(R Z6822 u85 85),Z2213,Z2213⟩,⟨Z3427,(R (R Z7527 u28 28) u108 108),Z3427,Z3427⟩,Z4737⟩⟩,⟨⟨⟨(R u1 Z392 1),Z4891,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1435 84),Z5572,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2617,(R Z6983 u70 70),Z2617,Z2617⟩,⟨Z3778,(R (R Z7756 u28 28) u101 101),Z3778,Z3778⟩⟩,⟨⟨(R Z620 u5 5),(R Z5005 u102 102),(R Z620 u5 5),(R Z620 u5 5)⟩,⟨(R u1 Z1663 1),(R Z5727 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2885,(R (R Z7131 u28 28) u101 101),Z2885,Z2885⟩,(R u69 Z4092 69)⟩,⟨⟨(R u84 Z905 84),Z5288,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u46 Z1942 46),Z6733,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨(R u127 (R u126 Z3291 126) 127),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u127 (R u126 Z3291 126) 127),(R u127 (R u126 Z3291 126) 127)⟩,(R u69 Z4464 69)⟩,⟨⟨Z1202,Z5437,Z1202,Z1202⟩,⟨Z2295,Z6849,Z2295,Z2295⟩,⟨Z3498,(R Z7582 u101 101),Z3498,Z3498⟩,Z4778⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4807,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1288,Z5478,Z1288,Z1288⟩,⟨Z2412,(R (R Z6891 u28 28) u70 70),Z2412,Z2412⟩,⟨Z3563,(R (R Z7643 u28 28) u85 85),Z3563,Z3563⟩⟩,⟨⟨Z503,Z4940,Z503,Z503⟩,⟨(R u126 Z1536 126),Z5620,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2672,(R (R (R Z7023 u70 70) u101 101) u108 108),Z2672,Z2672⟩,⟨Z3835,(R (R Z7833 u101 101) u108 108),Z3835,Z3835⟩⟩,⟨⟨(R u7 Z713 7),Z5040,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1777,Z5796,Z1777,Z1777⟩,⟨(R u121 Z2955 121),(R Z7221 u101 101),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R u69 Z4244 69)⟩,⟨⟨(R u84 Z1013 84),Z5340,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z2049,(R Z6781 u85 85),Z2049,Z2049⟩,⟨Z3333,(R Z7468 u101 101),Z3333,Z3333⟩,(R u69 Z4608 69)⟩⟩,⟨⟨⟨Z163,(R Z4838 u102 102),Z163,Z163⟩,⟨Z1358,(R Z5510 u102 102),Z1358,Z1358⟩,⟨(R (R Z2503 u108 108) u110 110),(R (R Z6921 u70 70) u77 77),(R (R Z2503 u108 108) u110 110),(R (R Z2503 u108 108) u110 110)⟩,⟨Z3611,(R (R Z7677 u85 85) u101 101),Z3611,Z3611⟩⟩,⟨⟨Z553,Z4961,Z553,Z553⟩,⟨Z1574,Z5644,Z1574,Z1574⟩,⟨(R (R Z2767 u85 85) u125 125),(R (R Z7058 u28 28) u77 77),(R (R Z2767 u85 85) u125 125),(R (R Z2767 u85 85) u125 125)⟩,(R u69 Z3966 69)⟩,⟨⟨Z776,Z5231,Z776,Z776⟩,⟨Z1828,Z5826,Z1828,Z1828⟩,⟨(R u121 Z3048 121),Z7267,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R u69 Z4336 69)⟩,⟨⟨(R Z1049 u5 5),(R Z5367 u102 102),(R Z1049 u5 5),(R Z1049 u5 5)⟩,⟨(R u106 Z2171 106),(R Z6808 u28 28),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3380,(R (R Z7506 u85 85) u101 101),Z3380,Z3380⟩,(R u69 Z4676 69)⟩⟩,⟨⟨⟨(R u7 Z314 7),Z4872,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1392,Z5552,Z1392,Z1392⟩,⟨(R (R Z2581 u54 54) u58 58),(R (R Z6959 u70 70) u85 85),(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩,⟨Z3670,(R (R Z7728 u108 108) u116 116),Z3670,Z3670⟩⟩,⟨⟨Z583,Z4985,Z583,Z583⟩,⟨Z1640,Z5696,Z1640,Z1640⟩,⟨Z2832,(R Z7095 u85 85),Z2832,Z2832⟩,(R u69 Z4036 69)⟩,⟨⟨(R u1 Z823 1),(R Z5263 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1879,(R Z6716 u70 70),Z1879,Z1879⟩,⟨(R u126 Z3201 126),(R Z7323 u77 77),(R u126 Z3201 126),(R u126 Z3201 126)⟩,(R u69 Z4412 69)⟩,⟨⟨(R u7 Z1132 7),Z5399,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2237 u108 108),(R Z6829 u28 28),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3443,(R Z7546 u101 101),Z3443,Z3443⟩,Z4742⟩⟩,⟨⟨⟨Z410,Z4899,Z410,Z410⟩,⟨(R u84 Z1440 84),Z5581,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2629,(R (R Z6990 u70 70) u116 116),Z2629,Z2629⟩,⟨Z3800,(R (R (R Z7764 u28 28) u108 108) u116 116),Z3800,Z3800⟩⟩,⟨⟨Z653,(R Z5009 u102 102),Z653,Z653⟩,⟨Z1712,(R Z5732 u102 102),Z1712,Z1712⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z7158 u101 101),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,Z4105⟩,⟨⟨Z935,Z5293,Z935,Z935⟩,⟨(R u7 Z1987 7),(R Z6742 u101 101),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u126 Z3301 126),(R (R Z7377 u77 77) u101 101),(R u126 Z3301 126),(R u126 Z3301 126)⟩,(R u69 Z4488 69)⟩,⟨⟨(R u84 Z1219 84),Z5445,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨Z2310,(R Z6859 u108 108),Z2310,Z2310⟩,⟨Z3505,(R (R Z7595 u28 28) u116 116),Z3505,Z3505⟩,Z4782⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),(R Z4815 u102 102),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5485,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u127 Z2430 127),(R (R Z6897 u70 70) u108 108),(R u127 Z2430 127),(R u127 Z2430 127)⟩,⟨Z3570,(R (R (R Z7650 u28 28) u85 85) u116 116),Z3570,Z3570⟩⟩,⟨⟨Z519,Z4945,Z519,Z519⟩,⟨(R u126 Z1544 126),Z5626,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2680,(R (R (R Z7032 u70 70) u108 108) u116 116),Z2680,Z2680⟩,Z3858⟩,⟨⟨(R u7 Z723 7),Z5047,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1799,Z5803,Z1799,Z1799⟩,⟨(R u121 Z2962 121),Z7239,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R u69 Z4264 69)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),Z5345,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z2073,(R Z6787 u101 101),Z2073,Z2073⟩,⟨Z3341,(R (R Z7477 u101 101) u116 116),Z3341,Z3341⟩,(R u69 Z4624 69)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z4843,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1365 u28 28),Z5518,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u57 Z2509 57),(R (R (R Z6926 u70 70) u77 77) u101 101),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3616,(R (R Z7691 u28 28) u101 101),Z3616,Z3616⟩⟩,⟨⟨Z561,(R Z4968 u102 102),Z561,Z561⟩,⟨(R u127 Z1583 127),(R Z5659 u102 102),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u126 Z2800 126),(R (R Z7064 u77 77) u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩,(R u69 Z3992 69)⟩,⟨⟨Z780,Z5238,Z780,Z780⟩,⟨Z1836,Z5838,Z1836,Z1836⟩,⟨(R u121 Z3058 121),(R (R Z7288 u108 108) u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R u69 Z4352 69)⟩,⟨⟨Z1082,Z5382,Z1082,Z1082⟩,⟨(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R Z6812 u101 101),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2188 106) u108 108) u110 110) u122 122)⟩,⟨Z3386,(R Z7512 u28 28),Z3386,Z3386⟩,(R u69 Z4700 69)⟩⟩,⟨⟨⟨(R u7 Z336 7),Z4878,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1423,Z5560,Z1423,Z1423⟩,⟨Z2596,(R (R (R Z6972 u28 28) u70 70) u85 85),Z2596,Z2596⟩,⟨Z3716,(R (R Z7742 u28 28) u101 101),Z3716,Z3716⟩⟩,⟨⟨(R Z594 u108 108),(R Z4991 u102 102),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1649,(R Z5717 u102 102),Z1649,Z1649⟩,⟨(R Z2850 u63 63),(R Z7109 u85 85),(R Z2850 u63 63),(R Z2850 u63 63)⟩,Z4057⟩,⟨⟨Z873,Z5279,Z873,Z873⟩,⟨(R u46 Z1926 46),(R Z6720 u70 70),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u127 Z3245 127),(R (R (R Z7337 u77 77) u85 85) u101 101),(R u127 Z3245 127),(R u127 Z3245 127)⟩,Z4437⟩,⟨⟨(R u7 Z1143 7),Z5423,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2248,Z6836,Z2248,Z2248⟩,⟨Z3449,(R Z7556 u101 101),Z3449,Z3449⟩,Z4746⟩⟩,⟨⟨⟨Z446,Z4924,Z446,Z446⟩,⟨(R (R Z1469 u30 30) u61 61),Z5591,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2637,(R (R Z6994 u28 28) u70 70),Z2637,Z2637⟩,⟨Z3806,(R Z7776 u101 101),Z3806,Z3806⟩⟩,⟨⟨(R u46 Z659 46),Z5024,(R u46 Z659 46),(R u46 Z659 46)⟩,⟨Z1724,(R Z5736 u102 102),Z1724,Z1724⟩,⟨Z2920,(R (R Z7176 u77 77) u85 85),Z2920,Z2920⟩,(R u69 Z4192 69)⟩,⟨⟨Z943,Z5300,Z943,Z943⟩,⟨(R u7 Z1995 7),Z6757,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3305 126),(R (R (R Z7393 u77 77) u108 108) u116 116),(R u126 Z3305 126),(R u126 Z3305 126)⟩,(R (R u69 Z4520 69) u102 102)⟩,⟨⟨(R (R Z1232 u72 72) u87 87),(R Z5455 u102 102),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),Z6866,(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125),(R (R (R (R Z2346 u77 77) u101 101) u110 110) u125 125)⟩,⟨Z3521,(R (R Z7619 u101 101) u108 108),Z3521,Z3521⟩,Z4790⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z4827 u102 102),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1336 u122 122),Z5490,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2454,(R Z6909 u70 70),Z2454,Z2454⟩,⟨Z3591,(R (R Z7667 u85 85) u101 101),Z3591,Z3591⟩⟩,⟨⟨(R (R Z543 u67 67) u73 73),Z4952,(R (R Z543 u67 67) u73 73),(R (R Z543 u67 67) u73 73)⟩,⟨Z1553,Z5630,Z1553,Z1553⟩,⟨Z2719,(R Z7043 u28 28),Z2719,Z2719⟩,Z3862⟩,⟨⟨Z761,Z5200,Z761,Z761⟩,⟨(R (R Z1816 u67 67) u103 103),Z5812,(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z3021 57),(R Z7248 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,(R u69 Z4288 69)⟩,⟨⟨Z1028,(R Z5352 u102 102),Z1028,Z1028⟩,⟨Z2083,Z6797,Z2083,Z2083⟩,⟨Z3355,(R Z7491 u28 28),Z3355,Z3355⟩,(R u69 Z4636 69)⟩⟩,⟨⟨⟨Z267,(R Z4853 u102 102),Z267,Z267⟩,⟨Z1377,(R Z5533 u102 102),Z1377,Z1377⟩,⟨(R u57 Z2524 57),(R Z6939 u70 70),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3641,(R Z7699 u101 101),Z3641,Z3641⟩⟩,⟨⟨(R Z571 u28 28),Z4974,(R Z571 u28 28),(R Z571 u28 28)⟩,⟨Z1606,Z5677,Z1606,Z1606⟩,⟨(R u126 Z2813 126),Z7071,(R u126 Z2813 126),(R u126 Z2813 126)⟩,(R (R u69 Z4008 69) u102 102)⟩,⟨⟨Z803,Z5244,Z803,Z803⟩,⟨Z1845,Z5845,Z1845,Z1845⟩,⟨(R (R Z3092 u58 58) u64 64),(R Z7298 u77 77),(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩,(R u69 Z4372 69)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z5387,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2198,(R Z6818 u85 85),Z2198,Z2198⟩,⟨Z3413,(R Z7520 u116 116),Z3413,Z3413⟩,(R u69 Z4724 69)⟩⟩,⟨⟨⟨(R u7 Z340 7),Z4885,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1429 84),Z5564,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R (R Z6976 u70 70) u85 85) u101 101),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,⟨Z3753,(R (R Z7750 u28 28) u108 108),Z3753,Z3753⟩⟩,⟨⟨Z602,Z4997,Z602,Z602⟩,⟨Z1655,(R Z5721 u102 102),Z1655,Z1655⟩,⟨(R u127 Z2856 127),Z7119,(R u127 Z2856 127),(R u127 Z2856 127)⟩,(R u69 Z4072 69)⟩,⟨⟨(R Z885 u20 20),Z5283,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u46 Z1933 46),(R (R Z6725 u70 70) u101 101),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u127 (R Z3258 u125 125) 127),(R (R Z7353 u28 28) u77 77),(R u127 (R Z3258 u125 125) 127),(R u127 (R Z3258 u125 125) 127)⟩,(R u69 Z4452 69)⟩,⟨⟨Z1182,Z5428,Z1182,Z1182⟩,⟨Z2252,(R (R Z6844 u28 28) u108 108),Z2252,Z2252⟩,⟨Z3472,(R Z7569 u85 85),Z3472,Z3472⟩,(R Z4773 u102 102)⟩⟩,⟨⟨⟨(R u106 Z479 106),Z4930,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨(R (R Z1495 u85 85) u125 125),(R Z5601 u102 102),(R (R Z1495 u85 85) u125 125),(R (R Z1495 u85 85) u125 125)⟩,⟨(R Z2661 u116 116),(R (R (R Z6999 u28 28) u70 70) u116 116),(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3824,(R Z7786 u101 101),Z3824,Z3824⟩⟩,⟨⟨(R u46 Z667 46),Z5030,(R u46 Z667 46),(R u46 Z667 46)⟩,⟨(R u106 Z1752 106),(R Z5741 u102 102),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2929 u116 116),(R Z7192 u28 28),(R Z2929 u116 116),(R Z2929 u116 116)⟩,(R u69 Z4208 69)⟩,⟨⟨(R u84 Z998 84),Z5320,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z2030,(R Z6766 u77 77),Z2030,Z2030⟩,⟨Z3319,(R (R Z7430 u85 85) u108 108),Z3319,Z3319⟩,(R (R u69 Z4536 69) u102 102)⟩,⟨⟨(R u57 Z1245 57),(R Z5459 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z6871 u101 101),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3528,(R (R Z7628 u108 108) u116 116),Z3528,Z3528⟩,Z4794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4804,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u121 Z1268 121),Z5475,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2401,(R Z6887 u70 70),Z2401,Z2401⟩,⟨Z3546,(R (R Z7639 u85 85) u108 108),Z3546,Z3546⟩⟩,⟨⟨Z496,Z4937,Z496,Z496⟩,⟨(R u126 Z1530 126),Z5617,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨Z2668,(R (R Z7016 u70 70) u101 101),Z2668,Z2668⟩,⟨Z3830,(R (R Z7821 u101 101) u116 116),Z3830,Z3830⟩⟩,⟨⟨(R (R (R Z703 u70 70) u77 77) u110 110),Z5037,(R (R (R Z703 u70 70) u77 77) u110 110),(R (R (R Z703 u70 70) u77 77) u110 110)⟩,⟨Z1771,Z5789,Z1771,Z1771⟩,⟨(R u57 Z2946 57),(R Z7209 u101 101),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R u69 Z4232 69)⟩,⟨⟨(R u84 Z1007 84),Z5334,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z2042,(R Z6772 u77 77),Z2042,Z2042⟩,⟨Z3325,(R (R Z7451 u28 28) u116 116),Z3325,Z3325⟩,(R u69 Z4592 69)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4833,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1341,Z5499,Z1341,Z1341⟩,⟨Z2489,(R (R Z6918 u70 70) u77 77),Z2489,Z2489⟩,⟨Z3608,(R (R (R Z7674 u85 85) u101 101) u108 108),Z3608,Z3608⟩⟩,⟨⟨Z548,Z4958,Z548,Z548⟩,⟨Z1559,Z5639,Z1559,Z1559⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7055 u77 77),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z3875⟩,⟨⟨Z771,(R Z5224 u102 102),Z771,Z771⟩,⟨Z1822,Z5823,Z1822,Z1822⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7259 u101 101),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩,(R u69 Z4316 69)⟩,⟨⟨(R Z1044 u5 5),(R Z5364 u102 102),(R Z1044 u5 5),(R Z1044 u5 5)⟩,⟨(R u121 (R u106 Z2112 106) 121),Z6805,(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨Z3375,(R Z7503 u85 85),Z3375,Z3375⟩,(R u69 Z4660 69)⟩⟩,⟨⟨⟨(R u7 Z304 7),Z4869,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1389,(R Z5538 u102 102),Z1389,Z1389⟩,⟨Z2560,(R (R Z6953 u70 70) u101 101),Z2560,Z2560⟩,⟨Z3649,(R (R Z7719 u101 101) u108 108),Z3649,Z3649⟩⟩,⟨⟨Z577,Z4982,Z577,Z577⟩,⟨Z1635,Z5689,Z1635,Z1635⟩,⟨Z2828,(R Z7078 u108 108),Z2828,Z2828⟩,(R u69 Z4028 69)⟩,⟨⟨(R Z810 u72 72),(R Z5260 u102 102),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R (R Z1869 u108 108) u116 116),Z5863,(R (R Z1869 u108 108) u116 116),(R (R Z1869 u108 108) u116 116)⟩,⟨(R (R Z3119 u116 116) u122 122),(R Z7309 u77 77),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩,(R u69 Z4400 69)⟩,⟨⟨(R (R Z1126 u70 70) u85 85),Z5394,(R (R Z1126 u70 70) u85 85),(R (R Z1126 u70 70) u85 85)⟩,⟨Z2214,(R (R Z6823 u85 85) u101 101),Z2214,Z2214⟩,⟨Z3428,(R (R Z7529 u28 28) u116 116),Z3428,Z3428⟩,Z4738⟩⟩,⟨⟨⟨(R u1 Z396 1),Z4894,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u84 Z1437 84),Z5573,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2619,(R Z6984 u70 70),Z2619,Z2619⟩,⟨Z3780,(R (R (R Z7757 u28 28) u101 101) u116 116),Z3780,Z3780⟩⟩,⟨⟨(R Z621 u5 5),(R Z5006 u102 102),(R Z621 u5 5),(R Z621 u5 5)⟩,⟨(R u1 Z1666 1),(R Z5728 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2897,(R Z7139 u101 101),Z2897,Z2897⟩,(R u69 Z4096 69)⟩,⟨⟨Z908,Z5289,Z908,Z908⟩,⟨(R u7 Z1981 7),Z6735,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u127 (R u126 Z3292 126) 127),(R Z7363 u77 77),(R u127 (R u126 Z3292 126) 127),(R u127 (R u126 Z3292 126) 127)⟩,(R (R u69 Z4472 69) u102 102)⟩,⟨⟨(R Z1203 u20 20),Z5439,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u46 Z2296 46),(R Z6850 u101 101),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3500,Z7587,Z3500,Z3500⟩,Z4779⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4808,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5481,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2425 u63 63),(R Z6892 u70 70),(R Z2425 u63 63),(R Z2425 u63 63)⟩,⟨Z3564,(R (R Z7645 u28 28) u85 85),Z3564,Z3564⟩⟩,⟨⟨Z512,(R Z4941 u102 102),Z512,Z512⟩,⟨(R u126 Z1539 126),Z5621,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2674,(R (R Z7024 u70 70) u101 101),Z2674,Z2674⟩,⟨Z3837,(R (R Z7835 u101 101) u116 116),Z3837,Z3837⟩⟩,⟨⟨(R u7 Z716 7),Z5042,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1782,Z5798,Z1782,Z1782⟩,⟨(R u121 Z2956 121),(R Z7227 u85 85),(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R u69 Z4248 69)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R Z5341 u102 102),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z2053,(R Z6783 u28 28),Z2053,Z2053⟩,⟨Z3335,(R Z7470 u108 108),Z3335,Z3335⟩,(R u69 Z4612 69)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4840,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1361,Z5512,Z1361,Z1361⟩,⟨(R Z2504 u110 110),(R (R (R Z6922 u28 28) u70 70) u77 77),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3613,(R (R (R Z7683 u85 85) u108 108) u116 116),Z3613,Z3613⟩⟩,⟨⟨Z555,Z4962,Z555,Z555⟩,⟨(R Z1577 u63 63),(R Z5654 u102 102),(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R (R Z2769 u85 85) u101 101) u125 125),(R Z7059 u77 77),(R (R (R Z2769 u85 85) u101 101) u125 125),(R (R (R Z2769 u85 85) u101 101) u125 125)⟩,(R u69 Z3976 69)⟩,⟨⟨Z777,Z5232,Z777,Z777⟩,⟨Z1831,Z5830,Z1831,Z1831⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7278 u101 101),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩,(R u69 Z4340 69)⟩,⟨⟨Z1076,(R Z5368 u102 102),Z1076,Z1076⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),Z6809,(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3382,(R (R Z7508 u85 85) u108 108),Z3382,Z3382⟩,(R u69 Z4684 69)⟩⟩,⟨⟨⟨(R u7 Z316 7),Z4873,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1393,Z5553,Z1393,Z1393⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6962 u70 70),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩,⟨Z3683,(R Z7734 u28 28),Z3683,Z3683⟩⟩,⟨⟨Z584,Z4986,Z584,Z584⟩,⟨Z1642,Z5699,Z1642,Z1642⟩,⟨Z2837,(R Z7101 u101 101),Z2837,Z2837⟩,(R u69 Z4040 69)⟩,⟨⟨Z864,(R Z5264 u102 102),Z864,Z864⟩,⟨Z1885,(R Z6717 u70 70),Z1885,Z1885⟩,⟨(R u126 Z3203 126),(R (R Z7326 u77 77) u101 101),(R u126 Z3203 126),(R u126 Z3203 126)⟩,(R u69 Z4416 69)⟩,⟨⟨(R u7 Z1135 7),Z5400,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2238 u108 108),Z6830,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3445,(R Z7552 u101 101),Z3445,Z3445⟩,Z4743⟩⟩,⟨⟨⟨Z440,Z4921,Z440,Z440⟩,⟨Z1443,(R Z5587 u102 102),Z1443,Z1443⟩,⟨Z2632,(R Z6991 u70 70),Z2632,Z2632⟩,⟨Z3801,(R (R Z7765 u28 28) u108 108),Z3801,Z3801⟩⟩,⟨⟨Z654,Z5021,Z654,Z654⟩,⟨Z1713,(R Z5733 u102 102),Z1713,Z1713⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7159 u101 101) u108 108),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R u69 Z4108 69)⟩,⟨⟨(R Z938 u20 20),Z5296,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u7 Z1990 7),Z6751,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z3302 126),(R (R Z7383 u77 77) u101 101),(R u126 Z3302 126),(R u126 Z3302 126)⟩,(R u69 Z4492 69)⟩,⟨⟨(R u84 Z1221 84),Z5447,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R (R Z2342 u101 101) u110 110) u125 125),Z6862,(R (R (R Z2342 u101 101) u110 110) u125 125),(R (R (R Z2342 u101 101) u110 110) u125 125)⟩,⟨Z3506,Z7598,Z3506,Z3506⟩,Z4784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4818,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1322,Z5486,Z1322,Z1322⟩,⟨(R u127 Z2433 127),(R (R Z6901 u70 70) u77 77),(R u127 Z2433 127),(R u127 Z2433 127)⟩,⟨Z3572,(R Z7653 u85 85),Z3572,Z3572⟩⟩,⟨⟨Z529,Z4946,Z529,Z529⟩,⟨(R u126 Z1545 126),Z5627,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2683,(R Z7037 u77 77),Z2683,Z2683⟩,Z3859⟩,⟨⟨(R u7 Z725 7),Z5048,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R Z1813 u67 67) u97 97) u103 103),Z5807,(R (R (R Z1813 u67 67) u97 97) u103 103),(R (R (R Z1813 u67 67) u97 97) u103 103)⟩,⟨(R u121 Z2963 121),(R Z7242 u101 101),(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R u69 Z4268 69)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),Z5346,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z6793,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨Z3351,(R Z7478 u101 101),Z3351,Z3351⟩,Z4625⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4845,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨Z1370,Z5523,Z1370,Z1370⟩,⟨(R u57 Z2512 57),(R (R (R Z6928 u70 70) u77 77) u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3619,(R (R Z7693 u28 28) u108 108),Z3619,Z3619⟩⟩,⟨⟨Z564,Z4970,Z564,Z564⟩,⟨(R u127 Z1586 127),(R Z5660 u102 102),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u126 Z2803 126),Z7068,(R u126 Z2803 126),(R u126 Z2803 126)⟩,(R u69 Z3996 69)⟩,⟨⟨Z796,Z5239,Z796,Z796⟩,⟨Z1837,Z5840,Z1837,Z1837⟩,⟨(R u121 Z3059 121),(R Z7293 u77 77),(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R u69 Z4356 69)⟩,⟨⟨Z1088,Z5383,Z1088,Z1088⟩,⟨Z2189,(R Z6814 u108 108),Z2189,Z2189⟩,⟨Z3388,Z7513,Z3388,Z3388⟩,(R u69 Z4704 69)⟩⟩,⟨⟨⟨(R u7 Z337 7),Z4879,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1425 84),Z5561,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2605,(R (R Z6973 u70 70) u85 85),Z2605,Z2605⟩,⟨Z3742,(R Z7743 u28 28),Z3742,Z3742⟩⟩,⟨⟨(R Z596 u108 108),Z4993,(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1652,(R Z5718 u102 102),Z1652,Z1652⟩,⟨(R Z2851 u63 63),(R (R Z7112 u85 85) u101 101),(R Z2851 u63 63),(R Z2851 u63 63)⟩,(R u69 Z4060 69)⟩,⟨⟨Z882,Z5280,Z882,Z882⟩,⟨Z1928,(R (R Z6721 u28 28) u70 70),Z1928,Z1928⟩,⟨(R u127 Z3246 127),(R Z7344 u77 77),(R u127 Z3246 127),(R u127 Z3246 127)⟩,(R u69 Z4440 69)⟩,⟨⟨(R u7 Z1145 7),Z5424,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2249,Z6838,Z2249,Z2249⟩,⟨Z3469,(R (R Z7562 u108 108) u116 116),Z3469,Z3469⟩,Z4747⟩⟩,⟨⟨⟨Z452,(R Z4926 u102 102),Z452,Z452⟩,⟨(R (R Z1470 u30 30) u61 61),Z5594,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2651,(R (R (R Z6995 u28 28) u70 70) u101 101),Z2651,Z2651⟩,⟨Z3809,(R Z7782 u101 101),Z3809,Z3809⟩⟩,⟨⟨(R u46 Z661 46),Z5025,(R u46 Z661 46),(R u46 Z661 46)⟩,⟨Z1728,(R Z5738 u102 102),Z1728,Z1728⟩,⟨(R Z2925 u116 116),(R (R Z7178 u28 28) u77 77),(R Z2925 u116 116),(R Z2925 u116 116)⟩,(R u69 Z4196 69)⟩,⟨⟨(R u84 Z952 84),Z5303,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u7 Z1996 7),(R Z6758 u101 101),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3306 126),(R Z7405 u101 101),(R u126 Z3306 126),(R u126 Z3306 126)⟩,(R (R u69 Z4524 69) u102 102)⟩,⟨⟨Z1235,(R Z5456 u102 102),Z1235,Z1235⟩,⟨(R (R (R Z2347 u77 77) u101 101) u125 125),Z6868,(R (R (R Z2347 u77 77) u101 101) u125 125),(R (R (R Z2347 u77 77) u101 101) u125 125)⟩,⟨Z3522,(R Z7620 u101 101),Z3522,Z3522⟩,Z4791⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1337 u122 122),Z5491,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R u46 Z2465 46),(R (R Z6911 u70 70) u101 101),(R u46 Z2465 46),(R u46 Z2465 46)⟩,⟨Z3593,(R Z7668 u85 85),Z3593,Z3593⟩⟩,⟨⟨(R (R Z544 u67 67) u79 79),Z4953,(R (R Z544 u67 67) u79 79),(R (R Z544 u67 67) u79 79)⟩,⟨Z1554,Z5632,Z1554,Z1554⟩,⟨Z2735,Z7044,Z2735,Z2735⟩,Z3863⟩,⟨⟨Z764,Z5203,Z764,Z764⟩,⟨(R (R (R Z1817 u67 67) u97 97) u103 103),Z5817,(R (R (R Z1817 u67 67) u97 97) u103 103),(R (R (R Z1817 u67 67) u97 97) u103 103)⟩,⟨(R u57 Z3022 57),(R (R Z7251 u28 28) u101 101),(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R u69 Z4292 69)⟩,⟨⟨Z1030,Z5354,Z1030,Z1030⟩,⟨(R u57 Z2095 57),Z6798,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3357,Z7492,Z3357,Z3357⟩,(R u69 Z4640 69)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z4854 u102 102),(R Z268 u5 5),(R Z268 u5 5)⟩,⟨Z1379,(R Z5534 u102 102),Z1379,Z1379⟩,⟨(R u121 Z2535 121),(R (R Z6940 u70 70) u101 101),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3642,(R Z7712 u101 101),Z3642,Z3642⟩⟩,⟨⟨(R Z572 u28 28),Z4975,(R Z572 u28 28),(R Z572 u28 28)⟩,⟨Z1614,Z5680,Z1614,Z1614⟩,⟨(R u126 Z2816 126),(R Z7072 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R u69 Z4016 69)⟩,⟨⟨(R (R Z805 u72 72) u79 79),(R Z5247 u102 102),(R (R Z805 u72 72) u79 79),(R (R Z805 u72 72) u79 79)⟩,⟨Z1848,Z5854,Z1848,Z1848⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7300 u77 77),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩,(R (R u69 Z4380 69) u102 102)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),Z5390,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2207,(R (R Z6819 u28 28) u85 85),Z2207,Z2207⟩,⟨Z3417,(R Z7522 u28 28),Z3417,Z3417⟩,Z4734⟩⟩,⟨⟨⟨(R u7 Z342 7),Z4886,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1431 84),Z5566,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2611 u122 122),(R (R (R Z6978 u70 70) u85 85) u108 108),(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3756,(R (R Z7752 u28 28) u116 116),Z3756,Z3756⟩⟩,⟨⟨Z606,Z4998,Z606,Z606⟩,⟨Z1656,(R Z5722 u102 102),Z1656,Z1656⟩,⟨(R u127 Z2862 127),(R Z7122 u101 101),(R u127 Z2862 127),(R u127 Z2862 127)⟩,(R u69 Z4076 69)⟩,⟨⟨(R Z887 u20 20),Z5285,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u46 Z1935 46),(R Z6728 u70 70),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R u127 (R Z3259 u125 125) 127),(R (R Z7355 u28 28) u77 77),(R u127 (R Z3259 u125 125) 127),(R u127 (R Z3259 u125 125) 127)⟩,(R u69 Z4456 69)⟩,⟨⟨Z1191,Z5431,Z1191,Z1191⟩,⟨Z2259,(R Z6845 u28 28),Z2259,Z2259⟩,⟨Z3489,(R Z7571 u85 85),Z3489,Z3489⟩,Z4775⟩⟩,⟨⟨⟨(R u106 Z482 106),Z4931,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R (R Z1496 u77 77) u125 125),(R Z5602 u102 102),(R (R Z1496 u77 77) u125 125),(R (R Z1496 u77 77) u125 125)⟩,⟨(R Z2662 u116 116),(R (R Z7003 u70 70) u101 101),(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3825,(R Z7799 u108 108),Z3825,Z3825⟩⟩,⟨⟨Z690,Z5031,Z690,Z690⟩,⟨(R (R (R Z1761 u66 66) u97 97) u102 102),(R Z5743 u102 102),(R (R (R Z1761 u66 66) u97 97) u102 102),(R (R (R Z1761 u66 66) u97 97) u102 102)⟩,⟨(R Z2930 u116 116),(R Z7196 u101 101),(R Z2930 u116 116),(R Z2930 u116 116)⟩,(R (R u69 Z4212 69) u102 102)⟩,⟨⟨(R u84 Z999 84),Z5321,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z2031,(R (R Z6767 u77 77) u85 85),Z2031,Z2031⟩,⟨Z3320,(R Z7438 u101 101),Z3320,Z3320⟩,(R (R u69 Z4540 69) u102 102)⟩,⟨⟨(R u57 Z1248 57),(R Z5460 u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z6873 u101 101),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3530,(R (R Z7633 u28 28) u85 85),Z3530,Z3530⟩,Z4796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25141 ok25141)
