import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
private def s37307 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342687) (lf 57349) (lf 57349)) (node (lf 2751782921) (lf 1080958476085461032) (lf 2751782921) (lf 2751782921)) (node (lf 114912724082829) (lf 7527172402059630149686) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584145481) (lf 8781442887394336833544) (lf 7584145481) (lf 7584145481))) (node (node (lf 95118293049477) (lf 112155286634503) (lf 95118293049477) (lf 95118293049477)) (node (lf 3691405347) (lf 1144031961552699432) (lf 3691405347) (lf 3691405347)) (node (lf 14698569875) (lf 8634040102376557953088) (lf 14698569875) (lf 14698569875)) (node (lf 7584210993) (lf 7969759128750899150860) (lf 7584210993) (lf 7584210993))) (node (node (lf 14429905047) (lf 1117009263874179083) (lf 14429905047) (lf 14429905047)) (node (lf 139650863194294) (lf 7822338316140471222316) (lf 139650863194294) (lf 139650863194294)) (node (lf 136903762043093) (lf 9150539935839179931724) (lf 136903762043093) (lf 136903762043093)) (node (lf 140204310257855) (lf 936849887898239002) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 2214846491) (lf 1053928081825628188) (lf 2214846491) (lf 2214846491)) (node (lf 15503909063) (lf 918844280247222324) (lf 15503909063) (lf 15503909063)) (node (lf 17114587351) (lf 8855473103149164445786) (lf 17114587351) (lf 17114587351)) (node (lf 3195179) (lf 909828291610361904) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3162479) (lf 1335443) (lf 1335443)) (node (lf 26941055131661) (lf 864791188308672552) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854107422429315212) (lf 8265105215404137693238) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 1630363545428901930) (lf 8191246156226359771144) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1140957193) (lf 1035922479140667403) (lf 1140957193) (lf 1140957193)) (node (lf 11437512784544503480342) (lf 1144042956669141032) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 990910679573217428) (lf 9150620994035402981440) (lf 990910679573217428) (lf 990910679573217428)) (node (lf 679987) (lf 6051225691885624573972) (lf 679987) (lf 679987))) (node (node (lf 14563844233) (lf 1053965465221333003) (lf 14563844233) (lf 14563844233)) (node (lf 5033746499) (lf 9371900847131911159852) (lf 5033746499) (lf 5033746499)) (node (lf 16711885001) (lf 9372026965513663807564) (lf 16711885001) (lf 16711885001)) (node (lf 3449251) (lf 8191237162221244547104) (lf 3449251) (lf 3449251))) (node (node (lf 10625612834976808796176) (lf 8486367050803601473564) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 5973286981) (lf 1080976068271767604) (lf 5973286981) (lf 5973286981)) (node (lf 123709890961569) (lf 9150639029324633423974) (lf 123709890961569) (lf 123709890961569)) (node (lf 3350935) (lf 1071965575314260038) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 1062946280693858444) (lf 1035933474257109032) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 53331750395921) (lf 9371981917422762115126) (lf 53331750395921) (lf 53331750395921)) (node (lf 1941709) (lf 7453151215494289850380) (lf 1941709) (lf 1941709))) (node (node (lf 10134659219) (lf 128649974415371) (lf 10134659219) (lf 10134659219)) (node (lf 9076626847213796245654) (lf 1144008871808237612) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 122610110881943) (lf 8855392028460266979400) (lf 122610110881943) (lf 122610110881943)) (node (lf 8523800631) (lf 7010456384819777716246) (lf 8523800631) (lf 8523800631))) (node (node (lf 10537361555) (lf 864776894657396764) (lf 10537361555) (lf 10537361555)) (node (lf 11953832472922519257092) (lf 9150593961442522431532) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 990912328639266970) (lf 9150593983432754987092) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3162383) (lf 891813892295540772) (lf 3162383) (lf 3162383))) (node (node (lf 11476983971) (lf 9150539909450900865052) (lf 11476983971) (lf 11476983971)) (node (lf 119311039013001) (lf 1117010363385823284) (lf 119311039013001) (lf 119311039013001)) (node (lf 15772475619) (lf 5682263782215928414216) (lf 15772475619) (lf 15772475619)) (node (lf 3244363) (lf 7969930296323065118788) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9740205152082650513412) (lf 85764591550475) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 62125695672361) (lf 1008918473160097832) (lf 62125695672361) (lf 62125695672361)) (node (lf 1080987069898653896) (lf 7896125303430559924288) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 13503584177088541573166) (lf 8191048000041778364428) (lf 13503584177088541573166) (lf 13503584177088541573166))) (node (node (lf 10537312403) (lf 1144019866924613643) (lf 10537312403) (lf 10537312403)) (node (lf 532533) (lf 8265006130714777223212) (lf 532533) (lf 532533)) (node (lf 53332287348821) (lf 8634085142770878251080) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775325369) (lf 7674701301061115166742) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 10477894764999764770828) (lf 7895981168451274506268) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 13758931077) (lf 1008906378532012084) (lf 13758931077) (lf 13758931077)) (node (lf 53332690034719) (lf 8486511197877514797142) (lf 53332690034719) (lf 53332690034719)) (node (lf 3195163) (lf 999900283486847014) (lf 3195163) (lf 3195163))) (node (node (lf 56628540137507) (lf 8855473069064303984668) (lf 56628540137507) (lf 56628540137507)) (node (lf 129206375243971) (lf 1144040757645852724) (lf 129206375243971) (lf 129206375243971)) (node (lf 7449927751) (lf 6493992579054663139336) (lf 7449927751) (lf 7449927751)) (lf 3473749)))) (node (node (node (node (lf 548869) (lf 3473761) (lf 548869) (lf 548869)) (node (lf 3288670217) (lf 105557411659816) (lf 3288670217) (lf 3288670217)) (node (lf 121509793849485) (lf 8633977046484216512566) (lf 121509793849485) (lf 121509793849485)) (node (lf 6912811049) (lf 972878683709308936) (lf 6912811049) (lf 6912811049))) (node (node (lf 112160656171140) (lf 123151745089547) (lf 112160656171140) (lf 112160656171140)) (node (lf 12282388627) (lf 1117012562409111592) (lf 12282388627) (lf 12282388627)) (node (lf 48933972254741) (lf 8265123235300205346880) (lf 48933972254741) (lf 48933972254741)) (node (lf 132507192107185) (lf 909828289194442764) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 10134659209) (lf 1035945568885194763) (lf 10134659209) (lf 10134659209)) (node (lf 4362477601) (lf 8486421102795223040044) (lf 4362477601) (lf 4362477601)) (node (lf 136903762043081) (lf 9150548943038434689100) (lf 136903762043081) (lf 136903762043081)) (node (lf 140204243140798) (lf 6125057710773940551712) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2080595991) (lf 7084369465202851627036) (lf 2080595991) (lf 2080595991)) (node (lf 48933166964805) (lf 1008916274136809524) (lf 48933166964805) (lf 48933166964805)) (node (lf 53332690018337) (lf 9150666044325327929434) (lf 53332690018337) (lf 53332690018337)) (node (lf 3178801) (lf 8191327243009885143088) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 11068262641749675245580) (lf 981884780365135912) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1827025) (lf 9371909859828724056118) (lf 1827025) (lf 1827025)) (node (lf 129207851638955) (lf 8191327221019652587528) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 3288473609) (lf 1116987273641295883) (lf 3288473609) (lf 3288473609)) (node (lf 135802505339063) (lf 819749693805723692) (lf 135802505339063) (lf 135802505339063)) (node (lf 1761367) (lf 9150666030031676768320) (lf 1761367) (lf 1761367)) (node (lf 2023603) (lf 6051252713483388846100) (lf 2023603) (lf 2023603))) (node (node (lf 14564139169) (lf 1053968763756265483) (lf 14564139169) (lf 14564139169)) (node (lf 15235326147) (lf 8634040091381441675308) (lf 15235326147) (lf 15235326147)) (node (lf 1558297154224275530) (lf 8486466160781729382484) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3383707) (lf 8191327234213792120864) (lf 3383707) (lf 3383707))) (node (node (lf 15100813469) (lf 9371810766343270563868) (lf 15100813469) (lf 15100813469)) (node (lf 48933703852041) (lf 981901273039798324) (lf 48933703852041) (lf 48933703852041)) (node (lf 1013431976714764448) (lf 9372063008604333998182) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3195205) (lf 999913478834339920) (lf 3195205) (lf 3195205)))) (node (node (node (lf 11074183301) (lf 3506553) (lf 11074183301) (lf 11074183301)) (node (lf 7449485359) (lf 1144019866924613672) (lf 7449485359) (lf 7449485359)) (node (lf 12396716473473078755344) (lf 9372026953419035902006) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 62129856929895) (lf 8781316788803793485836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 10403111059) (lf 139646432870411) (lf 10403111059) (lf 10403111059)) (node (lf 136902151184567) (lf 7822239236948668891180) (lf 136902151184567) (lf 136902151184567)) (node (lf 122609976631447) (lf 8265105225299742343240) (lf 122609976631447) (lf 122609976631447)) (node (lf 17114800375) (lf 6493974572352735019030) (lf 17114800375) (lf 17114800375))) (node (node (lf 119857237680274) (lf 963856087935942684) (lf 119857237680274) (lf 119857237680274)) (node (lf 13490495683) (lf 9150620983040286703660) (lf 13490495683) (lf 13490495683)) (node (lf 14832853197) (lf 9150621005030519259220) (lf 14832853197) (lf 14832853197)) (node (lf 3293455) (lf 8191327236412815376420) (lf 3293455) (lf 3293455))) (node (node (lf 15235113123) (lf 8855401011470265925660) (lf 15235113123) (lf 15235113123)) (node (lf 972888033719779464) (lf 1053962166686400564) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 15772442787) (lf 6493929528659879837704) (lf 15772442787) (lf 15772442787)) (node (lf 3440973) (lf 8781587036667273412678) (lf 3440973) (lf 3440973)))) (node (node (node (lf 106507) (lf 900805692213133323) (lf 106507) (lf 106507)) (node (lf 91882494582086001678942224) (lf 963886874261880872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 5704933443) (lf 9150503900445091135552) (lf 5704933443) (lf 5704933443)) (node (lf 140203907735787) (lf 828750301761896460) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14295474325) (lf 1144024264971190283) (lf 14295474325) (lf 14295474325)) (node (lf 434205) (lf 9150449846254446313516) (lf 434205) (lf 434205)) (node (lf 66526963769431) (lf 8634112164368642523208) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905708208312) (lf 6125039693076896153626) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 86322065875085) (lf 8633850931400998748188) (lf 86322065875085) (lf 86322065875085)) (node (lf 56630687899719) (lf 1144014369366392884) (lf 56630687899719) (lf 56630687899719)) (node (lf 12913153249393756520478) (lf 8634112172065223917654) (lf 12913153249393756520478) (lf 12913153249393756520478)) (node (lf 3391773) (lf 7674737338654227218470) (lf 3391773) (lf 3391773))) (node (node (lf 88859811120685952352403462) (lf 9371999917527620468764) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1053962173263995074) (lf 1117024657037197364) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 61029808136231) (lf 8191093033839028895752) (lf 61029808136231) (lf 61029808136231)) (lf 3490135)))) (node (node (node (node (lf 548875) (lf 3457383) (lf 548875) (lf 548875)) (node (lf 10994736874783047434250) (lf 117653515960360) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 114912724033677) (lf 8265060179407863906358) (lf 114912724033677) (lf 114912724033677)) (node (lf 8120770601) (lf 7674701293364533772296) (lf 8120770601) (lf 8120770601))) (node (node (lf 139275) (lf 864785690750451723) (lf 139275) (lf 139275)) (node (lf 1387137825643986964) (lf 1080987063388209192) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1531272257522401300) (lf 9150566950839874437184) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1085498367919390896) (lf 7969849200743446724620) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14563942551) (lf 1144031961552699403) (lf 14563942551) (lf 14563942551)) (node (lf 106115288670369) (lf 9371864818334892130348) (lf 106115288670369) (lf 106115288670369)) (node (lf 136904298930389) (lf 9150566957436944203852) (lf 136904298930389) (lf 136904298930389)) (node (lf 3187075) (lf 8191102054232423186464) (lf 3187075) (lf 3187075))) (node (node (lf 6375596055) (lf 8264961085922410414108) (lf 6375596055) (lf 6375596055)) (node (lf 5436416071) (lf 1117002666804314164) (lf 5436416071) (lf 5436416071)) (node (lf 1585320401457315872) (lf 8855473106447699329120) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3326257) (lf 999903583229689918) (lf 3326257) (lf 3326257)))) (node (node (node (lf 4630585349) (lf 3457393) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125901) (lf 1116992771199516712) (lf 130303739125901) (lf 130303739125901)) (node (lf 1958091) (lf 8855419040162426601526) (lf 1958091) (lf 1958091)) (node (lf 1062978719843958954) (lf 6051198665889813790732) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5436219409) (lf 109955995041803) (lf 5436219409) (lf 5436219409)) (node (lf 105015642841255) (lf 954857684640104492) (lf 105015642841255) (lf 105015642841255)) (node (lf 47834326425623) (lf 8043699260418551283784) (lf 47834326425623) (lf 47834326425623)) (node (lf 135255098540210) (lf 7010501419716539875348) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 972878685320429716) (lf 1080992560946429963) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 14161633475) (lf 8486484153190006341676) (lf 14161633475) (lf 14161633475)) (node (lf 12765570287405265141786) (lf 9371909876321398472788) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3260681) (lf 7674593222366639472676) (lf 3260681) (lf 3260681))) (node (node (lf 1335331) (lf 8855337961075482624028) (lf 1335331) (lf 1335331)) (node (lf 119310502125765) (lf 1080980466318344244) (lf 119310502125765) (lf 119310502125765)) (node (lf 1859683) (lf 9372063014101892137072) (lf 1859683) (lf 1859683)) (node (lf 3162439) (lf 1071978769453793374) (lf 3162439) (lf 3162439)))) (node (node (node (lf 73735) (lf 3416479) (lf 73735) (lf 73735)) (node (lf 4228243495) (lf 981894675969933352) (lf 4228243495) (lf 4228243495)) (node (lf 16174948557) (lf 8043681241621995257920) (lf 16174948557) (lf 16174948557)) (node (lf 62129856897071) (lf 6051225687487578062860) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 14161240211) (lf 1035927976698888203) (lf 14161240211) (lf 14161240211)) (node (lf 12819259563) (lf 8855256905078282829868) (lf 12819259563) (lf 12819259563)) (node (lf 135804116066455) (lf 9150548940839411433544) (lf 135804116066455) (lf 135804116066455)) (node (lf 17114783975) (lf 828759098526138390) (lf 17114783975) (lf 17114783975))) (node (node (lf 2214830107) (lf 1080949679992406044) (lf 2214830107) (lf 2214830107)) (node (lf 117111747322053) (lf 9150666019036560490540) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101304989) (lf 9371999948313946046548) (lf 15101304989) (lf 15101304989)) (node (lf 3227925) (lf 7969786164642314584102) (lf 3227925) (lf 3227925))) (node (node (lf 29140078370853) (lf 8486484144393913319452) (lf 29140078370853) (lf 29140078370853)) (node (lf 58829979623499) (lf 1035951066443415604) (lf 58829979623499) (lf 58829979623499)) (node (lf 15839543492) (lf 6051252706886319079432) (lf 15839543492) (lf 15839543492)) (node (lf 3211601) (lf 8191291228506517274698) (lf 3211601) (lf 3211601)))) (node (node (node (lf 1155085) (lf 981870486713761803) (lf 1155085) (lf 1155085)) (node (lf 12886352044) (lf 1117009263874179112) (lf 12886352044) (lf 12886352044)) (node (lf 14430150867) (lf 8486457142587358347328) (lf 14430150867) (lf 14430150867)) (node (lf 17114734831) (lf 6125057699778824273932) (lf 17114734831) (lf 17114734831))) (node (node (lf 1237015) (lf 1053954470104891403) (lf 1237015) (lf 1237015)) (node (lf 69823350956087) (lf 7896107278036934131756) (lf 69823350956087) (lf 69823350956087)) (node (lf 66526426865737) (lf 8855491107652069310536) (lf 66526426865737) (lf 66526426865737)) (node (lf 2089087) (lf 7453205266386399789082) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682645) (lf 864776894657495068) (lf 121506840682645) (lf 121506840682645)) (node (lf 12027736550504384708614) (lf 963875879145439284) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15101321435) (lf 9150639020528540401750) (lf 15101321435) (lf 15101321435)) (node (lf 3277089) (lf 8781587019075087368230) (lf 3277089) (lf 3277089))) (node (node (lf 126456052375714) (lf 94561490010152) (lf 126456052375714) (lf 126456052375714)) (node (lf 42336231399437) (lf 7527136373262611120182) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407143297191) (lf 7305658325498614562824) (lf 131407143297191) (lf 131407143297191)) (lf 3391835)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391851) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15771984035) (lf 128649974415400) (lf 15771984035) (lf 15771984035)) (node (lf 8707854109071898132676) (lf 8265096208204882935862) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 61030076801099) (lf 7674728314962298044424) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 385035) (lf 954857684640038923) (lf 385035) (lf 385035)) (node (lf 11437260579116744491030) (lf 1117019159478976552) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 121510599237781) (lf 9150593972437638709312) (lf 121510599237781) (lf 121510599237781)) (node (lf 974931) (lf 8191264172823892541452) (lf 974931) (lf 974931))) (node (node (lf 10805747849) (lf 1080983764853276683) (lf 10805747849) (lf 10805747849)) (node (lf 106115624206496) (lf 8486457131592242069548) (lf 106115624206496) (lf 106115624206496)) (node (lf 16711885013) (lf 9150621000632472748108) (lf 16711885013) (lf 16711885013)) (node (lf 3260675) (lf 972878685319921696) (lf 3260675) (lf 3260675))) (node (node (lf 53330676293663) (lf 7527136358968959959068) (lf 53330676293663) (lf 53330676293663)) (node (lf 4899528713) (lf 981896874993221684) (lf 4899528713) (lf 4899528713)) (node (lf 123710025212065) (lf 9150666047623862812768) (lf 123710025212065) (lf 123710025212065)) (node (lf 3408183) (lf 972885284000301124) (lf 3408183) (lf 3408183)))) (node (node (node (lf 4630814725) (lf 3424627) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 954868679756480552) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 9150593966940080570422) (lf 1712209) (lf 1712209)) (node (lf 15906726061) (lf 828743704692031500) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 119852807651339) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322647) (lf 1035922479140732972) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151126) (lf 9371864833728054919240) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8121147479) (lf 999900282278887444) (lf 8121147479) (lf 8121147479))) (node (node (lf 1269787) (lf 1144050653250650123) (lf 1269787) (lf 1269787)) (node (lf 46734412128323) (lf 9371927868729675431980) (lf 46734412128323) (lf 46734412128323)) (node (lf 120410684874907) (lf 9150566961834990714964) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195149) (lf 828759099465662500) (lf 3195149) (lf 3195149))) (node (node (lf 11208532131) (lf 9371864809538799108124) (lf 11208532131) (lf 11208532131)) (node (lf 119310502125705) (lf 1008923970718318644) (lf 119310502125705) (lf 119310502125705)) (node (lf 1892579) (lf 6051162634893771505672) (lf 1892579) (lf 1892579)) (node (lf 3293511) (lf 8191327250706466537534) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1122313) (lf 3441023) (lf 1122313) (lf 1122313)) (node (lf 35737416622121) (lf 1080973869248479272) (lf 35737416622121) (lf 35737416622121)) (node (lf 123709085556937) (lf 8855337980866691924032) (lf 123709085556937) (lf 123709085556937)) (node (lf 69826438324271) (lf 7231817308207136849932) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 46732801187861) (lf 1008911876090232843) (lf 46732801187861) (lf 46732801187861)) (node (lf 12752142506) (lf 7527136367765052981292) (lf 12752142506) (lf 12752142506)) (node (lf 9076770979996205891734) (lf 8855419050058031251528) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 16577781943) (lf 972878684648833046) (lf 16577781943) (lf 16577781943))) (node (node (lf 18143888187405) (lf 6715389547731715719196) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111478853765) (lf 900819985864507444) (lf 117111478853765) (lf 117111478853765)) (node (lf 8265136760400524181660) (lf 8265123247394833252438) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 3227927) (lf 891813892429758502) (lf 3227927) (lf 3227927))) (node (node (lf 94569074278532) (lf 8486511165991677591580) (lf 94569074278532) (lf 94569074278532)) (node (lf 12175328519691929477130) (lf 1144037459110920244) (lf 12175328519691929477130) (lf 12175328519691929477130)) (node (lf 15839297700) (lf 7305631303900850290696) (lf 15839297700) (lf 15839297700)) (node (lf 3342673) (lf 8781650092559614853200) (lf 3342673) (lf 3342673)))) (node (node (node (lf 80999653353768227677749252) (lf 1080949679992307723) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 131954281685164) (lf 1035945568885194792) (lf 131954281685164) (lf 131954281685164)) (node (lf 14698602707) (lf 9371900858127027437632) (lf 14698602707) (lf 14698602707)) (node (lf 17114718439) (lf 7969741114352389636108) (lf 17114718439) (lf 17114718439))) (node (node (lf 10256777044239291965446) (lf 963886874261880843) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12953575607) (lf 8633977040986658373676) (lf 12953575607) (lf 12953575607)) (node (lf 12691900407449987498056) (lf 9372026963314640552008) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 1720444884563509310) (lf 7453232287984164061210) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 990879889489084564) (lf 963856087936040988) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 127008023060679) (lf 1053947873035026484) (lf 127008023060679) (lf 127008023060679)) (node (lf 17114603743) (lf 8486511200076538052698) (lf 17114603743) (lf 17114603743)) (node (lf 3227943) (lf 909828291207708714) (lf 3227943) (lf 3227943))) (node (node (lf 22542605918217) (lf 954857684640038952) (lf 22542605918217) (lf 22542605918217)) (node (lf 1495239061920104460) (lf 8486367065097252634678) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1108012517094375590) (lf 8781397851398063046664) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3162463))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 26940786647049) (lf 1116987273641295912) (lf 26940786647049) (lf 26940786647049)) (node (lf 121509793849541) (lf 8043681236124437119030) (lf 121509793849541) (lf 121509793849541)) (node (lf 7584145449) (lf 855785093397463048) (lf 7584145449) (lf 7584145449))) (node (node (lf 112710479093893) (lf 116553870016523) (lf 112710479093893) (lf 112710479093893)) (node (lf 3691405331) (lf 1008926169741606952) (lf 3691405331) (lf 3691405331)) (node (lf 8043744303020015894674) (lf 8855401031261475225664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 62129856716849) (lf 828759097855049740) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782145171) (lf 1144030862041055243) (lf 118209782145171) (lf 118209782145171)) (node (lf 1581121) (lf 7896125292435443646508) (lf 1581121) (lf 1581121)) (node (lf 14564384981) (lf 8043744298613848326220) (lf 14564384981) (lf 14564384981)) (node (lf 140203773386943) (lf 972878684917268506) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 2214846487) (lf 1080949679992504348) (lf 2214846487) (lf 2214846487)) (node (lf 1035945575462789314) (lf 954873077803057204) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1144037465621479638) (lf 9150621008329054142554) (lf 1144037465621479638) (lf 1144037465621479638)) (node (lf 3244331) (lf 936849889374634032) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3211631) (lf 1597587) (lf 1597587)) (node (lf 24741897609229) (lf 900819985864507432) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898083468) (lf 8486466144289054965814) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1630361895557480490) (lf 7969930263337716285448) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 2214731789) (lf 1053936877918584843) (lf 2214731789) (lf 2214731789)) (node (lf 101717107957927) (lf 1117024657037197352) (lf 101717107957927) (lf 101717107957927)) (node (lf 972894631594852500) (lf 9371981922920320254016) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 1666396739890462770) (lf 6125012668180596998164) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14564139157) (lf 1080987063388209163) (lf 14564139157) (lf 14564139157)) (node (lf 13356277955) (lf 8043744281021662281772) (lf 13356277955) (lf 13356277955)) (node (lf 9150593986187843240136) (lf 9372062994310682837068) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3482023) (lf 7674737335355692335136) (lf 3482023) (lf 3482023))) (node (node (lf 10625756950164884652048) (lf 8633941003393546321948) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 48933166948361) (lf 1117004865827602484) (lf 48933166948361) (lf 48933166948361)) (node (lf 123709890896033) (lf 9371999958209550696550) (lf 123709890896033) (lf 123709890896033)) (node (lf 3522881) (lf 936859785516154954) (lf 3522881) (lf 3522881)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 3288719403) (lf 1053947873035026472) (lf 3288719403) (lf 3288719403)) (node (lf 62128917192777) (lf 9150639002936354357302) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941677) (lf 7674512144379207122956) (lf 1941677) (lf 1941677))) (node (node (lf 10403094675) (lf 131948911951883) (lf 10403094675) (lf 10403094675)) (node (lf 9076653869361651826838) (lf 7084369473998944649260) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804250415303) (lf 9150539933640156676168) (lf 135804250415303) (lf 135804250415303)) (node (lf 7986798679) (lf 7305604289999667413014) (lf 7986798679) (lf 7986798679))) (node (node (lf 120407060603027) (lf 900805692213231644) (lf 120407060603027) (lf 120407060603027)) (node (lf 11953868501719538221060) (lf 9371954890327439704108) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 999919527894007962) (lf 9371954912317672259668) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3211535) (lf 936849888569327652) (lf 3211535) (lf 3211535))) (node (node (lf 12013854883) (lf 8043744272225569259548) (lf 12013854883) (lf 12013854883)) (node (lf 972891882211819716) (lf 1144031961552699444) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 15504007363) (lf 5903624711100845686792) (lf 15504007363) (lf 15504007363)) (node (lf 3342667) (lf 8191327254005001420868) (lf 3342667) (lf 3342667)))) (node (node (node (lf 9740205152083120300038) (lf 774704900767711243) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 62126769446957) (lf 1035940071326973992) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728595) (lf 8265060184905422045248) (lf 1728595) (lf 1728595)) (node (lf 13503584177088541540398) (lf 8781343810401557757964) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 14295408787) (lf 981894675969933323) (lf 14295408787) (lf 14295408787)) (node (lf 532525) (lf 8486367059599694495788) (lf 532525) (lf 532525)) (node (lf 48934106603593) (lf 8855446071655795523656) (lf 48934106603593) (lf 48934106603593)) (node (lf 16712122584) (lf 7969903249436533407766) (lf 16712122584) (lf 16712122584))) (node (node (lf 88521223397525) (lf 8043555121041219354652) (lf 88521223397525) (lf 88521223397525)) (node (lf 14295801989) (lf 1053942375476805684) (lf 14295801989) (lf 14295801989)) (node (lf 69825498701911) (lf 8634085150467459645526) (lf 69825498701911) (lf 69825498701911)) (node (lf 3244315) (lf 1071957877524906022) (lf 3244315) (lf 3244315))) (node (node (lf 88858040197222780681601030) (lf 9150620974244193681436) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 129207314784459) (lf 1080992560946430004) (lf 129207314784459) (lf 129207314784459)) (node (lf 7449927719) (lf 828752500516749320) (lf 7449927719) (lf 7449927719)) (lf 3490133)))) (node (node (node (node (lf 286727) (lf 3490145) (lf 286727) (lf 286727)) (node (lf 1400875) (lf 109955995041832) (lf 1400875) (lf 1400875)) (node (lf 130305886871693) (lf 8855337975369133785142) (lf 130305886871693) (lf 130305886871693)) (node (lf 8121098313) (lf 1071957875511640072) (lf 8121098313) (lf 8121098313))) (node (node (lf 112161729912964) (lf 126450682626059) (lf 112161729912964) (lf 112161729912964)) (node (lf 1466531) (lf 1144034160575987752) (lf 1466531) (lf 1466531)) (node (lf 1531272257522516036) (lf 8486484164185122619456) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 132507191877809) (lf 972878683977744396) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14563860629) (lf 1053959967663112203) (lf 14563860629) (lf 14563860629)) (node (lf 1441187619047604256) (lf 8633995055385167888428) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 14564384969) (lf 9371909871923351961676) (lf 14564384969) (lf 14564384969)) (node (lf 140203706269886) (lf 828753601639006240) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 4228112411) (lf 7379517370382741323804) (lf 4228112411) (lf 4228112411)) (node (lf 4899528773) (lf 1035937872303685684) (lf 4899528773) (lf 4899528773)) (node (lf 53332689952801) (lf 9372026973210245202010) (lf 53332689952801) (lf 53332689952801)) (node (lf 3211569) (lf 891817192172601406) (lf 3211569) (lf 3211569)))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 97318390292645) (lf 1008906378532012072) (lf 97318390292645) (lf 97318390292645)) (node (lf 1958097) (lf 8265123229802647207990) (lf 1958097) (lf 1958097)) (node (lf 1071986469458690250) (lf 5534689831825006821388) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 5435957257) (lf 1144008871808172039) (lf 5435957257) (lf 5435957257)) (node (lf 101717107859607) (lf 864785690750517292) (lf 101717107859607) (lf 101717107859607)) (node (lf 52232775721031) (lf 9372026958916594040896) (lf 52232775721031) (lf 52232775721031)) (node (lf 1859795) (lf 6125039689778361270292) (lf 1859795) (lf 1859795))) (node (node (lf 14564139145) (lf 1080990361923141643) (lf 14564139145) (lf 14564139145)) (node (lf 13624729795) (lf 9150548925446248644652) (lf 13624729795) (lf 13624729795)) (node (lf 1558297154224275482) (lf 8634040113371674230868) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3178761) (lf 6494001601647080685604) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454621) (lf 7896107269240841109532) (lf 123708011454621) (lf 123708011454621)) (node (lf 5436416009) (lf 1008922871206674484) (lf 5436416009) (lf 5436416009)) (node (lf 1013431976714698912) (lf 9150666053121420951658) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3227973) (lf 1071971072872398928) (lf 3227973) (lf 3227973)))) (node (node (node (lf 13221666949) (lf 3539321) (lf 13221666949) (lf 13221666949)) (node (lf 3154468903) (lf 918844280247222312) (lf 3154468903) (lf 3154468903)) (node (lf 12396716473473078722576) (lf 7527172407557188288576) (lf 12396716473473078722576) (lf 12396716473473078722576)) (node (lf 69826572574827) (lf 5682272791614206427148) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 12013723795) (lf 963870381587218443) (lf 12013723795) (lf 12013723795)) (node (lf 16711622839) (lf 8043600165833586163756) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 8486466154184659615816) (lf 135804653068487) (lf 135804653068487)) (node (lf 16712130791) (lf 7010483406417541988374) (lf 16712130791) (lf 16712130791))) (node (node (lf 1286173) (lf 981870486713860124) (lf 1286173) (lf 1286173)) (node (lf 117111747289283) (lf 8855491092258906521644) (lf 117111747289283) (lf 117111747289283)) (node (lf 14832853149) (lf 9371981933915436531796) (lf 14832853149) (lf 14832853149)) (node (lf 3326223) (lf 828755801064947750) (lf 3326223) (lf 3326223))) (node (node (lf 8338730055520019054755) (lf 9150548916650155622428) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 972891882211819656) (lf 1080983764853276724) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15906660549) (lf 7305586267904576503816) (lf 15906660549) (lf 15906660549)) (node (lf 3457357) (lf 8191327255104513048646) (lf 3457357) (lf 3457357)))) (node (node (node (lf 221195) (lf 918820090991050763) (lf 221195) (lf 221195)) (node (lf 91882494649641645491191824) (lf 1008922871206674472) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933395) (lf 7896161332227578953792) (lf 5704933395) (lf 5704933395)) (node (lf 16175194347) (lf 7305631306099873546252) (lf 16175194347) (lf 16175194347))) (node (node (lf 14295408773) (lf 963882476215304203) (lf 14295408773) (lf 14295408773)) (node (lf 368669) (lf 9371810775139363586092) (lf 368669) (lf 368669)) (node (lf 66526426882121) (lf 8855473093253559795784) (lf 66526426882121) (lf 66526426882121)) (node (lf 16711876792) (lf 828750302701420570) (lf 16711876792) (lf 16711876792))) (node (node (lf 121506572230805) (lf 8855211860285916020764) (lf 121506572230805) (lf 121506572230805)) (node (lf 12027664485213765386246) (lf 900825483422728244) (lf 12027664485213765386246) (lf 12027664485213765386246)) (node (lf 12913288357932669026334) (lf 8855473100950141190230) (lf 12913288357932669026334) (lf 12913288357932669026334)) (node (lf 3178785) (lf 7969885243834116915238) (lf 3178785) (lf 3178785))) (node (node (lf 127005875298467) (lf 9150666010240467468316) (lf 127005875298467) (lf 127005875298467)) (node (lf 1679437) (lf 1144046255204073524) (lf 1679437) (lf 1679437)) (node (lf 108203214782563297027211302) (lf 8781388844198808289288) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (lf 3178841)))) (node (node (node (node (lf 286739) (lf 3228009) (lf 286739) (lf 286739)) (node (lf 11611234467) (lf 119852807651368) (lf 11611234467) (lf 11611234467)) (node (lf 130306155323533) (lf 8855355989767643299894) (lf 130306155323533) (lf 130306155323533)) (node (lf 1621357445350228008) (lf 8191210127429340741640) (lf 1621357445350228008) (lf 1621357445350228008))) (node (node (lf 253969) (lf 900814488306286603) (lf 253969) (lf 253969)) (node (lf 1499191) (lf 1117015860944044072) (lf 1499191) (lf 1499191)) (node (lf 119311307530437) (lf 9371927879724791709760) (lf 119311307530437) (lf 119311307530437)) (node (lf 132507124760752) (lf 7969876222341210996748) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 12416376969) (lf 1008926169741606923) (lf 12416376969) (lf 12416376969)) (node (lf 869299194036617376) (lf 7896161321232462676012) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101272277) (lf 8486511192379956658252) (lf 15101272277) (lf 15101272277)) (node (lf 3195139) (lf 7305703374689027883040) (lf 3195139) (lf 3195139))) (node (node (lf 6375858207) (lf 8855256896282189807644) (lf 6375858207) (lf 6375858207)) (node (lf 44535120453641) (lf 1144024264971190324) (lf 44535120453641) (lf 44535120453641)) (node (lf 1585320401457250336) (lf 9150621011627589025888) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3375413) (lf 1071961177267748926) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1409392645) (lf 3482023) (lf 1409392645) (lf 1409392645)) (node (lf 97318390243469) (lf 1144014369366392872) (lf 97318390243469) (lf 97318390243469)) (node (lf 1827015) (lf 9150566945342316298294) (lf 1827015) (lf 1827015)) (node (lf 16175177963) (lf 6124985642184786214924) (lf 16175177963) (lf 16175177963))) (node (node (lf 1204243) (lf 112155286732811) (lf 1204243) (lf 1204243)) (node (lf 105015642841239) (lf 963864884029063212) (lf 105015642841239) (lf 105015642841239)) (node (lf 52232641372183) (lf 8265060189303468556360) (lf 52232641372183) (lf 52232641372183)) (node (lf 2023543) (lf 828753600833699860) (lf 2023543) (lf 2023543))) (node (node (lf 972878684649324680) (lf 1117021358502264843) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 15235375299) (lf 8634058105779951190060) (lf 15235375299) (lf 15235375299)) (node (lf 121510733373595) (lf 8265123246295321624660) (lf 121510733373595) (lf 121510733373595)) (node (lf 3293449) (lf 8191102056431446442020) (lf 3293449) (lf 3293449))) (node (node (lf 2617548835) (lf 9150485866255372320796) (lf 2617548835) (lf 2617548835)) (node (lf 110514274869385) (lf 1117009263874179124) (lf 110514274869385) (lf 110514274869385)) (node (lf 7181492323) (lf 5460866824533992112136) (lf 7181492323) (lf 7181492323)) (node (lf 3211591) (lf 7305793463174249873470) (lf 3211591) (lf 3211591)))) (node (node (node (lf 188423) (lf 3359103) (lf 188423) (lf 188423)) (node (lf 7449468967) (lf 1008916274136809512) (lf 7449468967) (lf 7449468967)) (node (lf 15101206729) (lf 8265042170506912530496) (lf 15101206729) (lf 15101206729)) (node (lf 69826572574767) (lf 6125012663782550487052) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 7748434236364146507923) (lf 1080963973643681803) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12819259547) (lf 9150404810258172526636) (lf 12819259547) (lf 12819259547)) (node (lf 9076798002144061571270) (lf 9371909869724328706120) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17114783959) (lf 7674638250666331865110) (lf 17114783959) (lf 17114783959))) (node (node (lf 15944730714125) (lf 1116978477548240924) (lf 15944730714125) (lf 15944730714125)) (node (lf 13758963909) (lf 9372026947921477763116) (lf 13758963909) (lf 13758963909)) (node (lf 14832804045) (lf 9150666041026793046100) (lf 14832804045) (lf 14832804045)) (node (lf 3277077) (lf 8191147093527231856678) (lf 3277077) (lf 3277077))) (node (node (lf 10773096719422698307588) (lf 8855419025868775440412) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 58829979607107) (lf 1053965465221333044) (lf 58829979607107) (lf 58829979607107)) (node (lf 15839543460) (lf 6125039683181291503624) (lf 15839543460) (lf 15839543460)) (node (lf 3244369) (lf 8191327257303536304202) (lf 3244369) (lf 3244369)))) (node (node (node (lf 42333143965709) (lf 1008892084880637963) (lf 42333143965709) (lf 42333143965709)) (node (lf 16107577516) (lf 1144030862041055272) (lf 16107577516) (lf 16107577516)) (node (lf 14698586323) (lf 8634031095177303195712) (lf 14698586323) (lf 14698586323)) (node (lf 140203773485287) (lf 7969732107153134878732) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 47832447049751) (lf 1080976068271767563) (lf 47832447049751) (lf 47832447049751)) (node (lf 69823350956063) (lf 8043681230626878980140) (lf 69823350956063) (lf 69823350956063)) (node (lf 66526963769417) (lf 9150639012831959007304) (lf 66526963769417) (lf 66526963769417)) (node (lf 69826438225983) (lf 7969714100451206758426) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682637) (lf 900805692213329948) (lf 121506840682637) (lf 121506840682637)) (node (lf 118210990497987) (lf 981890277923356724) (lf 118210990497987) (lf 118210990497987)) (node (lf 140202833862875) (lf 9150666042126304673878) (lf 140202833862875) (lf 140202833862875)) (node (lf 3326241) (lf 8191327237512327004198) (lf 3326241) (lf 3326241))) (node (node (lf 15436529831) (lf 864785690750451752) (lf 15436529831) (lf 15436529831)) (node (lf 44535388872717) (lf 7896071254737473241142) (lf 44535388872717) (lf 44535388872717)) (node (lf 1108016365720846534) (lf 7674593206973476683784) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3441003) (lf 1204357) (lf 1204357)) (node (lf 128654404575394) (lf 131948911951912) (lf 128654404575394) (lf 128654404575394)) (node (lf 8117504253868195217548) (lf 8855392018564662329398) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 61030076604459) (lf 7969876220142187741192) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 385031) (lf 981879282806915079) (lf 385031) (lf 385031)) (node (lf 11437512784544503578662) (lf 1144040757645852712) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 119311307415701) (lf 9371954901322555981888) (lf 119311307415701) (lf 119311307415701)) (node (lf 974899) (lf 8781559983183671934988) (lf 974899) (lf 974899))) (node (node (lf 12416458901) (lf 1117012562409111563) (lf 12416458901) (lf 12416458901)) (node (lf 106115221553312) (lf 8634031084182186917932) (lf 106115221553312) (lf 106115221553312)) (node (lf 136904298930377) (lf 9371981929517390020684) (lf 136904298930377) (lf 136904298930377)) (node (lf 3285391) (lf 7969849211738563002400) (lf 3285391) (lf 3285391))) (node (node (lf 53328528777233) (lf 7822284264148849655836) (lf 53328528777233) (lf 53328528777233)) (node (lf 48933703852101) (lf 1008918473160097844) (lf 48933703852101) (lf 48933703852101)) (node (lf 123710025179345) (lf 9372026976508780085344) (lf 123710025179345) (lf 123710025179345)) (node (lf 3424567) (lf 936857586492899398) (lf 3424567) (lf 3424567)))) (node (node (node (lf 9463472261) (lf 3506547) (lf 9463472261) (lf 9463472261)) (node (lf 792728653582860428) (lf 963875879145439272) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 53331750395977) (lf 9371954895824997842998) (lf 53331750395977) (lf 53331750395977)) (node (lf 1974509) (lf 7010429357724455305228) (lf 1974509) (lf 1974509))) (node (node (lf 5570207763) (lf 123151745187851) (lf 5570207763) (lf 5570207763)) (node (lf 7010591510958326464662) (lf 1053936877918650412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 103367511405016791359471638) (lf 7896161336625625464904) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 8121147447) (lf 7674755343157132083220) (lf 8121147447) (lf 8121147447))) (node (node (lf 10404098780955983101962) (lf 774704900767809564) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412161093) (lf 8486511174787770613804) (lf 46734412161093) (lf 46734412161093)) (node (lf 999920078253867210) (lf 8486511196778003169364) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3244301) (lf 7305703376888051138596) (lf 3244301) (lf 3244301))) (node (node (lf 11476967587) (lf 7896161312436369653788) (lf 11476967587) (lf 11476967587)) (node (lf 119311039013061) (lf 1035945568885194804) (lf 119311039013061) (lf 119311039013061)) (node (lf 1925347) (lf 6124949611188743929864) (lf 1925347) (lf 1925347)) (node (lf 3342663) (lf 7674737355146901635140) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740061023700435124228) (lf 3473791) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 62125695688745) (lf 1117002666804314152) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 9150485886046581620800) (lf 132505178579145) (lf 132505178579145)) (node (lf 13503584177088541573222) (lf 7305604284502109274124) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801122309) (lf 1035933474257109003) (lf 46732801122309) (lf 46732801122309)) (node (lf 12752142490) (lf 7822284272944942678060) (lf 12752142490) (lf 12752142490)) (node (lf 9076798002144061472918) (lf 9150566955237920948296) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16577650871) (lf 999900282413105174) (lf 16577650871) (lf 16577650871))) (node (node (lf 2214830101) (lf 7084324429206577840156) (lf 2214830101) (lf 2214830101)) (node (lf 13490495621) (lf 918834384642424884) (lf 13490495621) (lf 13490495621)) (node (lf 1826911) (lf 8486484176279750525014) (lf 1826911) (lf 1826911)) (node (lf 3277079) (lf 909828290939273254) (lf 3277079) (lf 3277079))) (node (node (lf 1368103) (lf 8855446047466539712540) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 1053968763756265524) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1892455) (lf 7674566185375712411656) (lf 1892455) (lf 1892455)) (node (lf 3375445) (lf 8781650096957661364312) (lf 3375445) (lf 3375445)))) (node (node (node (lf 81000833945388945089052676) (lf 1116978477548142603) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1466419) (lf 1053959967663112232) (lf 1466419) (lf 1466419)) (node (lf 14430134467) (lf 8043744292016778559552) (lf 14430134467) (lf 14430134467)) (node (lf 1144046262788374758) (lf 8191102043237306908684) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 84023517546408279781031942) (lf 981901273039798283) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 17114341567) (lf 8855337969871575646252) (lf 17114341567) (lf 17114341567)) (node (lf 12691900407449987481672) (lf 9372062992111659581512) (lf 12691900407449987481672) (lf 12691900407449987481672)) (node (lf 1720444884026638398) (lf 7453250302382673575962) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 990879889489084556) (lf 981870486713958428) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14430036163) (lf 1080969471201902644) (lf 14430036163) (lf 14430036163)) (node (lf 14967070935) (lf 8855446081551400173658) (lf 14967070935) (lf 14967070935)) (node (lf 3260711) (lf 972878685991010346) (lf 3260711) (lf 3260711))) (node (node (lf 2751782949) (lf 981879282806915112) (lf 2751782949) (lf 2751782949)) (node (lf 1495237412451287052) (lf 8633941017687197483062) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1108016365720617126) (lf 828759097586614280) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3244383))))) (node (node (node (node (node (lf 155653) (lf 3408225) (lf 155653) (lf 155653)) (node (lf 3288670245) (lf 1144008871808172072) (lf 3288670245) (lf 3288670245)) (node (lf 130305886871749) (lf 8265042165009354391606) (lf 130305886871749) (lf 130305886871749)) (node (lf 8121016393) (lf 891813890416492552) (lf 8121016393) (lf 8121016393))) (node (node (lf 112711552966797) (lf 117653515862027) (lf 112711552966797) (lf 112711552966797)) (node (lf 1499315) (lf 1035947767908483112) (lf 1499315) (lf 1499315)) (node (lf 1744981) (lf 9150548936441364922432) (lf 1744981) (lf 1744981)) (node (lf 7583965233) (lf 7969786150348663422988) (lf 7583965233) (lf 7583965233))) (node (node (lf 117659959222418) (lf 981902372551442443) (lf 117659959222418) (lf 117659959222418)) (node (lf 4362592289) (lf 8043699245025388494892) (lf 4362592289) (lf 4362592289)) (node (lf 123709622509769) (lf 8265105227498765598796) (lf 123709622509769) (lf 123709622509769)) (node (lf 140204243271902) (lf 999900282681540634) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 4228128799) (lf 1116978477548339228) (lf 4228128799) (lf 4228128799)) (node (lf 1646665) (lf 963880277192015924) (lf 1646665) (lf 1646665)) (node (lf 1843297) (lf 9371981937213971415130) (lf 1843297) (lf 1843297)) (node (lf 3309867) (lf 972878686393663536) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597603) (lf 3244399) (lf 1597603) (lf 1597603)) (node (lf 3020251149) (lf 954863182198259752) (lf 3020251149) (lf 3020251149)) (node (lf 1712331) (lf 8855401025763917086774) (lf 1712331) (lf 1712331)) (node (lf 13355938164155175485482) (lf 8191291192222633558024) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5435957261) (lf 1080958476085461003) (lf 5435957261) (lf 5435957261)) (node (lf 105015777091751) (lf 1144046255204073512) (lf 105015777091751) (lf 105015777091751)) (node (lf 990909030104334484) (lf 8855491103254022799424) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 2023651) (lf 828747003763834900) (lf 2023651) (lf 2023651))) (node (node (lf 12416458889) (lf 1117015860944044043) (lf 12416458889) (lf 12416458889)) (node (lf 13624713411) (lf 8265105209906579554348) (lf 13624713411) (lf 13624713411)) (node (lf 1794139) (lf 8043744303011894837332) (lf 1794139) (lf 1794139)) (node (lf 3514795) (lf 7969885240535582031904) (lf 3514795) (lf 3514795))) (node (node (lf 10625756967207516225552) (lf 8855301932278463594524) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4899512329) (lf 1144026463994478644) (lf 4899512329) (lf 4899512329)) (node (lf 123709622460577) (lf 9150666050922397696102) (lf 123709622460577) (lf 123709622460577)) (node (lf 3547567) (lf 972888582535184458) (lf 3547567) (lf 3547567)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 3288719399) (lf 1080969471201902632) (lf 3288719399) (lf 3288719399)) (node (lf 12396644407632368042000) (lf 9371999931821271629878) (lf 12396644407632368042000) (lf 12396644407632368042000)) (node (lf 15906480301) (lf 7969660049559096819724) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013707411) (lf 136347495333899) (lf 12013707411) (lf 12013707411)) (node (lf 9076653868811560468630) (lf 7379517379178834346028) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 119311441649815) (lf 9371900862525073948744) (lf 119311441649815) (lf 119311441649815)) (node (lf 7986798647) (lf 7674539171474529533974) (lf 7986798647) (lf 7986798647))) (node (node (lf 14698127515) (lf 918820090991149084) (lf 14698127515) (lf 14698127515)) (node (lf 112713432342723) (lf 8634112148975479734316) (lf 112713432342723) (lf 112713432342723)) (node (lf 15101305051) (lf 8634112170965712289876) (lf 15101305051) (lf 15101305051)) (node (lf 3244303) (lf 972878685588357156) (lf 3244303) (lf 3244303))) (node (node (lf 15235080355) (lf 8265105201110486532124) (lf 15235080355) (lf 15235080355)) (node (lf 7969930299079227113608) (lf 1008926169741606964) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15504007331) (lf 7010429355525432049672) (lf 15504007331) (lf 15504007331)) (node (lf 3375437) (lf 7969930297422576746566) (lf 3375437) (lf 3375437)))) (node (node (node (lf 13490004101) (lf 85765396856843) (lf 13490004101) (lf 13490004101)) (node (lf 62126769446953) (lf 1080976068271767592) (lf 62126769446953) (lf 62126769446953)) (node (lf 5839167571) (lf 8486421113790339317824) (lf 5839167571) (lf 5839167571)) (node (lf 13503584176538450182190) (lf 6051252709085342334988) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 117108525670547) (lf 1008916274136809483) (lf 117108525670547) (lf 117108525670547)) (node (lf 532509) (lf 8633941012189639344172) (lf 532509) (lf 532509)) (node (lf 66526426882133) (lf 9150593976835685220424) (lf 66526426882133) (lf 66526426882133)) (node (lf 16712122552) (lf 8191264178321450680342) (lf 16712122552) (lf 16712122552))) (node (node (lf 88521223397517) (lf 8264916049926136627228) (lf 88521223397517) (lf 88521223397517)) (node (lf 7822338331541218279556) (lf 1080963973643681844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69825498701855) (lf 8855446079352376918102) (lf 69825498701855) (lf 69825498701855)) (node (lf 3277083) (lf 7305766428382346068006) (lf 3277083) (lf 3277083))) (node (node (lf 88859811084653856798556166) (lf 9371981903129110954012) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14698504387) (lf 1117021358502264884) (lf 14698504387) (lf 14698504387)) (node (lf 6912794663) (lf 7305649318299359805448) (lf 6912794663) (lf 6912794663)) (lf 3359063)))) (node (node (node (node (lf 155659) (lf 3514795) (lf 155659) (lf 155659)) (node (lf 10994466657705893576714) (lf 112155286732840) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301381) (lf 9150485880549023481910) (lf 121510062301381) (lf 121510062301381)) (node (lf 8121098281) (lf 7231979435594699227144) (lf 8121098281) (lf 8121098281))) (node (node (lf 112161730035853) (lf 139646432772107) (lf 112161730035853) (lf 112161730035853)) (node (lf 1466515) (lf 1035951066443415592) (lf 1466515) (lf 1466515)) (node (lf 1531272257522515988) (lf 8634058116775067467840) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 132507124990160) (lf 1071957875780075532) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10805764233) (lf 1080981565829988363) (lf 10805764233) (lf 10805764233)) (node (lf 106115691389105) (lf 8855355984270085161004) (lf 106115691389105) (lf 106115691389105)) (node (lf 16711885015) (lf 8265123241897275113548) (lf 16711885015) (lf 16711885015)) (node (lf 1148553160883421374) (lf 7305658338692754096160) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 6375596059) (lf 7896026204447548293148) (lf 6375596059) (lf 6375596059)) (node (lf 40136939708425) (lf 1053952271081603124) (lf 40136939708425) (lf 40136939708425)) (node (lf 53332287299617) (lf 9372063002007264231514) (lf 53332287299617) (lf 53332287299617)) (node (lf 3244337) (lf 936853188446388286) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1409359877) (lf 3375473) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292621) (lf 1035927976698888232) (lf 97318390292621) (lf 97318390292621)) (node (lf 1663175) (lf 8486484158687564480566) (lf 1663175) (lf 1663175)) (node (lf 1071986469458690218) (lf 5682263784414951669772) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 3288604689) (lf 1144008871808172043) (lf 3288604689) (lf 3288604689)) (node (lf 135802102669479) (lf 900814488306352172) (lf 135802102669479) (lf 135802102669479)) (node (lf 52232775720983) (lf 9372062987713613070400) (lf 52232775720983) (lf 52232775720983)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763))) (node (node (lf 828750302433935496) (lf 1117019159478976523) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 14161600707) (lf 9371909854331165917228) (lf 14161600707) (lf 14161600707)) (node (lf 1558297154224209946) (lf 8855401042256591503444) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3211529) (lf 828753601907441700) (lf 3211529) (lf 3211529))) (node (node (lf 15101075617) (lf 8265042150715703230492) (lf 15101075617) (lf 15101075617)) (node (lf 5973286921) (lf 1035944469373550644) (lf 5973286921) (lf 5973286921)) (node (lf 1013431976446263456) (lf 9372026982006338224234) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3260741) (lf 999917876880851032) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13221798021) (lf 3187075) (lf 13221798021) (lf 13221798021)) (node (lf 4228243499) (lf 954873077803057192) (lf 4228243499) (lf 4228243499)) (node (lf 14027432137) (lf 7822320312737077985344) (lf 14027432137) (lf 14027432137)) (node (lf 62129856929839) (lf 828744804203675660) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 14161207443) (lf 981884780365135883) (lf 14161207443) (lf 14161207443)) (node (lf 16711688377) (lf 8264961094718503436332) (lf 16711688377) (lf 16711688377)) (node (lf 122609976533143) (lf 8634040106774604464200) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130775) (lf 7674566193072293806102) (lf 16712130775) (lf 16712130775))) (node (node (lf 18143888236565) (lf 1008892084880736284) (lf 18143888236565) (lf 18143888236565)) (node (lf 13758931139) (lf 9150638997438796218412) (lf 13758931139) (lf 13758931139)) (node (lf 15101305045) (lf 8855491114249139077204) (lf 15101305045) (lf 15101305045)) (node (lf 3178773) (lf 828759099599880230) (lf 3178773) (lf 3178773))) (node (node (lf 1351717) (lf 9371909845535072895004) (lf 1351717) (lf 1351717)) (node (lf 972891882211803272) (lf 1117012562409111604) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15235326117) (lf 8191029983444245594120) (lf 15235326117) (lf 15235326117)) (node (lf 3490125) (lf 8781650087062056714310) (lf 3490125) (lf 3490125)))) (node (node (node (lf 352267) (lf 954848888546885643) (lf 352267) (lf 352267)) (node (lf 91882494649641645491159056) (lf 1035944469373550632) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 6107619411) (lf 8043735284817523802176) (lf 6107619411) (lf 6107619411)) (node (lf 140203907735783) (lf 7453205258689818394636) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 117108525670533) (lf 981896874993221643) (lf 117108525670533) (lf 117108525670533)) (node (lf 1564735) (lf 7527172396562072010796) (lf 1564735) (lf 1564735)) (node (lf 53332287332425) (lf 9150620998433449492552) (lf 53332287332425) (lf 53332287332425)) (node (lf 1941725) (lf 7010483408616565243930) (lf 1941725) (lf 1941725))) (node (node (lf 121506572230797) (lf 9150359765465805717532) (lf 121506572230797) (lf 121506572230797)) (node (lf 12027736542807803314182) (lf 918839882200645684) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 12913288357932668993566) (lf 9150621006130030886998) (lf 12913288357932668993566) (lf 12913288357932668993566)) (node (lf 3211553) (lf 8191246172719034187814) (lf 3211553) (lf 3211553))) (node (node (lf 12215181474) (lf 9372026939125384740892) (lf 12215181474) (lf 12215181474)) (node (lf 44535388921925) (lf 1144050653250650164) (lf 44535388921925) (lf 44535388921925)) (node (lf 131407143526567) (lf 6494001586253917896712) (lf 131407143526567) (lf 131407143526567)) (lf 3277145)))) (node (node (node (node (lf 548883) (lf 3309929) (lf 548883) (lf 548883)) (node (lf 129204227498147) (lf 123151745187880) (lf 129204227498147) (lf 129204227498147)) (node (lf 121509793800333) (lf 9150503894947532996662) (lf 121509793800333) (lf 121509793800333)) (node (lf 1621361843396739112) (lf 8781505937789120135176) (lf 1621361843396739112) (lf 1621361843396739112))) (node (node (lf 385041) (lf 918828887084204039) (lf 385041) (lf 385041)) (node (lf 30239992635415) (lf 1053968763756265512) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307530389) (lf 8486511185782886891584) (lf 119311307530389) (lf 119311307530389)) (node (lf 132506990543024) (lf 7674755338759085572108) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 14563860617) (lf 1035947767908483083) (lf 14563860617) (lf 14563860617)) (node (lf 106115624272048) (lf 8043735273822407524396) (lf 106115624272048) (lf 106115624272048)) (node (lf 136903762026697) (lf 9150593979034708475980) (lf 136903762026697) (lf 136903762026697)) (node (lf 3227907) (lf 891813892027105312) (lf 3227907) (lf 3227907))) (node (node (lf 1318945) (lf 9150404801462079504412) (lf 1318945) (lf 1318945)) (node (lf 5973286983) (lf 954875276826345524) (lf 5973286983) (lf 5973286983)) (node (lf 1585320401054597152) (lf 9371981940512506298464) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3391797) (lf 891820490707484740) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3359091) (lf 4630618117) (lf 4630618117)) (node (lf 130304007577765) (lf 900825483422728232) (lf 130304007577765) (lf 130304007577765)) (node (lf 1958087) (lf 8486511180285328752694) (lf 1958087) (lf 1958087)) (node (lf 1941739) (lf 6272559594774731063308) (lf 1941739) (lf 1941739))) (node (node (lf 1543675923) (lf 116553870114827) (lf 1543675923) (lf 1543675923)) (node (lf 100617327796375) (lf 981879282806980652) (lf 100617327796375) (lf 100617327796375)) (node (lf 65426780905495) (lf 8486421118188385828936) (lf 65426780905495) (lf 65426780905495)) (node (lf 8523817079) (lf 7010510426915794632724) (lf 8523817079) (lf 8523817079))) (node (node (lf 972878685320429704) (lf 1117024657037197323) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 8338874188302428700867) (lf 8855419034664868462636) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 122610245066907) (lf 8486484175180238897236) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326217) (lf 8781397866791225835556) (lf 3326217) (lf 3326217))) (node (node (lf 2885984291) (lf 9371846795140289593372) (lf 2885984291) (lf 2885984291)) (node (lf 119311039013063) (lf 1144030862041055284) (lf 119311039013063) (lf 119311039013063)) (node (lf 7181459523) (lf 5682227753418909384712) (lf 7181459523) (lf 7181459523)) (node (lf 3227975) (lf 7674737351848366751806) (lf 3227975) (lf 3227975)))) (node (node (node (lf 319495) (lf 3383707) (lf 319495) (lf 319495)) (node (lf 7449600047) (lf 1035937872303685672) (lf 7449600047) (lf 7449600047)) (node (lf 16174948553) (lf 8486403099391829803072) (lf 16174948553) (lf 16174948553)) (node (lf 69826438324327) (lf 6272586616372495335436) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1220629) (lf 1116992771199516683) (lf 1220629) (lf 1220629)) (node (lf 12819194011) (lf 9371765739143089799212) (lf 12819194011) (lf 12819194011)) (node (lf 8191327264458147414166) (lf 8265123239698251857992) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 17114783927) (lf 909828289865531414) (lf 17114783927) (lf 17114783927))) (node (node (lf 1946378261) (lf 1144000075715117084) (lf 1946378261) (lf 1946378261)) (node (lf 112713432342661) (lf 9372062976718496792620) (lf 112713432342661) (lf 112713432342661)) (node (lf 14832803997) (lf 9372026969911710318676) (lf 14832803997) (lf 14832803997)) (node (lf 3162391) (lf 855785095410728998) (lf 3162391) (lf 3162391))) (node (node (lf 11611185315) (lf 9150566931048665137180) (lf 11611185315) (lf 11611185315)) (node (lf 12175256454401242972170) (lf 1080987063388209204) (lf 12175256454401242972170) (lf 12175256454401242972170)) (node (lf 15168209060) (lf 828750301493461000) (lf 15168209060) (lf 15168209060)) (node (lf 3260753) (lf 8191327260602071187536) (lf 3260753) (lf 3260753)))) (node (node (node (lf 42334217707533) (lf 1035913683047514123) (lf 42334217707533) (lf 42334217707533)) (node (lf 131954281685164) (lf 981902372551442472) (lf 131954281685164) (lf 131954281685164)) (node (lf 14295916739) (lf 8855392024062220468288) (lf 14295916739) (lf 14295916739)) (node (lf 16040943847) (lf 6494001588452941152268) (lf 16040943847) (lf 16040943847))) (node (node (lf 10256632915856606773254) (lf 1117004865827602443) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 69823216672815) (lf 8265042159511796252716) (lf 69823216672815) (lf 69823216672815)) (node (lf 12691792317210438565960) (lf 9371999941716876279880) (lf 12691792317210438565960) (lf 12691792317210438565960)) (node (lf 1720444884563640414) (lf 7453223280784909303834) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 121506572181645) (lf 918820090991247388) (lf 121506572181645) (lf 121506572181645)) (node (lf 14430052551) (lf 1008911876090232884) (lf 14430052551) (lf 14430052551)) (node (lf 15101321431) (lf 9372026971011221946454) (lf 15101321431) (lf 15101321431)) (node (lf 3227941) (lf 8781650069469870669862) (lf 3227941) (lf 3227941))) (node (node (lf 126456052375714) (lf 900814488306286632) (lf 126456052375714) (lf 126456052375714)) (node (lf 1495239061920104516) (lf 8043645207327418089526) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1108016365720846502) (lf 7969741112153366380552) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3473755)))) (node (node (node (node (lf 1335429) (lf 3457387) (lf 1335429) (lf 1335429)) (node (lf 1417261) (lf 136347495333928) (lf 1417261) (lf 1417261)) (node (lf 8707800064226900869260) (lf 9150539923744552026166) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1630363545429098570) (lf 7674737322161552801800) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 385055) (lf 981879282806915083) (lf 385055) (lf 385055)) (node (lf 11437512784544503578646) (lf 1080992560946429992) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 121510330671253) (lf 8634112159970596012096) (lf 121510330671253) (lf 121510330671253)) (node (lf 811091) (lf 828744804740546580) (lf 811091) (lf 811091))) (node (node (lf 14563942549) (lf 1144034160575987723) (lf 14563942549) (lf 14563942549)) (node (lf 4765294659) (lf 8855392013067104190508) (lf 4765294659) (lf 4765294659)) (node (lf 15101272265) (lf 9150639015030982262860) (lf 15101272265) (lf 15101272265)) (node (lf 3318163) (lf 7305793446681575456800) (lf 3318163) (lf 3318163))) (node (node (lf 53330676293661) (lf 7896071240443822080028) (lf 53330676293661) (lf 53330676293661)) (node (lf 5436416069) (lf 1035940071326974004) (lf 5436416069) (lf 5436416069)) (node (lf 123710025113761) (lf 9372063005305799114848) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522871) (lf 972886383511928902) (lf 3522871) (lf 3522871)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 1062946280693907620) (lf 981890277923356712) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 62127843418185) (lf 8855473083357955145782) (lf 62127843418185) (lf 62127843418185)) (node (lf 16175177933) (lf 7231790286609372577804) (lf 16175177933) (lf 16175177933))) (node (node (lf 1812127763) (lf 126450682724363) (lf 1812127763) (lf 1812127763)) (node (lf 9076653869361651925158) (lf 1080958476085526572) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 119311441748167) (lf 8265096218100487585864) (lf 119311441748167) (lf 119311441748167)) (node (lf 8523800679) (lf 5903651740395191353366) (lf 8523800679) (lf 8523800679))) (node (node (lf 85232590831888008332066826) (lf 85765396955164) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 46734412128261) (lf 8634085127377715462188) (lf 46734412128261) (lf 46734412128261)) (node (lf 999920078253867162) (lf 8634085149367948017748) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3260685) (lf 7969786163542802956324) (lf 3260685) (lf 3260685))) (node (node (lf 12013838499) (lf 8265096193911231774748) (lf 12013838499) (lf 12013838499)) (node (lf 114912455598217) (lf 1053959967663112244) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859779) (lf 6493884492663606050824) (lf 1859779) (lf 1859779)) (node (lf 3162443) (lf 7969885260326791331908) (lf 3162443) (lf 3162443)))) (node (node (node (lf 9740205138888510980100) (lf 3506559) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 62126769446959) (lf 1144024264971190312) (lf 62126769446959) (lf 62126769446959)) (node (lf 132506252353741) (lf 9371846814931498893376) (lf 132506252353741) (lf 132506252353741)) (node (lf 110621361578709332567834670) (lf 7453178237092054122508) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 10182836931262867980292) (lf 1080969471201902603) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12752076954) (lf 7896071249239915102252) (lf 12752076954) (lf 12752076954)) (node (lf 9076798001593970114710) (lf 9371927884122838220872) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2039929) (lf 1071957876451164182) (lf 2039929) (lf 2039929))) (node (node (lf 2214830093) (lf 7379472334386467536924) (lf 2214830093) (lf 2214830093)) (node (lf 14295867589) (lf 954863182198259764) (lf 14295867589) (lf 14295867589)) (node (lf 53332690034775) (lf 8855419057754612645974) (lf 53332690034775) (lf 53332690034775)) (node (lf 3326231) (lf 936849888703545382) (lf 3326231) (lf 3326231))) (node (node (lf 30239321546787) (lf 9150593952646429409308) (lf 30239321546787) (lf 30239321546787)) (node (lf 14698520779) (lf 1080990361923141684) (lf 14698520779) (lf 14698520779)) (node (lf 7449927779) (lf 8191075019440519381000) (lf 7449927779) (lf 7449927779)) (lf 3391829))) (node (node (node (lf 81000834017446539126980612) (lf 1144000075715018763) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3691421747) (lf 1080981565829988392) (lf 3691421747) (lf 3691421747)) (node (lf 14430134419) (lf 8265105220901695832128) (lf 14430134419) (lf 14430134419)) (node (lf 1974385) (lf 828755799320117260) (lf 1974385) (lf 1974385))) (node (node (lf 12282159251) (lf 1035944469373550603) (lf 12282159251) (lf 12282159251)) (node (lf 140200686117047) (lf 9150485875051465343020) (lf 140200686117047) (lf 140200686117047)) (node (lf 123709622509781) (lf 7896161338824648720460) (lf 123709622509781) (lf 123709622509781)) (node (lf 140204310388959) (lf 828759098794573850) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 990878240020267148) (lf 1008892084880834588) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15503777987) (lf 1116998268757737524) (lf 15503777987) (lf 15503777987)) (node (lf 140202699612375) (lf 9150593986731289870426) (lf 140202699612375) (lf 140202699612375)) (node (lf 3309863) (lf 8781505956480817807402) (lf 3309863) (lf 3309863))) (node (node (lf 26940786663433) (lf 1008900880973791272) (lf 26940786663433) (lf 26940786663433)) (node (lf 1495239061920055308) (lf 8855301946572114755638) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 9076870067985174806694) (lf 7305703361494888349704) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3277151))))) (node (node (node (node (node (lf 286725) (lf 3440993) (lf 286725) (lf 286725)) (node (lf 2751766537) (lf 100059182432296) (lf 2751766537) (lf 2751766537)) (node (lf 112713566560397) (lf 8486403093894271664182) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121016361) (lf 936849886690279432) (lf 8121016361) (lf 8121016361))) (node (node (lf 94568470126724) (lf 119852807553035) (lf 94568470126724) (lf 94568470126724)) (node (lf 12282388643) (lf 1080983764853276712) (lf 12282388643) (lf 12282388643)) (node (lf 46734814781461) (lf 9371909865326282195008) (lf 46734814781461) (lf 46734814781461)) (node (lf 1657386792661942320) (lf 855785093665898508) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805764245) (lf 1008923970718318603) (lf 10805764245) (lf 10805764245)) (node (lf 35738356162593) (lf 8265060173910305767468) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101272279) (lf 8486466156383682871372) (lf 15101272279) (lf 15101272279)) (node (lf 140204243271870) (lf 7969876230037792391194) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 6375612447) (lf 1144000075715215388) (lf 6375612447) (lf 6375612447)) (node (lf 44535120453701) (lf 981894675969933364) (lf 44535120453701) (lf 44535120453701)) (node (lf 53332690018385) (lf 9150639022727563657306) (lf 53332690018385) (lf 53332690018385)) (node (lf 3391789) (lf 999900284157935664) (lf 3391789) (lf 3391789)))) (node (node (node (lf 106663500726404) (lf 3285391) (lf 106663500726404) (lf 106663500726404)) (node (lf 26941055082509) (lf 963870381587218472) (lf 26941055082509) (lf 26941055082509)) (node (lf 1712327) (lf 9150548930943806783542) (lf 1712327) (lf 1712327)) (node (lf 131407411765419) (lf 8781587002582412951560) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 2214731785) (lf 1116987273641295879) (lf 2214731785) (lf 2214731785)) (node (lf 105015777091735) (lf 1144050653250650152) (lf 105015777091735) (lf 105015777091735)) (node (lf 990910679573102740) (lf 9150639008433912496192) (lf 990910679573102740) (lf 990910679573102740)) (node (lf 2023635) (lf 7305604288900155785236) (lf 2023635) (lf 2023635))) (node (node (lf 14563942537) (lf 1144037459110920203) (lf 14563942537) (lf 14563942537)) (node (lf 14161584323) (lf 8486466138791496826924) (lf 14161584323) (lf 14161584323)) (node (lf 52232909840411) (lf 8265105231896812109908) (lf 52232909840411) (lf 52232909840411)) (node (lf 3547567) (lf 8191264183819008819232) (lf 3547567) (lf 3547567))) (node (node (lf 12953329821) (lf 9150449837458353291292) (lf 12953329821) (lf 12953329821)) (node (lf 5973352521) (lf 963886874261880884) (lf 5973352521) (lf 5973352521)) (node (lf 1013431976714764496) (lf 9372026979807314968678) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3178821) (lf 972891881070067792) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 4228259887) (lf 1116998268757737512) (lf 4228259887) (lf 4228259887)) (node (lf 12396716465226405969936) (lf 9150666024534118629430) (lf 12396716465226405969936) (lf 12396716465226405969936)) (node (lf 1957999) (lf 8191020978444014092300) (lf 1957999) (lf 1957999))) (node (node (lf 14161191059) (lf 139646432870407) (lf 14161191059) (lf 14161191059)) (node (lf 12953526455) (lf 7527091331768779194412) (lf 12953526455) (lf 12953526455)) (node (lf 122609976631495) (lf 8043744296414825070664) (lf 122609976631495) (lf 122609976631495)) (node (lf 7986667575) (lf 6272613643467817746454) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 954848888546983964) (lf 14698111123) (lf 14698111123)) (node (lf 117111478853827) (lf 8855473077860397006892) (lf 117111478853827) (lf 117111478853827)) (node (lf 14832853205) (lf 8855473099850629562452) (lf 14832853205) (lf 14832853205)) (node (lf 3260687) (lf 999900283352629284) (lf 3260687) (lf 3260687))) (node (node (lf 12013887651) (lf 8486466129995403804700) (lf 12013887651) (lf 12013887651)) (node (lf 936859236700815496) (lf 1035947767908483124) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 15772442819) (lf 8191020976244990836744) (lf 15772442819) (lf 15772442819)) (node (lf 3391821) (lf 8191291226307494019142) (lf 3391821) (lf 3391821)))) (node (node (node (lf 13422895236) (lf 864776894657298443) (lf 13422895236) (lf 13422895236)) (node (lf 91880723694654925561987088) (lf 1117004865827602472) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 6107603027) (lf 8855355995265201438784) (lf 6107603027) (lf 6107603027)) (node (lf 132507192090855) (lf 6125039685380314759180) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 10537312389) (lf 1035937872303685643) (lf 10537312389) (lf 10537312389)) (node (lf 434221) (lf 8855301941074556616748) (lf 434221) (lf 434221)) (node (lf 53332287348809) (lf 9371954905720602493000) (lf 53332287348809) (lf 53332287348809)) (node (lf 136905708208312) (lf 6051252716781923729434) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 121506840682651) (lf 8486276978811053899804) (lf 121506840682651) (lf 121506840682651)) (node (lf 1630279) (lf 1116992771199516724) (lf 1630279) (lf 1630279)) (node (lf 69825364451415) (lf 9150593984532266614870) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326235) (lf 8191210143922015158310) (lf 3326235) (lf 3326235))) (node (node (lf 88859811120685952419553286) (lf 9150638988642703196188) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 129207314768067) (lf 1144042956669141044) (lf 129207314768067) (lf 129207314768067)) (node (lf 61029808365639) (lf 7674584199774221926408) (lf 61029808365639) (lf 61029808365639)) (lf 3424599)))) (node (node (node (node (lf 286731) (lf 3424615) (lf 286731) (lf 286731)) (node (lf 90068884478223274941366282) (lf 116553870114856) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 130306155323589) (lf 9371846809433940754486) (lf 130306155323589) (lf 130306155323589)) (node (lf 7583899689) (lf 7305766411889671651336) (lf 7583899689) (lf 7583899689))) (node (node (lf 918828892453707908) (lf 94561490010123) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 3557187605) (lf 1053965465221333032) (lf 3557187605) (lf 3557187605)) (node (lf 1531270608053633044) (lf 8855419045659984740416) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 132507124990128) (lf 7453340366678639755276) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 12416458903) (lf 1117010363385823243) (lf 12416458903) (lf 12416458903)) (node (lf 106115691323553) (lf 9150503889449974857772) (lf 106115691323553) (lf 106115691323553)) (node (lf 123709622493385) (lf 8855419052257054507084) (lf 123709622493385) (lf 123709622493385)) (node (lf 3162371) (lf 7674593220167616217120) (lf 3162371) (lf 3162371))) (node (node (lf 4228112407) (lf 8043600157037493141532) (lf 4228112407) (lf 4228112407)) (node (lf 48933703852103) (lf 1080973869248479284) (lf 48933703852103) (lf 48933703852103)) (node (lf 1585320401457315920) (lf 8634112177562782056544) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3309873) (lf 972881985465417790) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483101701) (lf 3408241) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 1080963973643681832) (lf 95119232770189) (lf 95119232770189)) (node (lf 1827019) (lf 8634058111277509328950) (lf 1827019) (lf 1827019)) (node (lf 1071986469458493610) (lf 5903624713299868942348) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5436088337) (lf 105557411659787) (lf 5436088337) (lf 5436088337)) (node (lf 135802102669463) (lf 918828887084269612) (lf 135802102669463) (lf 135802102669463)) (node (lf 48934106488855) (lf 7896125307828606435400) (lf 48934106488855) (lf 48934106488855)) (node (lf 1728691) (lf 7305631310497920057364) (lf 1728691) (lf 1728691))) (node (node (lf 972865490509791368) (lf 1144040757645852683) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 15235342531) (lf 8265123224305089069100) (lf 15235342531) (lf 15235342531)) (node (lf 1558295504352788506) (lf 9150548947436481200212) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3227913) (lf 7305658340891777351716) (lf 3227913) (lf 3227913))) (node (node (lf 123158188531868) (lf 8486403079600620503068) (lf 123158188531868) (lf 123158188531868)) (node (lf 114912455614661) (lf 1053958868151468084) (lf 114912455614661) (lf 114912455614661)) (node (lf 1013430876934635680) (lf 9372063010803357253738) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3342661) (lf 1071975470918910040) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7231862348606289805445) (lf 3219847) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7449468971) (lf 963880277192015912) (lf 7449468971) (lf 7449468971)) (node (lf 15101206733) (lf 7896107289032050409536) (lf 15101206733) (lf 15101206733)) (node (lf 69826572574823) (lf 7969669056758351577100) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 12013756563) (lf 1008906378532012043) (lf 12013756563) (lf 12013756563)) (node (lf 136352328261814) (lf 8633895976193365557292) (lf 136352328261814) (lf 136352328261814)) (node (lf 135804653068439) (lf 8855401035659521736776) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130743) (lf 828753600967917590) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888236557) (lf 1035913683047612444) (lf 18143888236557) (lf 18143888236557)) (node (lf 14295802051) (lf 9371999926323713490988) (lf 14295802051) (lf 14295802051)) (node (lf 15101305037) (lf 9150639019429028773972) (lf 15101305037) (lf 15101305037)) (node (lf 3195157) (lf 7305703377987562766374) (lf 3195157) (lf 3195157))) (node (node (lf 29139809902627) (lf 8265123215508996046876) (lf 29139809902627) (lf 29139809902627)) (node (lf 1663051) (lf 1144034160575987764) (lf 1663051) (lf 1663051)) (node (lf 15906414757) (lf 5903651732698609958920) (lf 15906414757) (lf 15906414757)) (node (lf 3178833) (lf 7969930299621600002122) (lf 3178833) (lf 3178833)))) (node (node (node (lf 614411) (lf 963856087935844363) (lf 614411) (lf 614411)) (node (lf 132504104607917) (lf 1080980466318344232) (lf 132504104607917) (lf 132504104607917)) (node (lf 5839151123) (lf 8265096213702441074752) (lf 5839151123) (lf 5839151123)) (node (lf 16175194343) (lf 7969714092754625363980) (lf 16175194343) (lf 16175194343))) (node (node (lf 954848892909928580) (lf 1035940071326973963) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 35738356211759) (lf 7822320301741961707564) (lf 35738356211759) (lf 35738356211759)) (node (lf 66526963769429) (lf 9371981927318366765128) (lf 66526963769429) (lf 66526963769429)) (node (lf 1933532) (lf 7305631313796454940698) (lf 1933532) (lf 1933532))) (node (node (lf 88521223348365) (lf 9371720694350722990108) (lf 88521223348365) (lf 88521223348365)) (node (lf 12027736550504451858438) (lf 954868679756480564) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 123710025195735) (lf 9371981935014948159574) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244321) (lf 7969930279830390702118) (lf 3244321) (lf 3244321))) (node (node (lf 15436406946) (lf 9372062967922403770396) (lf 15436406946) (lf 15436406946)) (node (lf 44535388921869) (lf 7379562420672666271798) (lf 44535388921869) (lf 44535388921869)) (node (lf 135805726941351) (lf 828753600028393480) (lf 135805726941351) (lf 135805726941351)) (lf 3359067)))) (node (node (node (node (lf 548899) (lf 3359083) (lf 548899) (lf 548899)) (node (lf 15772000427) (lf 126450682724392) (lf 15772000427) (lf 15772000427)) (node (lf 130305886822541) (lf 8043735279319965663286) (lf 130305886822541) (lf 130305886822541)) (node (lf 1925227) (lf 7305793433487435923464) (lf 1925227) (lf 1925227))) (node (node (lf 253963) (lf 918828887084204043) (lf 253963) (lf 253963)) (node (lf 34638307581975) (lf 1080990361923141672) (lf 34638307581975) (lf 34638307581975)) (node (lf 121510599237829) (lf 8855446067257749012544) (lf 121510599237829) (lf 121510599237829)) (node (lf 974947) (lf 7969903243938975268876) (lf 974947) (lf 974947))) (node (node (lf 14564139159) (lf 1053962166686400523) (lf 14564139159) (lf 14564139159)) (node (lf 106115624272032) (lf 8265096202707324796972) (lf 106115624272032) (lf 106115624272032)) (node (lf 14564368585) (lf 8855473095452583051340) (lf 14564368585) (lf 14564368585)) (node (lf 3252619) (lf 936849888300892192) (lf 3252619) (lf 3252619))) (node (node (lf 53328528793629) (lf 7379562406379015110684) (lf 53328528793629) (lf 53328528793629)) (node (lf 48933166964745) (lf 963882476215304244) (lf 48933166964745) (lf 48933166964745)) (node (lf 123710025212113) (lf 9150639026026098540640) (lf 123710025212113) (lf 123710025212113)) (node (lf 3359031) (lf 936856486981271620) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630683653) (lf 3391859) (lf 4630683653) (lf 4630683653)) (node (lf 130304007577741) (lf 918839882200645672) (lf 130304007577741) (lf 130304007577741)) (node (lf 1958111) (lf 8855446061760190873654) (lf 1958111) (lf 1958111)) (node (lf 15906726093) (lf 6493920523659648335884) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 117653515960331) (lf 1812111379) (lf 1812111379)) (node (lf 105015642742935) (lf 1008900880973856812) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038939215151174) (lf 9150503904843137646664) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 8121147495) (lf 8191120062033862934548) (lf 8121147495) (lf 8121147495))) (node (node (lf 972878685320413320) (lf 1144046255204073483) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 1613893) (lf 9150566939844758159404) (lf 1613893) (lf 1613893)) (node (lf 122610245001371) (lf 8855419056655101018196) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178765) (lf 7969759141945038684196) (lf 3178765) (lf 3178765))) (node (node (lf 2886000675) (lf 9150503880653881835548) (lf 2886000675) (lf 2886000675)) (node (lf 114912455614601) (lf 981902372551442484) (lf 114912455614601) (lf 114912455614601)) (node (lf 7181459491) (lf 5903588682303826657288) (lf 7181459491) (lf 7181459491)) (node (lf 3260743) (lf 8781541996272953114686) (lf 3260743) (lf 3260743)))) (node (node (node (lf 581639) (lf 3408255) (lf 581639) (lf 581639)) (node (lf 1450033) (lf 1053952271081603112) (lf 1450033) (lf 1450033)) (node (lf 16175079633) (lf 8633977051981774651456) (lf 16175079633) (lf 16175079633)) (node (lf 61030076833839) (lf 828747003226963980) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 46732801122323) (lf 1144014369366392843) (lf 46732801122323) (lf 46732801122323)) (node (lf 12013887643) (lf 7379562415175108132908) (lf 12013887643) (lf 12013887643)) (node (lf 9076798002144061571222) (lf 8486484168583169130568) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16577781975) (lf 936849887629803542) (lf 16577781975) (lf 16577781975))) (node (node (lf 1946378253) (lf 774704901304713244) (lf 1946378253) (lf 1946378253)) (node (lf 14295834821) (lf 864791188308672564) (lf 14295834821) (lf 14295834821)) (node (lf 14832738461) (lf 9372062998708729348180) (lf 14832738461) (lf 14832738461)) (node (lf 3211543) (lf 882806693175001126) (lf 3211543) (lf 3211543))) (node (node (lf 11611185285) (lf 9371927859933582409756) (lf 11611185285) (lf 11611185285)) (node (lf 12175328511995280900106) (lf 1117015860944044084) (lf 12175328511995280900106) (lf 12175328511995280900106)) (node (lf 129757540286628) (lf 7231844327605877866504) (lf 129757540286628) (lf 129757540286628)) (node (lf 3293521) (lf 8781623070961850581072) (lf 3293521) (lf 3293521)))) (node (node (node (lf 42334217805837) (lf 1053928081825431563) (lf 42334217805837) (lf 42334217805837)) (node (lf 16107700401) (lf 1008923970718318632) (lf 16107700401) (lf 16107700401)) (node (lf 14295916691) (lf 9150539929242110165056) (lf 14295916691) (lf 14295916691)) (node (lf 17114718443) (lf 828753600296828940) (lf 17114718443) (lf 17114718443))) (node (node (lf 10256777031044682629126) (lf 1144026463994478603) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11732417495893667069982) (lf 8486403088396713525292) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 12691900403601495457864) (lf 9150666034429723279432) (lf 12691900403601495457864) (lf 12691900403601495457864)) (node (lf 1720444884563640382) (lf 828753601236353050) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 720662262378037388) (lf 954848888547082268) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 15503794375) (lf 1035933474257109044) (lf 15503794375) (lf 15503794375)) (node (lf 140202833862871) (lf 9372062999808240975958) (lf 140202833862871) (lf 140202833862871)) (node (lf 3162407) (lf 7969786166841337839658) (lf 3162407) (lf 3162407))) (node (node (lf 26940786663461) (lf 918828887084204072) (lf 26940786663461) (lf 26940786663461)) (node (lf 12248998395249496195084) (lf 8265006136212335362102) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 1071983720075411622) (lf 8191102041038283653128) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3490139)))) (node (node (node (node (lf 1597573) (lf 3506539) (lf 1597573) (lf 1597573)) (node (lf 26941055131685) (lf 139646432870440) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132620) (lf 8043744286519220420662) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1630363545429098538) (lf 7969885227341442498568) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9961448981879765155846) (lf 1008900880973791243) (lf 9961448981879765155846) (lf 9961448981879765155846)) (node (lf 11437512780695877238806) (lf 1117021358502264872) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 990910679573217476) (lf 8855473088855513284672) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 811059) (lf 7674521155976508391444) (lf 811059) (lf 811059))) (node (node (lf 12416360585) (lf 1035951066443415563) (lf 12416360585) (lf 12416360585)) (node (lf 5033730115) (lf 9150539918246993887276) (lf 5033730115) (lf 5033730115)) (node (lf 16711950553) (lf 9150666036628746534988) (lf 16711950553) (lf 16711950553)) (node (lf 3350935) (lf 7969876233336327274528) (lf 3350935) (lf 3350935))) (node (node (lf 53330676293649) (lf 8043645193033766928412) (lf 53330676293649) (lf 53330676293649)) (node (lf 44535120437257) (lf 1053954470104891444) (lf 44535120437257) (lf 44535120437257)) (node (lf 123709890961617) (lf 8855491124144743727206) (lf 123709890961617) (lf 123709890961617)) (node (lf 3244351) (lf 999907981276201030) (lf 3244351) (lf 3244351)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 1008911876090232872) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 62128917192781) (lf 9150620988537844842550) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175177901) (lf 7305577262904345001996) (lf 16175177901) (lf 16175177901))) (node (node (lf 5570224147) (lf 128649974415367) (lf 5570224147) (lf 5570224147)) (node (lf 9076653869361651925142) (lf 1116987273641361452) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 122610110881991) (lf 8486457146985404858440) (lf 122610110881991) (lf 122610110881991)) (node (lf 8523800663) (lf 828747003898052630) (lf 8523800663) (lf 8523800663))) (node (node (lf 10404368998033136959498) (lf 819740897712603164) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 97926090784102505085681668) (lf 8855446056262632734764) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 999920078253801626) (lf 8855446078252865290324) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3326221) (lf 8781442902787499622436) (lf 3326221) (lf 3326221))) (node (node (lf 15235063971) (lf 8855392004271011168284) (lf 15235063971) (lf 15235063971)) (node (lf 119310502109321) (lf 1080981565829988404) (lf 119310502109321) (lf 119310502109321)) (node (lf 1859747) (lf 8190984947447971807240) (lf 1859747) (lf 1859747)) (node (lf 3195211) (lf 7969903274725300846660) (lf 3195211) (lf 3195211)))) (node (node (node (lf 79791760605864921497911300) (lf 3539327) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 35737416605737) (lf 954875276826345512) (lf 35737416605737) (lf 35737416605737)) (node (lf 132506252353737) (lf 7822338327135587500096) (lf 132506252353737) (lf 132506252353737)) (node (lf 13503521126143666995246) (lf 7674539165976971395084) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 10182981046450943836164) (lf 1116998268757737483) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 11946770586) (lf 8043645201829859950636) (lf 11946770586) (lf 11946770586)) (node (lf 1777753) (lf 8486511190180933402696) (lf 1777753) (lf 1777753)) (node (lf 206716307161176) (lf 7305766419586253045782) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 1946329101) (lf 7822194192156302082076) (lf 1946329101) (lf 1946329101)) (node (lf 117111747289221) (lf 981884780365135924) (lf 117111747289221) (lf 117111747289221)) (node (lf 69825498701915) (lf 9150566962934502342742) (lf 69825498701915) (lf 69825498701915)) (node (lf 3162395) (lf 972878685722574886) (lf 3162395) (lf 3162395))) (node (node (lf 56628540153895) (lf 9371954881531346681884) (lf 56628540153895) (lf 56628540153895)) (node (lf 120410282221763) (lf 1117019159478976564) (lf 120410282221763) (lf 120410282221763)) (node (lf 6913024071) (lf 6125057697579801018376) (lf 6913024071) (lf 6913024071)) (lf 3424597))) (node (node (node (lf 81000834017453136196747268) (lf 3489988619) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 3557187619) (lf 1117010363385823272) (lf 3557187619) (lf 3557187619)) (node (lf 14698569923) (lf 8486466149786613104704) (lf 14698569923) (lf 14698569923)) (node (lf 7584211025) (lf 7453250294686092181516) (lf 7584211025) (lf 7584211025))) (node (node (lf 14429642899) (lf 1080980466318344203) (lf 14429642899) (lf 14429642899)) (node (lf 17114325175) (lf 9371846803936382615596) (lf 17114325175) (lf 17114325175)) (node (lf 119311441764553) (lf 8265096220299510841420) (lf 119311441764553) (lf 119311441764553)) (node (lf 140204310388927) (lf 7453277323980437848090) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 990879889489035404) (lf 1035913683047710748) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 127008023044291) (lf 1144019866924613684) (lf 127008023044291) (lf 127008023044291)) (node (lf 17114587355) (lf 9371954915616207143002) (lf 17114587355) (lf 17114587355)) (node (lf 3326247) (lf 891813893100847152) (lf 3326247) (lf 3326247))) (node (node (lf 3288670247) (lf 1053936877918584872) (lf 3288670247) (lf 3288670247)) (node (lf 114912724082885) (lf 9150449851752004452406) (lf 114912724082885) (lf 114912724082885)) (node (lf 8121098343) (lf 8191147077034557440008) (lf 8121098343) (lf 8121098343)) (lf 3318163))))))
set_option maxRecDepth 524288 in
private def p37307 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x7920f3c05503cd03ee02980fa81ef014c07b40f980a603e207ac05301e90f5603783d487b301bc1ec407b80d201ea413c43f07e90846036821087b701bc1ed4821908a20e2407c845101d1f9e42287e68f3721143cd47c790a21f1a3c3c8510f0d1da642887688e2b20f438a4813907a204a3bac83d0ee91d4641e8750901b2134870470f909a1c3a3dec84d10411e9642687bc8f471e943d1480b901a202a3fbc80d0fed1fa640687e88fc720343f147cd901a1f3240ec8331039204641988108f9720cc3e5471990aa1c6240bc855102d1e863d0882a90031e8440047d98f421f623d7c7a10f5d1ffe3ff8828902b1ffc40a47fd904e1ff23f6c8270fd91dc641387708e27213c38947a9909e1ea2351c83b0d451c6641a86a280331c6400c47158e2a0062389c71300311c3e3878018a12302f40299090a227060488951198d9641b288bc6cb0dc544563b781a0a22701ac05b814d0275171e2e38026a2231904377510f8a12443636686e2a217191420c479fa1321e7a884c6690e151f0e3d087c28ebf21343af5107816a03d2882c0fd01a51d1e01f8066813f1d1c04f51038a3a16ba84ad09500f9440606e8753904e1d4a3acc1a706351d16028809f00a21d1441e875921ce03d287fc45f0d2943f61e88a50a1f71ec4395471f80a201bc38f90eca1f31d843d950f78f661efe42787be8e83014404f8741109a1cac02f8007210543d602890f4a12f027c84b80f6a1eb0174004836aa1e72a5c54e8655154943c61cf84448e2f02a438b50ed80a20c8487650ef80a243b61c9836ca1d7027c3a2872f00bd1d2e3a5809ea1d3014407b50e7852607b2872c58b09b5438e39787d28e2f08241cc80510e2d43863a0809ea107420c0f2483790a220dc35150df8e5e1e3286ec05100620e9402e50db860e09b286cc58b0895435e1818276a1ab42643b147858ffe1e123d5c83d0f551eee3d087baa12b425404f50d3808a08bc868c1bb03b11d0e3a1809e89b7027c22584db0e81424e0dc9092a19f012485550cd80a2028403c805d21971cbc39d50c988da157429550c788ce122a106c06d0419431684c876ea1870b1c15f50c184de076285fc7d90f421cfa85ec23304e1429611990a4a17706b42d7471d8e3a1f6285cc107062d1c9639287e2a05f40bc2c850b790ae1fc642887f0a16b1644859d02f0dbd210e42288428e931d2404f50b18fd2203442e47dd90a21f72857c6bf0ac61be2856c3bb0d29214e42a885320c942ae0dc81d8a15306dc2f481e88ef320f43bc50a78ede1cbe41e872e8f17014c04f909701f51e063c0878b04d11ce64278738a0ff41fc13450a5808a021a851c84f0f0142860d5831aa12b1d0442687368efb00ec0434777807600f40be471f8f761c7604f871f0e951c463bb877d0e221c7439587b921291ed63a2809e8e2f027c3a087450e221c5c39587b5212b425402f509f907a1ed284ec77d0ffe1ee284dc32109660dc23c5c84f0f151c6e38d809ea13320f43ac50978eb220f43a2471b8e361d1a3c7c71d0f1d4256004836c8eab21343aa507d80b6027c83e872aa1270a940f64765904e1d923adc7b10ed51c6e38d875b01e942460c480f4a11f21343bb4761909e1d823d8c84d0f6142363b581a28ef71d6c413877aa1171d54426872aa1131db43a7c84f0e9d42060569080a10f1c743be508590ae20664288818a1071df404f871d0e914206133907f813e1e2483ec84d0e8141ee0218086a0f306e40f64831837207ba391c723106141de00f802503b13ff60208ffca0eb1ad4839c4df0dbd41c63368706a0df1b6c1638101050e0afa1a8c3510f3b154c24f47278e4e1e720e2c1c3038a1ac2836c5150dc541ae24690698fc61b7c392c72510911ca63948852a0cf040416050658d6a1be23cac8510f291ca6394883f0dbd418e221858ea0c31b0c1b484b6a0bf1b3c16486e6a0bb1ad436f505ba022009a82cc59108ca201c82bc7df0919415636086f88f2f21543cb50538b1e1f744288804a0a303a40bc504f88e2140c826c55501d21282825c4390d194126233848ca08f152437750458d9a1434371504384fa077c14d483990721a8a3efc8450fbd41063648706a07f1f6c3f7c8550fdd40f60d585ae8e431c843cd829ca0771a8c3f98845107140e625b87db0fcb21543f2503785b60b74145821aa06b18dc2a483e3083140ce4298855105940c62c7902f90862114403502d8ba240ae376849ea0531b04178829aa04f18344fa502589c6408e232848aa043006c0118364a03f06f40dd82dea03b0b7c80dc1bb0435406617d82daa02f405c71183911c3d405e1d383951c390006004800500020e3c257836b01ee40563db9013904e1d6a808c1bd037e1ac2807c4370d1940362a7841ea0171a9435584d68dd31b2c3745009804603ba3fcc84d0ff1401e28d86eaa00b191437750038d921b9a800c7b109b721343e744d589b61a9c26a45a38b461bba7ffc5970ddd3ff61de80669ff719147fcc5570ddd3fde1e886209feb19147f9c54f0ddd3fc61e8852e9fdf1bdc41f8fed90aa214a7f5c0d102913fa60f685f89a5b34b469f84e51ac934b627484ef1a593f9e35d86de88ef11d423b80269fcb07040fa4fe38aba11b42944fe19fc213a42758c529fc3313c2798c7c9fbf321464c84e718b53f7621e84431a29) (ReplayFast.packedGroup 6 0x478642086de8ed31524888416188f2156c06a806b00d21da40b0887523bf152c8eec1450a79476e40288070fba210c24686990dbd476607684a4a37716fc2de8026a36b05fc2118195087216528d9c4730a75236e353853a917b476437791d9236a46cc3fa881d0f961fcc42188bd123e01bc034806d0c6a1904321892911de228431183f905d60b8c34b843910ea236c0d5919d237616ba8ecc8bd23b2247a8dac8bd123e46d48ecc551238546d68d987f5103a191c8eb8929236a1bba8ebc06f00da18828e9c52f122946ce8d988bd123e475c8e986a722b5474e8d988bd123e475c8dc86ef23a618fc48a88a10a7a0bac0a28874a3af01ac037855b0ae615dc48a890908da14c28ddc6c909be1b7c49651b3925622f448f91b900de01a403691d3122a15cc8d988ef237614ec35387050c8e19dc49486210856207c2d387cd07f210f428e88e6a37722f448f85732375222e306888aa37710c438586ef0c8646ec45051b3917a247c2b991b307ba14ea8d9c3dd117a247c2b986a70e0a191c23191d711fa01bc03690cd12521884215881b0b4e1f7c26f848b066e46cc20c51d7917a247c495847323ae1b24496860b11ce143c1ab849ea3af22f448f857308e614ec8eac4310e09474e45e891f237201ac037919b0a5a14bc47e855b08c611b448486d309fa134c21385a6a37301ac03785450a9a46e28e8c06b00de15542a591b9922a466c47e51af84de0c628d1c2170c5922f68d786ef235e468c035806f117a207c3e687f723a22454296919b0ab623f4384855510ea0b948dc51d180de01a42a5854910ea23bc17282eb237e0fe446d88a1125610e48e3c26f0d2922f68e38929234601bc03686210c8e22f438351cf824605e28e6c5bb0ba5471e8e391af0ddd472610b82d8917b22f417091b8a38f46bc035806f00d2472443a85550a96155c8e388fd122a23bc495919b0cd21fd43e5904b07f147268e491cb85ca236a8e4d1a305f61c1c334892b238e470e8e18874a38f01ac03785550a96155c47e891511de466c8df91c58f961fd28e1c2e9117947061378690a35f46bc8dec92b0c7e46c28d7d1a3235e46f28dfc06f00d246b28dec06f00da190c31a88a112521884323870723770b8c8dcc2fb11b546de49491b58c7246c28d7c06f00d2207c3e691af236719148d8c8a123570b9c45e51a99086206a8d1d1a30dda1b4c48486c9125a13a435986a900d601bc03491a911b640648d58915028a21d436f88410f8e18ec49582eb114219148d7c8ef235b10fc1fc51ab89d2469a8d4c6d312121b2449684e90daa234435486a700de3f9c42087f11fc624541728875028a14f4380c70105b5468e36989090d9224b427486d511a201bc8d188db1fce21043f88fe3122a1bbc2a582e510e9468e36989090d9224b427486b30d5201ac8d18915234f43248d2d19f0fe5468e48490190dde05142a3887511fa119436f88410fba12348d0c0d91179467e42186dea33b0bec383519b88ce14ba8ccc0550f72427c84387b5001e07928cbc06f1019465600d81d8a32715242a05133834244cc03c5191808e02228c7c7390f654636190839923170db487d805ea313014c259909b202a03ea8c3c03300a6028c8c2882b0eaa1cda8c2c15900f10bde123830705ed460e2e0862aa30315440bf517f80620e341b6917da1f601728bdc5450a9e052400d8088a2f300ec04451778af611e429d51758c8a10828b9c5351fd545c633f85e10cbd45be3698706a2db14742d6516b80f244cc0d1516988f215142b7853aa25f18d4897420f843e06d4107459f8b3e1bba8b3c02b029e01ea8b2c5c90b8d458e2a986eea2c31554377432f865e0cb4358515f86520d9286dc471093d08de11b90daa2bb20843f985289dab043476a515b8ce21c128acc30f04e1455e2338528a2ab0b9c06e51538da615dc384515180560e7c1f9914f80ba432e865807aa29b16ec2e8462f8c6619a4317514b849e1ed28a4c63d0ddd451e0c5813aa28b0c0414282dea28709dc31f823ea28308d4897513f8ee2006289ec58d088944ee18e836aa27303040825137809a0d9289ac1a300f644ce39c876ca2630ae415986b0a25f16ec318512d8ea21cea895c3a90b1a018c85381a2a24b1d4439c9124a2530fcc03d51278056016a892c0dd05ce01e2891c58d03451dee07b877b03d1448607b90130031447e1918364a18b162425681a3218a03da88ec4b301f54236406908ca237122406f5107a03e07623a9c753003143c611c86eea1d31cbc02f50e1863a0db286dc41301151e063698704841f090c3c0820ea19b18dc37747038e060c02854c7e90d453f7e03c8fdf0e7542763978062a12b1044045508382e61bba194c329064e1ac2804c0450472105c0454fdf8e5e016a42ac80b0b1d0b0e08682bb85761aa41614851a13a0db2427c0692129213602a9082908b012c804471780de1c5a388c0570e2120f605590f09077091c86d483980ae42a241ac069219920ce7f08fde9057060c8834829830643a202fc05100bd016e028805a80c30144030405d80a20172031c05100c504ee035813a83c701540f1407d80d201f203fc06900fd083e036820e827b01ac09e413f80d604fa1b6c05706d901e6034807887af01bc1eb436b80ae0daa1b8c05706e10dbe02b836e83d301540f441e580aa)) (q (ReplayFast.packedGroup 6 0x46f61f6858ea36f3fb437a5059859a24b281ac2cd0a321baa497c4290b5d24b628f86ea9257138482c492988ca1384246490988ca242248fc591122b202c42e490989c242bc24687df10b123f628f85510b5123be2a686ee91cf153424f48bd8d9e1b92450c4790a7905860b091c287ef192c37b435185da42ba0b0c909237a058440f8909117a24bc037806d236d05860b0891f0aa2239c1fb88a1122a01ac03780690f9a1fdc8cd88fd206a0d4424f88ef066e0fea484d1db02c3239c4508915117a24bc035806f23a61fcc3fa87df0f9624a447e84671256058449683f7221e1b8c48486a509c2482e2e88337091524ae31d8641125646fc477492980de01ac45e892f114224548e987f5103a239c2aa83f712520d5c24f92098d561742473c8a1122a058449688e70a3e247a473c8bd125e137c0b0892d00d601bc2af91d30fe61fc43ef87e7100a163c28c85210a1a23f4473890908ce409435f8387096d481e23983509143152c450520588e6127a8dbce97236d479631986eea3630b3437343f791ce22f4497806b00de01a48d8891f11420fdc47e85530a8e23bc8f28914a3d3127c8d5c6a70dc522868d591f9114146c68f491b0a40316bc21485a8a3d3239c8f491f98c861bba8f4c54d07ee23f28e8c63b0d293a4674883faa373011c20391a1864a0d9243ac6e30d4a174a1fbc3f7123e46e42a785450aa21fcc477891510ea1f7c19d84672342123a1fbc06b00de01a427691e92336474448a88750a9223bc21d833b07ee1f243ef91a1092147a603780690fea1f2c8f489150a9223bc21d833b07ed47a63f987df09da1bb40b0892d08ce122c19b85d10d4a1b8a8f2c43b23a61fd43e583f8a397157c2c851b58a8e11cc25045318ace14c2783c46511171f7424541619116210440c8161125322f4497806f00da18ec31a8f071255058644588410fe2058448f91b90ddd0586445884110321f1c8f2816111de0cdc494806f00d20fe42e885b123d105868f2833700de222c42087f100d605843e391cb11fa466c48a892909de21244058549235622848e1808523694796037888b10821fc403581610f8e472c47e919b122a24a4277883f1fda20643ee88bd125e01b424584630d3a480447791f923c9480e0a2817ca3f3152435a85bb07c614ec8fc862aa403222c42087c700de01a41fd51cb917a24bc035806f00d240d48e989150a8e129419b835706ba239c477843b07ed222e8e588e7117a24bc35a888b123e13cc36f51ff820247f636d84dca3eb1b6c15f51cb917a24bc35a9073239524a645e892f00de01b4320863b0c6a23bc4958929237e478e7488e96a397222c48f8161117a24bc35a86df09de13a447e890906ae41d623884a2911747d48f190752396222c43a51fb86ae129a445c1a9111541d645e9075125d472e8fa91e32396222e8f8888b125547c622f85aea3c747d48f888ef0dda15448dc88750fea1fdc3e5881d10ba478c26f91cb117a24bc037806900da47ec4958e9707f624a419b914ca3f71ad422f868d0b5a47e6323855b0de9472e0d691caa3eb22f449786b511ce47d436f51f78d56174c2e8804d064e0d928fac16109be13c427588fd121215348f9c471094147c60b0854f23c6137c8f888e709e223f41ae84a6a3e3478c26f854f02c211641a984a711fa13944848375078547be1ae85d6a0af1b6c08082be82c3470c82b816123b7247c835c5510ddd415e32191b0a05b085c16f4fbf89ca41aa783c9291d2f192c3104e798b7618aa468c2ed05b5058646888fd09de03548ed80d502c2234447e84ef1cf2415c48a806f00d201b42c7855b1d2e21043e387dd1032123434e83f90c4623bc494854907c614ea74bc8bd125e234447e84ef20b93a4e2de85d09d23205c3e24e79a0ae245445e892f08c611e424689091cdf1f742b18e4f900a163a468c0e923850f7e36d81010a06135a0b0c16111fa0f7c2748909209e470a24ac35720590f7e0b088fd117a24bc034806d1d2e3c1c48a8fbf0ab6158c2c5890907be151c239853d0a76012c24d83250186009c24a8e811cde071c0e481c10d6239e416a86db1d22234408382971c9d12560258169080e02221efc43900d601bc03491ef1d26125429e853b018613fc4738443087624ac477863d08460f7c2e8804323d716fc0134fbf887222f449786b523d61b7a783c8bd125e1ad4035806f0abe46942964e939f7e3a4c783849f02d214e47f551ef80d212642a985551d2647b602180889d2f058447e843900de01a419b839d11ce47b41e683c3007a47bc24f83510aaa10b40448e96a3df161445e892f00de11cc23889150b06157c2168fd2a3db0e7447381610a2e23f28f5c83f1fda1bd4323867f1256479e31d868ca3a7157c296503580d601bc231847323a5058621c80d500de01b42779057122a058440287dd10321234248869d066e40d20b0c0d509de415c48a816123ce470a82bc06b00de466c23390570fe540d68f488ef206a47928f3c54b0b16065427788bd125e1ad40a2817b0086479c36f51e9866e01bc036843f1256188c31d914d1251479e06a88bd125e1ad4037806d108220fc3ee88191fda123437c84630d3a0bb42a082db018a0a2c01383e723cb188c494416189de05842c851e3917a41744974161917a24bc2b189090abe245427786b502c2) (q (ReplayFast.packedGroup 6 0x22443258e97103e20743e6885b237e0fe444f8439087a06ac44985af0b56146c2ad8fc311511886170935905ce01bc036864311220bec9b19365103e4d849318620a6cb156c035806f0f9a1fdc8df852d113e15cc44e53638e124d8636886c902c217fc454535f83564a1299ac14526694d7621985f2a6b3190c3209358a6b70b9c452535985ce225a9abc28505794d5635c91a51fc54d4e27f849e917722ec31d88c2917722ec31a88c0917722ec321888e917721fc45d860d11894d4634b8622a33b1b448ce534f85fa4a9245dc6ed00de01a49a79351103e1f3417588650c8222cc1fc91bf087210f445d88b10356146c2d7535180de01b431092771d2e191c0b088c90d9646729a7c2e3115d4d3628584d4a6970c440d751a9a3521b7a9a4c5bb0c6a174a9a3c6af0581462e89c81368e23462c388529b836e4a6a450c57d11414d1602480eea6870ba41758abea6831534250533f8d861ae435f8da8a67b33a4677864919e933a6327864b19d14cee36c85b90be54ce680b85ff0c1a295280bca5b0c0633b27e2cfc5202d4cde16f822b20393f161cc8fc49e7700ac79d533588e614f2427c0a5109d4cce3588329266317140134fdf863e0fb41ea4f3b81423f7a797cf2f03fa3cea997c2710c7e09da996c55125e14cae0dc81f4a1ab085c11e44dba1aa04fa123c24701621a1426d5329845a4c9e0238086a54f17a4953532582ca0222991c16502914c863208ff29117119c445531f8e521bd289ac03322694abe0d992aea63b069417281a28a6f14dc0a4531b83b2175a98cc54902914c5e106878524794c560ac9133814644ca201c4030ddd4c4e0c884b301ed4c4624b86eea61f0b8c134530d874a0eac7dd530b890a0d92984c2e103413cee0fc8f3aa60f0564051807aa60b1b6c16253038a9e452289ac15922694c061f8807aa25b00cc051912ca5ff1aac25252fda5d2385c1ce8e1ca5d30e4497452fb882a4b8238ec71d08914be635c86dea5ef1cac02d52f5872a0e8470b4fbd874a0eb47de52f3836e2132978c63f0ddd4bb69768e1ea55f07dc95752ef8306069278bc6730e0d3c5678b83931e294bb61c58e1a9f8b0eac1d68fc4a5d71edc84f90130f6a003407b52e987163862973c5b90ba54b9635586a509b117ee24e86ee8bef17ec35285f6a5c700ac83e4e0587563812896c15922594b8620b86ee9ddf4b8477781531cd54b860ac814d1cb53f0e35a86f49b9f191404284229b870c841ea4dc183123f0a6dbc5470ddd36d66da8dc31b66053c6e04db59b6a36dc0a98dce9b6b05640a68db4a25b01ec89680de9f2b3e54702518b802e001c8c552df8d921b9296ec19502594b6e31d85d0a5b300c402e92d786821ea439652d588ca4182969c26f06353e561c9839f1f29463e8c7807aa2ff1b3c16486e49e9f0c748bf4f2f9e5e080c7a752d185da0b12967c7a9067d3f3636486e29eeb3f347b685e11ee93f362f285e31f994b3636092c8a36f46dc40152cba58e1be2964c6f5258f215442e4f118a9605140bc4ddd9e2208046ee52c5845609c2961c2fb06314b062a586eea30f0a5c8c34de79e6208046f352bf83fa07e479c52bd85de0a6a95dc6430bb14ae62dc85f8a56f1b0c8549060a56b119483092b38b1e1f9440152b18c8a411a87ac7310f6e0e4c87a46298c4e18a42f942f7830a0bda957c24510991c4638881e4a55b1aac35781caa5570a1416d52a9863a0e241b552a784a60792874d0e90fa54a9636a8706a54707140f652a18a4e04fa94fc05303221d2294ec3330d614a6e12581e8a533070410d529785c22d9294ac50508a6169a949c81d0c394a4640e87f4a51f0b1c18b528d8cda4a2e3688704a5131b6c35852878792109c1e652858aa216aa941c55f25061a7434c861d210a1bd2941c55f242249e2940c6ed02f649fe0bc8043011549f62dc85d0a343174c2e8804d234149ee36d84d2a4f3157c29452778c9216cc30e527586920d6c0135273808e023a938cdef1eae0e347ac526f9e963d6c30d8f62a4db1484375526b8a321b9a934c1ad062d41c63689070a4cf1b2c37252658d461f8c2454ead8aae107a752cead1d4a053c71c52638c8e1c1a930c50f093d13f62a684fd23e5497e33187ff0e914976754814f1c61496e1e8861ca4b30f4429452578a02443292ac3d10c45212e376817a8e4f21744058592853b1aec14e47218e42216214ec29d0dbe1c9c42552538fc649464248fe6a49f157c295524d834e0c5a925c6cd0dcd492612b8686a48f1b3428686e6a48b07040f75243808e022a920c1c703921ac291fc6b103920b7a91ec06d04861d2291dc5e906dd3f0e05e90968adb161c2b64f219f86161c2c68f209f873f0c2c58f1e9e4f161c2c68f26a47308b404552378d7a1bda91ac21b04e618cc315485390a620fa919c4670a55477623c91dc8d3745f41b542a1a16e14aa14cc2990d360a82107c61b041d48c6015922f87de01ea916c52707a948ae0c49229817a04ea88dc0372235489e24484f4a44b1c4c396509780a6425a911c1890276435407b5221809a009a90fc5c3243b1b64358521b8bc20db290cc1ef003a019a90bc68304d948560648104a427187c176820b05b148463fb885d0fea2074325861d0d2e1bd2907c4fd0a0a0d92906c2f9050a0b628edc557010a05fa8e1c03b0115) (ReplayFast.packedGroup 6 0x16cc32a86bd28be189440d88571042524c37b548985c252824b1c2e712c518962d984670fe2206441b919b29121892a57d49729324f1c2af940b0fee2f7ca56c85d29555266a4c8b74a957195435e86f48f93467c3e483f4a9530b9c59b51e184fa20dc8f054a785ce2cbaa52c2e71685528e1738b38a9430b9c574549f85c252761738adea9370b8c55f549985c62adaa4bcb7305c62ad2575c2e105ce2baaa4acac105c62dfaa49c2ed04f60b62a48c2e11931523e1708c9aa91b1fbc9e3548984165222a45c6cd0d6150762a7941ca91304e413d82dea86f0524a1b82dca6df18eca2b5369a6d210c49b7548785c62df2a42c45f22d90b26142920d05f21b3c16492990579520e1718b6ca9031b2c9ee547f8ac61bd214ac2950bd551f626f8fcca8f709f43628718a78b17642e9836123d51fa640587e90fc61afc2328563278951e6356901ca8ef0a1436c82c08a7314e43585475969a0b9c5f2547385c62de2a38d29926ad51be36d810109ad25c6364870492b70b9c4ad495792ae0b8c4b8546d8a361b8aa35c6470c3925b6173896c9177152c45d529d86624a72a34d2e70bee4cec83c531b804a007c98d545f8b66195430e537388be1a329b8c6470d192aae1728aaa838f517c9b89373253205140bd83e5004e14f40be9037038e1a9c083811b034e0b04180546785ce2c6aa32c2e115b70b9c56d546385d62aeaa30c2e715c92aae1758aaaa8bf008410d531b86660c9498d545d808a0222a2dc2e112f95166323904aa8af10c4a2ac4250d19514e17089a0a8a30c94013497592ea0b945b6544f8a8a1bbaa26c481028e14f2a25c6a9203151262128694a88f0bfc36a8708a88b143426954438a16134aa20c6d70be550fe142921ea7ff4ffc5f3543d8d5e0b6aa1dc3c300820f2aa1cc2d90d5a1742a1bc149228950d627289c49ac713946b1543380d601a40b092450bd2394aa18c10709a950be36986b0a7e7039401349a7934e4fcaa16c425084547662a9835f23b150ae35a919ea8531fc47275427834e0c62a12c2e118e9508e1708c8ea8430b84654541f84fa0a42a0ec45d0b4d506e080934ca8330b846494c9185c23242a0bcbe927ae2f5aa0ac6c105e21bdaa09c45d0d19503e17f940ea823217437a540f8daa1c329ccc5b30d7a4e629fbc33327ed07260e481bb0ba535365d48d4d175d503635b91a924ed502e35a84ef234a4f1aa04c97f05ca2dda671c4ef09e2338aa03c6ab0d4a134aa02c35324f9500e15f9401819205229ffc2f116c54ff619b927ca7f7182c5c653f98b6640ea9fbc3250ba14fd6350848ca07f3f8c81f8928a7170bec9c549a785d20b844d353f3930a0b945be53d9a7b24e929f8c30105b54fbe09c93ed85f24aaa9f5c2e913d54fa617489e69a9b35345da53d7979a4a0c5f653a1a7ae4e829f3c2ed02720b6a9f2c5b927214f8e3018bc6a7c304e4176882104f60b6a9efc2e913c94f7616686e4a7b71af432786f49a9b2ec49418baa9a8b35146a653918d9617ca4d1c9a32721267e174899ea7b30ba417089a49d73036475c4d458c9e35124cfc2e1133d4f5e17482e113514f565b582f116b14f4e325865519d54f4632586551b214f3e32586551a8d4f362af85631a494f2e325865517b9475636491d4a79313a42798cbaa78f119c93c53c5891612dc1c3858ea71b4e342718bb8a787009c14693c188fa1ac29dfc6c922b54ef6233919b207e122a9ddc2b702594ee62b38d60a76f11f408191fca7674ecc6cb53b58a421b8a9d9c55f1b0d4ec66538c9d0c0e290a7dfc4651f7d4ebe3f78802a75b1fbc8cd53ab89de12428c5d18b02694e669cc86249a9719246a5485390a61b7a312c5b30caa18929d4c5b30e314e9e0dd85d699e303644944ce999d233c27dfc0d90d723efa1aac35508454e964c182e516f54e8e74b864b103a216c37b53a1930e0b945bf539f83ae175a9cec45b06a60f1a9cdc9eb01b2354a9ccc82110354e5e4be82e516e94e561708c5aa72704c41df812c93374e4c17482e113354e4e4bb82e516dd4e464c0938f85ca2de29c6c4ed09c22e129c5c4310e154e263648708a70f030c077538589da13bc2708cd093470b8417489a2a70713bc2708bc0a70313b42778b90a2d7028c8b550c5830e4312895c0ab225544d60519134a1eb02ac87a52178162485a9bfc0a7034546260c891888e3f02ac38f537d8d5a0b6a86ac63921a94ba61cc92e89f7b0e647de52838c964a0a950c18d254123f60d488fca25302948945223817a488a8bdc55122f5461601991848a6311b42985151814a454286cc0af21b120ee056883a9073093c41c509b80ae426a41ac02b106949862a69260a6d7152c9b553358a8e4cd2983c033260d373e2ab8dcea4d70b34935537b85e241528eec54b23b94de631d91cc9057014c4154e798c6a39e29bbc03b00cd4dd61669246a6e7022c9b8c01d04354dbe37687050e161a9c16a853ca6db17a4388536b828a14fa9b4c6ed1177051429e88a58d5e0b7a310c62111760b9c321863b11494d9e239936581d212929b1c43f0b1d188645d82e70c42224a448c2e105ce2242485c06f12163f8c48b52498e160c643239248a6b30ba49ac5361835a16a243bc2e910ed4d6617388629127190c31a88a28c434d6417382e905c2188432186ed00de01a403688ad10c6)))) (q (q (ReplayFast.packedGroup 6 0x3f862df81ca97eb15549b38bf497e71b7c35d86b917e52fd682793331fc254244ff94fd2a561554a6d84a517ea0becaa28163289709cc18c4fe1aa12512c4ff94fd2a561554a6d954305f60b84a44953f1fc22fc2a25c5552a9e4d925fac49f09be0b845fa4bfba896548a5fad48917e32fc435d94e697e32fd45f88bf317fa2fecaa8c43f2a91553ea84855513fe536c353952308e253f4a9580e92a7e4ccc25384df2912553c35d82e129cf0b9ca3094e715be0f4456c554f85c22fbc5fa8bf117e62ff45fd954d888655261e88cb0a85b50b421054fd850a0bfc36a82d9043653f49205547a4c6187299ac57f2669551617d9036aa571554a959364a9db0a1417f86d529da0b12a95d52b13fe550c17d8ae0aa871a9ca98c4370e0d53f635786a70aaa0bfc16c9299058a4d5c08b94fcaa5715549b289ff0d4e548c570552981be42240d1552385f61c224ffc9ff2a3f11cc2aa9515828a15042179334a59b192c96655038c9610fcaa455018c821742a51c64b1f8552861e8928323d70b9c5a849ff93fe413c2c151d9851616fc358511187a24a0a7e8c2e716812cb616686ea93ff27fca8f91111fa2528c1ab91d905ce2d5457f91eb09ce2cb28ecc35706ba0b9c5a78b5516222bfc1e891eb08764762999c5552a2947666588b2ca2233f441ab952505ce3f665a9860b15fd3f46a508b452a4a54241738b5316722c4421f83d11962413c5964cb18aba50a47f14b458aaa137ca7e49ff968a0d5c1ae951f23b23f444ff952508c244446588fd905c20b9c56f8b37166a2bcc16491eb0c962b2c59186c10ac654027ecc43f08763362688c6d7266532c61b18357069e0d746888d0f196247ac32584431a06158c2738fd91faa19ec24985b90d9654ac999511186ae0d742af82e722224a0c32583d1161e2bb48f5844316061afca80c4e7259127fe7e8952513fd3f465a2835706ba547c8ec952508c2540c7e882e7246f551459a4fd18abe0b9c8f483d125063f4421d8afaa3d32c343058aeca23316cc32a9213246d2d16a80951f0aaa2d1417082e716662b7c59b82c90dde54a4a6d8acb0c822c8c59a86c1160a158c32586f5087e2174405858f09be47a25a2d5012a3e47642aa855f2a4a0b8417389ff168a4444325928307a22c3c56c952905922c0c56386bf08da09f437a8857106e16cc58486cb24d544462af8b0d16a20f44a9191192a852d162aa911093ff0b9c5a58b4d2a622d1430189feaa632d2c88c8af90c1e27faa80d1d92a3e54942aa95312a020b9c5998b35160a192c21f954b2a8e2c8aaa5c56309d255269638fc2aa8f11c424f84ff2a8b182c579550185ce5404aa292830c160f44a9f8aecaa8b0b9c58683d1161a157caa28fd1087654fc57d5545aa7e1182aa1cafb08c2550621d8fd0aa030b9ca80953f8aaa03a428b84a6aa7b011404554b781d252daa98d1d90aaa190421080832a621742a9dc56318f554e61e89472aa3f5294a8f94a6aa6f1a9c24986e2aa6b0be41639356aa63155435585bf0b7a4fcc252551fa96254948ec95312a3e0d741ab846105ce2cfc5a08b0715ea47ac1e8843d164a159c7e851eb86c60d3c2aa84710a0247cc07291eb0d9a009c14586b0aa3f52c4a9895250aaa54241738b3f16822c1ca9483d12a3d54ce32583d11fee544c30e820b05da1a7416e81391fe151e62e894790bb154c6a92952f85ce54b659f860d13f954ae14686b0aa5311c4280849eaa4f17e421a85f4aa4b1554a6d51d9885e4762a02c6412809548e2af928328e62d1a8ecd3350aaa548c320835d23b21742a91c3e906620c949b255218c820d742e8551f964a54762368567242214a2a8dd01103b1476635591d895c30b9c1708ae0aa3304e4297551788624f92a8ac51929f9544e325861d0d2e1bdaa88c0d52a1f06540bc550d850a0bfc16d550b850a0bfc16c43dd8a421ba20e3c54b11760f740e355098c823fe2999c02705164ccaa83c32507d154163f387f2aa070b9ca804c458d6a1aec62255019696182c57c54ff8c82458a8ecc55306ba129432086ad0b7e53ac061842523b20522a30c2e128c153f607484a6a9f7075c0ea8026a8af1bb4a2b54f983261c72a7bc2f1215d53d6a4d8b7ca9e704e417686f9216e474aa78c2e913c553be2b3855f1acd53b694c82d88847154c041835f084547662a991d9004e0c942118169094953ae10d82dea9d31bb434654e78dbe210417387f115c22b7c7f18adca9cb10ec2c754e39eba07f470354e185ce2b5a839c84320e5537e35682d8a6874d0c4c254dd85d225b2a6dc63b0ddd53661738966a9af18ec93e4d1b8d6a1adc68d54d58dae1ac2a69c517094153462a38473009a012425253e7a7ce4192842c65528be421491b54cf85ce2c82a63c2850d9e1ac29d3d3a704354c6e5d48bb51756531c5d651c18c760fa4212843123824c6aa66c2e7163d532e1738b14a99318fc8e054c78abe51caa62d32f0d2551cea2f908529555116a398aba92b711946af495792b6255a555c3312889255e555895692b70b84174895aa98705b411f54c185d2259aa5fc2e115b152f61738b0aa9770b8456f54b996ee0b8c55c54b7834e05fa9d3c5bf274d52d65ed8607143152ce35a93c70abe13bc3fb87f110ba2014a2cc6f528b2163aa58c2e7167952861738b4ea9270b9c5a6462588ce) (ReplayFast.packedGroup 6 0x2e6c5c48b6117ae2eac8188bc48f9327fca84814b0f92532cacf82e723d22cdc5a68b0f15fa56ae23383d12b4f13b4aa1c33b0876569a8f4c2e105ce13bc8f48b0515962bcc35d833b08761b7c42088490f8e1f7440583fd2756163c2ca8033030e44ca8f4c4ef05c20b9c23391e92b561aec8cf86df0fe621043ee90c706762be456b83d12a863fc2ad5c467158a2b3cad4c33b08760f44ad3c48b07ea56963e587e0a3d32b1c56c8b0b04fa1aec17d86df108220dc2d98b0920e247a2acfc2e716822c1c57a8acd165e13c4818c33b0d7640c2a65c7c9106655e4a3282e716362c545808b1f15922bbc1e886bb09e610ec36f8cb110922c4c40586d326cf163c7ecc55b2a451f26419814b1fb24d9c17387c9166e2d345878afd2b4a2d523e4c2e105ce13bc3e48acb15e62c1459c86bb067610ec36f884110921f1c3ee880b07fa4eac2c785950066159489947c989de0b9c30c94cb15aa2bfc5a786bb067610ec1e887c8a99713bc17386b52816157c8cf83d1100e539457c461988ce13bc1738ac716222c2c13e86bb2816157c8cf86df10b2210437a8619106d4fbe30c86f4a6cf20cc7ec82e716822c1c5a18af5165e1ad4278833b206341a48634fd9aaf2532c1738b2116022c7c57786b50abe13cc21d8b3da0621b7a4ffd509167a20cc9c08fd92a1a04e495294472b32156c9b393ef292e119c4ff88050b1e55d4aae5367972a2e0c5d48baf26ce2eaa7ecc833167a4e0414295091fb24fbcacf8ba317da2e445e68be52b4b0f4419d843b278e568e8e283f4ab3f567c91b9496ab3f567c3f9959102724fb4a4a9445290656861e893c6ab3f210c3ef90c7066e1b7caaa86b50d6e535c5f0559daaa64074a7585d7003a1bb4ac25591ab12466c5d283d117cd4fbe5cd8b89178a2f4c1e8833b277a4fbca4c4fd990662e545da8b8317522ebc5d583d10abe10ec6a68fd92a812cf659e9489246f0b1c91b5585811605f2982c10126093f6609c863b2b252cf6a8495852b2220cc9f69599027248347ec8b3ca46f0be49264fd985ce4e9c31d92371fb2562e277958aab37119c7f853a7a74e086cacbc01d004a0d92ac5c6b52b1556560e4821a967b483494c93ed02720be414288332b2a0b9c5838af5165e565c59e55959ace56549825591ab0a5644accd20d25321b54a9a559190665424ac293ed027255e41738b1b162a2c845808aef0abe0f4421d84f32a815616a8495912a1a04e4ac282e705c22b84a308ad915ae2b7c277959787a20cec9de55958202359a952c2ff0ce24a92ac9d553203a174a90ec5b924395646a8495852b1f2bac17382e115c2518456c8adf2b1b0f44a05558ba34a5626233924eaafb55f430286071499561e2df85bd29d956164199464ab0715f48ee5581aaa619042e885d3069a407ca76557fa91253d2abeccbf0c2229b2abdd465282d50b62ab864101060d84a164d4385ce2bf2662cd4309e63312abcc2e7162d55de36b84c7086e17f2ab7d0d103b255b614582d8aaa71ab42df94eaa70b4e14637541795620b8c5b753c997222f7c3048a1ca7034e045c88bd709da2eca9c0d3c9270213cc5c153c9971213c45d5538589e631326b3cd67270a4f24a0b554d839253b2a95c02109064762a8bd4fd05b1359ea9595171acd54ae6938d4109d632f2a8bc4e509e233226b3cce509c6359aa0bcd2f09ce330a620c6b50d761adc6204833a09e505c4198b458a323f32419cb4506ba0d5c2aa941729b61184a8f88330b065584a8b95652aea155407485192ade128409c84630d4e49ac4ff88050b260654a955417a09e2d141ae83570aaa547ca6d8833282e55b42aa80e92aa65532abac43f08862e02ab9c63b25ce1b5c80894ecaae32f9c2af8bc8aadf1554074924302f955b6ab684f309ce2f02ab6cb91266713a45c24b45a6662d12ab5c6c905f6548c21b9040aad310ec65853d7a1921574a14536787a210ecaa051d5885e47525a2c55526ce413c5a2536585c62aa25a2c555168a4f5c9b25483a9062abaaa1c52917f704e45fd53d78aaa4f5ca6d88332a865424a4c953f2a9955462d986490c3d5536aa88be5179a2e445f48ba32a9a2f02aa8d55d288a182caa855438d4e0becaa19522aacf2ab41718b6aaa83163c9d7852caa2b2acc1718b70a7af15549eb84732a2954e62178540a7af4ccc9eb5517aaca54e4aa0842d2a2d55065d08bcb17c62e3c1e89540aacb558c5e7855d178554e65df8ba117962f8c5f58bdd0aba54e2ab1c5630abe2edaaa8cb81170a55445c35561978a2ee45cd8bd317b22f54a8ec3d12a39557e50482e313e1557655e955b85c62deaaaccfe716c9555e5e28b9b1fe22f4a5cbcb9f173243247f88b96a7af5494a84953f1066505caaa8be917ca2f345d183d127ad5556aaa860b0c1a282aaaaca1b0c222e3aa73c60d0c0e2f72a0bcbd717124cd63058bd497eb2f945e68ba307a2505a4ffc7f113fe0b8c5bc8b6d1fe22dca4ffcabb155e3fc455a483393fe4cd45fa8363069e15544ff88330d921bbc2e595370d624764a735471a9fa0b6a5fdc55b17f52fc6a98952290670b842aa89ff17ea0d741ab80e9209e554c4198ae12912554ca6d947117e1554e0d3952aaa9f11c4a1754eda9fa009c0a094eaa8e30a14a9582ff0daa53b416c810f28e154ae921817ea9fb0a2ca73c28d004d)) (q (ReplayFast.packedGroup 6 0x564486387f7066e2174a6b94ab173922964198b95176a0f442af931b1a9a535c31d846b06b60d2409c94fd2a9a474c16c87f705da2174832488b975e2e7c5f3957108ce13bc4458be3087e163c2ff880517b61f743f885b9091a431c905959101aa0cdc376813911371754a9e817c911713bc31d846b296604e4ac887f30fe21f7c40291bd218d1a86a848075003220cc30c9445282e13bc35086ad292a225419b92db1115225686394830fb60f44a4646a19066542400c94170d42222eaae8783a92a4444a4146a18c76564c09c95910fe61f7c863949529060cdc1e894d7295d18664198b9b17562f4c1e884670c32526417d8bfb0fea20742208bd524ee2f443688bf08c3320cc5d5846717a62e6c1e88bd90c3255845ea864b0d42554c81b82ed210a1e0c5e8843716491e0e35a8bd3210a1bdc5e8885920e62292350cbd30272555c3fa87f72422207442e855b28be544c74b8bd105da082c36b837905b21abca214619a9322f4c55b8b9b0c76470423581392aae1fd43e5881d28be2f44a6b92e7066e0d6c86883f507f655bc21c82250d2a0c347bc45b5888201d2235c63b08d3564ca3c828b051a49d2220c63b07a719c422a868c851f1b5c5ae41dba8f2174409c85b120763fc206bd59524190066a84801901ad036e17d942681af52a441982e705c2522458f8b41161e036c5aa82fb2b322b4c06b84e103b504ee1bc83ca81af09f45a68b0f07a2119c5fd87f1100a1fcc3ef82fb1152229c0a590c7091a0cf419c80d70276076e9288b2a82771f9c1e8855d0d8e12e465885911042060c22081a10b6e44fa06dcb4d07a252842af93c70c7651cc3fa8b490f9649f419b83f5087219bc34640199066542403a8019294e0b9c1708b1516662b7c277813b159609f435d86df1082036c17d81db08ca494459140db89de1b7c41f8fed108220643ee87c70f2a2b7c44d889d160a2ce40ed869d08d211ac06d93ab05220cdc19e828f0caa192c59894d716690a3e30f86f7049a06d438a87830419036e2328b230d3a118c59c8adf01b6121c0d3850b051e2cc42dc83790dae510421b84d2851f052c32a94ab0c3e1bdc2ad856504160bb416e82d902820a2c93a8f1f1e4244cc1fe41db8fba20dc246848b0b6216cc06a8337166249f40d385d50dda54f40bf413b90660b9c58a84ef05c22b7c59982852b32483459c820b25321ad409d84630d3a487459886552352187a09dc6b509de1b7c17382e115be0be4420883f0fba12341478719058e16cc9ab86d916610066a848075070a052c35081db09de0b9c170801902760f4c2da87f30fea467c40e86970d661aec5678ac307a20becaa345b585c20b9c27784670b6a0f447f88bfb1fc614a409c8ac315ba156c13e86bb0dbe21042858837114a16cc57145b585c20b9c2778467159e2b9435d8bfb233e1b7c40388410fba122c1f6858f0ab61574a9186d316510f4e17082e708ce2b1c44a8b0b112e2b6413e86bb233e1b7c3f9884117f61f7441b83d3091612342db80d701b61c3c3d3834082770b8417384672a1a542cacc8139041651849478ad880330b9c27784672b1e4d4430c888b07a2502c4558ad504fa1aec8cf86df10821f7441b848b091a16d42db88ad0fe60cf406b8019273214a43b285610275222e17384ef188a2d3c8cf86df100e2104838888aa7330b9c233958b1fe22d3a9a8c2e709de119c9f6920d0272082cac58b4f16224a3e1e88ff10fe61fd48cf881d26a147a62dc85d4a0e313bc2af91bd281540c6163905683b7119c0ed94b105ce2b8458382fb07a22fec3f99599159a09f435d88210b662cec838952c964b0de4a2041db88ce52c41738ae1160e2d0c1e886b5034e27fc566827d0c4a2cec2dc90310fe61fdc3cd919f10ba139459283790dae17e4a2081db0c8e0a7c7e180f10ab64d32818c3d11fe214a409c855b0ace2c94589c50b11491896233862504164e62452d55306f21b5c2fc84d3253222924ffc2f9251d1f2631d92e68d4320cc35087c913fe40c4a3383d128ca0b9c17d8ac90d7647a442086df09d22c4c928c6d322de10dca9151e985f61fc440c8fe317f62c4c8b7869d28d5469631d85d8a06320ccacc946496bb0de42fc49ff8f921a84419946707a2533c35a855f250651cc1738b1d163218eca6b92e706b60d24a7694fd2a9a407ca7982d88f9320cc1738b008d4320ccabc4075aa121f24419938113fe40c403a8ba317222ecc5e68be508ce56a203ac7c92a1220cc4ff903127022d748d28b99170e2d7c55a8bc9067610ec1718b7300ea2f3c7f3884110921f7440590250b1e2edc32cc55b053b1b4ca91407597322e1c21d833b1172494c24590250d3a1a8423586bb0dbe210442487c71032202c1fe858f00ea08942b2861f0cb21bcc84b829ca34b119c8f4942924a22ab45c68b5907a21aec1718b6b234a2fea928c4670676550c86383d10fc649445b154299c9e2e4c5c683d125062e3c31d94b29c9f119c19d843b2a86431c1e887dd2ae2393a8f4cb8123d22d6a5fdc52917f614ba8f4c60b1742494c863833729ae18145ce4b5d8f92542441989ff20624e045ca8b8317522ebc558843b07a247a434e8b5d10821f1c40c83f9044a188a8f4cbaf07a22ac48f48bb516ba21043f88ff105c604e4aa28b6e96bb3f9c5ae51e98abe50a493c5031a702) (q (ReplayFast.packedGroup 6 0xd24a958026913745fc1738b01158e2c44582958908ce1b0413e93f916111c9e31d86cb29ae1c9c973433d87a2119c94195a715fd01d606b80751136152c0a292df067a3f3244dc0d700ea5424164883311363f32453c04702f9226e26f82e705c25194a308adf15b2119c1e895430a422b5a03ac0d71066226c2a581450c4a22949f886a900ea4a0437281290dc522960a280d70a96189414286cf29d6564c00e92812b0a046c372489b8592035c41982e705c22baca32946115be157ca848ad907a24f1c94194730fe62b9c57187df222e535c26f8337218d222e21f86869087554ca75901d003a00941b285d4905b49d42e847538c965052394d42d0c82561c2e84727809a47dca8d46fba192342cacd8d308d430a9416c4697a7e21abca9c45fd8fee52b2164c0d7059255ac57045b586b6175219ec129239d0b26a5280d70bfa2b842349509059220cca5882e7160e2c5c59f8acd04fa1b042da8b2f0a96071c2ad861910b20cf42d9947310420f3c34b45b587a216d234bc4630a8111a6aa9863b28f2174c026910680eb554c23480748cb319246ca46258c8251e41b095808bfb035c419814515c20b24a8494b12af20b9c5838b43165e2b341e8827d0b6b189419ed4811675076e417882d10323fb437a86fb0d2e484a06bc019028a05ec06b8abf03b65514a4341db80320514a84846b02f6035c5f48bd7174610fc5f28abf17da071c325855b03b64fb45b3861910b61c8c34382611439076e0bd94f501af20cc00c81452a1211ac0bd95530a96035c0ed88a12a8a505c277833d0ab65574a41843f0b1e545440284650fba123424580d5066e226a19ec1450a9614f429f86af26d211a419e41db81ae20cc00c81452a1211ac0bd854b038e156c0ed93ed0d4213bc2da85fd0cb22e945b4843f0d762cf232cc6b50e52528a2fed3ed173e311432c45b5828a554c2a58beb0d6a1ca45f1906529563f0c17685fd17b9076e2ad86ef25020654a4a94452906557421f87272945035e00c8145106605ec5d581db2a8a071c06b84e50af62ee206bc019028a076caa280d710b2210c0bd93ed1fce2d820edc17b2931035e00c846b02f62f545e981c701ae2f620bdd5091066006423581450a96076c9f69545038e156c2da8fd105ce2c7c5a68b0f16aa2d44569843f0c32215c42e87c71016163c2c984e1032a2cac0bd847900e215041e783f88c33192c36086f48bfb0b7416d864725321abc35485fd085a15022dac833003205140ed9545038e156c9f6950908d616d4173861909de1d4c44588a50d761b7c41f88491fda202ca51858f087e2c42452cac72a062b52445c7532aa62b445a986bb0dbe20fc7f690551f8652ac1768647168e0b7416d92990d5217d23a9cc4516962c2c32cc43f1679186658e860d13f116d600c846b2a5d076e0ed948888d7152ca6d433da74e0b7a0edc019028a152ca84883303b62284a6d8ae128ca13bc17082e715b22b9c56e843f0d721b7c8cf8841100e1f742ca951112510ce619d902483b700640a295091066071c2ad81db08d62b8419c82ed28ca13bc575906505c20b9c42e8ad915ce202c9b14339828a40da0edc833003254240ed82e105ce2b5c3058ae6838f05142a581c70a7d076e0a295530a9618ec03a40d78ab6528a03ad1a123ee150200cd509106601d400c81db17322ea45e28bcd09de525c06b82fb2b322d7c2208fe71796211c424843f0e46202c2c785950ab6065492440d7979e035c5e582258c1a284a06bc4ef0c76035c5af8225178e535c19b835b06925534a7e82d905da3f9c420883f0fba3fb424590af08c655cc5db42258c0e284a0edc339106600640ed8bb308ce2f94a848ba307a22afc5eb949b16fa0bec5fd85b50fea2fa43e5881d087e49dc1fc8bdf044a1b449318ff6867300640ed8be52a122e8c1e88abf17ae20cc5d9807517da2fd42af93c70c7611aca3982e30fea04e40a08bdf16fa1f2c2dc94d725ce4704377833706b60d2493a8167277a0fd40dc93831e4e55dc68841dbaa12006441980750c32076c19c9599067a1d4c23384ef0cb20f445fd87f30fea1fc442187df0f96201424680d50882556421f83f90b2a01c40ca817f0dda4d9c352920a8cb313bc2338b5b2a8a1aec09c86df10821fc49198659172d1d4e22086a197621834507433d975e2e7c23384ef2a8a04e42208be3087e4f5c5de86d32a46156c2c793af0a550ce630c8833288a505c23384ef29060f4419c833d0fe61fd43f887df0f96201424690c72aba035419b843f281a0fe42ca94b900e2065493e86ed02fd0cf61e8833909de119c8cd8fe30a5204e42ad955d281a52e45899514867313bc31d83390fe61fd43f887df103a2014863833725b616c4352861d0c8e1a3438284390ab6163a19cc63b08ce466c29481390ab651e4ac9928d066e09ec86394b90fb61adc9d442838b722c920edd50900ea006441986190d42222c45284ef03b60a0c1e8958d17d610fc6588bc3281a2f841bc85b9288210c4215850b1f9d0a0e2778467174a2e842af864b1f8617fc42b885d173a1f743f8880b0b72123490595910b22035437681392a1d076e2778467029618ec06b88a707a252cc46388c916d211ac35d81392b224ef43f98337067a0ce43ef81db091a0a0c140875301b9229e2778b5b174a11ac2af813924a6) (ReplayFast.packedGroup 6 0x13bc6734d33995a328c3028c5c9a4f349c2b38d32a7bb3d3495f8dfa9a4333e421d8d20a7a305b437753c78f3621629d7c0c5018e1ac29d5c5e523114d469a88f4d040237ea9c6d38d179d4ea62ab9174963b1b3c58e502983be40a29d3c0cb09b14e661b48f9ea71b2f645c98ba5176a559456753699526077c6c953678d6e35ba9aec2e114894d460ff82091bdd4cc65d0843b171d4c6e5be8be904ca287298bd1e119554b3664982e1179d4a4610b85bb0c724a3e318926b886218b2931c4330795494e17094e0a4a31ad435c8d74a49305142a0523f844e3cea38ec6830e39484e2bc85a6a3e30c8c1c14d5d88ce11946ae4b1588ca29d2568cb1515a147861708beaa39f119c2328c7aa38314748f851bd8a3e445a8dbc2e11769454e17d91528aef15dc94a51a98ab64d7a8d3c6cb28d9467e28f85aea2930b9c500513f95e242c61738b8485431afc2b3846d05421bd2839c1a90b5d41c62bc86790e0934be233846d1a5d414e9488ff096bb0bec5ae504185f62fc281dc6d70d6240de2e193309fef051416d4fef886e17ca7e8d0b1097127ce17082e713e53f3e5de904f175d3de62338f27908220fc3f88fed27ce14aa429c6b510a5342e857942b10b12cde6858b36992332445e641db89d2076a502ca1f05ce2812790c27d0d82208278fc3790785393e3578ad69aff157cac490b720a9353616a82c49a6342fc2224d1188ce2e025ccc6d31731342e1738bcc988b19b49468bf588521a325f9c7ef24652f1e3d2873697331604a914b9784864c5a5cac2e717552e0635d91e096db0b9c5954b6990822fca5aec6710e0d2d6e363827d0d452aa62368aa90a552d3e1768b4296970f444504b438d7e11b42b382a10df12cfe61582f11afd2b8657094988cb34f4432c8d9a96730b846374b2f8aaa2cba599c27d0d8e2082598c13902f1247e48f86f8965f49ac3538b049653155c8a44b23859a4932590c2e7168d2c7616586e496374a6416f4b1585c25572568cad116f52c4e8db85909617157c2b18d5c960b03a428c84a095f3157ca9d4aeb85ce2be2572c2e1193d2b7e91f94ea95b315ec8ee4ad78a960514a9c91de95ab0b84568c2e715cd2b36820843727112aa6a8284b8914b16041ba84d49143466c44dd2910c3922565c68bc9173e2b3c5d748438592210a1fac3d107e9210ea708b6a906752745b942c985c20b22403d49f292d1e0ea3094448d2f135c21984d88c4b0cdc96d41c78ba2035e02681d880eb14847e6401981ae00640a2807510661a5c31281c68d2f0514aa2941681af006406b9509038d035e06b801900ea0514aa2949881af542406b801900ea071ca3e8782838f05142a581c7100e229434b48078a961bbc0a281a725011e0e2a594db028a5434aa288a10dde1e0c2ad889505c62aa45578abd15661b1c21f84650b1e201440387dd0fce24a424584b701aa0cdc19d83672b0a210c556489596da2dec5ab8b71087e1b1c232858f100a201c3ee87e71252122c25b80d5066e0cec1b3958516d6210e290806507911e0e2a5814526d214fa393cfef0dbd0066a84801883b71ae48d340198032035cab58075293201d4a2280d7003201d44199417292e3f34a4195ab03b6148455641db9f9a56ac171852116d505ee2dc935c8033076c00c817b118e01d4a2241db83b600640bd80750e4d1ca6402885715991c9e463949683b7076c00c817b00ea231ca4c41db8032076c463817a83b705ec0ed83530e51076e0ed80752929076e00c817b00ea20cca0b81db0d521ab43c1955d0dc64b6c26f83371129076e0ed84e1221e54520edc55f112a076c19b885729561e0ca5c94d72ab905ee0bd80188bfb11ec358433d8e9e1eca0edc4670fba1fc4245848d2b120cdc06a81392b3905ee03a817b293205ec19e942d0aae536c394834d00ea20cc2fe8ab1175e2e0c5d88bb517522dbc221864b04c6157ca7e81db0d0d17f60bd833d0e520cdc03a949700ea119c2fe84ed09161f6c3f794952b1204e431245fd80ea559a19ec33d02f601d4a41433d82f601d4419833c88d313b47379024867b5264a4b9417067a559a164c2e3155905ee03a88332a1205ec5ec8b8917362eac5e2833b0592137c886938c85932f4c1e890c7277a1f843ed8139103a3fb43f784692a662f520bdd17f02f62e945ad8b8117322e545cf855f09da0b245d0844325990b262af8b9f172a11a43938139173a17f4ac4417b82f60b2419e8baf07a23534393931a867b13b472742c997262e342af83d1250651cc5c78727171505ee5e78ba9170e0cec21d84ed26ea2edcab19053204901d6419817b00ea54241648145067a231c421433d8d524f72164c17b00ea55ac44d883302f601d416482e7067a2ccc58d8b4f0abe2b3c4638af8959f0cec21d84ed1597414c863433d913620cc0bd80752a120b2446382e7067a2c8458a855f07a24a0ca398b1d0e4e2c6219ec2e715960f44233833d2b4e2bfc57d863b278e569c17387f70fe22174402937515e213845664acb85ce45fc5798acb16721b0413e8acf26ea2c8a567c4ed067611943f4856324ca550c42e93ee959b1afc2b19458913720cc0bd8075059255aca8494bd1136231e2908b2c9157158c9ed489baa12226c1738aed161a183c4fb489baa1211a431d81390282226c88b927d25ce1c9c365804d0a12))))) (q (q (q (ReplayFast.packedGroup 6 0x51f4a47513385521ac2882c0fd05813f4e35386a901a53e66a7e802701c2050423e94a69eef16f41a785d09e3351942ec4f038ec21cb2743c185226538262f786b09c0706ac8c04d338db217e268dc5bf03aa174a03fd52500fd3316063817c80ff2ca403f863b29ae53d497381d706ca0c8c8fb943f20f230b633785f6945353bc9e68d7c80ff01fc8e68f768e3f043c26a46fb85c22eca03fcb2900fe536a157c5bf29e501fe15785510a9653d410e91b902961c7c9b78a290a46160c6b38e8b1f4a3e647d6803507e201fc18f8d1b0e6e1b7c3d2884107ae0f543f885271e06059c78c818722d63f4c37d4a29a9ea1c7c61681d703aa4b6c2de8a29004d30be013814128e130b638f91a494531ab4355814101c2529a38fd4f5055e154410e91b90c76052c38f85bd064628a42918d671d163e742e987471c122ed61cc883494530cdca7a9291055e47342a8854b043a46e45da874710623a4ca0a942d18821b7c41f8fed10821f740a58cc52afa28a486383011c060bc43798c2d295630ba662d57d218e44125dac63b28c21c7e19b82af239a15442a594f5043a46e431d814b06ca075c020823f248a3a1c6628d33176a148c7498c410e3e1b7a743d1cd0aa250ac31d94f523720d940eb823f248a0104948854b066e0abc8e68551043a052c82e8841107e21243ee8fed10162ed42918e932afa431c8828a290c8e1a3418084391c061bcc2c78b3e9c073a1c7aa8e0304023cea882d3b119165284a554e93850a419a5dace091e8a505c0fc8f5e855f0abc31d8e9317693f4e693855f0ac6331c19d8d02976b53d494891cd059e0abc2a891b90c762ed40eb81d51fa6148ca3c8285266e1d1c0b58167295d3f4ea7a81d503ae4734167863b23ee04041429483004e048c0a080d28bfb1b6c2fe4bb5850a08fc2eb8213248a1aac3528bb5004e3c9e0a08d4d81c244125dac28501ce013c09281131a9a05da38fc8410fba2ed2157cf27239a0b3c2a8854b29ea46e431d82af06ca1c7c0eb80e7047e49147e9938ca0cb4cfc9b34fd3a3ee543a157c2cf050a15442a5801f06460ca436d82a90b060b6c0b5816700ce0aba38fd4f525223c9c19b91cd059e15442a591b90c760d941f481d701ce010411f924523ee543c1c18d670b06148c82e88410fba1c7c17088959756431c5e2471fa0ba2124405883f1fda0b84ab2931f20ca22542c78fcb1c523f4ca55825505e61c7a793d1cd0aa24e14699905d107e3fb48e68551270a152c6998337059e53d414292911e4e544419486db239e31c469394ab18e5544623194f5239a152c16791b90c760d940eb80e7047e4914a8791cf2af9543e1429483260a04a416a81769e4f21043ee848b18de31b42af8f26a79307640dc9066a783181c6654f7b80ce04ba7bbcf7705c24f227bbcc5b194218245234f3d8c7641aa79bc6670c593a1636b93c09d03039c0274e739ef63e141108e8a844739cc7bb8e8504463cf2739ce73043e089c7404e739ce6088479b5289a8fa4a22a82c42d0bed540e308860515354a2623c9288a7f34fe493d54f5a9ea536a9b2c2e126c952262dd85d327a25222a0ad57d09de13c466f860714a528a682e957d108220fc3ee8fed218e50546018611145153d62a8801926f252e4a7a90d0a943314430894a0a9eb16ec31d93d0a9e718ec2e951cd8c7641ac8e65129806a44a20e3c6ad037a071a8cac021232947368e694ed8c7653861379478a99f1fbc8e951cd803216ec8e6863b297243449e8c04d0ba142ce35a90b2a39b18ec8dc93d1239a0062a65ca6b03be34eaa5ec0b501ed52e62dd863b296319ac31653d184de09028dcd1b929624f42a59cc5b05c22e42a58c0810c7617442ec86ad0b7a16fc11782df0282009aa57d45f004d4f4631d906b003216ec2eb804503b24f4480f4fb9857a045c1624f2983de419a6e0c4b31b813c567948fb9060e3e226eacf151ba952b621a8692a94f03fc06954a38a96528aa52cf8f1f5a1bcc7d754a38902050ca9c854b0a7a050c013495b9a5e256c69c51b98c76458431d906b294600648dc804729110abe19382cf050a4fe419482af025d528e023808506ca18ec2de85d3046651e6a3c8694a94328fc2af8a3ca93f1b64a3e86b0976b0b845da549d946a52661708a0aa92f00b402e549597260b8462e53dd99de181c52e4bb5976a431c5e752bfa7ba378c95f8f2c9f1b3e347d44e0587223812a47c6db2781523657a84ef15dd52262dd863121a2174aa3ec28728f942560239094a90f2bf45a084ed163d520e36d81010d2d517e07e812ea7bb517c9ee547d8512009a6e4cdfd096637227a9c2e1178537fe6ff8f53041237da6ffc1ff040237faa3cc42b0d1d1c9e35a8726a8db0b845c9531f8d6a4c7aa35d48f17b14f362b18d5e9a4f4f3469354679ebe3d140fc8e08a8cb0d94a30c5bd0ba53e367d586f31f19356624590c708ca35629c6c2e12719517e10181f71bdd516636d847d05121ac2a22c55508ee009c07284a0a8871814505542da85a2a9c67d86091b5150b669982e11726184450f53ef943a4f9e1708a46998b4fbc9f38cc4a8574e141709380a0cf1b6c8334ead810a3ab2a14c1010575505e7048f3b1d15503635782bca7f347fc2915385a70a316c63b84ed19314e169c284f109de314a9f7ccfb1aae13b46ce53e789e2) (ReplayFast.packedGroup 6 0x59361f983ed1c8143a605590e92c61592e18e921aac93060c25780f8ac8f047c16056458b1a0e3c2255643886a5906213868cac7f0074044563d82de58e2b1dc18301f158e602180eeac6f1f443df83d6ac6b08040315633809603bab18c3ed088d32e63798cb8a7534ea4346562f81560ea422590e300b958b622a8066ac5742fc2235629a48a20c411f5627886a1a32784d097083a3bbe00a836a9bc73bbc10081fb1bc53bbe79682071bdd39d628f86e29b7b39d46de81ff1b7539d610082091ce91a662458fed0d321bd26f6c1fb040237aa6f0cdd31ba33c241008dd09ba7081c0fd8dd29bbf37b47778ddf1bda3bbc6f04ded840a081c0fd8dec9bbf07fc6ef562598aa0b845c556238082019ab10c51f0a1a160ab0fc6330cd61a32b0ec47129a9586e1d785d0ac3315440d491c0ac2f10fc2ca561588ca1394246520986ae4824930535386ae4d4a986c54d0a1e47ea44dc3d1113614a292ec6cb27693b9e35486ad0be53aa61cc930c9d4349747504e659cca3b9c0a98ea89e57167c34a4eef840208241038f2a9ccf054c7334ea79dde3a9ab09d07925cd58460a781a2ac1f427c1b650f9a13643e495053c58c824f12b06c42d084e107a599c46d07a22ccc40d861ca5ff154c1ae92ff23dd582eb0582132a2d582e013814728e14e7e3218363273d5826044823eac0f08b43be5605816a064407b560382220afab00c37509b157fe21795fd886e18aaafdc0a700b957e63d887eaabef05149f654c9a992006287dd0fb2ae157d60d585a8abe7085c90653078e724c1aaf8ccbd01b226b2af7d0fb00c157b63d887a6abd710448c8518f814a55c41f7918eabd3063ca5e55e78156523aaf2c58122b5578e214900ea52b15d494a55e188520f2aaefc4350795577606c894caac300dcab055db8c6619a4ae5868cabb3572c8f355d7a75e009a920d2410435575610982de8483190c12055d38c86174a0bdc17b12e146e68dc8026882f420c20b86432485372e028805300ae372aae8c0510152090c04f55cf88e2573636d810109b1572e2148970ab93157c7e14fd18d7e3f4437c55c78a26129aa94c0b5030654a2ae2c5450aa20522ac5c5552b150f7e23883deab87012c24f55bda04640e623290389e6f11b492c461f8c96187a29cc53905bd3bae2e08f369caf56f47758e56ab8319042ec55bf8aaa12929a9c47126a5460e3339182ab7b056472b4e5382b205347294f8b9f1617947aa540d8d4e5032addc1b9056e07b296bc031063e0fc496b80a100bd56e60c280af0e9556de33d95b5886e1c22ad9d5b3040a07ec7a655b39e7207fc7964eaf8aa6129a755c5110dc53a9e7538e3e9d473a8c7194ea79d5e053c7534ea39d46053c7554e699c7a38cc71f81b3063a0e244284e579cd2053472b4eeb82a63baaa8dc03f2a35569601795a4ab63082403155af805e0172ad6c1f303de0ab40e255a9817a03daad3c52502913b060c28ec0ab4b080c02d559f8ee20692acec4af09e95666190836cab2b00ac02e552faa5e0692ac9c4fd0a9a144c09b812f09420b1c0668104aab3144c2d754bf80da01ac72a54118f5e1cfa95bc03f03b244f632185d0a24702bc8914991932225340ef89d8a15707040f64b11876e019a586d19906da2c26008801710992c1e1c7913c960718d4aac429f80a6015414f4b018a8a15cc29e4aaf8aba1642392d0230e4a4be24fbc83f25f117765578b030bba2c3c4fb86070c1a18445848b0d15da535c31d833706ae3114580951116212abe55789f6958f51f48334aaf8bba2c3c303860d0c222c245868aed06f21b5c2dc94d70f920d6c85585f88bbb2abc2ee82cd297d177637585dd0a322c022eec6eb0bba147c58345dd8dca1b345818465155e1b3c563827d0d962c2437584df0d664b7c58885630a422bb495b87e90bba5042685c4e91a1556463559539aa7214f2ac7c6af0d52135aac5c477093d5126a24866b0c550c4e16381a70625561e0269450ab03138441395a5204554462729510aaf3295452b864914b155dea3880c9004d1c86360872120a943ae02890ea9e0700b405b814d014e04f4781805caae712bc954557186420daaab7c0b7030204f28a7c3a307e2453aab3c589030e4dfaab1c0c90a6d44760c8911caac30c741c4955d89120cfaaacc5bb0c591a3e334868eaaaf19a4316555386ae190c93e554d8b82468aa1ec14528791c0635486a7028a1c048ef55479f3a17947af446f816a11bc25c5545879e18aaaa1d2f10031534e2aa80e929a554ee23284b6aa67029c0d0952fa14e0172a96c35725b542d627790b4aa573d642598f60aa2b151c29d5225a44a017aa89c63f04de1a3aa88d05d1e0e2102a87d1a3042e537a8d1c639234552be31d94a786ae49f29d4c5f103dd485e12492169e6f18cc79b52eb810a4ea2924c54b24912c162aa8b04a3df19048f751858146461268dc6431a3548162a392048e37014c38d51418456450220ec05325d505ee365817a88371074376841a90a317a442892a6a943060ca5e548f873e00c402e469ba1ea0e4c8098829002a001434d5483807e416aa32d06b003151861bc942d8a160f2a9d8c545276150ae31d8c44a82f012c1b253cd8a264d029d8c5730b554e360ce8590a70b157c82a52ed9f7a4bb29b3c10325c94cfe7e583991c5147362938dc2a373)) (q (ReplayFast.packedGroup 6 0x38ccb428e43084e38fc2f48a8480ab0804b444017a5e638ec00b8e39054e0b4a00bd2f31c761f0c7198055019238b4035809b013e1d243da8765210e1ffc84f8e091c92214421684251c7e390c2f48269002e0c749538e3d03fe38dc20186170cbe19f4b318276880702cc0118021043604fc29283e90c8a100a134c36d21de0e3c1348db290a30324716806b01361f0c7198055013e1d947048e490f6a427c0598e412542391c2198e3f0bd20c84428836c9c1302cc21b84311c12391ab4fd6852d3b10ac72152f381920bb406582da8f874bcc3e15683886a39223e1c02103d9026e04d80210f8607b2704d2a11c811f0e04d87c31c920954b4140fbad3a03ea3e1c09b016600842158435086e10c47218e3f1c8e39043e181f505265a447048e2b09664474b4ed0152ae13826010809b0f8638240fa56918726423c6d94e098512032415b82da8f8710d471f84311c820c8421b8e470856390c04d80b30046006c2ed839106da1ecc3b094fd254208ec0688e2c8ecf4624715423b8bda382204dce3304a639242188e41086a38fc19084371c8e5a44721824b1c6a091471b82511c76026c04c80b30046006ca7e82d51c5a149c95087630ece427c3e183db0c2e4cdc71881b30e2a00bc6d9908f04755a46129842b1c91599e38286a50c5558de0c982d3054e38ea3bfd6671c5d159621c8e411d765a4430d831f2c6d07962f18253040207943bf87d90f421592b4dc61b1c695a5e36c81eb0be907a601081e91c560e0408241e9ad0a176c029969503d238cc0e08e3500da093c33f87490ffe197c30d969683d35a540f4969980de5a5e2168e4083d3094c029968503621ed43a487790f0a1ffc0f482971c7238ec18683010de2198c33e8279043a084c1068e34ad2b06442198e46ad2709543da5691ad0a10e475d8444883b10741b5568f83f61d1c718568d8fb21112b42c0ab015e5a12b45c38722755a26b2a8db2ad0f02b405496859c5e1a046d955a581525692b41c8251c755a063ae87bb06dd59fe1398e36acfb12cc1b7567b802238d41b896798bb64912b3bc22b04e54bde4268007901a001c97b456584a608042198427085a198c7238e431c820eac05587410aca112ab24d17d1b654ea625780f51c8a060c0948e2ea65f38ac3408e2f2cde0a4c0f785db0db259dc0338385265e04c49c983b91c7a38fc18e836d0f6e404c07c80f5096602cc72380270b863fba997c067070a1a047178293058e04ac13b932f1c8a4ea47fe8b110d1638f471f8e49063a592480a921aa75319f43408e2f1c8659e49d48e3eacf302bcb2496450fb21d72b3bc03f008247a2b3ac2b50d620ca40668477090559ce18f83d6ace3063c02982970ef61ed43c58779002607a23bdc00d001e1deab37c183030a59b671582b71c751c0e1868702acc312a42599660840706440c38e2b1c5e04341018db2acd71edc3dc9013210e03dc00981e4acd319f413c424d80da09343da5667821e38e2910c3292441599671c9143855638aa847c38f242d09a608a8e44847717941b64203acb2015c71b80b1040600bc02f872b0f62423c11d8e33048a06cc8b881e31c920a4c21b84311c8e39048cb9571032206342548e2b242a38b211dd6591c6e02c4101802f00be1ccc3c7872b0f6208ec2ed82691c9210dc2188e471c8255c425984ab1c56044472242699c6e080c05882490d064914134821f1c6908ee8768e410862091c72441c3838206e411d91430386598e1868e38acc3041471541c38382070c16c5143838206e48a1823aacbf02ac02f565d81621a14225565987260e3c6d981271c894bce1558e38961b018410082071c6641e47184825854a38e232ec3b32c450b4616886f104564cdc13a86170cee19f432e8e488f7b01b497942f385e60e143a342f385e602b47178681824a38e2179c68104a617a40ff9659104a198c3c68b0d04da0bcc71d87bd2cb710a472356598bd2427c3bc836d002e4a9a90bce4522fb04ac71c51718162094c0fe839326d91ef63c88191030e38ac0868e2e8f231a042f181ff0f2201b40358e3505aa38b23c8c24500aa21343a4907f036206dc3ff821d1c6a197c16a861705a253aa3a0c06f0e81091e02b83910f221ef490b820903fe08146d98e391c6638c409290931c5e38ec0c291712436004419082471c82162c8be51718f221ef490b82051c6208246d98e39024a38bc0ff8e33212638ec0c2868301620924135821d00ae1ee484f87ff0f6a45c40368617253238d23dec7bd041207fc1028db31c7238cc7188125212638bc1838e3a8f7b1e44124868301624c3a3c8c5e10722092434180b10f1a1e243c8909f0f7a1f6490d836f0cc6112c19085632caf39048bec42f1c8d214671c8113022e36cc1cb8e4485a7595c0c08187030a38b47238e3b242a132426782d3254638ca169d215099a0b5471a8e3f022636cc08b8e45072e12a41698839886e3922169c2d3247600248be42d38bd206dc036825300aa21441b681f90f72427c3dd8e31210e1cd441c82932cb21ed40878f4f00ba38bc71e80290302061c0c28e2d1c8e38ec0649215099e132480882d30652009ab2cc0a72caf043c7175655822638e2940c23321293a9631e92809caf395c7525653898612f435856518db6135ab27c46d113559362ab84189d77593475d83f11c85) (q (ReplayFast.packedGroup 6 0x1a0471784331c8e109c721858b04d22a5c54682f7a9d216aa134c3770e8e588c8f4424d83060e3c257824d00223c22126c38f030612bc20e423b870e438210fc6811c5e10dc723908f0b165972101c2571c9210dc72381b100ae5a140dc81c11c6238d410f8203172d083e71b86852d0e10d42168e491c8207bc0dc81c11c6238d4102820e83bb06440c9966c836710cc7239685106238c40178435085a392472083ab040e19fc02f90e90e6a38f43ec83230896161c72283b1070612f4ad68e3881f307f4b43909c81e716ec2eb40cf814e1dfa04dd6851c86109c71f80a71c5e38ac04d84af1c8a04a471c409bad0a390cb2d8e2b2d0a390c2138e3f0126026c1cc87b70f76404c39a80f926260a4c0028b0c81375a14721842b1c92109c71f842500aa0c8472040558732486a00bc187232d001e1268e47107209347238371000e005c715809b016601547178183085e3904037909680ab01541268e4701e638dc2148e43000e005c71580cf1c660dc404d81b31c7e17a4b388e3b0d020c3cb2c8db3085e09c413b923b03f2390433e87b91c621ffc115969b0cbd01561268e470852390c0d98e3f019e38cc2f48371000e005c715809b0e92060c717868100a903ce0d98e3f019e38cc2f4824d1c8e0dc400380171c56026c0ff8749030638bc34084291b6645c47214007849a391c1b881b31c7e005c71580cf1c66093472380b3000e060c0798e2f0d0210dc6d9842f1c9239042f483210852390c87787b720264ea471c40078806005c71580cf1c6608ec71c829305ee38ec0d98e3f095e39141268e47000e38b4029809b0f6a1d2c3a1872f0f42428c38d874503ba09a471b8703061a392416a83011c6a1bc41068663043a59a2134c1fd04d11d160678e33000e38b404d87bd1c111c6e0ef836900c6592217bc0171c56033c71982970477005c715809b0166100c38d40cf85ee09347238371000e38b406880cf002e38ac04d80b300421d146d986811c5e060c3bd8e4904761f0c0fa82930e351dee0d98e3f002e00840f6932f048e38da3a2c0171c5609347238371013602cc01084030e8a063c71d80211049100e1268e4700de10bc72042f7849a0bdc7234371ad0a0bde2148e42849b008417b8e3321ce0bdc719824d002e38ac0c881b31c7e12cc0038e2d013602cc1b8878b00da38221b8c02106e1093617b8e330042100c1268371909a176c0f7424d9c7609340d98e3f0166005c7158403223a1d743dd82f71c66064425980071c5a033c04d80210f1600441b885db0f8607d472482bf23ea1b543798910849b06cc71f80b3002e38ac201911d0eba1eec84c82f71c660644259805301361dec3c5824d2cf51dee0038e2d01a256b42ed884c88070bdc2018e3285ef005c715877b052e0bdc71d477b836638fc3cf8e490bd2005c71581910966026c059884d0ef61e2a17bc7911c5e0bdc71b81b31c7e001c71680171c56026c059801b1c720c3416a8e3500da2144b4280a71c8636ccb16827690a3064425990968f2306cc71f879f1c9217a400b8e2b0966001c716809b0f2201b40488e352ce20b5471d47918d0236cc0d98e3f0f3e39242f480171c560644259809b0f225a1472184251c820804b35909a8f3f005c7158191036638fc259809b01665a7c3e1909685ef005c7158191036638fc259809b01665a1c4288db30d0238bc84b806d1c6a001c71681b31c7e005c71580b305aa38ec14b911d0f3e0bda428d687002e38ac0c881b31c7e12cc04d81fd0e9217a472487910f8701bc2188e408f23005c715809b032206cc71f84b30166425a3a4d19916120dc2134c12b1b65001e0038e492d3e001c72480171c56062403581b31c7e014c04d874b0f7610c421b842b1c82391c721832109665a441b54007836638fc3c88e330bd2005c71580b3000e5a147218429084a391c87c8e40800f06cc71f87911c66005c715818900d6014c04d8749210e1f0c71b81ff04d24a9c0038db28f87005c71587911c661f0c71c82971c7606cc71f8189013601ac02987490ffe21442f4830d06021bc4331867d04ed21460d98e3f0f2238cc2f480171c560624035809b01660a4c38d884d836638fc00b8e2b01665a147218429084a391c8c48e408f2300843c881ee904b20940f647c3802e38ac03581890166026c38d4791802e06cc09c87912d3e38ac0c4806b1c7e014c04d80b3013e404c201911d086e391a3c8cfd31dce17cc35580d285a3109c72141b3802e38acb4a92f31c664abc6d98201002e38ac3e182971c76026c42885db052638e43c88e37061a109c72196850602014c3de8e3505aa38b4035884d0e9206cc3ff82d11c611e4621a9687002e38ac3e182971c761e4472452f388061f0a957d2af06ee2142957c01b00cd382616a8e3490a3005c715809b016610cc21684271c8e3904721819100de5a1484b84271c865a1400b8e2b00a610cc7238191013610b4720806f101a1cac01184a9095a0e0c72283b1077238f4a478db28f8710cc72380171c5606442138e432d0a02cc04d842d1c8201bc38d44038042439a169c433085a391c2938e4084d35a1c2f492af1c62091c1798e4280ab59649b68db2802f03240658055002e0b7a02ac7c31c66032406696852d3e390c21484250a86015471696851c86109472084291c8e149c2138e490bee) (ReplayFast.packedGroup 6 0x8bc0bb42118c6a086493a914c841f0bb43934203885e49220f4c639042e18c20f3c6370c8a00620f2c6451d59078e35686a505790776022808b1ff242920e1c4072a0d06de0568402836702bc406413f837220c413980d729ad03ee216841a81f319ec067c4310c61026e00390ab045a0a1492286d9218609c202ac1b92441004e27484ef18d5001e003968701f638fc00984330136391a009c1dd1c8603ec71f800700aa38cc12281c31b6607f4b4380131c7a00c41cf969921d5004e07d8e3f000e01547198245038636ccb4380510646004cb4c87b4802703e43bc80fb1c7e10b4720806f00260e0c2ed81b28027070c6d98051000e5a1c02a8e33048a03ec71f842d1c8201bc3a1876103fa465c3c481dd1c8610d4724868304da0c0c0db8e350952033c71d81e50de20c0414982d503c638b400982d3027d0796254800700aa38cc1229687038636cc02880fb1c7e10b4720806f0e961e8440081fd03ba390c21a8e490d0641fc10e84331c8e06dc71a856d0cc2391430b84bd09864902067c00700aa38cc1229687038636cc02880fb1c7e10b4720806f0e9620040fe84331c8e465c3c481dd1c8610d472486830de620ec2b68e39019e38ba0dbc0fb1c7e001c02a8e33048a070c6d9968700a206dc91e8785085a10d47208e490c36084207cc1c31b66001c02a8e33070a03e20eec0fb084e38fa0d9c00700aa38cc12281c31b6607f4b43805125ed03ee02a8e330bca070c6d9800703fa0914b4382f2819f04a4722405580aa390c2128e4101f6033c71f40fb80aa0b42067c0551c86596c02a8e43000e5a1c0e18db3085639242f082490e2e026e04d8e3880ab001c12b81c31b6608241d580cf041e38fc1238e49040610dc21881f51c8e390414981dd2cca12cc07d9571000a1eec39a8054819f070c6d983ab000e1a14104843904ae033c71f85f106ee1a4c52c40cf8bb6070c6d983ab000e5a1c1238e490862390487687bb0e6a56c2003c0071c6d026eb1b81911c55017e8559079047d01561c9965e800f070c6d9800700aa176c134809b1c6620c40678e31005e06cc71f85e10732392402f8431086e1cac7208e470f6255c471c84b3228659820d9c1c3036636ca04dc0550bc6179472484351c7d01560e18db3000e079c02a8201040e09a47198e311c7241e40dc82ad0556424c151809b244238f41d281e51e9e38fa0f2ce3d1c763924219842d084e0ddc723870d08363aec65c405583ce392402a81e51c6501561b881e71c92070c6d981e91c7e3b9c1cc837d1c8610942148e411c8e0c8402a87bb0e6a087c83c8e31005e018210fc1c31b660c8402a87bb0e6a0e6436c821f00c10df60e18db30732001cb42841d1c6241e40dc86d9244238f411d80310f761cd4b2f41e9800e109c1be8e430aca00a401381eb03d115960e18db3084e390c1d5867f2cbe1ccc40a861286e3070c6d983711c6620c471880cf083a38fc0d9c4270366390a0e2c1c503dd10760e18db3073200bc003918d00be3904395842f0f62391c1b7967d2cca59821b8c1e71c92079612981c31b66033c1798e3f084e10cc2168e431c8e390433f83ab0e8207940c68193036e38b47048e3a85e70e6438840cf838636cc067809a83cf070c6d9842b1c865a141d58435086238fc72090ed0f761cd41798269231a00bc718883103ce38ca134c1c31b66080410382691c650bce2158e43038636cc2188e41086a38fc87687bb0e6a10dc72383ab2d0a079c71985ef00ba087e0e18db3000e0014018802f1c7a38c483c81b924420a4c15a876683cf070cb1a8db28387079c72481c30bb6087c71b866f06e1087e0f38e492d3a070c2ed82f31c7e079c72483910862087c72087d30642583a0e1c2f31c7e070c71985e503ce39243408e2f083a10ac2188e431c820e4421b83211c8e0db480090d8883b0bcc71f81c31c6617940f38e490cfa0dc471b86852d390dc61798e3f03ce39243408e2f085610c413b8e431c820c0cb428391086e0c84723836d030e162cacf87b68387079c72486811c5e07cc92281ef2cde38d400e806708560e1472181c306e219f4342967e86e31a0471781e71c9210ac72184371c8e162cb42806d05e638fc02b844b21ca1f5412187711c6e0694181827085ef00fc86842f383ce5a0a134c8311c61079e0f385db0bc238fc2138e430bc638cc9228e350d0238bc90c838507660ee471e8e450b1a10b42b241e784d20bdc7218ffd22fa391420e8e3303ce38c40fd8e6883cf0bdc72182691c7e3ff471e838b063a0db43dc908706e21074719825303ce0bcc71b96551c7238ac14b8e3b061a115413b41e783ce4a6c0ff81fb1c6a38dc718822b08aa09ca20ec41d02c20dc41348e3f05ee390c7fe8e3d07160c741b687bb00ae1a0471792451c6a093c0f9966f0e965a1c71b845503de346c139441d84d2191c00385f7083a00fc0dc80270b8617cc36c9078883b0bdc7218ffd23d1100e12487b486e30bdc72182691c7e3ff471e838b22fa39143a384291c8e12ac71c811309aa47a466542f7a42e09a471f83910cfe5a143408e2f2c8a1f4c84f836d06de0c84255965684d309a432384271c8619fc1b886811c5e10cc723858b05ee36442d683b92d1e486471942f78c8e109c72186811c5e10cc723858b05ee4dc4376863f02fe2cec17589d886e3)))) (q (q (ReplayFast.packedGroup 6 0x194c3278d0b117e230421f8b9f240e2ebc2329511216a22ae25b95b90f7608ea1eeca19171a0f744638b7887bb28645c687a117c62aec17984a90b062f4c18183dd10ae21743ee880b1c1210fc6d68b9e87bb2f9c55d8bd3115642bc5ed93ff05960f726d6c30315762f4c6d68baf09c224a42c8938d01aa06544c091db0f05382655d84a90b062f4c6d68baf09c2163a6d6ce37134528663d08be315760bcc254858317a62f9c22184e70c162f9442a8b791432217440587e9271a2ebc4c08473160928665bc8be317ce2aec5e990af27fe0b2c50c842904ca09dc7c1485595762f4c22182cd10aa2174455926717b5215655d8bd309ce21523d0cabb05e612a42c18bd317ce22fc46087a11c122f942748d0b25f24c7c6d68841107e212412a89810fba1f944058e33171a38dc5d784652a2242d4b0a858f0972061405a8037015e440404f4e3788e6534a719c38500fd382655d8bd3276a1b9458e86e3171a0b345b184df0a322de45d794f70fd221723d0cabb05e612a42c18be717a61a9c35287a1175e13847048be50d962f6c7198b8d06d238d631295bc9c67231c5bc82e51c65382631295108f431a9c55d84a90b062f9c5e987a1171a139c7048e3395ae2602704cdad17ca40d49c74dad95762f4c97c931f1092191c4058dad2096163a3d0c6a52a590bce5de82f3208a2f943d08abb17a613cc5c684ef175e41145f28a19295e181c5ed47a19c120bcc33e8bbd16f22aec5e98be7117e230482e931f10a6212412a82ed27fe202c2c8858f050a56e498287a105b259e432f4e0985e62aec5e98be71626544c309864708724b22284c28505b2491498242f3977a14245f282f30a122f9436b8e091c5f16e47f74e0997c60de49fd450997c62f9c7048bdb27b62174405910d15762f4c26f850920c62e32704c6cd1c1212fc3714e098b7210dc9c845018a0246c482789a2839707ac0e54abb943238245f28e2f17b6469c5c68abb0c1e2f8a718c1a90aa2467a717cabb17c6180c50c492f8aa224ba716c347093d38ae289904c9c132aec6d94df98aa240f2598c467209214ac06a8b309bdb10b48854de98dee40cc3434da39b462f926f3c5512be9374e17c83169ba3183c50c4db397c6368e3068a189577368c55d8be49b47147c5968bc311fa268a658d05d17cd2aee658898105d6368c55d4cb19b662f0c6588b8d251a18145ed4db38dba01fc658c63b0a3a117c6588be70ce21a32658cdb308be2f0c2d3854d175e1a345f285ad086a0f0c1e58337021a13546584db388be2f0c28d900721fe169c2d685510622268a6d6c63f28c5368e31f8da304de41ac4d14da38c7e115c34a4cb98a2616a2658d51117792f0e22b8b96974b077c7b14b97886e479a59dc2e513012c4e55d82eb00322602586cb0d1b4a19546d54b0d8c96193c6d04b099b5236c43248dae93d301a402880a125c5279636b84d893730d4c96d49b5a32a4d12428c5b929a921360a294ea907715442d74839838a0b02412c3d120a61872411c7f1100a056c2c848178c6e3fe2079c63501e517c608090770be251f49e4457d8afa548a40ad42920de07ba404c035067e504403d47c381fa0b123ded045059d1ee60c181a28d131a24377479f8d5a0a241438791a4ea4b6a3c5c6d120e11e261a995c08f0b0b1c92642c3858e0be4161831685ef08ac17b474b8b1212ac1b595f909e91d2636887088cc71ecc1b5459587461586ab390a72bf50cbe891908922350836024804502f9066e2ba85ad084e1352039c0c30291002e00580730336140c6bb419b80e61d2428082e9178501ce005855300e614646914073801601cc28c851719f5065e197838280e701cc00585470a9a137c0cb8519087655246c641978a323672039c00b0a3236ba005c00b092e145c67a860b0c0a36b4a6b8da280171d24005819707a2066a005c54d0e9201cc2a387490016137c28b8cdd0a064d54669400b8016065e2a982e91749002e0cb800b0337151c1748bce832f1534039c2e917b1002e24b86ed09be002c2d885d0801710ec302860b00e60fe43e287cb102e202430e86230b2a0bac127806d032e066c005407380ee01cc034815d02ae1654aa088050ac2206430e8623049e002e33188230f42428c3a5800b04191d264f4854d0f0a27bc2a989b90a8e275c1e889df0dda1e244da84ff294e27344f2846d0aba16cc3a4889a8f1315342a989b90a8e275c1e889df09be10ec658850313991e162a989b90a8e275c1e8854d13be137c28a8501136a55a44e6477f8abe2c4a3bdca291b391de6628876785c22e1a3a4c4e90d7211b47f1855d0fe61f9c2f084b68e8b18fc7524741a376175238dc639042e08fa199c33307d11c5e3199379009a4532388cded1bf2081c79a47038e063744386858b1bcd1c3679982011bd11c0e6e9820703f637dc2c58df28c5318cc8c18eeb085a18a2340c5210cc31b3c373461b8cce5532309c63f238d16d62dc85b48be3012401f81328bdf0de495c45e98a9a16ba2e1c63f0d2915b65a88b41087e2c3a2b2c55d1ae914b66ad85631af1130e6bd8b0b1b1512f66c8855f1b4d107635386af057d100e137831486fb0f44908852c86e30f44ad18f3685e72f6c2ff8be285a7140c8f942d186ae128c35592da8557190c2eb42698d4a1a9c24a424789be413210fc14105be) (q (ReplayFast.packedGroup 6 0x291a156c1b9026217342e78ee724ea0ab406886b0a1db00cc0a9922ea1d70d2493a80d1293d43a62579680a1cf031c90e50e5887e1a1c3238fcd12e2137c2ad93629d97031c9a24b9f8b66192444d49998856169a339d3452c66175a20ac415232114e629c86730b8226649d286691d9519ce29c8957042e468c5cf867321c914e64ab85391dd943964cc93a48a7314e44ab82170d5a438618082d89ddb07a421891a28a73255c2dd8539134e3bb49d290c38c1a24f2776c9570c3625fc303893c9d97107c4ab499992fe180c49e453983d2085ca6386cf050a14e47f5902c92eb25d417089989d8334b46cc8d7309c2354a75ecebd0312060c0c78eec9d7b3af40c0818b1d953af67608ebca167051c24080d2a14712b4312509d97b2159c5dc509b8abe1574669500b85f60b627e7cfcf2015425e27884ef15e9423e01e95d6a11303840bb5087a8fa44ca83fd5b50e0d41ce2579570a0e340543125063871a418a837c06d04861ed2832c6ed20e52c265868b08a0c744ec01895eea0b7029c0508e6a88bb370c87b95708833153c22e84189f2b190c7ca8d1b24e9107e10b8b028833107c9938418a0a71b542b98708a0a31af42af86f887bf2f2421983dea00340045c58611142d412e0f79304a07b26bc3038942a06726c43068942a05f0b3c09850018c0e510a7cacf950ba13fbe5078bb10c062eb27edc023003e03ba7e7c43325c93e568dd81d70bb120b668d882c9e673ccc3b74f35928218344d24f33a1321892784d0212c653c0e05091269dcf1ab4144882c93330ba44cc4ebb8d521362756c2cf26a1032e06581049d4b11b42b384b698531aec35a8c289cd30b840cc4e4985c22e12723ca291b19391607180eb004d194e0c086529b5b205c6d647e989c61fa2005c5550015390e0c08f028b2b00c42ca424d815e09326e8c0af2c89368e35f947e996301b4ae84be7835a564a5f2c63328912aee0108aba97c70fb4b39468185961a025edc22d04e52f4e05095949793140cae74bbd89564aa25d7c14d2add2e7e319955693031b744c04b8d8a8e46ca5bcc16f23d92d8e0b18072967718d48a64b138c66460a555c069297d0cae1958aaa9577006ca5149818d6a4192468ccc719ba158c66a48c188e2413ca8a81488f43012482d465381465842312c1892b51077611981dc8b230e2cb2545018d4e4d1a0c9c1930de6497a1eec63b0cde0ddca3442f39f2a3e6a0cbc6a50d5a065a0ccc50117c618ec2808be303320bcc5f28c45296906661798be515762f4c1ee8b7917ce194c46082f317ca0f745bc8abb17a6066427484ef177a2ebc8278b3a83332f9c0cc8abb17a6164417990b317c906661ee8b7915762f4c0ce89810a022f8c1798199175e1554074846b00fe2aec5e983dd16f206645d7819d13021554074846b171a14045f1863b05e61e845f2446b8a2e47ea0ccc625177a14045f183dd16f22aec5e9819d13020bcc5f28485033215742358bc88c4b14045f18625117f1b4caf24625962632c45ed88d1107e3fb455d8bd307ba2de40ce8981209e2ebc5cf87dd0a022f8c1798be517ce194c03f850b0c4a51bc5b193ff270a22fa312c4630d5618942454cb195762f4c1ee8b79033a26048278baf173e1f74589850117c60bcc5f2942b29ae1b5c329807f066e0de4285848b08c6134a5cfcb130a022f8c1798be5108223445ed942b19612c4e1ee8b7915762f4c0ce898105e62f9427484ef1f9d23461798be50d6e1b7a280cda305e737445ed82f3171a14043008be28a030bcc5c683dd13462aec5898bd3165218fc9608b9f22c22f245d78acf0ab6157c9df8be685e701d4179910f17790bce6e88bdb17ce1af42808abb17a6158c17988d117c619ec32785211fb5234655d8bd30ac637445ed86bd07ba268c5898501165218fc9608729173e45845e487dd0fe22ebc8118fe321920cdc1f6813925964b6c35688d09ba30f744d18abb16262f4c3658dd117c62ca431f92c1173e31148b08bc917ce2ebc2af8acf276a2e326e8cdd124ba2e32720c54b2a8538fe2b192ca960b14648d58b049b6718fc8b04dad9ff6006250cc79b0535140650c8bbd221e28645de86cd15762f4c5c684ed0a022eba50cc4df15762f4c2708baf09ce2e341ee8b7920da1a9c8268b3a90ab155482843dd87ba36cc5f243dd94322ef471f8be715762f4c2b18dad17c621541ee4e3f9b6655ac5f24e3d8d5e1a9ca918535203138ee9c5853a9b6736b46d94a199b5a4dd450c4e3983de20c42df85d29c6f40bc97c4e338ce21c2a2bfc57f22b538262af92ca9b5b2aeca768b12943336cc5f248c18ac6157c5de88bf97920c0c8ee89a283c31b2cb0992b883332ebc5de84650d722aec5e984ef117e23045bc86df216a210441f8849033a067c0cc87dd0f2e1f944059615204612e425b846f0b1e00dc18e80dd0e9a1ec43aa870f101a08ec41581e105024af2455c4650d7213bc36f90b5108220fc42487dd0fca202cb0a9023097211bc2c7803703060374057875122291e863028c4517b5194e2ad8be70d6a0bca1eec8c717190bce55d82f30952160c5e98be7117e23043d08be314322e341ee8be509d2342c97c931f107e212432786530fca202c6d68517175e1194a8890b51156163a6d6cabb17a613a497c88491016163c55d8bd309d24be441f87e5263e) (ReplayFast.packedGroup 6 0x106248fc4650ac63f44484891f01aa03c496e52cb868e5112964c2ad0a854af652082e1142d48f61728a408f0b13bc53642c385f24fb4163878505860c5ca0682bb0222500422a83cb086610d4216868d0dda14ea8e0c45f035a47048b68437247947060d691c0902b0b1c40a45e98a2606b42f452b7abba29aa957c019286d0a9e09782a7026d4a9e23b949e813b02741e34f079e0e215a2c8c2e1176d12e6b0a8465204611bc25b84b901ea40542c8529b94d213a453552739a4e3f0a92fc6af056a1372926c2e11421490650f82e1149148f637685970d1948ee36c952685e74ba4179522f949e139452649e58702279290cc2e505c22fcc308893ca42f18f4a095213ab8612823d0c6b50abe2cf2252c7a10949481e33783770bed47f67888d80a3f706b46e951f5850a0be4a0193ec9157158c45551e7820639328f2c3790aea506a875c54521d544161449104a3c3147449751d983d634ca5f8c2fd17e135d60728d74a38f0ddc69951b98ac613a498f51b385c22d6281dc47b207504fe09f8fa6a3630ba40cc4cb5887e32d233ac6752a9946ae1738b58a34723442af85671991467e8559504a33315bc9b0492f835624bc6f3417d8aae05f28cbc94305d2282a57bcb8b05ce2bda7d4cdb30aaa3ea288ac4e9222946361738af097e31b545f85189ab6e1c1a8c1c477094145f617f8acc933326644b85175a8fa0b028b8c27704794536174898aa2130b9c57d4e3ba20210bc8844be585f619c4820870b0d4a10a45f294c8955b38f471d49738d52402a4aec95d05d20bac556495d92e60b9c4ae51479bce10a48a3508f8ae6423a8a3c5512425451600c895699ab2e2466a95f12091450e4d982e9172118be33491a3042e1a9431751338c7e3112317c62f0e09449e28f8fcca1fb43f452b511da2ca468a88ac55d1c6d2fce5f98997932e0ba45b54bf385c20b944b949af98b60b944d9492b97160ba44d7417d810a4bac0be83cf2a31208e2ae8823209224ac3ed815117e5208e0aa8823246518be217862ea20318cc334868d0852599a78bc6d11e2d43e62938cc683d3085ca6f81e8811f023c939804501e543dea1e9248a1df1abc92450eb8ae6266485f50e985d226aa85fc5730e091a3e319868ea11f548c35385451c7542260a09088998b084c2ab8085198a0c9c1989174998b30bc01382d51989422e45d91df20df084c1564faf86961e727b9c31d067d3aee3578eba9e933d2471481f91ee53ea68f280189663157c5984fa38ab21bba755ceab0a221a9c9a04f87a3ee47f27a8c64322c13c9632481989e37190c8354f1584023d42049c09300b93c0684586248e4b13943924efd830e068a779c54d0b4d3b9e27290229dcb086416f48a78096229a771d535242925ae4b582e9157917e635686a90d5e4a8c2fc4ee18dc61a942ea4edf8aaa129a769c6a50d4e145424a4ea1a3b24f0a168c51705a139462df81b90ba5277e01e8066939f394475049c5939e27142b389de9ccb45e43be854f221539467328159029a3942768d565213a2f124afc2e912bd3b361b2864125cd3b261d980669d8f00fc04e80669d8b0a148af4ec381a20b6a760c2b502020bdcb3a4ebd98b23a7e1708b8e9cbb01a40378e5c9d3b5a0407b4e4d8db6136497286af0bf9027604e883084bf097c1328b5098531ae4614407d87de111485f807c9b8318fc87f4d7588ee12922fec5fd23711a060358dc08bdb4b9495b44a39c8a128a17bc6b1055b120423f8026827f3ebc3418f84826313bc537409d813a06e42dc92b6813b20c417b83bf07663ff41c281b9007e41e4340933b0692173c1a9835724ea51f421881d9013a08cc117917901c204fc0989325055904c6070814b01664cec36c82930bb6034c23e8131057e04940bc85510d2a3af421b85ed00ae39343b1876f1aea3a7474f8f1b228e3bca74ecec91d8e02c48374e4da13e4264acc836f01ea3b8c2558ee48bdb3af42f68d750ede1dac84c80f51dbe3b0c3af91469aeb02bc0d1858b0342448c78a45ed9e263c943428ec08263424c09881a70cf2451204ec09d027f00fc0dc8ffd20f21b641d9933b069249d4a3e84310bda43ac847813f0166176c16d9093086e3e6c7d18fa921f23c02135cbbf2a222faa0a9cc7505c22ec204ed0790d020d5c0dc83bf05ee1b6401f83b326760d2493a947d03b202cc21885ed0c8e176c19b83851d8a049408c90eb057e034c176843708fa19e41ee8675266e4fb404e8e4d0d0a054ca10931a82a735d40a9826b195535d66ba89c90e4e06a47604153a3c21c9c76084e502a509ae39395111d82054e0d489be813b4fb410e814b035e16140a9809d012609ac726ced11efe3bf47c090f91f0d09ae342965d0fae1e3c172826a82a70a4c766965d0fa6426407a8ebf1d3a054c7264ecd85263b447c28e9f1efd3b1601f81b920f20ecc99d85ed21d600fc0dc9079069251f493a82f7077e3b1487381309d8b41e401f834928fa424c16d4e9fa1d203d2183c4e509de29da09fc2f71ffa04fc74f42f7837207b407e9274827f43bc09f82f71dce3ff47628ed31dc23af476680b7029a0c1a773cffd021a049476b42f79ffa56ec87b413fa1de06e483c82f7027e08d477382de860f0c1c05681a10eda1d848a350f7a1263b5a877c1b9007e173483c90eb03dd098e5518a0304c6))) (q (ReplayFast.packedGroup 6 0x3b8c08781d70d1a191c98192e325d2346c0f785d10d5a1a948dd8435086e4edc765872701fa4b42107ccd50ba1043e069863b1dc61a3432384190dba01fc98192e325d2346c0f791f70bb2174c81084350d5a1a942188437041e3b2c39382ed03c60b1408781170b59083e323916924f6052426f820f26f93b8e22b80d29d9755f488c922f09ca4f0220cc63b08323c9c06986dd00fe3b2c7c38419056242cc2df81ef0b761a9435689571dc653aa88cc6110c0a13ac53c50b38c7616fc0f786a50d5a4c1416290b308ae4742859c30d04e1106606986dd00fe10627c3c7c920ee16e4158866f242d3b2e0808eca9e4f009400f81d91e313b2e36e807f01a618ec22b868d086a18ec20c85751f0d341627784e51a09268e4aa82e514910abe93a81bfa3761742069c2af037e18ec06985bb16760d6c94890d12961034e15780d3037e1e7c31d80191f2a050499b859188aa1a5222dca3f05c22852157c1bf01a618ec15785d30d561e7c79342af8c761764157927481a706fc31d80d305870d5c28b8f7a81a70b0c89b81bf01a64b7407dc0fb1a4e13a476540fb89de13946b0860714ed034e0df82c3226e1e7c22a934125ba260498886df108220fc3ee8fed01a60cdc1ad83490b9a255c7ca80fd0b223bb499f80d5216603ec349864724e6116a07dc22b266e0b64068908681a70b0c89b81bf26824b74988883101f61e7c31d85d116761aac35292f9247a3e5407e80d3058a04e417690b313021b7c41f8fed108220643f893a1134625d488c88530a5a566c4cd523d88aa09c4a8d923d0d254c4689b81bf05864d0496e8981035e4d1c19b89571f2a03f49889392a68f115431d85d119aa01940eb83c704e252b296ec4550c761b6c080850b06ea46dca1d8e4d08fa11e496e5341837e0b0c89b879f0c7617642e9833706b61aac35291bb01fa46dc4c086df10821f742c8899aa36f142cb00445ba36e116a988c6df10821f7406a9310a67f1b7c42087dd262312444cd52f98246047c9434591a18e124481180d52166164463d4ecb9a76181c5354d279a52181c53442c3a26e06fc76582c294e7349c5394cd599aa03f48dd523d886a0f1a89bc3dd037d2dfe1d98ec72571004e0098c7d09ca31ba160c0fd0db20b0476390e7026526d607e82c11d8e4ebc09949a9a86a26f222dc9a905d22dfa07dc9b90d4a1aac1a9845b0f1226d41e683c32a3603ec11994ac936b26e422d8789280a18ec4da8cd50256589c9ce49b5937216fc2de845b06a603f408a8027273a011407d42b18c764b6c89b85d2837f0ac40df86dd247917ee50b849385d2253a0dfc1bf05621b7403f863b29da124c2fd80fd136a3f447bd804d26813dee7bb85d10d5616fc25149b581fa18ec8fb94ed25f241dc4da81c71ef644dc96d4f7b858e18ec35285bf29063dea97cc2c70c7617642e98f19055e3c2435686a500823dee15e8137061e51e22fdc2c70c763dec66a92db0ba617ec9934cd58d5a33527bdc63b058e53b47bd85d91e323c2402081329ef726d499344938c760ac416394ed1ef61b7429184930222374a7e8c5d90ba63efe1b191ba89270b1c31d8493038e4c14352931125b5124e2ec85d309261ab435288389ef70b1c7e88cbd8d5a32f215ec1ef05793b2e31d8e3899ab1a949824cbf8bb20d349e24cbd838e174a0dfccbf0e8e1b7403f92f906c23efc65f82c7069a06fc07e8cd5004d06fe7df82c70dba01fc15881bf0c76458c97c8361197e32f429181af025d32f67658cbc997f3efc16392f9069a0d8436e81bf0c76458c29182b100fe174c9e286ab01fa32f40d78f7a997b1b746b392e920ba21043ee91f1066e148c4c080d5023e4e1c65e8fc5092229343038cbe997b1b746b3905d10821f7419b852308720ffc8c985830922349c99f8b3d19793efe97c834d06c251f415881bf23e21b7431d91630a4601fc9aa934726c203f401381d51ca21d1c36e852304e211449a88fc5149e29344a18fbf14154d860d7806702694d562e993c50d561a9407e8838a68f4be41b094ed26834344906532f88d229e2993c74702654c1671c82c0a5f30ac40df863b0ba2065c35286ad0d561b748b18d670a4601fc97c91bb01fa019c41c82c725da2fca97cc2b1037e18ecae086dd22c6148c03f81d712ae570401f80490c76174416381371062078c187845123a14bde2df8e4499ab07544ab4cbd99aa32f20dfc2b10dba06fc91ec07f17e61844302923d129d4bce1748b88a5d718443028a8ca5d3540c9ee41bf837e0d841a682c70c7651f47e8ce3920cd06fe163863b2b8217440df86ad1e510ac636e807f0c76535c3e482b125d2211602685b90db23f4402685b90db2565c1b291f70a460c8c95c8ec7243a211476082a302654ba6a6b87c9009a0d3436c85b90562549c0f5802728fa1b741ae85231d8e487406893af05ee59d40998697854a0b6a158c6d902020ac423885030d2d0ac636e82b125c7535c3e4804d0c760d948fb943e8563535c3e4804d069a51f42dc9289056201fc31d94590bfa4b760e4943680ab16e436c94592ca6015495c42b1a9ae1f2402685b90db218ec1588fd19eee100ea9381eb254d0ac67e894d70f92013436c863b06ca47dc19192b9243a0ac41518403038d3f46a6b87c9009a16e436c952703d60764309840d29b5106690b863d0862) (q (ReplayFast.packedGroup 6 0x1f9435a82931d2635ac2b18d0b237238dc0c284b8827f02340698055013a07042e685cf06a20154027808d007e034c04e81c10b9e17341118ec705c2335417c93ed027e0aec064882c8383034c02a8223009e023401f8b3b0f8643441708019241a26d4087408d81a6015404e804f011a0ecc1df834906b60cdc3c493490382078c5a9928926ce46ea0e0c1c1011a0cdc069805526921e1411182a305da0b84163850914722924a888a3a8383034c02a809d011a0d6c19b9349108a0704ae981e30d2d088e50b85ff143507060698055013a02341a4835b28fa013c1df878926921e14794906720ae346c0e0827305da470c11182a30c1a181c5a3408d811a1764376864301a6015404e8789009e470c0278125023e0b1c2524e4d8c0e369a046c5d50b7e01540f7808c809f034c02a809d009e137c3c28357250d34b62ea85d90d5640aa3c2cd2d026217fc3c28a8c826304c45484d2d8c1a181c6c884ef1a8d33564da8a449937190c416404f81a6015404e804f06ae145c9434c9386ae17542ec86ab0dda145c24f49b58bfe29020f1c60d0c0e369c6a395111ad5013e0f180d300aa027402789818c6a16ec1a8c351105a0844935948886a34a448ca41e3809e034c02a809d03c618343038d911b4e2f7435a82e90dbe278441f80191fda346c0eb8bc91f3230bc1a88d6a83c7034c02a81e305da0a8a3e1c64303ae083a0f1c04f01a6015404e81e306b60d241a985cf027e346cb058c2f1f4504fe868813e83c7013c4da80d300aa02740f185d10c860a1480d82d88e4f27841748bdc8d2f00644c0404f809e034c02a9349058e1f0c176869705470a8c39390f30c9617fc54a47c3809e0b1c0698055013a4d244da8c9306b60d24a3e91450c86346cae982af0d4a1f0a649c5d503c71ab43528fb9250d02369a485d50bb2078c3218c92809f034c02a809d2692013c1ad88452ba60234649c01905f2255a046c05501a602741ad88452ba64d2400c8e3912ad013e4da80d300aa02743c493490baa176435586ad0d4a190c41c9105250e46ec085804f003202324dac055106226d25e4c023003e41dc32182ae96a718343038d9f1a2e351c6d38d912b1a36024dac055269249140f78d1b027f006409f498182e217fc2fd48458b96335234bc60d0c0e2b945ee42a3953617fc55241719436043e1748950813b027436e933914b2181c675409d8c22182c3028a9680ab043c02a809d06ae0ad428b83cc813b034c0878055013a10740b8835b069251f42dc86d905460ecc5bf92b92692574c0f58027293e0344a75441d9a5a1834183c30725350a8e02a841d0db20a8a20ec055021e10741bb83ca883b01542dc817106b60d24a3e81eb004e0ec499d8647293e034442286430d2e1b642dc805502e20d6c1a48027275e527ca02947d05ee03f4069810f013a4e4c20e819505da260439389b505c2287c3068bea936b321c64991151935260637781a70ab1211602a817106b607ac0ec805502e20d6c1a480270b7251f4a4f80d1269253aa0b8c05502e20ad62dc85d50db23b1c151c377257105c6087805506ee0f1a09fd20d12ad02762dc86d906f24ae40f5809d24ea38bc9db409d813a175202ac5b9027e190c68d85d100aa3ddc79340558dba0154291813f0b72574c0eb86430ba2346c36c8981069a0c8c42292b91d8e457c76082a3056a04d40b891f893031b7402a85230b7204fc32185d12ba6075c68d86d92a4e009c1b2947d1d8e26d416393af1ff606bca2f4055820204fc2dc95d303ae346c02a83818702393202ac5b9027e574c32185d1050a0152350c5b90db247a4201c363069e100a09fcbc9130218d480d85b90db24654a9381eb03b204fca688ee2827f2f247c380d32aaa260431a87472036173c36e8d670a4604fc21a92ed05c2483415bca350c1a316209fcbc901a6260431a8f870e8e1b642dc9527219e1b7429182b503d6076402282732036043c99d84330d421b742918d6701a604cc15b94a5027e39cc5a942b585460ad40994f8793022f2431a86ed0b7251641c0901b267610c48bb8ee3a41a4aba5e4d1e917920c9ca1f4bc9930247a436c8bc90b72549c0f58f272c463b8a793c5b906c64a9a771c6dd1dc618d494c8641282e1a8436e85230c6a4a6409982b705b13b8e15182b528fa0d8c0258ed98a4604ca5e4c9810c8247a4b1186350db21b741c092b9179238bc94c93f924be11eca0b86a1020204b49068019035d38e61398314930316e4973885f8ba201343d1c1d90f3f16e436c8e512d2e10d495c44a582fe255a087c42708564cea069cf2701a6043c2528f951dc6260431d9373086a43fc22f8e3901664c0c309864704ae1e7c90482930a3a586407e83cb0cd610dc76c916d0b4e065408c81250a8a4c1415d8fd305da04e49d0830b8dee215c42f87f10f460c2c7c38d27168631b27c3c4e5239e31ec6408ff118c13b6628e83cb086210dc8b681251ebe3e7476c8fa527563eb2793c3dd021d3b8e282847d020615d4b28413b8a0a04ea252c63b01a6043c87f827101a64704087c0d30c76043c2a68f770832129468d8ecb88ee39149e644a581a618ec7718695021e17a4138441980360d8c7e88f770ba21aac35284a4821f1b7403f80d30c76106498194ed1dc61a5408792c51d9640848fc8545286d3b2e20c863b01a6) (ReplayFast.packedGroup 6 0x1f2468d8f77273e16a4a7e8403009e44cc61486dd059e009c72293f1242a051c99384df0dbe20fc7f685090c8e268c7e18ed105c22be451f4509a2661e8c11590ab0a121a4a3d1c3012a2d16a62d482a28e0b3aa497e43519c0a381c1cc8f9a8563391416942a3827e1b74a15807f0f92535c1b1863b1eee53f46db901d232a052209fc5b905621c14aaa813f102a16e415887052aaa04fc1a885b905621c14aaa813f0c86174419b95d3039a013c151860d14460ba44a181a70f4613bc8358a528f471aec0e086df01aa210478887dd218e2942151c5b90c86174419b95d3039a302c17489b1034e0a8c8358ce285471aec7f381c1108203543ee8f110f4504fe308860b054629bc9ae8643009e28bc1748951034e174419b82e912a21aec09f86df01aa210478887dd218e2a1a40accc10c1a29323e1c2f114b91e8e8638cd88f3f06a4832909523011c1615887050f3e0b9caaa479fa04e2bea382c2b10c22182c8a495548d43431c5e5426992d609a4175898285630ac436e942b00fe1a843088bf28d434864504869785d22502201c7c929ae01342dc86d708050ac615885a98cde544a29ac68d0a13109c2fb4501a5e626b2158c7c90dba50ac03f85b90c761bbc8ca81c720ee407498c82b088070ca49e1421b823a048c18b40558b72100c2e8404f80aa086c1ab8517009e3dec3218bf12a7e255a25ec43508661c12241c34d2a010e06280822280ab013c17f8054841f083c3038d4680ab01541c082230702013c5f8850080ab0154241804d0b72086c1a4949f28fa173c25e8ec3105913c6504860d16f512f602a8483009a173c3d144838b7201540278b3b0ba2190c80d950a856b0114024817e84370e04aaa804f17e20b8415a40558702013c02a822304360bf4280421b87020154027934909e1015602782ff0b72086c2da804f23d20d24a4f80550daa1c2425e848301a2543225ec5352a190ade2dc952684374b9c32091e92b2e16e4ae993490436013a15ac2b50c160ada1c0d2a5009d086e10d950a857b0b1c15e405580aa0e0425e8223a9ce088a278c6d5231112e625c8607147228f451b8b4b148512e66458c71193a2d2c632438189720e02264c93d0c1a260a1c0c04f05fe013c27886d50e1216a428485cd28b20e0414381b9202213241624509813a18ec28485d08b5313c404e94f30a131ab42df904a89e30154027942b2aa9015625e8055009e13c4280c2e119aa18343038c9e89e30bf440a44bd917e013a02ac0550973013c1bc8679267511ae3208cbe80ab013c02a88bf01390e0602786d507010b061a78f2680ab013c2dc94590daa0154160860b0c1a0b9c4fa8d1b2ba60e06142922086a30b8415b42c1809e50ac1708bf1056b0adc3088a4480ab16e42e8864300aa182c306810080ab013ca1585b90ba22cec32182e705c201548a98ae684d70b9ca60426985ce25aa0f1c2ad0a75034e55c82eb003225fa046c2e705d200644b3405585ce00644b5404f81a6013c02a808d013a4c341ab850f24c234b413486af250e3b1c0849646811b0154046804e82030b9c4fa408d8a26023432185b90a9a1a8491d85cf219e129a046c54d1eee10643cf8eca80ab013c0698055011a181c3068bdd013a0ba44f091e115c9023602a86110c1a013c069808d0c8604045c78abd0a3a078caad4101811a190c02a86110c1a013c06991090a3a078c069860d15a9023608085b900aa183406985d1066e02341358bb0811b4b9c02a860d01a6040492882b5011a0b1c1608351058e50921a8c0d309ca0b8464142c18b721744973804d06921834a4f8463284a1b7c42087dd24150ad602a85b90ba20cdc30680d3020218446608ccf2a2233e2080c0550c22013c8f285070202190c0f188428203040428385b925ce174402683511a360e020e0c6df10821f743ca93f5052104fe36f88410fba174419b849080ab034c02a8223038204fa107ca6d0bfe29ba09fc0d300aa088c09f91fb009d078e37681ad240101560f1820f0b9e0154027851d056a114c1e6420f80aa49f40f186d916fe013c28e8377267610ac1e5408d809e147493e8349009a51f42dc8351058220b202ac0d32aaa02341638054811b083c321808c841f034c23582c7041d11ae0f185b90ba2013406995550db20d4468d846b06ca0c8c95c8ec701a6555402784b900aa06b49dd8316897341ac784446b809a0d34a3e86d9004e03f48828ec7009e034c873812d035a01521a8c5b910bd078e2dc95d30db2013c0f182c706a2147423581a912ad12969ae8a1a88d74b9c37691e90b5e16a41d78e2e86a3078c16380d3041f0154aaa41e3841e078a151c60b09e229ba107c5b92ba647a49a486d90b6a0d24a4f947d041e49d488280d11635083e0f591c683c716e4ae9808d809e034caaa808d00ab0b8402a408d835a09cc18d4055856e182c522404f811a013c0698055013a078c1ab8517023e3dec376846a83c7013c0f1808d01a6015404e8ec7007e0d5c28b820f0f8609a4376951b08d6042428041e381a6015404e8c93011b034c02a8785009e023409281e30c1a181c6d38bdd1a8e0a1482e82e913c20a8c6c0811f1e210a8e6d384bd1ef1078e0698055044602340e0c2c7027f0b8466a408d809e023476380d300aa1e1409f860d0c0e36446d38d470d6a1b7c420883f0fba)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268c7d383b11fd1257e02f8ad10c1a25664f9955e928f41a44c3493b941a0b8451b484785f646220bec33702f9205623b94d28f2f41248e591132b111c9e1b3953a8e4b393455245c39ffa2f9a287d02f242a05e2278c233011513269af83bb1bcd0a7e02f8a9d0c0e367a0abc05f0e4a088c3928199053e170c02f809d009e5014264850f05d60b9427887970c1a283c50689f112ce190c508927d0dde139419b85451dce284c3f083d10f964ef40ab83fa8e4b017c1748725152a17fc306894e8e4b0ba4170829f0b86017c04e87270a9a1c9479a47278bb60b9c17482e100be02740278f350b721e5c306893b12ce574c68d864303ae2f243938ab08f2f16e404e805f009e09a44b395d31a36190c0eb8bc913da1c9ea7e86d1132640648b986b08e4b147485d450f8a9a143c9868357079a177608c85ae892735ac3038a7c853f017c04e87250c1a0a7c24982232aa62052249c7250c1a17fc249829f0e4a183404e804f280a554ca5386ed26a60ba4173895712c217744ac89650d8e13a421f89b515a90a7e02f8727013a501414f87250c1a24f43cb829f03321c94306809d009e0bac1728a15140e28344f88a090d7610fc4b389b5142226c450f4797853e1c943068a1509de283a14fc05f0e4e0a7ca02809c853f017c39387250c1a017c04e804f053e257c4b3841c853f013c04e87250c1a0ba4173893f04fa1aec17086df1082211c41f88490fba1c8c7f6879710160a7c4b4864324fa251c4b38337204625224b4c95710c617744b48965087e4d8cb0b855b030e264c4b783f70c9629224c9c2fb0e911c9602f809d0e4a264c13495530445264e392809d00be09a4174955315291c9602f89931762027402782690e4e190c93e8967066e1c924c9c05f013a013c13482e9137e276c4c984ef0d761b7c42087dd0e4e190c93e8967066e408c4e447258e4a2efa302c2e9128d170e2e18ab30c1a257c306860521852b961e78e96850710ac1414ad585d20b9c4b08969129a26c44b74ac189de13945dc4ab380be170c1344ab185d2251c4a48955129e4ff4a884a9592a2181c4f04977809e25dc51749ed80be27b45df8bb104464ff439249ed80be0ba44df89c913da2544a888607066e49f44f0472784462ac439345c380be0274027842b0b86088c54a8ab18bfe18342494a9580be088c393c7270c0e043a524c2f521021a1a4dacb3d0da23f624d8c64b2a95268e36885b92c363fa24c3cd5d0915117e22f8c8293072f542778bb092f31ae435d8c2492ef181c61e496ba8120ba4a2949679a361e8e0f6813e8b87346c2dc864303da586c2fb445f85c22efa02fc05f08be18fc161809c8b2313fc83a44b986ae4692185c5170942145c7168e4480bf017c22f863f013a013c18586131f2a346c00d802307a60c04617430b88aa027207dc4ef09d234aa02fc45f0c7e027402f930312ce164202fc09d08be18fc1e984550c26013c02f8f950b8603ec9b98435201e137c2d683cb021a4d340ca85a70a8a191c6e082570036008c62083010f4651c4962813929e616c425c93a106160bc4027896b09ca289c3038c2292d7013c69382a1182d03ee26f86dd009e006c04e81af01f60dd423e80ff09b240bc354938727e1170e04e845f1f2a006c044804f00be07cc31f83d308aa184c180867d0dba0b3c2e1858526e6403c21a84310a3a3a2c7d38f9d1f4a3d7c7d68f8f00d202941f7805704a253e22e1c5c312cf013c22f863f013a0f4c22a86130dba06bc1678f950046006c18089670456545a4b3cf950046006c68d91a52c1651c4abb80732725170e04e845f08aa170a02fc63f240e07b4b1f805e8d6f3a8c7298e671dd1034e35b80d28a5b14b42af93b88b53119c92c445f88be0274b0c801888bf02742d4845f23a24704138495f85d20b9c49d45a98b52181c4a1c84510bf24ec173893c908b0ba430245a98b52023240ac93d0c0b0bac4f845a9813a16a4b0c80190b5117be28b92048b530274a57942b29ae1f2419b835b03b206e409f85a90bde2b045589511156517be4af82e912de54444b045a985ce0bac4bc89872a2225da09fc6d70bdd034e35c86bb1845027609f809d027e400406995250b5204fc800813f013a034ca92885e81a704fc069809c854703fc7e740d38c0a034c09f88151e7a4004abe813f0dba01fca6d854b108a5054303813f0546295c52885b31a2121161708c5504de2f922d4c13f0b512056302813f1029181609f809d027e181479e884520011816069813f128655f409f94db1ff6152c302861125d62a5453195ab1509250e09f900110bf04fc422c6110c0a124a069c13f013a034c79e801881a7257409f90010c0a182c09f8b2101a63cf4302813f04d5034e302813f011b02340694815a00216a6174903c8547013c5118607180d04fe09f82a31ea216a2151c2a317e60a8c2d4864329c2555417490328b53211409f85a910292116151895c902b0a8c201c01912b90a8e201813f054616e43218d1b273e3ddc765479f8c8a458a2d4c5b90a9a144c2d48e2b1eee4b9c20c86a7288a06e4a934403827e0a8c2a686ef080616a628980e90f3e3b7a284c5b92a410a8e151860b0c2204fc28486432aaa0ba48b089508a130064201c2a30c1609a2151c13f0546100c2a692f088070a8c31f91330c2204fc36e85b900fe) (ReplayFast.packedGroup 6 0x4a2a739c6772a1d385661782192a2d2ad6ae48e1524f1258e55a82e912c62ad24e1c563138514e617285389ccf0d642534e5d8ace593a729c2fb1e2d072e2e281ca9ca311d47d74e4d9da641b248fc6bf123d091e1238d66832709540c94e47803209a271fc6bf1c7d19a688086690c66515271dc2f9050a40c271bc71b01023bb43569165028240b2716c6672a2507a60f48e2b8862543a711c453235127e627994e48e3b092438e483985ce27e20f1d45103c5040e08188389c370204740407d814a01f270ac6472a89379635892f70941128e23885030945276617489d884c33cbc1308de481cb1aac07295be850f48349f69245050d38369ef8be09c0b1554a5b4287a8020aea0e5c28703951a4621484370d2137f617c831489d7413c2754de98d4a574a6e7c35b069230ba6e2c4430f41370631a906a8d431a845d84db5a9fa575244acbab17362e2419d88949b3f151428391989b3706b48b64d758c864b9a6b7c1ad0b592ad655a82eb12f5264617489909adb0ba44a64ab785f638ea4bec97d05d60ba455b457d8da615f2275c4eb09e64cca6b2c47d1ac913ae5dc84eb1711359636993a7285d358e36b93c29abb49148b84d55885a39e2386d34900bd07e675a8dc503f23ac2131c70d040e07ec6fb425f84be098a6a8c1190795352e281907489af3faca0084d69a9310bc9c5407792a6299c03b8a0284c33cbc6f881f71bf9097e12f8ca904be09822f9cd930c063662278c04509e10dde1bb85f29a8b0c348c4426184c22ba267ecb1f165613845a04b1588ce2c5267cccf91a29307660e8cfd184d34f669e8c270d8630fa69ec6c50d8e35b2696cb2b00ee3422695cd631a79349e6b88d9709c2353a688c6351ca207c2685ca0319ff0bac4a94cfd89c230e2183c307152629fc2708a708f2346ec3c84cf989c2342267ac5450ae64ec409485a699d327744e084e11395338e59d805e99b331dc17289c0889f113c8064cd59ada35242708d92998318dc7f94b3f967e322265fccf3196e0f4466d4c938aa64332636cc6d1c1a0e647d94c6d874a0e2c7074c5f828a152c23f83e70a8111ee23d948a98833edc1cc8e14945328a49e78d449853178c2f08f64866b1a9c352833494331b0437b8a1910b128a66aa8d4b1aa114b62968a2896273f745894c258a8a5132611c53d28ae150a60bc66b160d2f9e6cb85631ae12f965a882eb13d52f265848fb0974f0644782452d8a5a36142ae8d6e945314b46ca477b94521dec723855d1aed17e621a8fc486ff0dfc2fc46b78d6e36d21d0cfc5223e09b613683ad07420e9c70c4b81a5da3ef497a4b579d0a40ec0134b5396a610ec2218a6496a72a4421e8a609697127c37685d6968f2d1c529426d84da0e741d28e22962733dc65b843f19c9273e3338b13233e3baa35bc9cf03f21ada5a3c56314b92c6e3258de895832c6c6f74ab195822ac2590cb210bc617947d04b219eb217847b1462b8c661a34212862a96373d641c98f5c961703e431645c7960e171c07c4b07a2ca18b214bc4350a6909b67e083ab1c35016e122805a83fb2a34536932f1535016e05481fd04da437c02d425391a209467c88edb052e3d82125c24b04a609447be4afb8456406a468d1a311a2426c6734007805a00ac0034ac1a67a2b0257cc0a7034915961ae8460898715942614ad5886610d44b84ac394ce0f445444ac1a7a633e255dc43b1a3d130e6b28d9b0ace130a2b2cb0b0aca130a559cfa10bca3d8a558cce919e92a5617f9052950b487c81b949e94e74bfc8f780e301d646ea524c5231ebd27ce2a581452b2105f682490c701aa05f24f8d3771bdd27b632192c093b733fc2748cfc939302ac02e49bf95822e9c2748baa937703a4722828b042626d603982de936349d415549a985ce2dc24d1cb7105ce2b724c9c2e528b5261e1708baa92f30b9c0cc420fa6ca083c5ab497785c224f24b4c5b92c39257e1748a1a928f0b8450d493b85ca24f2072c0ed01ca46ea416cdcf28a207923cac3d125261f823c2cc5f07a231b2392cb7105d22672196c383065a127a195c0a106551a6e05290ec8a1f1afc7524493815e2c1a248c0a70d35121e2a592028907008c55d441d8b7a120a159c06b1cb9032e15980ca8833014483e438180a24892195c035229d087e146821e8367061c0d942c38c6a522214fc157290d0a46366832a844750cc555420f85ce2b0a0abd48d212e13cc58b409d935213bc27489ba80bf027402f82c30702346c321841d02ae088c20c848712ee0a7c10786bb04fa069c83587850dbe124c42086070f2a1f741488491218e03548fe4493952e16cc4bb86bb0dbe2e0441f846508ce3fb42498a8723ba560c2ad94ab0e49121e111804f0bfe18345168a6d034e121c8358784890f09f435d86df10821e543ee850f05230cdc2e885d90b6207345c084870521143e24890c701aa3c44542441986ae15547bb84191aea009a20ec3810c860b0c04e85b925ce20b40ab8141051a0b7c11781a721110e06161809d02ae478400c42c380be027402786dd12be346c32182c302ae0e042dc896724fa20b419b834915760384287841d1276054c4bc89468a1f14740d485510a1d24ee1c094050c1a24ec93e83370dba013c167845b083a10fc4b48c290dbe2cf44208a731da21f7481182e1147525a693e85b90da2)) (q (ReplayFast.packedGroup 6 0xf3c5ef82e907a2278c9248d82857b11543094287858e0a1a15dc019235e059c9784287a41a0be49228ea913fe19b490692451bfa2bec17c926905762a6415e86db034e0444086828728ce46d466a42bda41a123c109828505f20af2247cbdf05ce2d221d0c7c314450c46247866f283a0c4438687471de62c3c02683a0961f0c44337870d0e8e09b2247c5a70cde16b42a881ad17e50c462478b0f0b4e1bb42d68caf0d2a0c443754caf8b4e1bb434a86e31f9a1aa436792c521c1326617489d4961f169c2a88d6f134d1e569ea8b92891f169c3768875283a3bcc33785a70a8a1544376848e83a3299c5d181d1161d123e3239349234a174c19b9623086a16c4a038fc512b62e4465b89b31986336c67980d90f2a123a337c5a70dda43fc6638cc90b5a169c2a8941d197646440d68caf0e1a1514376864704e2332c335867106ce19bc1e59629024a043449684d519323d840fd8f46998f16b42d38551283a32ec8c881ad195e1c342a286ed0c8e331c1b390ff04e20f2c092810d0cd619c4337892d09aa58a464c8f4503f63d7a663c5a70dda16b40d68cc69993169c21885ad035a32bc38686ed1992331e6638ccb8b5a169c2a8941d19764644657870d0a8a1bb4323866b0ce210d433783cb2c520494086892d09aa32647ac81fb1e8133261c2858506ce12ac27c87eb0f623bbcab883cb024a3b52663c27121fd313e2558c4e995f10c42d68caf200e0494aef4caf8b5a06b465785a70aa209c48a08cc580be269a65dc435078532be2d386ed21fd31662b192c71b45313e1c48bbd0f6e1fb427c4c0b8e7a0b9c8c24bc7863e0fc49168bc700f52e962368ee2971f01b48a54b85970a0e641c88dda970b3c8c1d58dd895e319fc2234a598a4a160a4d5cd191a3e4f6c691466d858e19b42dd920d043257cc17c83150cd64dbc91a466dabe60b1c17c8e388beb0be416382868a1353749a1437f86fe2d5a275c6dd09d64e02227c41f19ee017c5c792912211107e284841f0d9e3a7c62c8dd320bd107e5c791090a12499c22789ab20f2296420f85f5252219ea2facc0b0a1217d43368f629357190c6058509089e4b9c675841f252219ec0f98ba514b119b60ef8cea85371b0414d93c720a9107e323841f156114261668ebc88d716e436590792a4d113e5c782e12ad631621a6d29123110bde5c282e1189e0d3417d844f05ce2bc49488ccf069a0bdc66591890bfe1b24668444fa31a0d341708c4f05f609bca1390e8869b0b84627834d29da463206bd37901ae52e21a6d18d21d23c6c87489ed198e334c6678cc91ff632bc888929119990bde7248679170a19b436c85b91c9242c457886432ba6346c2e881d7056e3b14657841d0a120d342358cbb05ee527c9d780d125560b7c1528431045e331422789ab11a2160c75c4ec58cda0fac527c6d905823b12336d13f149e19b46678d1b0c1a33443658f7983da0ada336ce490cda3de468d8b8503da0adc365807f21d13de6724866715e218eca3282eb1355392672490b12a9a2bc22fac5b90d96574c83c85f49c933924627805f290233427b3c39312ed3d9628c911699d30ba44d945338c7610949fb85332c3e0fa24bbc00700b914ce299863b1eca174c7b28976813b02746744f658d5610bc61149778c764fdc4bb92da99f333e46804977809a51c2299c53329b525064bb89409e6b029c0314f2f815e4c72794c05700de1ed25bfcb7f24f918a631486d9139d3c9e6c18c3303be2a2206bc63b20d600640dd80d716752e0613684271701375e6eb838b074a37620f4c2fb03d1236e17489948a0b236c87544cb8a0a379a263c4cb098e404211cd53d04723ffa55ac841107e1fc47f68ab48c2b0e6430a4f1f87da20f278ec387088d3c5e3d28fde9ddf1d543d884b31dde4c4a787c03100ba579c0538f0e9baf3c741cc8dd69c1f0eac1c88e0e9e0f1a2cae54e139ece08047094ee9829253aa769c6351d813a2e2a59538979319ec2c1877b179132862c1867b156223447d84c9995322a7c2d98ed298b7316c63b8c99194232147458cac9dcf3ba477392608397084c0e54f05949e157452841038d5616f408149c38abe270a235cd1b004e075c23541038db651f408180269dd3190c2df81d50bad3b9e355939f08ed3b8e2ae889a87c70f8c1614edf8a9a556276dc13f03d60de478f943b23ce49d2769ca7f154e299c5448e5d153d3b0e2d9889a85a318eca9682d11eee4bda760c5bb16153afe2b189149bcb11cc9029213069e51f46f24eb5832e47c42e849158b1e24549ed4eb18fd22172072cfbf01c917f62e885d3009a17f21b0c03f022a45d21a6c34d06c251f2754d0b905750a1e14386d923e93a9606c8a709ca313842768a4e87c34a741f4435986b20f82076c55501da229cadf435981da0d64adf435f9ca251141af80ed094d374e14282f92c06374a751c4431c7d3a4e7838da29d1713b435e83690ac656f2695d49117ad341665082e117bd1bee37d8c7697cf32a41708be888d310ec2344b1397ae4e0c5d944238daa108a55dcb131b322aec67b4ba797ce36ba4edcd0513b52c1e9e58198819f033c5834637842655b2211c2ff26ad0f86965958a86ab15440d49102869718dc2118e150c6e0d2c1f0964c8107155c041835481f703ec695418d831a2e9c75f418d8312063476d4e818cf2) (q (ReplayFast.packedGroup 6 0xe6417b429b8f3a03147ac80e309520a6c0908def080a0474286810b1e163b3c2488f5d08c222fc03f9632880b12a40628f591bde10141ff8f5c96f3047478543ff9bde104473b83ff1eb627fe1cc8e22881f4e1c77b4405853612a40628f59080a3c2c24889fe880b047414dc4a90f3a03147ac80e31ebe0a6c6f7839716f20fac670901319ce3d7465d8f0b080a1eec39a8bd32c7a39da202c79d018a3d6402580e32ae23d6c20294510b7e103c7544cbb872e124c3e9909f0e5e32ec1b54ce788220ffc73b8e391eb52de60628f59072e038ca0b83251eb638e4ab88e770f6e2de48c881690ee23c2c0a58ef72ace06047b09123149310a47ae475b8eb655c23cec0c51eb2038c06380c1018640847678ef707d606243ce84a90c4a1d7484c90130fb21dbc5248f5f09b21b349c08ce11bde046478584931eba104473b814f01464c22670c731072e43d45e98f5d082239da524c0c11d9e030c77b879d095218943ab873901c640841f580c51eb204740908f0b1bde029c2488f5d0822459c73b479d81c640840608ecf0186031c0628f5900961e747af8523024237bc37286c907320bdc2598f610b0610bc8c9479d895e19ce17b83971b41031607186731dee1e74b1980b3018a030476784db0b723a149d786cb1ace292226dc189064610b41c184331eb612a47b086250a4e136a339c0e300960c8c1b28641018646ec339879d81c6012c191950906c91406b118134881f030c0b1867281c7103c7ae879d1ebe3a7c17a80e301d2140236dc4ad1d89038e0718f59081e3d743ce8ed51ebd108eaf387350fb23c7c72442f587360ea47ab8def0537012c033424d821237ba071c79d1ebe103c7ae842319c2038c23884a90f3a3d7c2078f5d071e0d9c74f8ecf09aa13642ad86db0da633dc6f781191e1616341268b8919ce301417a827d053533de87a8cf720263c2c3128b631ded3386071879d06ce33842bd84d499c31e747af840f1eba108e211858d150b041c785442381c612a43ce8f5f081e3d741c7848509ea04243f690f51bdd038e3ce8f5f081e3d741c78e9f05ee12ac2578f611d9e03ac071810722723c2c2c6842308e60a145428cdf1bca339c21784371ec6195473c8ce09bcb151c36a8de48847108c2c14ed58b0e3b162198f609d832f4c39a87d91d8212ac2578f611d9e041c785849307de3332760d0f51c721fb47ad84f51d7b161c75cc42f1ec13aa677b81070c4a3b3a74fc79d0dd603a407180eb06ae46ec59d8c9b1ce7017c2844e4f8836442c3be479d9c9e0fac3ce4e4f881e3d7424d8f571ba612140908def0062579c39687a91ee60cfc7ac831f1c9310b47ad4dd3873e04846f7479d89363d5c2078f5d090a1e747ac8121085a37bc7ad839f00621d2eaf383ed063e1d2a3cec49b1eae103c7ae8485070e0c74074812123da37bc73b80312bce0fcc3a5d2cf0e59103e3ce8f57084a3d6c18f840f084e10a47ac8f610e960484938850305ee12cc4ff474b9ec23d642428f5f071212ac3a582f728623c2a207c79d1eae10947ad831f081e12141c285171ebe03a48f68e77006a0fc419f87a70f5e1ec439a8bd31bde0edc0848f5920e63b3a3cec427093610942158e790f3936860338dee8f3b1bac2fb8b21089b017c041440f9b2636847af840f1eae1e74238844d1ba538e61cb8e22881f0ffc7ad840f1e1636847af8485072a0c843a58da49bfb189477b440f9b4237f420791629c4743ec5e94dfd9ebe3d5c902842916c6041c7b08ef71d9e12b48388bbc9b430fac24d8f57024237bc242811d1e160e946d04dd3884e3d641c482f71b5312ac6d2c4291ec13686053803100ba1cb43d48f731b27109c7ac4d8382323c2a1b7d57106de3d6c2188b2080fb087403e4d6f814a58ac03d4d3182223b3a404c3f3101134661f98d31225134160c281831eaa032c7674cf7895e1242665c4bf19963d62676c58d2a5d33ae05e8cd299ab12bc669c1091d9d33460a78525199f01cc77b4ccd885e3d6a0aec15d22a1332e25484c109223b3a664c6851eb9331e0838ece99770024afd4caf80a21f4c3e7872f0366000c02e4c3f9eba0e447ac4bdf8e86060c5a4c1151d9d2c3e6f78b0d87323d62572c5371ded2a6677789ff82163b3a4f1c2d51e9520b640b80188cdf09dc6ef461f943a138e1748952891f138c96a43f7a7362fa2155c20b15c90a1e2a695c68107341424794ed17be53c42478287055619bc6d083f723c2020c35782ab1b520fdc6d28d930c3e0f3c5a4408387ee0a1c24782d905b6084c0a0808313c63462041c645089a020c41649e3850e3fdc6c182db02720aac6d483f71b4a0f441be8e230c3d0aae1fb8287091e39cc8c486a90d4a402c1098dcf055659dca13466f8c72472410b86ad1615187e6d482871b4a364c9418d831c9e3fda1fbcced15323692143cda5091e0a1c61f82ed05f636a436087c31b422c341fb8857103227fc4f1866f04164e8c30f85b1161e33b454cc60f15312c3e1e78da1161e34641e88d830906326a337c48f0c8641ac6c987f1050e30fc3608a990c1e33b4337869d195e2d2435782df027205149278d82995f0f3c21792831176360a5a4c48f2492360c8888b488cdf20641438c3f17be09f424788370c3a118c1e7866f16933464587c44d03c927fe1748bde8f87190c10b8ec08cdf) (ReplayFast.packedGroup 6 0x3c04afd402f800a02fc1c283bb077a0ebc7af8def1eb200bc76784af084a3d6c71195711cee1edcaf59013023b05a46fe402f800a109405f8005020e3c2c1d78f59077a37bc1dd8f5f070a3d6c01795eb1cee36a4711402f82963694255875b2acd00160178f5f092202fc7ae80050b1a354478540058366041c76780051ec200bc7af811d095e06da08ec1b3023a3d5c02580e309223d641e681891dee058c9c3456187de39da248c0051d890f360178f5f1eba02fc1c2800107021cac1e689c91bdd0f3608c81b3823a3d5c0178f5f1eba02fc1c28f0b015e06cc1d981091eb23b3c257818307021dac3e792ef1ba25974181867d0cc10e063d8875506d6005407b4009815e41ec8f683eb080e3d6c22287d30fa21cbc3df95fb2b5e002479683d7045e10dc9374281815e2f4c3968739246233320d9c0051ec200bc93180be800b00bc7af8f5d017e0e142c381b30296001476781091bde02ac1408f0b030e559c895876f0ee61cbc3ec8bd32b5e111473b8f2d07d613c49a84281998e00160d9814b1eba00bc7af8587017e0e140c884ad070237bc1408755079a03dc78580050ac10e060d9814b1eba04747ab80bf070a0ecc7ac86e71b0506ce7ae802f1ebe161c05f81b31e16041c76783cd07020a06256838505010f3625681910eaa1fe485185691dee14945b142818156161c39587cf0fd6018c225860d09f106ce7ae802f023a3d5c05f81b31ebe3b3c25681950b0e156c1c2813507663d6426a8eef14ee1fac27c87cf0c1a43620d9c1871eba02bc0178f5f0b0e04747ab80bf070a04246f7805104b24364222867d07d6464473b806900562f4c676872b060619cc0d94259830e02bc3e987d5195e1cbc3b88bd300c656bc57c8e7704b23cb48528f4c823b00bc7af8f5d017e0e1408e8f610b0e0f3478582811d9e04246f795e70b2a1cd40a587d9080a20f2140c187015e161c25682810ad214942488ef7017a428c862875d02961f6420284448923030c0a4814b02d2346473b4281815e1ff440087d50ee6111414087b8879b3d7408e8f61005e3d7c2c381071d9e12b41e681911dee2d8c292856902321fec6f7872f2bcd0f3608e8f61005e3d7c7ae81071d9e428c80987312bce0e0608c8dee823b04747858119017e00bc19b84330789047619b802f017e04747678109079904767ae802f1ebe1634057811d080a02fc1c283810fa611121c0c02f1ebe427cab981b788663d6208ec1831eba00bc7af814b22461db43b08739225239dc0b492291ded00be7ae80bf023a04840858f0b1bde3b3c0178f59076206dc7ab4281829610120dbcf592bce1cc43b881831e5e162c762402f823a3c2c0858ecf030604846f780511eba02bc05f8385092212cc7b08745009620a477b806b02ea03147a6802f1cee00ac0a7883505c654ca062c1b70f3900be0908def023a3c2c0858ecf03063d7405780bf092212cc7b08745009620a477b806b070a05d43b180bd066e12c425a852109be038c0628f350e561ec43aa909113be3cb40178ccd064256641c085df0502499438c89f714e1277e852814b245505d66f7872f02e920a66f78051017e0e142178f5b10521cbc5e980631cee4d446f18169214920a63e98f29086e3d8c5788b8f04920fac1f78f4b1e9a48e473b474582420d9c1e380be8dcf02bc2c58eef0ed61ee2202c3eb07e6090e8f68e7682eb2f4c0318e7702bb4d44062cde32012077205fc24316f2090c09080c5017e14340858ecf02ba109c7ac927105ee12cc6d2415d848605d40908def018a3d5c0188f5d1ba6579c39687a902ba41ec8f683eb080a3d6c2049004880b0c7c1a0415d9eae3d740ae8e7682eb090c0908def018a3d5c0a584051eba05d48a88e7682eb374c0a5819502d205d477b86e700d606042278121015e37bc02880312bce54cc3958303101a19ce12e866184ee3d32202c195048604846f780a70cc23bdc20281750ce61cac3d286e7085211842128f61084e3d6c7ac83eb23991b9e3a286ee8ce703147ab8243024243746f74405818a3d5c12181211bde00c40a584048cc303147ab8243024237bc018814b02d2101673b840500f61cec20fc72f21b910161f88343884a3d6a05fc243018a3d5c0718523023a04847858def017e19f41a18243024210121a1c031014e12a402e872b0e6a1ec43ec83431eba109c89d8f588687332c86c8f60817f03147ab824301c604846f78031023a3c2c053810b1d9e148c25484df01aa101402e872b0e5a1d543d4963b1052005405f92d906860fac24684610fc63d744248fe71575101612180c51eae374c938829b884e3d72121cf5f01c60a6c9c080e3018a0a6c4ef8f571ebe37bc1d1803105c20b9c174829f106a190c73b85d90466434c7a68f4b0152090c02e87330f1e4d44133429b818a3d5c801829b249610a47ae89df0b0614946f795e70e561e947ef8ccc85373d8492586dd1ebe03147ab829b1e16162462791171eb20e0c373801f0d9e019c8c5429b8232041c6f78ecf074612b417b40c5809603147ac829b080a3d7c20f8f61095619ca20fc40501c60a6c7af8d67018a3d642148f5d071e0bdc66a84af1d9e041c330918a880b04846f780e305360474785810b1d9e148c0628f59080a3d74560849109663d845cb841f197719fc3cec4371ec510162148f610966)))) (q (q (ReplayFast.packedGroup 6 0x1f4c05f8def2c4604641a28f0b2322158424940bf800a161405580bf0ac21112004c02b1ebe0e3c01c80050b0a427c3979571095612bc66a8f611d9e37bc0838bd31e16002473b40f7890a3d640158f5f071e03dc6f780ab02d200ac7af838f017e3b0473b40f7890a3d640158f5f071e00142c28cd509ea1fac3d8836e80c750c42d6404380563d7c01c80050b0a010c0318def07660464b198109090a3b3c36d84271eba16b417a84f505ee1fac2b7875500e637f2031c29b00c639dc05083ef1c9102860158f5f07522f4c39a87d9014200142c2844480c700ac7af80392bd63d7407b8def01560ea405f87d30e5e56bc0318f2d214a4d4207bc04b1d91010e0158f5f007200142c280b30182030c7678ef70312010c73b91ed2bd63d7405686db01ee1d743ec80bf2c4637ba05fc0392bd63d748f6802b1ebe00142c280ab0752058a056c385076637bc05581630fa61cbc0ae80628087030476780c31dee0624059802b1ebe00142c286db01ee4264809876f0e62194c78581191bde0eb45e9402b800a02fc02180ad00563d5c24d8323282e153c320960c805700140908def008639dc01580a102de3d742d2859b1e163d840858f5b063e0fc411c8ef7049a107c3e0424d9eb600e40d983d48473053c5e3416f824201646f7410b885a02fa021c005007241ec8f686450086167c7ae4043800a00e48f6854f20f602fc21c8043093637b2021c1211bde010c02c8f568087042c01c8043017e0c8c1d89633016603040618ecf1dee3b3426d410b800a00e48f6854f21e241ea05fc005024237bc2c280ad017e3d7456080ab00b23d5c24d810b07d611140b4c1750fa5042e02c8f57015600e400285852322505c73b832517a63d6c39a83ef2d1902fe0568f59000a00e4090859b1ec202fc7ab849b02163b3c25983ff1e1102fe00285a51e16166c7b081211bde029c7ac838d0062017454c872a815b14740024059807200142c284052bce438c41e4039800a16140a580bf1cee05bc0b48f0b1dee060402c8f5700723d7405781a30ede1cbcaf38def015a04847af40ad800a02fc73b803902de154426f85ae807301647ab80bf1cee05bc78581691dee0604002814b0b0a00e46f780a7049a068a01cc42702423d7c02c8f57017e39dc0b48ef7000a15447ac83890072100422c84131eb63ffc0848f610a7e135425590f8807301647ab831d02423d7c02b80bf1cee05bc78581691dee060403580430296001404580ad046e08cc91c8fff1e5a3d2c7b08039036a2ef43d98ceb0e2502b610e85851e9a02b40d1876f213e1dd45de8f6104723ffc796823100723d2cad981b503a5016605f8e7702de3c2c0b48ef70302010c0a5800500b2109c12d82819ffa37ba12dcf590b0a029c0d1876f0ee21cbc12d8f2d2b5e56941cb8f4d1ebe08dc2cf425ba12a4a041178f4d19623d2a02cc0bf1cee05bc78581691dee0604035814b000a16147ae80af03461dbc3b9872f0fb201647ac8057211a0a046f78ac11e6a56bc0b1844b04b63cb42788f4c85033d7402c8f59017e39dc0b78f0b000a16140a580af024211747af405980b219746f74059817e39dc0b78f0b02d23bdc0c080050b0a052c7ae80af03461dbc39780592b5e3cb4804906a82c70fac222405980b202fc73b816f0a02001205fc005029616140b18def095a3c2c05f8f5d0a0202845e982810e623d843b88efc817f12b478581631bde028405f8f57000a052c2c285691ebe166c2cf8f61030e109c0d18f590c6a173c3b7805f1bc6204c2158b210c2915a60a584271eb20e5c5e987310ee2559c6d24501a50a10cc56044ad83520012248cf5d1bde0ea456084c51ebd0f363af922a82c7360c1e68f5d000a058c0908f5f029616140ca85ad08663d6422ec38f19a6103e0c187b9095e0e043b543cd817e3d5c09083bd0212046428041638146117205fc0bf0142028c6c18dee817f00140b18f5f017e3b3c090814b0b0a37bc8a88f5d0b4a3c2c3dc824d883e1dba05fc0bf02c70f347678163049a0d0e77b80050b0a0e8c5e987310ee2194c5424163879a3b3c0a581631eb20e2420783f307e20d0c7ae440f806a038c126416382c63c2c01a814b000a1614207807b0e7a1dc40d181871d890f361e684af1eb2001401a814b0b0a103c03d873d0ee21ee422ec1a91e150f3601a814b079a1edc39e92a900f63d64207c3f11c910f360a580050b0a404c3b886250f723bdc0b18f0a81c72f4c05090ca805f26fc5894005800a1094071802f017f042c7af402f800a038c084802f09be02fc21383c8823b0304b1c40e39d9e3d6c0178f57017e0e1408e8f5f01c6010c01e80491cee37bc6f192d6823b00bc7ab8005017e0e1409083b51bde3d641e68e232ae2418c73b87b726a2378c809811d21490f3600280bf076a3d642598f6108520012071cecf000a038c2568da481c73b3c7ad802f1eae001405f838501c60edc7ac95710f661edc39c90130c4a3bdc1e6814b02c605a47858e77006a028c98043cd817e0e1400283b71eb255c43db90130c4a3bdc0178f57079a0fac1f891791ced0f3605f838508ba06ce292807281c73b3c7ad802f1eae02fc1c280e31bde00c40d983cd0e561d54312840e879b37bc0308bd326a2378c8528e76836700bc7ab8031017e0e140a5832b1cee05bc0b48f0b1dee) (ReplayFast.packedGroup 6 0x38a077cf5d000a3acc019811d1bde03bc7ad83ef0756038a077c11d1bde3d7405280051d6600cc038842d1eb22b047b380ef1069047626f8009066e3d7405280051d6601041df81271e160454767811d1eb2053c7ad832502ba060c01991352a520fac985415d9eba162c75c414f80a60294019806907de0c8403d912d0e761cdc3a890990e2a1e9406e94a104fe0f5c25884b50b6e499208ec1271e16045476781831eba001475984331ec210b42c58f5b07de44d2004cf5d1eae0e747ae8f5722521cdc3d291511bde0fcc0028eb3006601c40a78f5f02ba12140b48f5907720474004842d05ee3d6c20d8fdf196615747624169a2521cec3d583f3063a0d020aed1290e761d4405280331012005406f414fa2521cec3a880a50912446c00a8808823304647af867d1eba00147598033029e3d6c1f783a71add053e21681191ebe19f47ae80a5000a3acc0198f59071e35bc1f78f5b026a3c2c2178f5d1eb23d7c1c7867d1ec2161cb17844b1bde1f3c777810d1d9d04d60028eb300660e3c6b783ef1eb602942c68dd10faa1dc40d181871d71047605280051d6600cc1dc84bf098a3d84767810b016a1d5c39c874f225201ec06f8f5707d61214020911e8233046433e8f5d014a00147598033023a3d642168f5b07de01ec39f87d908923d742198f610b1604860938f0a823b19f47ae80051d6600cc08e8f5707e60e1c6b7411d82320efcb1141198cfa3d740028eb3006637bc08c8bd301c61cac39a83ef0fb23d6c2168f591d7243647778d311e1504667ae83ab1bdd042e0028eb309521314b028ece820f37bc7968f4d257e48fa07bc4072322490c32180f70a96070c21885bb1606434c2e940f7880e47e492140ef8e5a1d3c8aa40bf817e3b3a063c0bd1d9d02fe05080bd884e10a4a9540a1800a3acc05a8159006652843ab90130e9e302c06e4073977a0cf488d40599d9e02d4989404b895612cc5a48f5e807b1d1ca794009801219742c28f5d000a3acc6f7802d01560eac01e404387d60fbc1b280471ced00f602e87350fb200e6225867f005710d47b1400980123d5c2c28f5d0056108c0938dee805700247ab85851eba3c2c015842d16923d5c7ae8f5b07da01bc0578585000a3acc0298183226a39dc732814b0f7242343b687730f7e1f645f18449086a19347b14035a8ba1c32018d5e721c63c7a004c0051d663d5c7ae8f5f00123b3c05a80311e16060c1978159029a39dc77b917b0b5d00c60d681a91eae3d7c0028eb309121bac59d805f19b10026004810d1eae3d742c2802b884637ba004c83b0b5a3c2c7ab8f5f000a3acc244813700121bac67189c0801300147598159029a39dc77b803b011245ecab18e4e800b001401c802b00123d5c01a8ecf018200c47ae8405008604246f780a10079010e2a681070b5d00f6b1c8e76806b00247ab8035023237bc01880591eb900c60188d92806b00d401580f100623d6400285ad026a00f45884035836e00c60048f5700563d7c01c80050b0a0e2401a84850a9a127c06380311d9e12bcace87eb0f621d5477795710c4a3d845728f5a8063001401a8009005648142428f571ebe0e2401c8585020e50047858ef7021237bc01880a700ba1cb439887a90ee23dcc32983eb048500d601c80351cee012c08e8ece806b00d40158f5f00123d5c1c48367007200142c280431eba116405e8ecf095e0bdc26a856f0b3a01cc78580bf1ded02f601a8005001201c42a780bd0c82108201ac02b1ebe00247ab8389007247b473b80ef1eb60fc401a8ecf021237bc1958bd30e561e940838dc319a23c2a01ac0ef1eb600e48f68e7700123d5c1f88035063a00ac7af8389095e44ec3d987a9068103be01c91ed1cee02f40258ece817f3ccc32940bd80563d7c0048f57071200e40848def17a61cac3d88bbd1ec2558c1a1404b807200ac7af80091eae0e240028585095e44ec3db90130fda189427c8ef70e1a030c9a2404380563d7c0048f57071200e40028585080a029402c84451bde1f4c084909f2ae63b3a004c02b1ebe00e40028585001210542a28e7700863d6405f804b1eb6109421784311eba3d842d68f63014a12ac5b181071dee06347678681017a0e0474e87cf0ca2112a05fc0431eb200ac7af838f072e0a047ae404b8072002420a8e77000a15140158f5f0b0a012c6f781091d9e046478580a3081e053c667404b8072002420a8e7700563d7c0028bd31c721cd425587d91ec202fc2cb8f5c801300ac7af803900863d640048f5d2bd639dc0258f5b01de37bc6d48e3881df03bc0218f59009600e40048f5d2bd639dc0158f5f000a16141de810902323b3c78584af0146103c17b814f22d2333a077c0431eb200247ae802b1ebe0e5c140404b80123d740218f5900563d7c7fe8def072e00ac0048f5d1ffa37bc01c95eb1cee010c7ac804b1ebe2f4c39587310eaa1dc43f680f7090a03bc06080c31d9e3bdc257862481ef00ac7af8039000a1614ace84f51d9e12ac06081071ec214dc0ae400980863d640158f5f00720e3c07b87d30f9e1cbc0048f5b021639dc5e98def021204647678f0b095e060c1c0410b880e47b207bc0431eb203dc085802b1ebe0e3c21c80050b0a04846f780ab088a0fac1e5941682bb3bdc3298f0a824300ac21c85dd0009042e0158f5f071e00e41928f5b0012)) (q (ReplayFast.packedGroup 6 0x1ec0c380331eb6001475980171eae00dc039808900a60e141e083b51bde3d64053805d0e5e3ca2029c073002e3d5c0198f5b00f6061c03780531cee01f404a8def00a2107c3da409580a602e203ec0a713e1014e0448073002e3d5c0198f5b00f6061c03780051d66028c1f8805300f902267af80890fd60014759807b002e3d5c2448589012a13d41c48d92812b12ac6c94089802e3d5c03d87b1177a364a039c073011237bc6c9804b809601ea044c0171eae364c04a83671e9e10ac5904073812a001475980171eae00dc0198f5b01123b3c0398def014202fc0628f5924e20052062c4c5074a0bda05fc195000a04da050c0051d66005c7ab803700f60e1402e872b0e621ec43f6913b1eb20ed47af8589244d01ce0028eb300e602dc05f8ef680e701cc7a5824f014101ce0448ecf018a3d3400b8f5700f6001475984271eb2031c0398115822a3d7a063c0051d66052c0ac96071ced031612480a188563d8a044c0171eae0014759807b294202246f780a11cee4ddc0028eb3016a0e141db80a51eb102268098731012a005c86e8f56802f005c7fe80891bdd02fe2158f6304aa093c4f18f5481130e646c94017818a04747af80bf011200cc7ad807b030e00147598051005a029c02e872b0e621ec43d280170ee2068c21584271ec63d6419095712b32157432b83da817f04d477b811d1ebe0eec05f8e772bd610440b680c705ee141c0a7d4db08c104d608e8f5f00f600cc7ad80051d6602dc2938e43175e37bc3b19099022a3b3c9898d92823b031403d8187000a3acc2c4828101c700b4afd90a726fd03160028eb302960564af58e768177052c0b1919080fb4c1c3a1407b9ec210a403d8f5f1eba3d8421b8f6300fa10cc7ac80331eb60c8433f921b213e1f4c6e8407d9ebe0e3c0db407b9ec210cc03d807d1b4a046456080b9a6ee39da03ecf61085200147598f61026a37bc01680a700ba1cd43ec872b0e5e038c2198f591eba046473b804700fa3b3c0c180c480fb3d8407181191cee011c7ae807b00fa0bdc2198f5900663d6c19080051d6604d46f7802d014e017439587b106da1b0c39a87d90e5e015c26f806f018a060468281851dee3d540649215086e0ae47b183290bce009c0d8870f017202ec854846e818b00cc7ad83210f620db402b806f101a03147a684371ec62e3c3288f4b023a111a09ac0e300f6588a08cc0051d66056400440e3885200cc7ad84331eb20c847ab80e30fa21cb408c836d00ae06540378f5d1e1e02bcb188def17be19443ce411980663d6c2198f5906421ecc071c0051d6600dc0198f5b14921ea41f6834080fb10cc7ac80331eb600140718eb280f701ec03e40e389521304ab881351d9d01ee1c280331eb610cc7ac8321000a3acc1dd83bf1eba37bc057802d00ba1cac3d8807b06d901f621484331eae00cc7ad8f5d07da02bc7ac8cbb1e3a1f4c84f823b00f710dc590403380663c2c03d807d1ced014e02980511d9e022608a8dee80f704640198f0b00f63d5c0028eb3084a3d74057842d085e10c47ac8f6101c63d8c1c381870b16068c0a5814d22f2022477b8def0036579c7a7825902921cac86c85250ff2193c2b54135a02a5282071c0e300f63d5c3b7872f2bce37bc84f8f6100965a2a08ec3eb247103de0028eb3016a34c2019c42500660444767842f1ec2001475980b500f63d5c7ae80e301df0e1c052d31309661d743dd913a80f700cc0028eb301ee39dc2168f59084a3d7400480a502b23c2c0938def158225dc39581111d9e3bbc75c4033885a03bc73b807b007610bc7b08f5f000a3acc7ac84ab006602241f58401080e3d747ab968b2bda5582019c42f1ec23d7c7ac80051d6600cc77b80b701de39dc0a5807301ee3d5a03dc42f1ec20f3c03d4119881610243774107821a37ba019ceb9084a3d740778e771ebe0f3c2c38107023205947858187015e068c3b987d9023a00cc86c4119820e03bc73b83cf084a3d7403d8f5f0b0e156c0028eb322f2101c2048f571d5e12242d389bc820f03bc73b814b079e01ec8bc8409200a1df2077c425000a3acc0af800880fb00147598159084a002203dcf5f1eb600147598def005a10947ae85872c5e00ce0b48f5a802b43ec02e40098012005402680331bde01ec7a693511e7608740a7407b806604640ae821d04e500ce0048015009a0014759807b016a3b3c08c8f5d0066019c0868385077e3c2c7af858d01de19fc3428f631e9a10c47ad807d04e503be7ae8009002a013403d80051d6602d4767806707663d641df8f5f021a04d4785401582323cb400a821d044e09cc7a640159eba02940028eb3006601e439d909f001203bc020807b016a3b3c00a8067021a0e141df83b31e163d7c7ac858d22d60db40c38b21086e3d82077c119020e03bc0aecdef000a3acc03d80b51d9e02dc77b8009023220d41c28ac109220c8c1c192150db254d413b414f844243447a540ef843a09cc083407b9eba03bc03d814f02ba05a633f84311ec505767ae80ef1ebe01ec08e80a5000a3acc019844b0fa644943e8414f9d7a3d7a08ec38f01c710b47ac407b81de3d7c0048f5d014a001475980331eb60fbc03d873b0ea2037c0718def023a0e14b11411d8012001475980331eba3d7c7ad83ef01c637bc052807b0e7e1f6422284e1231e19747ac40e38752) (q (ReplayFast.packedGroup 6 0x1475980091bde00b400080ab0756017417b87350fb200547678433098a00e47b085871ebd00560048def07560014759802d015601743958755000252f40c88ec48013000432e80151ebe00247ae800100663d6c0028eb31eae00dc18f839b07da122419f87a70f5a1e943f68be30c2e017c76a84fa802b005c0904009884e000600b8f0b000204346f78b0d000a3acc0168035002a052c00480331eb63d641908057002e3c2c0378e232ae2198c73b87bb0e9e059439a8ef700c2525c05b80a90e2603747a681cf21063cb40228236806b30fc00b8f0b1eba000401a80ab020d00d60198f5b00123d64ab887bb0e6a005c7858001000a3acca4b8106802b00240008f59002e3c2c0198f5b000a3acc01a8f5d021a37bc560802d0156005201ac009002e3c2c00080331eb63d6419080051d6604346f781111ebe38e41cb8e772ae2198caf587b70f523d5c3f6956109120fac01a84f680133d6401d8f5f09563d845248f5900763d7c00080171e1600240868def072e0014759802d095202ac025805d09c21cb43a78043020a48540598ef702aa037a021cf5900763d7c00080171e1600240868def072e0014759802d01560174395872d0e721e942558f6100863d5c07e80531cee464420a92e080a73d640198f5b000a3acc34d83ef1dee569c6e1404b80663d6c0028eb3005a02ac018805d1eae1cd43ec844507d60fbc8c88e768077005c78581110001002600b8f0b0002044401d8def02963d647af839709563d840048f5900a610a473b8f5d008e010c7ab40099eb23d7c2558f61007637bc25480171e16012c0d48f591ebe0e5c0048001019a0014759802d0296005c78580331eb63d64190805700de014c73b816508523bdc7ae80b70156010c02e8f570e560c9c38781b1004d00267af814b002e3c2c12390030852160c0048e8b02ca39da029c4290011012e7ac8f5f09563d84af0803b802e3c2c08680019eb2005c7858ecf0076000425781271ebd000601d80011d9e00cc7ad8f59009655c400b8f0b024e0e547af404b800a3acc05a80331eb60c843d987b70f7e404c1eb93130c4a57a47b08ef71eaa10dc16a926e80773b3c7ac80331eb600147598def005a00ec587804b2ae100ee6f780011d9e3d642598f6107320014759802d00663d6c7ac832108523d74055805d0e561cd43d887a50fb256641eb803b088d010e0198f5b2bce02ac39587351e9e1e943ec8be32c6200ee324879c800300147598ecf016a00cc7ad8f5907d600047ae80431eae0fc473b803b24e202946d2404b8f6e1eec8098735012652f201dc0051d6602d400b8f0b007645e4992812702963bdc7af8189071212bc88d83810e99010e76780011eba3d640218e7708523d840c880171e16012c6f781271ebe12bc0028eb300663d6ca5e875d0f760e54ab8404b80663d6c05e89fe80873b3c0008f5d07d63d6400b8f0b000a3accaf5816502e63bdc0c480431e9a3ff46f7802d0152012c7af83bb0b4a053a025c397095e01741c0872a808757ac0238237210500061f580051d6602d40198f5b1eb20c8402b80171e1601bc1f783ed1cee3d5c023919124864c940a58ef70312010c05580b11bde3d34093822d04663d7c7a58f2d095e00040da9120808706240028eb3016a3d640198f5b00861d5c84c87611e5204f42938f61086e3d8c124824f1e9a08b47a54043831210e40028eb31eb2005c78594bd095e3d7c0938def158200b402e83cd0e55005e0028eb300f6061c00b8f5d023202bc2c58e7700e63d5c03e83eb2322052c0d1876f2132010c7ac804b00b1010e00b8f5d023239dc0398f5700fa0fac8c880470116014c0198f5b06463d44021407d802e046473b805300fa01444f8407d80f6005c7ae858b015e00cc7ad818700de0014759807d02b6423203ec07d1d9e021c02584351ec609240508f4c8097005c7ae8f5900962b041c78114809700cc7ad83210e5e427c00b8f5d015e0014759836b0096525c6f74087802e046473b80731eae011c03d8f5d0b1602bc0c3855b00660014759876f0fa6068c0d284490296053412e8087082a3bdc7a6822d04660324a0081e3255a14ea03ec01700f63d742c580af030e01f47a680950cfa02847b1808921321dbc86b81a48113001475980b5011201ea050c017023239dc0398f57008e093c7a592fb247102560028eb3016a01cc7ab8053002e046473b807b1eba162c0578033030e11243e987d70faa42643ff8771294203d498981a3034a12a41498f5902960c0c17791f126523d5421a83010bb63d8c93786f10cb501f60028eb3016a01ec00b8f5d0b1602bc0198f5b030e01bc38e8f6300fa11243e9909901134c4c21a8f5880fb005c664407380a6005c08c8e7700f63d742c580331eb600c44f8405380f6005c7ae858b015e00cc7ad80051d660e140398f5900a63d5c01b831f07da00c42228def0fa60ee43d5955d1ebd014e0398f59070a005c08c8e7700f63d742c58187000a3acc1d98def01c602b40294073870a005c08c8e7700f63d742c580af030e00cc7ad832100fa3d5c0398f5f09560dac3db909f0ee21f4c05d912280fb00cc7ad832100f6005c7ae858b015e0fb401884451bde1f4c025909f06d501ce1c28017023239dc03d8f5d0b1602bc0c383bf02ea1dbc3e980bb0345014e0a59190802f) (ReplayFast.packedGroup 6 0x2a7c5518a670056020c2d98649002e17542ec86ab0d5a1a94376935314e200c45448467104a04e456f4031a21e005400b85d50b7e1ab49a48009109a1c3430f402d85d2287200bd10f0f121c349a480150056020c0048a0306ae29c400b8ad919fd005e5338337153e2a8c2d98a031512005c5618467173e01dc93b855b103e1f344138a9309920b8c523402ba21e1e243869349002a2a7c0048a0314ce2a8c00286d723d216d497385b9027e0d24376802b08f22a241758953005a2a9c141911102762a4a016c5770031005600a800505065182015d49f25450056004870d26920014887802b0c8e2c24016801522dd00b69a4910f0e1a00ac58486d30c8e00240028ddf0e0e07cc15282fd04be37ec1038f38805700140168ddf005607cc21a803a805b0024139402b805608241028dea805738041038f3e802b09e49a7830d03e6378a004d10f0f121c349a480051a364aecae98643066e0d6c1a492750b621a942dc808303de00240388015047a582424180170056191c01c8b088057378c388866f1a8a19ea00bca9f1546299c56186491d22187200ac071041608b46ef8a9f1546299caa8881f0f9a0fec1fe83cf158610fc8b48a928013190c68d95d30b7207bc38680830d4a1ab495d9349048208fc12b820b00122a7c5518a672aa2192440e881910b620bc00a8aa70d0e4f6c35e86f7087e156c176802b184a0b6c617920f09ad005650e884727cd00266f180090c8e2c24383884705fe1ef2004c7110cde211c33d4005800a1e24386910f0012005c1d983bf024a044c08f92e50ba6574c37691c30029005e00285d50d4a1aac0048113236d00560bf8508801300142858065001217642e983b3002900260328005001217543a086ab0d4a03fc8db4009a21e00143868017027e020c004864300ca00b49a483b3069200c433d8ac70a1600dc4528273021a0c6a00bc0050f12190c8e180650a1600b43869349221e09cc02183bd07660d242e580170dae510476d92a308f20fa4025831500a1012e21b84d50cf2043418d8300802f001403280430b960d241d983bd005a4d243c486ed0a161c34887808303e64a24ae6941b08c610dc2ad8581252a2c240158fab009610fc00b405184be3ce47c08e831f060fbc0e840438baa47a42df810303e100b600291a529e60ecc1ad83bf002b4b9407f91ba800b005431d8005007e443c8dd8c9b0f2206ec60b94651ce5005600a85cf0b9a0d240028ec7027e443c93a94fb008600b201cc5810f0100b60dd862d0a160ef41d98ec7005a014402984d5022600e2029cec7005a00e4089857b033600640a4901e80a302342ba85ac805b3b1c09285f1006e06b40164043802a001493a81bb037a173c2e68ec7027e010c80580f8809736ac68f8ec31b11010e763801506920014a7d83b3027e443c02184310585010e01b803b886e506a01bc27900be0b3c041825f001217947bf40158a160054019c43508560f0a00acb3b000a3b1c09f803f2376326c00a83b70a163b1c229842909aa044c016c03901190056887803f1d8e04fc59d80052376326c2e886ed0a160f0c1b98027098e169c00c8014800b001401685cd0b9e0d5c1a98ec7027e443c1df83b31aca3b1c07f934d006e047caff8032807300c4004403787660efc07f934d1aca3b1c21795fd006e04948ca85750af6087c7d14037876600ca01acf710bca3f22019c67b00121134018c5e3156500b600283bd005a184c8ca402d800a0efc1d9847d1d8e04fc88780ff2b9a4d34016842f0cd639e2016c05f01060b3c76380090bc610dc559402b8be62a4a00bca670c06347a002c50b06ea001200ac05f0106342c3018be4800b008407f85ec8003005c785800507d600c47ab8001002a0ebc7ae80331eb60fbc73b8417232100160048def002a0e140028eb3005a00040188f57075e3d74055805d0e6a1f640158f5f088a111c2c38cbb1ec100c60158f5f002a0e140028eb3001237bc016800100663d6c244874b053500ae00a8385001237bc00080331eb60ed41d88f5d1eae02acaf383ed0e6a1f64578802a802b00246f780151eae0e9401a8f61006200547ab80091bde000401b810b20261cc4af3829a806f00547ab800100663d6c01b83ed053500de0188005002a3acc7ab8f5f0912002409980ff00663d6c01a8f61063e37bc01680171e160cfc3d387af0f4a1cd41ea922d17a6149477b93231ced00d601880090002001426684bf026500c600a8f57001237bc00080331eb6109c2198f5d1ec20e7caf3803105ee1cac2ae8f16802b001475980091bde00b400080171e16109c21a8f5d08663d8c7b080151ebe0ea42c3804b2c5e19f434181a70cc100560008015095210d48f880171e1603dc088800108663d840048def084e3d740558f630bb60014759802d00663d6c0378ecf032200dc01a8f4d04924d4420c4037832200246f780ab1ec601440198f5b00de00147598f4b24de2e3c127872f253e1d0ca4b87ff0f7e199432f8567087a0f6201ac00108663d847678191001237bc0558f6300a200cc7ad806f006a1cac397875f2d263d5416a92a11ded00d600084331ec23b3c0c880091bde02ac2ed80051d6600b402880171e1600cc7ad806f292e00d47aa8255032619f421e827317b608744278e76806b0c3c13b928d28ee0c0200ac0010536))))) (q (q (q (ReplayFast.packedGroup 6 0x458c5cd40c59c9a2e2421e80cb066e495c06240cb802e190c93e8bd10c062852062c0170c8602f46db8bc5177211b41e883f506e21f1484e87ef17f502f65ba80f5132602f45e880170b72017c5eb80cb221e326c24180c48197032c5ea8a1501e7183c5c440c581ea06640798b9b178a0f440628bd901962f545dc8ed124223cda062c0f7019603145ea40f781be03d6948801681e703cc50a40318fba1fc401840f381962f5405e8bd10c1e50145c440cb802e02f45e8861b01be032c594939681c711ac3e440cb96ea264c00b863f2582032c8b08014819706645cd8bc507a2005c31f80bd17a2311488b84df0196121444a87db0fde455c8228ed081bf017c5eb40cb817a0f745e840bd96ea005c065804f17ae1b3c50a86030c122f545c4863f221e3e545dc80bd01c6037c1e98bd881c71b8c9bc8b3b077652e411591d081bf06642d9865503322e6c72e8bc50906264a065c0df01962f5a06fc0df0d9228549da86091711037e06f855b01962f5c00b8a150c0618245ea8b89221e3e549da8ed10d4e051c61140df81962f5c00b8b7516c22f6417886c526f6215c42c87dd0f36203c50a86030c12077c8148bd517120a6434f910f1c9a4ed45dc80150d4a4b6c19b92912046066425786550bd5032e3038a14818f180c5e8401795c2032c9a480c717ae037c8bf932b16c22f4450a81df002d037e57080df018e499c5eb40df818e0b345eb40dd8d960ada063c0c717a203742ff8bd481bb25f406b80ca818f032c06e80c70c6a49f206ec0cb1ca62b82063c0c7019700644be40c792fa1b740638b8900fe4cd2063c70d009a16ec19b8bd906ae005450a81d9037254445dc828f0c0e2f42062c6c9142a183c9da8b88817f11ac97340bd93721a949da40bb83be02e60f98000805b1e2c01640b79a5a272a016c02d276202dc9d885730a8a1a9c212853a816f10ac85f40a18a8a15cc28f8998805b2a548478545010e00b48fc8274805b15cc2a280b7171a45a4282853f0a7616943538709097a0b540a2912f289e4c8402f851f0a3a04a409380830172565c2e781f526a200b405040b78ae610c44b890bf0e1610b43538b0105aa2c0c02f842519ea02da05cc2f3228502de04181f3164102d63258c5881633c945f440ad8cee4472055c5bb2a5902961ab8ce281270d5c59d40878c76513c00d404786760bda00dc09300be006c31d86a50ba602c428980ab26061744acb80b303b24cb4023851f134d006e98180ab0c7602c4289801b0ba202ccacb80470162144c98180ab0c76006c043851f23ee1ac414282ce810f18ec00d85d1260602c428980ab2042174c8fb85070a3e02b45e180a5010e1c24358807f268a04b41428104810f18ec00d85d1260602c428980ab0ba647dc28393030156408405680a51e7a4d1409680cb0d61006e058851301564c0c31d85bf00363c64043855123f20762043c5b90b7e18ec05580b1003602b4023851326061ab48af8507032e167c3828bf2808f144c981863b1e324304795401b8b7e1ab4049863b0036011c2ec81d71e7a3ba2023c63b20d602c428f85b9260601343868083008e16f40558513282e141c0cb85bf015a029405a812d280207bc04380b6816b4c0c026870d008e16f405580b10a26505c00d85b90a0e18ec8fb851f015a2f0c05280b50b5656b40418197016e571404340b792a618244d940b5816218ec2cf40b3a7a2174a058c0a51786115c2d640ad81562f0c98180a50c7602b42e991a50d5a1a94020915f0a9a32e2056c74701572f0c0529484815307ec6dd40a78c76578a052c0a50c76029c2ce85990d2a1a2434640a78c76029c31d85a2814f0c4434640a58b42536a051c5bd0bad024e6608092810f1adc0438ea68143254c01d82608127024c04ac63b28f1024e31d8093012a10c49b94095812616ec31d88ef2341024e9a4863b0b7618c411582c2811328c452382f1154d021e0418a7f06d2296a03ec1fd14a901ee31e904680ef43bc16f40738aaa4d4a038ce0f1f6a0e647084065a53219b485540619d6253da02bcb6503be286a025c061033216ec7768061033218d402b8bb100ba2f2c2338abd04d201948358983009621043c387dd0fe21a8419b80f3039a54245d08ad105f62fec1e783f1225e082ca138257045101961348061033218d45f5906b0b7618d402e8bcb00ae2ec45ea898300b24172030c61700bd017602f929100ca2efc55e8061060601745f5863500ae2ec4175944f11562f52032c06100ba2fac35a863500ae2ec43868065289e2f54038855b10a642d413482ed032a152c62f82b51c2901c623c91df04d1019602b8d9f130501869488ad080bb1c34948805d225e06ec03082ad249209a2030c0610e190176386929100ba01860248045090e09a202ec3e7252253f402e821920162b4202ec70d2522076202cc4671569015e67183572aa9014e2aa916123f218d472340519b82017a025cfe7009e2d92021c1df000100ee4e58369136500c6233817c805703ec693401597562ce4004c02b183200c4a658b95162e002400a82cd0002346c0f84039a4fa4b9c0f0804d223d00de1d881e080630024a408014805745fc00a4017859a000200acd41172a2c5c535805f0c1a181c69f861b1a7500264c38c6e800b0024002845506ea50b2004c7890e1a4d248878009002a) (ReplayFast.packedGroup 6 0x11e9ba804711d5068e59688c9116a22cc9ba8521116e040c458419b833624cc0c6887b0a9624940c88939003257dc46a86c103464bc449a41a3828a24e4035806f00d201b43258193274623d4176808521ee10c4731419b918a063443d8c5f028a0b9c45482171c6e40b4555804529f9065e17388a8832701bc034806d23c646b20c8d56b05f638f40c6887b0e0254c48ef418d85d223120c4c2e910e5060e1728864830336440ef8c3682fb0dd427f83570b2205f408483c882fb11c41ab84ff0b2217bc0be84d9066a26ea0bec425085a10bc1e28109269905d631c85c9042a4a3a0b9cdb5004d05c65238953033a2a4a0b7c2e118a905ae31b801881f70d6c1a4947d06f216e407d8b5682d3129c020918282cb3dac1008e1e827b12a44e28563027902a60548db9040239c2054c2070151058e0f9871082bf1b0c3638a2c80af015c5ee415d888632d20adcfc523e209b20acc2e912910556174898c829f139c751414d88c2103480241499ea6321a009c2e1002504f62ae89d6827716848fc413783be304209ac94508762532098c2e1006d016e273805a82431bb4a614077828a01da08ec6591b1d04662708e92821b11ac6ba40f38d961b8475a835080b7110c75f4007963a014c28c810d01e618ec25484df01c6001c290801b1d6a016c2e886ab0d4a1b9409587050232283c08e833b08a2283208cc63b0ba21a94372812b0b62137c09082e10231048638282e114720cec2288a36823b281c50b8a0f0d8e0da4ade855b0aba477c5094119941228e451084650232408a02dc33701c6137c92095db00b6282451c8a411442290c23290230b6604663f18b5a80b7016c089c2e1141d016eaed83370036119481187e10fb620443f282e1140e285c0cc86c72bb20da42d9864709760a5493240078a42014c08680f3248212a4029863b1d6a006c0f992df025204ac0918007128206741748a08800f375c5c280532bd6001c1b485fa800f3c346ec8e6b000e416c7818f070e663c4c3c7805b048a4c3a086c10d021f2c74071410d963a146431d80f3021e1afc2b184df0e521f74086811308ca408c19b85d10b621a9441b93b504fa006c516839d2569044e51282f11471043635f85630df2217408987e90219044e1708a38821f281c5048519141e0184086c521003503ce290917f09be006c07180f30ac61afc0868a1706d20b3428c86e5141e1a9471a410d81e6006c31d84df059a146437294ed0d4a1ca496d87dd066e409441c40f3aad618ec50f82cd0a321b94a7686a525b653cc059907705d20d94594895480a7286c08784a500a6044c0794053954603cc0298a1b05ce0b845008a450e1a0beca1391f92cee05ac16e40f394364524552805301aa286c1708a45023228bc13e86c1023a0734a0f87930fde4a4454e8643021a29940798a9113da458454395a114dd04769488a9d0c8603cc0868a6515224b9c4f69161152e2a1c53785b30abe119c1e8915c823345fc08c410d81e636b2029c0f3021a014c0b84119809e2a8a086ca1b26ba04345518119009e28ba08cca1b05d225440d38a6f01e604345518131023229f41498a1b023a03dc0908aa50da60b9c50082fb12ce0d32090ca1b021a2a8c0798a9114de0ba44a8812114ca0b9c5008f1125222a1cac68a9c8243043455180f302621aec36f88410fe21f7450d8a9114de0ba409a8950823b29bc079810d154604c408c8a7d0d761b7c42087f10fba286c54882e912a204745528121026b155c5988179028a2a1a090c0f30d761b7c424880b152229945a989f90f42156c8ee8a86823b03cc35d86df1092202c54895090da629947ec89f882331aec36f88410fba408c08ac33719c5043608688c70949044e4af895105f62c8a086ca1b021e29bc0868a7d089e03cc5488113154a040c6d68a648227251cab58a44821b286c9ba935c82172dfc973410786ae3b9a081c33b08d104062aa835e81fb0a246a640fb8b8a4762069c0d31a7903d60258be880ab1b6402a40f39436043c2a882e723f22802050c5b90c86346c0598d6316ae0a141bf401ba32e03dc00d8e31085223f200dc01b14ba03ec17b8a0b232e03dc5298b4701fa0284857885d10160b841738a3513ea0b3459781a71ff64b4c5268a4b089e39449b140a18036465c07b82ed07422c8c51a401b81ee006c8be8a22803703d452b80f7232e54245258a0b01f60bdc0798a550b660404050801b14a255e45994101941603dc0798a5501ea295c2d980fb05ee1b1c13e91972a12292c52980191ea227b45268a5121fa3c14232915c81fb03dc8bf949c81f703dca4c9375146903de52d805f01eb282c948810081e7282c1709481146903860798c0f01ee113c174898b01ea03a407080e7237630048d58ac50c864a4483591f723423024602924901f503d622782e9131630048d582e1158a2fbc3219291034e41ac6048f1101e903ee8888c0281ef54248a640f59806444460240f3a3560b8456294ed17dd037e28f892e819730d46ca82f11929031e1159478818b4da461c40bd8c8651e201cc5b324b500de05e803717aa53b400b4037806e03d40cc4037806e185c05e917f01bd00de50a80370c1a2f5a01bc0170c8603140658a15018e1b2c93e8039006e1b8a065c017142a190c065927d018d032e50a835301e5031600b8643018a)) (q (ReplayFast.packedGroup 6 0x34034800300d601bc443888903b6221445f888d20ba502c02f84f3110602ac00d40658006013c036405d800617fc0b086210006017c2e080b32692011e9478eed21a100360238003001a017435d86b90d6a232c2be88d680bb000c02e80690c1a1b7c30586210036029444184ef289e222202ec00300ca0174001805f25224d6a036c0030c0e017c4e7816080cb019431d92c1013221fa032c003008e181c02f81610c6638b4775866700ca14d2034c0470122210440c87c700da2104a7687f129ea025c034807b19264d6404240698b7618ec94782c3000653d4047870d0432189c8ca958729ae10b403482d50a6501a603580691cb6088c731409985d2218204bc05f000501b6461935b0c8601bc034806d05d221e47fd929111e624c41fd8623066e16cc93e8160810b01ac03780848123011c0488841012e026494881988133024410e8841012e224c3e3806f00d202647fd906b252224848d688f081334a4443b4097903201bc0368e970c4655448eb869d02c2191c8ce88c90c861fc4035806f0a5e247417492c110f902464208091012e026444795090135026617582e72a12219204bc0030e1a073440c91d70c8e01b4aa8816100de3a5c04b919d1159025e40c91d70f8e1e1c037806900da08a434182e707f222ca048c09112f2228a048c091112621043f8806b00de025c44e919b11320264a7f8896813301bc03588410fe2466c44c87c7237e23bc44f409790821f1c1f18897237e513c44f409185ce21fc3068002810b22d48cd88b8808f22bc44880118006003e948805e801b013c001c0030022003443382e9115d003600182e10305000e00188c50022000c17088de8007004404b8003001a0b8c448888e801b000c44888ae800736b4001806f00d2003400782cb1d11003e001800d001e011c034806f00da39fc15982d5159a160cb10910c808f0034037806900063a640368e7f0426085c15982d527123a3c16b804725e2021428680911f32039c0c6817f0de63a6c21a871f1d11024623d837b280d011e006806f00d2000c74c806d1cfe0acc16a93891d1e059c0c680471cd9021600784c3032e064c46c82f1119d00360078003001a01ac034842d010a085c21784250666541c1f4936f00460cc4a638291020a024472d8e611cb2397c0778e4a8123003c8ea8098810b003c0018aab010a024471591d5085e0fa49b78291013306240c8816c81234754180408580d201b41658e7c808f01bc03486f31d3610ac74a858b060a2362007c00300d601a40368145090e0acc72a82130906039c1f2802680070214023821d0122003c001809900d601bc036950d23aa3bec118822f045a420c77a8d751dfe3bc47f28ef903ee074c3ba878d0612099a098d02d051a02b2042c047026236cc31f8081010a01ac037806d26de3bec117822d10ea3c6485692ba8263011c042819b034604c40cbc06b00de249c48e88f7032e46fc82787c5275a240a098c0470336068c0408085034a04c446c41a5832640b431c82170d5a0a34067419380de064c476928311e1068e035806f1246237449b891923a6157c3fb885d26f6234c14292ab05be0bb411790511aea05820cdc54b008e02040cd81a1885e422a0cdc541090211fc0b9419380d601bc03491ad03261f14a6789168323065c0c888dd05c2230a0cbc06b00de01a449b891d122246b48e290c8831b0634470419180de01a48d681930f8a1fbc485418d85c223220bac0810282085c33a81750b8d0626037806d11b2248449189271d2e207442d8753119e0514367828507c105b603788f311ee23c4941814511d9011e0b6819a8023004482c804681370ba443140978c4241aa023c047031a21ea023c8c5002215448fc8196802301ac03781890322011c48d809b1202466c3f987df00220bec46282e910f60b9c454809701aa24a45cc890e802306240c88047118a01bc03581890322011c48d809b1202466c3fb885d1272068c008890f1c76235436086f50c8e4e1417682e910f6069c0cb950f235e24cc9088934812f06240c88047034e01bc035891b013624048cd87f50f9601a48ed91af11ea46b449a40118322062402381a300de01ac48d809b1202466c3f888050fe61f9c3ef846706060244008809709c20a8435f903f20465504557850f15520e1c46282e903421dbc84f909906da20ac2f38f20834706240c880471236156c2ae855f121e0a7449c409b8312064402388c50c424584174887a808f188402388b92ad62cb428c88fb0a42238c9ba8905059a01a4036891d0b06040c2b187e911da217485782ed22fe3fe418a831704362334438811104a2036404d8eb6808f2cb428c86210a420b349ba84df00d601bc0d281a311f24ef417480471ff221ba0d1c55d08da0b349ba8b2d0a4214640d1956b0fe61f9c26f806b05d2499c0b0906110d223a45a78b22834b068c3f987e7116e22c445a855d091e499c0b041a380d601bc8cd8fe311f106460c48925122606440cdc6210ddd0646ab5892722fe233c0c89375120d064636086ed165a137c035806f08da159c29887f30fbe1f9c2908519096e23940048369204a4ff40b041898322066c0d180370c424b040c441a3965a068c31086ef258215240d2887d10d64dd4290886f020621a20d2c54b0a8e21b20d1c6210dde36dc2a482e90345) (q (ReplayFast.packedGroup 6 0x51ec29581271875001e33e8011006606b400382f1150100ce6f080a90e0606140cf807908561cdc0b182550311004607e8de11d0e02a2006c08700fe53b433e821d001a0044170803301fb001c51d403384c607e46f080a9030e4c52008d56504c605c2006c03705c2325451f860918a5002e978806b29da0c042de86ab26de190c58e800d001615242a1814705aa53ec11f91910bb10036355807f1f2a050407e400ba5e201aca768301010e190c005845505a21a342ac80330f11002e35285b90d56071403594ed06022c7497882ed010e190cb21819309be148c2a9800b092e46940068011009e1dea008c8530021064ea768087035e4bc418085bd0c86064c346819708a20a9c4dd855883271a942dc86ab038a53b404381af06022c742de86ad0c8610ac0cb82a70bf226ec4da801b11a2359c0638f48806710d421585b90b7a1a9441885cd078e00cc095836080d7190c03586a5032501aea76805f033a069432185d3010e064c03586ff2c81069671981a38c86578a0cec9ed29da3314364857e833705c417481a5129105c6043867d034600da0b6cb6703be2872069c747035e04b2062c171010603140ef8bff033a2652006c0bd0d160f7c3218f7705a210d43a381d50c8e53b404394fb1c8a06bc344945f092e137c59d913d0e0a002c2d882f711a24c7c006409d813a0ba4017408d81c22d6203ec07d18fe0b845dd407d80fa231c17b808d1ad6183c53c408d80fa2cb428f8bbb29da0ba44e380d7011901f65dd82e7164e01f46b0864305d241ac4e3407d80fa2eec1738b270c860ba48b089c680fb2eec0418d2909de0b9c593804f01a60ba44e38ffb1a0e1c340e681c101aa4a446b481a71e22087c6ad8f952b560bda030c07d066e18ec043816d00363ea496090e1297209ec35486e3208a137c0cd81ad162a1b1493285b314862a8453d8061151d05b603e804d217a18ec0cb807103e6021c0a5860925824384ab686a903b21e54371821d01c24114b1081df11a239ec41a8df680fb18eca1c407182da07cc04381b5003601c463684390d1609c419b8c411b664114614807c836b07cc043904529b6152c2c18e130a5a182446841b1a5e2021c2ac410f836231340878c750c1e28e20d8c1b118ee28e4290810f18ea445c3018c70836306d402f410f836e043c63881bb00ea06c20dbc1b7037731dc0878c710c0e28e20dbcc79010e00540db8563208a31aa0dbc1b518e6021c63c810f18e2266ca398e4116521e120dad2912af5043e5b7810f18e6186c56d410f8c2e043c02f8c76836328e43048c4c80d30b3c03441ad810e19f4513800714550696043867d000e25320d1c0071421066e04380150cfa001c53441978e8e588c2ec41938ce22fd48ad411d832e064c08e406b8da21b2404186d50da60b3c9958b2100021bf40358064832f18ec5ae86a50ba6064c354901b2015064e55b82710d1d06460ea81ca831f15445f9418d806e55d42c740fba7fa408a04fc0fb24f9000e001809e8313000c4064183aaea4cc2034c069010505fe85b852882db109c21a94c52c8501ee31d86e529da1a94a7992db016641dc03d836482c30cdc08c414d834e2152093c55f0ace308207ccbcb284655ac04d40f78a222cb2052c09b014a03dc07c8d8917960b84ab58c8e81f3026c05280f701f211043bc411d810e451207cc4412ad6336a07bc6dd01f20474a158cd70c0e03da08ec44101f303e45e582e701de2cd207cc80700be18bca118bca814b03e400780a481df07a402f40a581f2026c07780a519b604740f48d8705f6049c64c816b17e230cc13e90410d4e1aa435986d30da2402c041820b0b66554440d882112b6145c1ac413b900a20bc2c981950d0e095c9614127993214748a3411d8136029464840f9813603e417380ee81f3026c07c94bb01dd03e604d82fb0cfa258c139942681df0294073c225179902ae0b58c2e814b01d43b3956b18a1026e5e780ab1b1a02940558d8d0136148466e40ab80be2a2c30686071b1618a46c2409b9516026c3088d8c8137026ca4092cc814b2cb4a0c409b951618246c2409984123c52036c6e50d4a01b446387472ba501b6036831705da0c6c933917f03e61b9435286a90d9a4b7ca7688c7125a40d404d8de3013259dc06a812d242a0b7a04dc6a50d9a2cb400d864301dd02660008de3040259dc11a8b0b01f2382c55885e31452183c08e8d6b1212369a036c0a50136026418a82ed24ce45fc0f99351165a137c37286cd25be40d40368a6d153629e448f8a8c81370294055926722fe07cc000809b0dca1a943668b2d25be53b41879677046a2c2c07c824b0dde1684463811101ce2ac4077c5d1029a03ca073ce0b1dba3e4c7468201031e27a2055cde90dc902960938b2c81371b9435281a70c8647e420a85d0813304ec596406da6a253b4029806d118e180400d406d80da4d4450e82e90eb2254a036d35129da01b204bc60d01231b4436486030105023e36493ea810b1b24284406f9d4a2872036c5ff00a501ae0418f27018a1574034cc27008629fa032c5e51f3d01764f589e70c9627ba008cf750105003665b8cdb19e62e9467240038022000c17182e1111d000e001804f000601a402e800d00a6181c0b085b911a63f9c02f861119c618d4227835711fe4a3c27290ab027e2432006c065010e) (ReplayFast.packedGroup 6 0xa65c89395172233a45c8802919e64a446a1402980e23394035844f0c2e00647fd8643196e2aec014806919b632fc03c911124ee1fc467d808305f61b443a487070ab6191c09d406980e2185c00c806b089e01a42a58aad11764dac1558cfa805301c430b801919ca01ac227881f103a1fdc42d807900d257dc2a58aad23ba303467d80290c3101e60388ce5196e185c035844f19b632fc8888cfb22c22fec2338cc280e32e441738f1b15f901ae00594f512b901a60359143028a152c034953880d752cc31f826f0d2101a622790170d4e10cc717404b85163b92016c081026205040564013805a004c31a906b009600cc016929112ad012e009802d0c6a41ac9488084805b017c01686c90026021c07a91eb0d92021c07a8f1b011d00b60169321002500b602580130d9200b40cc8b4d1e364fa2016c6c9002600b402586d312b61b4404186d50d6601ac2d9802d00f62b4c78d88da8097004c01686c90da6256c3688083010e1aa410e82e7179a02c40cc85b326422e8c4128139203255fa009c0690066004c08782e100d21b24009805f0da22eb433485ff01e9004e03486b30da2004c02586df10821f74369807108ca17fc03e404b80d200cc02f86d3009601e4232866908bd012e02f8669009501e6009806900f20b8436a80330da62da43ee848d01b200cc02f8669191e1c044d240798d66119c36f88410fba01c608a848a80d31b24034807100ca03d2038c6c90da2020c034806b8c062872034c6c900d201ac0488a9280d701a4364801300e201ac174896d0d921c04a54957f0cfa1b243698b6d0d52406409c82e70ada4f5a035c0690d9201ac03880690d921b4404186d50da61acc948870112b601e43018a9e80f319242d9807900f709f4410881b24ee180c5614079984e30cc5d28c1480e31b24038929105d254244b640718d9201c4174801912d901c603486c91ff601ae04884e280d31b240348d530cd21b2400294cc80d31b24368808300261b5436986b30d5201940298c471ae609f423280691b5616cc41088370d46206c3cc87e32086123417382ed27362d4416c87011ff6082c6c492551a3d01a636486d5188e014c36880831a22010c16781e923d5019608e862f0009004e36486d3005e004c0328b6d05ce2d042708b1e80cb37a403280690456036c36986c9013901a64b980658d921b4c36a8013183a1b440418307059e02ea009c6d30d9200bc019801280c3276c67c4041889e180c00d403b96a6006a01ad4e31f0500ce077805f1a920b0a008c005293500360538035165a00cc088917f208a485481a800b118e0b3437286a529e6465431d85d1016600341b28b292c6602540ee811d00f6038c1c181f3010e000472b801100ca09ac4bf4033806a40d400588c7059a1b9435294f3232a18ec2e880b3001a0d945949633023a01ec8bf904501c607cc04a8197165a021c096915908a200ca01acb1d0016021c8a2800b0e2e18ec08e8301269232f486882d8806703cc129808c802304f44e289c31399003600f90771eee107478c400ba5220012003c0350bc617847b440058346346c3218005050a001c2fe86ab2c8647fa002c0071a36001405081f0800b53b402f800700d6190c00587c9000a574c35586a5032e590ca0384dd0602411408b80831bc602247c5400b800e01ac02f80bd03ae346ca7680870c8608ac87086af0d521ab489e80a100160d24191819709ba134c08b9247022201fc0418001164203140b693ef0856375402180e08017438435686a92785001e03594ed0c86001c2e9800b001a004415b86a90db230b421a84270d2608ac8704011800e002c00686430ba601aca768087043a3ad4008805f006600ec7bb8041018e00f4a3c82d905ba1aa490a86e50dc6048c09490bd010e017c020936f00c24af44b5814b26d601c42968ddd00d201e473d8bb51bed01e61008dbf1b9a461c6e340699eda08047104061810e017c0208061033618245f94041859e148c6b39547010500ee32180b30ba6031ca8b4033a9da004403583008023002c003913d0c86174c0358087050a00440198f77064e0ca4a639131055201fc2918fdb264d00ce14286430166174ca76808729f600cc16f814101a20324061908701a500ce32180c70ba500461428643000e174c06382d8801b346c0f78d1b03da190c2e98ec7227a346c04382850db248741609221275e034406682db2126499c76c400b800e44f41a486430166174c0058f9529fa050406382de8017001ca9689b90c8602cc9b78d1b1f2a06c40a392c8800f190c356800b05b2031c00580070d5a003416d8f95028e12e43c481b0801b01ac35685b90016001c00694ed0d4a16f435582d9038a017c00886e50dc604ac32180c70076098c019860905ee158ca4a403b8cfa05c417080fc806701f42b18e0c802353b41c18d1b010e190c041801103ae176419b804106c6316c2918d6705ca254c01d816480530bdc2b18cfa8023020c1c195772c160b143bd82cf00d24e644d7400d8b72001c043803713b2021c01b82e9135a18244a640078d5a002c16d81390b7216f435285b10d5601ac68d94ed010e190c10e814b16522b5c61781410052075c0408f9501ca17640e2838300fe0cdca6d941700822c743718167242a137c6e5800d000e00dc06580151ab22cfc3ed84670fde)))) (q (q (ReplayFast.packedGroup 6 0x47d415f831301e22f6c5548e05005501de0cc800327d202242a58145015e01dc3bb88a71c3501de04480bb00ee41bc92440bb83420222057c54b028a083480f908b055a080a049c0032362279a044c00328e901ee001819927d2000c03d81991e36524a03dc003033200647a8801305c24104653405f80062fb404480f480a311cc002400380be000c4c0870c802b157c00a40038006184400b40478b8218d4059804725cd00ce3d181b9027d003e5c080168007000c019800f140900ce007803312b1000e00780510b0a000c41689428007014403d84ef20ba210441f88490fba1fc47f6880b012600142af90c70f2e5624a0587a12b92472c429876503160fb412a80af1102000a049c70d108a02ec42f407b8e1a2114028858500f624f450780190176001405e8093002d01ee386919500a2161406189430032084403d40bb8a96051405d40c3908a005c05e8005107211cc56b8942817b0144279905d1092202c2c2855f1b8a1e84a728053026a549452f40bb841a441a028c0bb006e003c028894281770b9c007894300a227f2058d2c1000902a629d80048133005c3088609010602640538c2c81330d7400b8611013202a42898df5072a0e9c6f884271be502661ae8017075a02c4230854d0a2647e413980988163005c1d683ab040e3dbc7988497015b173c37740a988c22aec6f940a78c760a5a052c33b002d02766d78b431ae1026e28d8b2c812b3c4400240918a06436a016c02d0e35023e321828503aa084c7f0920d1ab90236170805a80d3493402dc05b001a268c94887251902320c4d1806918c2016c0468c7d011e0244002911100ea321a048c48313e6326a047c0691906268c02d8017011e180403e408f8c8616e46ba927d1a3602cc527846a811b3c6c4d1406996e20b9c1748add1ff6267202dc9a915ba003c642404faa3e0012004c145000b023c00b8005001201a40068c8f0c1e28f2004c095000a0024027809d000a4dd453a8005059a4dd4048808f002e0cec242809507d62cb426f808d06721f74402805b0cfa10f43008461014a408493381051af247c476b936309663e6a02dc0950122023c00b805b02062a0a02dc005001a03e2027c09501220014027808d011e005c6159375034e0b3460f831b0672040c12b87e10fba026c391880521ca016a04ec005059a0272052c09501220fac047801708c23e5c21d843d1af50276002808d011e005c006926703e600040ef860f1b01025600280df009d0246002804f01be0014006804f000a36b46879375009e00146d68d0d011e005c6818b232ad60bb40a7809a811f00148878005118e00147268385014a01a463d810f0d7e023c644856309c202446d18e9318b2216419b84390a421f9c39383c2812300140068069191e0e1405286470c9e192c6458c8d1aaa4f92047c069009e3c6c419406980d2005c1708005001a2f2c3078a1280d3001488782e1176e02345af8385014a0bc40028e4d175200345e580750606148403480370b063b442708e3f0d0a09dc7c4406985c200140068bcb234e01a2046cb1d000902263258198810b180400b4005810a0014306808d14250216046804f0112021406b8bca811b0b9c0028089009e27eca7a860d166902260078004810b017c002ca89166e013c94880051b12361c042864b0c8641ac6be86030c1e020c00b80a1294e49f46af81611a71021659b9291000a3624052860f151101ee2dd8635251d01e621e801680b700346184009918e005c81a805b001101c6009904080b74dd416690351a4a00349338d371a6a55ac02d809a809f013c17482e516e6258ca768bcb01ce53b45e5917f021a01a69f18a12809f25ec4cf806913aa0b344bd899f009e01a44ea807124ce2742038c98f12960b3402c406992c6002c4e9860d1295013e4bd899f22fe013c4ea4041874a005a014c3ad002d006e1cc80178036005c82c801b031e00a200dc017163a005c02094810036265c00d8069021e1554014c0290ddd01a600d848516d601c462e80410b72494c00b800d089e00a47fd929100d247dc8d092488037006c038946c8037006c17091b30d820bc4181884317e6005c0068ffb2522113c035819904ca2c6a020c041180e01c400b800d00f601e40208cef0d8224ac00b82cd165a137c227804119be33bc01492c11646335c65082ed1c12205c0ae407b802e4dd403cc0412c4901c600b802900e2078421a817a80e301045c5816f2ad6005a034cc5718a2314c8888c4a80b3176c05d4041802e003402040298dda00a48fc88428053190c01480590c6a2baa02cc0290c6a0662014c01b00b200a43218af680531bb4301802880b3185c02c8017165a1bb48fc86410806144423580dd03da565c8f44059a2fe005a014d4db089d005e0388635002e4a440384017805201ec35a807900e216eca7a8dc1089e005c1738af500d22bcc2af808520ba2cf44298059087210fc1768aef06962bb2042c07900e200a46e08af509d2055c82782f680d34b0403c401780f24b0403d8079108601c401494f51b8213ac82e8849101620fc7f685bb002e113c33682c900d22e1c9c2855f0f420164176818d08720d2c5c1407b80e201ec948884280f701c4014803317260b9c9488afe80f300a44ae800b089e183400d407180be00a2035c183006d01a6046803317dd) (q (ReplayFast.packedGroup 6 0x26c053818301aa026c01780d5013602dc05380d900de53b40bd80df0186180c04180a701aa026c7fa811523f2027c049807b2522547401540df80261e2c17d81e92311035605380b720b201bc06a81ad03190356053905901b901be0378116814f037c08280d51c06379c043851d0aa206ac2d58f1b20d6104ca9e9095014d041606a8087125e380c082851d011741ac78d808b0c82490c053c0a70ba90416497859b1c61022e0228641011503de78d81ab28950376a768182816f035414385c30bd1029e0ee85b9010500a60148f230036376a014c01703963762008c0111eca03da008c36300220d5c05380290a9a47e484a8e0503f606b40b7402981ee16e41a780a700520b3c76586d903d6549a014c357002209dc7fe834f014e144c7658d1b02da3e140148dfa815303d41748f1b0219029e00881e4813303747f1814680ab03e4054401181ee52bc03f8099002253b40fd40118c76020402a89cf05c2004204cc0f7295e1f247fe8099020a029c2fb868b016d04161ae836301ee06e45279078816f16e46998eac813303dca57807f2bd60d7431d87c90b720d8c7fe94ed038e07648ca81b9013207fc10080552c3a029c29a8429020a1a2c6ff8dbd1b9202da07bc1f1010603dc0fa806501e20d5c0cd40f783e2020c07b81f706ae066c0f281fd29da02020fec07f0106066c0fdc09d05d6045a0fcc1b118b107de0f886f105c203f417180ae83eb03dc0f241f181ee00340f2c3570ac9076e1ab867d0aca03de1ab81db01ee2c1404381e392d60776042819b00a5076e04180850336021c02941d3829a03242ae80cc802f0e4400b41d1871e005a0e7c393002d07361cb801683970eac00b41c58746005a0e1c395002d07061ce8016837b0e2c00b41bb8886005a0dbc3a9002d06d61b480168363139c00b41af89da005a0d6c60f002d001629e8004834b14fc00241a38a8200120cec3e7000906562b88004832311fc00241578902001207dc54b000903e62a3800481271514002408f8322023a018c2e10a7100be07d92b1000a00bc07e80311732052a018cffb01f500be0ab80f901f63fd401b8145005e15744118093006220142c78aaf087206540f291db079e035481f41578f3e03ee0ce808301f6191c07e806501ea1b4404485b90c1e0ddc00b40fb81fa067404180fb0f1600da07dc0fd033a020c368904101fa019407a8135087e16140ce80830b72190c948802b02ae1a1c41787c70fba052c07d800507ea0cdc89e40fbab06547c0a280fb01f1067604480fd00ca180c07a4103a6c6201440187dd0d3103f60628103001603d40ce929100be4a4401580890b7203d409a86430142051407e944f2a3a001207ec1450c8602cc68d803701fa10fc62c80050c1e137c01782ad092a005a0cec19d011106862d986bd00720f44233881b11424f8484240fb805e03ea04fc643013e259a081d3210205054630180a10105040e00580f5018a00dc07e8769000901fe032807e81fb03f4948802a81fb444409a8ffb012606840819291005619f4378805f0a4a05442fa80fc82a3068c07c855f0b0a0a4c360861910ae1fc4ac4815101121dfc3019381005e259c04141a3a22253fc09a41a185ca024a0cfc675033b180c041419b8c12005a0adc15b002d003e943800e832f10ec00b419385c2036a0a1c0f905d201da079c143000900ae0158e6901e5000e00193e68023000c008418f800633f202ec00300b901be001806e816f000c05b418d80060fda041c0030105062e00189aa8313000c5f3418780061bea0c2c0031a55060e001850882f7000c9cd417180062aea0b7c00317c905b6001825e82cf000c5844165800615b20aec0031a5d055e001931a829f000cabf414d800653ba0a5c003134d051e0018d72828b000c5e0413f800632a209ec0031a0104ee0018c14826b000c5d1413180063422096c00318d1049e0018d1e823b000c68a41178006254a08ac003136d044600189dc821b000c4f5410380062df207ec00316cd03e60018bb281e7000c65340f180062a9a077c003163d039e0018b5081cb000c5a040e380062ba2070c00316a903760018d9881b7000c65640d3800636c2068c0031a4503360018d768193000c6ce40c78006355a062c00317d9030e00189ee817b000c53340bb80062caa057c003157d02760018a028127000c4c2408980062872040c003148d01ee00189ca80ef000c4e0402b800601dc002808900f636bc0498f1b1b2e4ecc05d8d1d0056005c21d8acf1a9e413c6b884e727ae04e40a6402b81120af40158021013900ae001808901263c6c6cb80bb1a3a36ac21f81a7010221546a7807b1b5e01dc9d9814b033202bc13e80050056030c17682db051a02f2061c6c11c121c842709222817b0c6416d82dd0d5a2bec4d84081800602ec68e807b1b5e01dc04480931e364ecc6cb80af000a04e40a080811a9e35fc17682bb0055020604480931c0a020404e88148057000c6cb8dab087e01ec6d786c10332121423392330fe61fdc3f88f2110ba20142d886f50b1e191c5848b25005502760018077000a02240498f1b1b2e02bc03d8daf003a00940b5817305da04e404e8d7f209e353a05dc0891ff6024a057c0031886000c9f6813905f248341428077000a022403d8daf29da0b1c71d92691ae22e9c5e486bf0db2) (ReplayFast.packedGroup 6 0x14c0dd92b681074b7c001407b834e01ea040c6bd0d7e01f203dc00300da01ea03fd17f000501ee18d8273000653b437286a520b20064335862a80ef000c4638003059a0034933806480e706ec2ae86c3036a4acca9d407183763afa032c1dd17ba06b450b406383762452030d03500050156212800a808301040de8e1c802f072c0e080171c2d012e0dd807914c100b631c802d042e1c6ca8790d505ba048434481748073499c001402f805e000a01ac003001a155400191171c9a000c59681e280671bac001402f801a1182015cfc71faa0734712402180061b8c365815a8027145c23a84771c8a399a005c05100a9000e0058013000602240108033035900860c1802f0017000c01a803905d2002c009804b033e045a005c003001600d4009867d013e00e417480c31fea045432180b7252200aca8e80a100f5004e010800b01ba004a010c021010e004e00580f505d20b9c009810c80bf017c002400b8016052a01ec1b5096d000e001814f03060bec03280f70041000e017803d05d2000c17d8065021a045c04b907e80bf190c3558157193647da010c0210006006202ec01b002e381a025c003022200f4a76805d0186017c025807b0c86045c3018083294e49f40b0807680bf000c0a881168097044403d81bb03f100f6001814a806b00e40c14027807a017c02582d30dda009c01a925703ba020c65e896880bf012c6a5834f0a06009c01a925708e253ec0ee80ff13ca020a01ec04b05a61bb428185d305463f42013c04b1a96140c025803509fa18ec7bb836324ae017c2e6803d00fe590c013812f02661354214934b0d29009e01a804b0c763ddc1b191f324ae017c07f80f900fe569c31d8f7706c6407c013405fa9e616fc15180268097017c02580ad0121017e02f863b00961bba02fc03524ae11c402f88510135017e281805f2b1e10cc75d405fa09e4d2402580610b7e017a030c04b01220d3c07581090a0629cc060803524ae11c403094fd1d42553c42884cf09a223049b784250862059c03181711f92389c0e68fd680c3495c0258091069e03ac06081730305017e048834f0561012e23886ed093a12640258b4b014616fc251404b8096030424e86ed009206fa025c499093a1bb47e785d0806b495c0be80730305008631a80208067000c0a78003004218d400c95090dda06ac019927f109500ce010863b000618d400c802b2a1200cc09c8009006a0b9c07a805f018a0a841be81450ab6132a01ac2e70269008601a85bb00064d24059802103b100d600194648043008401285c9006900e61738032806b009c10c80ce8067000c01c8013806a004c9af80030066022c0094035800600cc073801308a606b404e40339e7a004e001801901ae004c00180611ff20592009c00300c2004c070804b006a03bc072801901ae039c0388033031d01c62af8acb122a0cdc08240338016000c00c80610026035c2dd80350cda0a7c9a485d101660d247cc81c900663b4a030c0030c6a0062025c003003218d405840358006006402580b103ce00d2025c0030032205c00180e500163ea400c866d02ca155470281a701d2413c8e1817901764854097813909be4f5a01ac00900a203b42aa8009006a012c9f995848073038c17080ae806b06440ce81a28027458400980032082053a005c003029d00160d1842f0009000e9488ffb001600bc001803501aa00e47a88193005e00ac030808302ce005406f4061805e037c015818707a202840e98189242216a201cc0d50006002c01a929100563fec01780df01520b8406d80812a3a054402d403581aa3d4478d8ffb0016000c0179291005600d435980a7016a0cdc047803912ce346c0ae806100e2373c04683d105da05340bf86f8807300ac04181670b6600e4063408f8016023c04c40c7823a04ec09e80d104fa119c2af883710ae062a05ac6a52279029e352913d02e200ac19b80610dae026a04cc2f91b9d00d601a92910016000c2ed81671e3600ac7fd80a700730054069860301e100561e881a1002a51ca01ac083246e00e401a408d81a610fc0644071824e047409e80d10262192c08c406180e2049c08e80d100c202d4098407182ba0f441fa87c50fde0264294814d0192031cac080cc807307547bc40359aea020a001c64300061bbc8b080fb002601c4a91400381aa01c4a23803500160354038864320d63fec0179291005609dc11e8e8101063f94001403583aa002c06a80710c8641ac7fd9291005600bc01a808303de511c001c2cf000600e4021813a806b41ac36880350cf2503a01ac277059e000c0f6803502164d4201ac46102e21d1c01a4039859e000404181ff007101c60058643011a01c419b855b20d600bc948802b1ff63d4406f83d10312061c8ab87f5030a1f2c41340718c8601c2046c643011a01c68b08070811b4a44017802b001603f4321808d020b49f404140fd9ff600bc06fc2e10259035607d91f88073035401c8819105e0624445818481ab19240c4408d8ab61604046864905c204fa046c5b32c9e023205ec00901f6069205bc0930ddd029e09386030179027e04d84531b36020c948802b0b66026c08393211e36156c2ba8579032a05740b3889b022a0ba407e409b83ba020a045c18308520d546fc82732142048c0458e0280df02dc06a809b00de029c0a1406f81aa))) (q (ReplayFast.packedGroup 6 0x7c02d80c300da02d4019855d0d8e005c1b895bd015a06d402380a8803f002c00e8013002201fc06d84df00060b840358bb1177e007c00bc00308c2036c01c8337020e005a00ec0130006012a009c1ad0026004403f80db09be000c033801d00b602842ae807303762b2c04f80a5017e190405d401d803a5424041401d8006004400980db005600e426f806708c200ec03d8643017e041c0148041218e1f843ee8723100a00f407a830901d9004e00580c3035a044a008c0db0056009404a8083035a0372005c0590016007476f808d010a0044473400b810a002c040800101c5002e00580270102004c0108035200a1182013cfa900f2020401a400b80160214067803501aa036c24f92130942034c3548347021201a40d9807080170154005842d004e033c21283ca804f01540058425004e025a02ac02700aa021c04bc08102b5021e0679262810b1a9c04080d480f34bc403040338066030403c8096803b020400e4053a52e028a028c00d00ce0144327929700a501b603380a280a7014c327800d0161014602986550c9e191c14986f10332014400680f680a70b9c32a864f05c2176c378800d015a1f0c04d40518212543a00ec035003a0212000c11f0001013e0928000807304ac000402b82520002012c1230001007608d8000802f0f1c00b401b89c20092009c00101ee020401a801301de045c08d86a701a216bc0ed849e802703840308001004e1614040904d00a2044452c80e9006a021c084801d02d20404009804f08c201642af806d0055005e00b801a8003042c00040338376065c05a400580120012012ce6f2045000601c803301120454029800d08c2000401280b880a7047408a8dac804b04840298025037604dc689405380a6345c0ef8c128243065c03c818100a5047600680dd010606b4044803281c700d4250407d85c2027a025c03705c2025a012c04b08c2000200ec025003a01f2042c4a101c6129a015c02b010a38840e88e28810b06dc0e78fca8037010470c801b1f75020e041893b015d00f60428a62804301fc0104003a24e000a018c03d006104668de8002801b003400140bf817e000a08bce75000504564968002819700f40654111968a000a087c46b0005043601e866e821722f40014109807a0c02083cad50005041601e820e81ff00f4abd40fd807a451207cc03d02a503de01e8ad081eb00f422d40f19c62000a077ceab000503b6872800281d73b8400140e783c2000a072c03d0f05038ea9b800281c300f457040df807a25aa06ec03d27b1036e7e6800281b3445c00140d78a3e000a06ac6e30005034e367800281a31b2c00140cf8a2a000a066c03d1311032601e8c94818f00f44d040c5807a327202dc03d00b5030e01e810e818300f463140bb807a28da05bc03d18c902d601e8c66816700f45bb40b1807a2dea057c03d141102b601e8ca4815700f452140a9807a327a053c03d17f1028e01e8bfc814300f451f409f807a290204ec03d15c5026e01e8ae6813300f45fb4097807a325a048c03d1955023e01e8ca2811b1444001408ba4ba000a044c5210005021e165800280eb01d40014083807a0b8434b40818a32000a03fd045000501f670a816a80e300f49f840699c2a02aa02ecd7f0011007e2ae8aca8003000c9368003163a000c01e80690002007c3a38e0700ba3e6c219843512e20c047c6820100ed017600f874700b901a600f907900cf2c74001401f8006003400f80671f05007e00f82051e85007e001803d003e14340348003001a499c029801f0a3e01c40428a8c80e3000c01e800d00a64af4001801f09be06d40388f9b15aa01da03dc03d12b1019e01e8276803f000c37480031f4e01ec00f8e07038a3e5c92391f0803f000c03d8067003e491c1c1407b9f36070c7d3406f80ee06b401e9316809f01f40378461004e01ec52c804e80fb00f403780270362052203dc03d00f6009c7ea804f0aba052203dc1bb1a41013e01e804f27410156214805480ef00f4920406f807a51aa036c035004e47c4196401380260c2a030c03d12ad01667b28002808725d401ec003059a000c03d807726ea00f40ac803d00c201ec03b86050006016401e88c70072020c03d8077165a137c021892919e200340378955129e3afc02940438006016402186c7007a231c01c808300f601dc59684df0fb61f941748955129e158c0da953a80b3000c01e80868087000c01e9059008645fc51540438006010c01e88c70072020c03d8077165a137c030807f144a28cc516893f02be158c0da903919e1010e001803d26ea45fc513403d800641649ba807f008600f402c8c20807b000c036800100fe416401c807b00ee00f44c84043800601b482c9375007201ec03b804300fa00f44ec406d80fe00e40f9405980064dd401c803d00fa01fc02c800300ee4dd403d8154807b000c46381ad000601fc036800d007207cc0458003118e4dd401c808300f601dc59684df125211943ed87e50112312461e80810ac600f2044c2e9011901b6001806d0111023602189e0811700e40308d4700b2306a044c07700fe022406c82e70072018458c8059159102260019059118e4dd4041807b00ee2cb426f808901160b9c4b0896f00e22592045c003001a01ec1344089807201eca6c8076810f01ec03b90591ad901be037807700c2) (q (ReplayFast.packedGroup 5 0x20c00980030cf64cac68d81d71ff6006401185bd193644f401d802f223e001c03e4013800a01ea008c00500061f0c03d4005801e002c00a800900260014001801100360b9c17086030186027406487c3018a0ba406380171ff602dc88880fb00bd006e00d801e8023019c176801d00420094082800b00ce005404c80c30012004c00280010c86075c17480cd00d2008c2de93f7193600440d78062804b0b840044021803a007e004806705c2029a00ec00b05da00540048013000a0004033800305e20b9c061801b019602743e1864303ae031432582e9018e01a47fd80230b7a4fdc05b8c9b002206bc05281028037180c0024015802a154408b80d1000a037c3018082802b47e406b801500c100260058013000a002401b811701a23fbc00e8199160e034400d82e32642007c321807b0c062ae200fc6ef20d6024c02181a101bd00760028009006e045c068801b0c6a41ac018401b815e180c0594009800a0024041860301be003e0008067021d002600585850002004c033800901fe41dc08280fd16760134883806905da005a004c00300020024007814129f5003e80f800e80130004011841d0b7a002464d8064801f00640248045007e01340bb802b001d00660338109185d005e09c805c802b15440d49200800b03dc0338053000a0374000801300ce000c3218d1b03ae002400a80b117ba015c1788051143209ec0ee82af028201c200ac00b0002190c00481d71a36004c1709291016a02a4056805103ba0abc00a81a101f1005600580fb01e6017a004c00b03ae190c033927d01ce0c8c0458364800b3fec06e4001800203dc06e8ffb0016000406e80f7003a004c0048199174235d4ae98f1b17ba2c1c35580048013002c00080dd01ee007400982e11aea574c78d80ad016a02a43558051000b005407d80048003002400c801b0032004c00b82e1003e066400480671aea3fec78d81f3021a00dc02780010c0602548888b9c803f005c0188019003b019c00181090059005e0048019002e007402187890359007600c8017001235d47fd8603016d0066004801300ce000c03093490032039406b80f10232192c0758ffd0cf6058a00bc009002e006e6ba860301bd005e00480170c063c6c6ba80c8802f10fc009800b01864aec19b801b00fe016a004c00b0026020c03d801705c24d247fd8f1b015602ec00480a0802f002c9a48ffb1e36066450680370013444407d800900bd004e00b800300ee2fac301801317c1005e001807700260b840488603011d004e06c8003011201ba008c55b0abe02f2001c0750026000ca8480dc8007002c00e8013002201fc06d84df0006) (ReplayFast.packedGroup 0 0x1a003c00580670002002400a80050022)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37307 : (runProg 6 (evenMask 217) (s37307,get4 s37307 0) p37307).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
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
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4075 := (m.poolC true [13, 35] [4] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4145 := (m.poolC true [19, 37] [2] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4249 := (m.poolC true [21, 62] [2] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [19, 31, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h52 h64 h76 h84 h90 h93 h103 h114 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u103 (R u71 Z322 71) 103)
  have u69 := (R u103 (R u71 Z326 71) 103)
  have u67 := (R u103 (R u71 Z329 71) 103)
  have u79 := (R u103 (R u71 Z331 71) 103)
  have u87 := (R u103 (R u71 Z332 71) 103)
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u39 := (R u103 Z1977 103)
  have u50 := (R u114 Z2560 114)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s37307 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3757,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u52 Z980 52),(R Z5070 u84 84),(R u52 Z980 52),(R u52 Z980 52)⟩,⟨Z1954,Z5443,Z1954,Z1954⟩,⟨(R u52 Z2672 52),Z6838,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨Z290,(R Z4145 u84 84),Z290,Z290⟩,⟨(R u57 Z1250 57),(R Z5164 u84 84),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u121 Z2128 121),Z5621,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u52 Z2885 52),Z6978,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u76 Z529 76),Z4583,(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R (R Z1604 u79 79) u87 87),Z5258,(R (R Z1604 u79 79) u87 87),(R (R Z1604 u79 79) u87 87)⟩,⟨Z2271,Z5715,Z2271,Z2271⟩,⟨Z3256,(R Z7357 u28 28),Z3256,Z3256⟩⟩,⟨⟨(R u7 Z707 7),(R Z4948 u90 90),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u103 Z1808 103),(R Z5352 u90 90),(R u103 Z1808 103),(R u103 Z1808 103)⟩,⟨(R u103 Z2444 103),Z5829,(R u103 Z2444 103),(R u103 Z2444 103)⟩,⟨Z3519,(R Z7691 u28 28),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3818,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1079,(R Z5089 u84 84),Z1079,Z1079⟩,⟨Z1975,Z5474,Z1975,Z1975⟩,⟨(R (R Z2743 u54 54) u61 61),Z6866,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z335 7),Z4235,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1366 u28 28),(R Z5189 u84 84),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R Z2185 u122 122),Z5645,(R Z2185 u122 122),(R Z2185 u122 122)⟩,⟨(R u57 Z2947 57),Z7054,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u76 Z587 76),Z4659,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u1 Z1672 1),Z5276,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u76 Z2288 76),Z5751,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3333,Z7465,Z3333,Z3333⟩⟩,⟨⟨(R Z779 u12 12),Z4986,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R u52 Z1832 52),(R Z5370 u90 90),(R u52 Z1832 52),(R u52 Z1832 52)⟩,⟨Z2493,Z5864,Z2493,Z2493⟩,⟨Z3613,(R Z7753 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1128 u94 94),(R Z5122 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2045,Z5502,Z2045,Z2045⟩,⟨(R u126 (R u114 Z2815 114) 126),Z6895,(R u126 (R u114 Z2815 114) 126),(R u126 (R u114 Z2815 114) 126)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4299 u90 90),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1391,(R Z5207 u90 90),Z1391,Z1391⟩,⟨Z2222,Z5669,Z2222,Z2222⟩,⟨(R u57 Z3031 57),Z7179,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4908 u84 84),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1735 u50 50),Z5296,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R Z2346 u125 125),Z5772,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3382,(R Z7524 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u65 Z849 65),Z5019,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1862,(R Z5388 u90 90),Z1862,Z1862⟩,⟨(R u121 Z2544 121),Z6732,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3665,Z7808,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),(R Z4051 u84 84),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1195,(R Z5141 u84 84),Z1195,Z1195⟩,⟨(R Z2082 u72 72),Z5599,(R Z2082 u72 72),(R Z2082 u72 72)⟩,⟨(R Z2849 u39 39),Z6929,(R Z2849 u39 39),(R Z2849 u39 39)⟩⟩,⟨⟨(R u76 Z467 76),Z4467,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5240,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2243,Z5689,Z2243,Z2243⟩,⟨Z3107,Z7260,Z3107,Z3107⟩⟩,⟨⟨(R Z674 u46 46),Z4928,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u114 Z1757 114),(R Z5320 u90 90),(R u114 Z1757 114),(R u114 Z1757 114)⟩,⟨Z2405,Z5797,Z2405,Z2405⟩,⟨Z3443,(R Z7594 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z932,Z5048,Z932,Z932⟩,⟨Z1903,(R Z5411 u90 90),Z1903,Z1903⟩,⟨(R u52 Z2619 52),Z6795,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3712⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3761,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u52 Z989 52),(R (R Z5075 u84 84) u90 90),(R u52 Z989 52),(R u52 Z989 52)⟩,⟨Z1959,Z5450,Z1959,Z1959⟩,⟨(R u52 Z2676 52),(R Z6844 u28 28),(R u52 Z2676 52),(R u52 Z2676 52)⟩⟩,⟨⟨(R (R Z295 u69 69) u72 72),(R Z4163 u84 84),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u121 Z1277 121),(R Z5170 u84 84),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2151,Z5625,Z2151,Z2151⟩,⟨Z2908,(R Z6995 u28 28),Z2908,Z2908⟩⟩,⟨⟨(R u76 Z574 76),Z4603,(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u30 Z1620 30),Z5263,(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨Z2276,Z5723,Z2276,Z2276⟩,⟨(R (R Z3260 u125 125) u128 128),Z7398,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z716 7),Z4953,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1820,(R Z5356 u90 90),Z1820,Z1820⟩,⟨Z2461,Z5835,Z2461,Z2461⟩,⟨Z3545,Z7727,Z3545,Z3545⟩⟩⟩,⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R Z1099 u54 54),(R Z5094 u84 84),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R u103 (R u71 Z2012 71) 103),Z5480,(R u103 (R u71 Z2012 71) 103),(R u103 (R u71 Z2012 71) 103)⟩,⟨Z2764,Z6878,Z2764,Z2764⟩⟩,⟨⟨(R u7 Z340 7),Z4247,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1374,(R Z5193 u90 90),Z1374,Z1374⟩,⟨Z2189,Z5650,Z2189,Z2189⟩,⟨(R u121 Z2957 121),Z7068,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u76 Z591 76),Z4695,(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u65 Z1695 65),Z5281,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5756,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3341,Z7483,Z3341,Z3341⟩⟩,⟨⟨(R u76 Z797 76),Z4990,(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1836,(R Z5374 u90 90),Z1836,Z1836⟩,⟨(R Z2503 u128 128),Z5868,(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3633,(R Z7760 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3863,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u7 Z1139 7),(R Z5126 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2054 u39 39),Z5507,(R Z2054 u39 39),(R Z2054 u39 39)⟩,⟨Z2826,Z6900,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z424 65),(R Z4311 u90 90),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1427,Z5212,Z1427,Z1427⟩,⟨Z2228,Z5673,Z2228,Z2228⟩,⟨(R u121 Z3045 121),Z7191,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u79 79),(R Z4912 u84 84),(R (R Z647 u69 69) u79 79),(R (R Z647 u69 69) u79 79)⟩,⟨(R u114 Z1741 114),Z5305,(R u114 Z1741 114),(R u114 Z1741 114)⟩,⟨(R u126 Z2382 126),Z5781,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3388,Z7561,Z3388,Z3388⟩⟩,⟨⟨(R u65 Z856 65),Z5026,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1868 u116 116),(R Z5393 u90 90),(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R u121 Z2551 121),Z6753,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3674,Z7826,Z3674,Z3674⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4075,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1205,(R Z5148 u84 84),Z1205,Z1205⟩,⟨(R u57 Z2091 57),Z5606,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2853,(R Z6936 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u76 Z479 76),Z4511,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5245,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2248,Z5698,Z2248,Z2248⟩,⟨(R (R Z3121 u116 116) u122 122),Z7294,(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩⟩,⟨⟨Z683,Z4933,Z683,Z683⟩,⟨Z1773,(R Z5326 u90 90),Z1773,Z1773⟩,⟨(R Z2423 u39 39),Z5807,(R Z2423 u39 39),(R Z2423 u39 39)⟩,⟨Z3452,Z7613,Z3452,Z3452⟩⟩,⟨⟨Z943,Z5053,Z943,Z943⟩,⟨(R Z1922 u69 69),(R Z5415 u90 90),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨Z2632,Z6803,Z2632,Z2632⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3789,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z1049 u29 29),(R (R Z5079 u84 84) u90 90),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1963,Z5457,Z1963,Z1963⟩,⟨(R u52 Z2686 52),Z6851,(R u52 Z2686 52),(R u52 Z2686 52)⟩⟩,⟨⟨(R u7 Z302 7),Z4203,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5175 u84 84),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R (R Z2162 u46 46) u58 58),Z5630,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z2928 u128 128),Z7005,(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u76 Z579 76),Z4619,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1649,Z5267,Z1649,Z1649⟩,⟨Z2280,Z5730,Z2280,Z2280⟩,⟨Z3318,Z7420,Z3318,Z3318⟩⟩,⟨⟨(R u7 Z723 7),Z4959,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u52 Z1824 52),(R Z5361 u90 90),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R (R Z2477 u46 46) u64 64),Z5844,(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3551,(R Z7738 u28 28),Z3551,Z3551⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3829,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1112,(R Z5100 u84 84),Z1112,Z1112⟩,⟨(R u103 (R u71 Z2019 71) 103),Z5485,(R u103 (R u71 Z2019 71) 103),(R u103 (R u71 Z2019 71) 103)⟩,⟨(R Z2770 u125 125),Z6887,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4267 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1378,(R Z5198 u90 90),Z1378,Z1378⟩,⟨Z2204,Z5655,Z2204,Z2204⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7086,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u76 Z595 76),Z4711,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u65 Z1703 65),Z5287,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2321 u61 61),Z5760,(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3355,Z7496,Z3355,Z3355⟩⟩,⟨⟨Z811,Z4999,Z811,Z811⟩,⟨Z1846,(R Z5379 u90 90),Z1846,Z1846⟩,⟨Z2507,Z5872,Z2507,Z2507⟩,⟨Z3642,(R Z7767 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3875,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1146 7),(R Z5130 u84 84),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u103 Z2059 103),Z5590,(R u103 Z2059 103),(R u103 Z2059 103)⟩,⟨Z2832,Z6918,Z2832,Z2832⟩⟩,⟨⟨(R u65 Z431 65),Z4351,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u93 Z1484 93),Z5219,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2235,Z5678,Z2235,Z2235⟩,⟨(R u121 Z3055 121),(R Z7238 u28 28),(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u30 Z655 30),(R Z4918 u84 84),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨Z1749,Z5310,Z1749,Z1749⟩,⟨(R u126 Z2390 126),Z5785,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3415,Z7584,Z3415,Z3415⟩⟩,⟨⟨Z875,Z5031,Z875,Z875⟩,⟨Z1879,(R Z5398 u90 90),Z1879,Z1879⟩,⟨(R (R (R u114 Z2607 114) u116 116) u122 122),Z6779,(R (R (R u114 Z2607 114) u116 116) u122 122),(R (R (R u114 Z2607 114) u116 116) u122 122)⟩,⟨Z3690,Z7834,Z3690,Z3690⟩⟩⟩,⟨⟨⟨Z247,Z4091,Z247,Z247⟩,⟨(R (R (R Z1229 u72 72) u84 84) u87 87),(R Z5155 u84 84),(R (R (R Z1229 u72 72) u84 84) u87 87),(R (R (R Z1229 u72 72) u84 84) u87 87)⟩,⟨(R u121 Z2112 121),Z5612,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u103 Z2859 103),Z6946,(R u103 Z2859 103),(R u103 Z2859 103)⟩⟩,⟨⟨Z493,Z4539,Z493,Z493⟩,⟨Z1560,Z5249,Z1560,Z1560⟩,⟨Z2256,Z5702,Z2256,Z2256⟩,⟨Z3211,Z7301,Z3211,Z3211⟩⟩,⟨⟨Z691,(R Z4939 u90 90),Z691,Z691⟩,⟨(R Z1791 u39 39),(R Z5343 u90 90),(R Z1791 u39 39),(R Z1791 u39 39)⟩,⟨(R u103 Z2429 103),Z5812,(R u103 Z2429 103),(R u103 Z2429 103)⟩,⟨Z3472,Z7626,Z3472,Z3472⟩⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R (R Z5057 u84 84) u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨Z1931,Z5432,Z1931,Z1931⟩,⟨Z2658,Z6811,Z2658,Z2658⟩,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3803,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u93 Z1067 93),(R (R Z5084 u84 84) u90 90),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1971,Z5466,Z1971,Z1971⟩,⟨Z2731,Z6858,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z309 7),Z4215,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z1362 u28 28),(R Z5185 u84 84),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2175,Z5636,Z2175,Z2175⟩,⟨(R u57 Z2940 57),Z7024,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u76 Z583 76),Z4639,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R (R Z1656 u94 94) u128 128),Z5272,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u76 Z2284 76),Z5745,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3323,(R Z7449 u28 28),Z3323,Z3323⟩⟩,⟨⟨Z768,Z4980,Z768,Z768⟩,⟨(R u52 Z1828 52),(R Z5365 u90 90),(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2484,Z5850,Z2484,Z2484⟩,⟨Z3574,(R Z7744 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3837,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1121,(R Z5117 u84 84),Z1121,Z1121⟩,⟨Z2030,Z5492,Z2030,Z2030⟩,⟨(R u126 Z2807 126),(R Z6891 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z395 1),(R Z4283 u90 90),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1386,(R Z5203 u90 90),Z1386,Z1386⟩,⟨Z2212,Z5662,Z2212,Z2212⟩,⟨(R u57 Z3021 57),(R Z7134 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z599,Z4731,Z599,Z599⟩,⟨Z1717,Z5291,Z1717,Z1717⟩,⟨Z2339,Z5766,Z2339,Z2339⟩,⟨Z3373,(R Z7512 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R u65 Z840 65),Z5011,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1853,(R Z5383 u90 90),Z1853,Z1853⟩,⟨(R u121 (R u114 Z2535 114) 121),Z6717,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩,⟨Z3649,Z7791,Z3649,Z3649⟩⟩⟩,⟨⟨⟨Z141,Z3883,Z141,Z141⟩,⟨Z1187,(R Z5135 u84 84),Z1187,Z1187⟩,⟨Z2067,Z5595,Z2067,Z2067⟩,⟨Z2840,Z6924,Z2840,Z2840⟩⟩,⟨⟨Z459,Z4443,Z459,Z459⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5236,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2239,Z5684,Z2239,Z2239⟩,⟨(R u121 Z3059 121),(R Z7253 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z663,Z4922,Z663,Z663⟩,⟨Z1753,(R Z5315 u90 90),Z1753,Z1753⟩,⟨Z2396,Z5789,Z2396,Z2396⟩,⟨Z3425,(R Z7590 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R (R Z911 u84 84) u90 90),Z5037,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R Z1895 u39 39),(R Z5402 u90 90),(R Z1895 u39 39),(R Z1895 u39 39)⟩,⟨(R (R (R u114 Z2612 114) u116 116) u122 122),Z6786,(R (R (R u114 Z2612 114) u116 116) u122 122),(R (R (R u114 Z2612 114) u116 116) u122 122)⟩,⟨Z3696,Z7847,Z3696,Z3696⟩⟩⟩,⟨⟨⟨Z268,Z4111,Z268,Z268⟩,⟨(R (R Z1234 u72 72) u84 84),(R Z5160 u84 84),(R (R Z1234 u72 72) u84 84),(R (R Z1234 u72 72) u84 84)⟩,⟨(R u121 Z2121 121),Z5616,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u103 Z2868 103),Z6967,(R u103 Z2868 103),(R u103 Z2868 103)⟩⟩,⟨⟨(R Z518 u12 12),Z4555,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R u93 Z1580 93),Z5254,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R Z2267 u12 12),Z5706,(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7326,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R Z701 u94 94),(R Z4943 u90 90),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨Z1799,(R Z5348 u90 90),Z1799,Z1799⟩,⟨(R u103 Z2435 103),Z5818,(R u103 Z2435 103),(R u103 Z2435 103)⟩,⟨Z3501,(R Z7646 u28 28),Z3501,Z3501⟩⟩,⟨⟨Z973,(R Z5063 u84 84),Z973,Z973⟩,⟨(R (R Z1948 u46 46) u54 54),Z5438,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2663 u116 116),Z6817,(R Z2663 u116 116),(R Z2663 u116 116)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z982,(R Z5071 u84 84),Z982,Z982⟩,⟨Z1955,Z5446,Z1955,Z1955⟩,⟨(R u52 Z2673 52),(R Z6839 u28 28),(R u52 Z2673 52),(R u52 Z2673 52)⟩⟩,⟨⟨Z291,(R Z4151 u84 84),Z291,Z291⟩,⟨(R u57 Z1251 57),(R Z5165 u84 84),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2131,Z5622,Z2131,Z2131⟩,⟨Z2888,(R Z6982 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z535,Z4587,Z535,Z535⟩,⟨Z1606,Z5259,Z1606,Z1606⟩,⟨(R u76 Z2272 76),Z5717,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3257,(R Z7358 u28 28),Z3257,Z3257⟩⟩,⟨⟨(R u7 Z710 7),(R Z4949 u90 90),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1815 u67 67),(R Z5353 u90 90),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R Z2450 u79 79),Z5830,(R Z2450 u79 79),(R Z2450 u79 79)⟩,⟨Z3521,(R Z7692 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3820,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1082,(R Z5090 u84 84),Z1082,Z1082⟩,⟨Z1976,Z5476,Z1976,Z1976⟩,⟨(R (R Z2744 u54 54) u61 61),Z6874,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z336 7),Z4239,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1369,(R Z5190 u84 84),Z1369,Z1369⟩,⟨(R Z2186 u122 122),Z5646,(R Z2186 u122 122),(R Z2186 u122 122)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7055,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u76 Z588 76),Z4663,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u65 Z1689 65),Z5277,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2289,Z5752,Z2289,Z2289⟩,⟨Z3335,Z7469,Z3335,Z3335⟩⟩,⟨⟨(R Z780 u12 12),Z4987,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1833,(R Z5371 u90 90),Z1833,Z1833⟩,⟨Z2495,Z5865,Z2495,Z2495⟩,⟨Z3619,(R Z7754 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u7 Z1132 7),(R Z5123 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2047,Z5504,Z2047,Z2047⟩,⟨(R u126 (R u114 Z2816 114) 126),Z6896,(R u126 (R u114 Z2816 114) 126),(R u126 (R u114 Z2816 114) 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4303 u90 90),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1392,Z5209,Z1392,Z1392⟩,⟨Z2223,Z5670,Z2223,Z2223⟩,⟨(R u57 Z3032 57),Z7181,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z632,(R Z4909 u84 84),Z632,Z632⟩,⟨(R Z1736 u50 50),Z5297,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R Z2347 u125 125),Z5773,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3384,(R Z7526 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u65 Z851 65),Z5021,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1865 u116 116),(R Z5389 u90 90),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u121 Z2547 121),Z6733,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3670,Z7812,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),Z4055,(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1197,(R Z5143 u84 84),Z1197,Z1197⟩,⟨Z2083,Z5601,Z2083,Z2083⟩,⟨(R Z2850 u39 39),Z6931,(R Z2850 u39 39),(R Z2850 u39 39)⟩⟩,⟨⟨(R u76 Z470 76),Z4483,(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5242,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2244,Z5690,Z2244,Z2244⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7279,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z679,Z4929,Z679,Z679⟩,⟨(R u114 Z1758 114),(R Z5323 u90 90),(R u114 Z1758 114),(R u114 Z1758 114)⟩,⟨Z2407,Z5798,Z2407,Z2407⟩,⟨Z3445,(R Z7596 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z938,Z5049,Z938,Z938⟩,⟨Z1905,(R Z5412 u90 90),Z1905,Z1905⟩,⟨(R u52 Z2620 52),(R Z6796 u28 28),(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3762,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1023,(R (R Z5076 u84 84) u90 90),Z1023,Z1023⟩,⟨Z1960,Z5451,Z1960,Z1960⟩,⟨(R u52 Z2683 52),(R Z6847 u28 28),(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R (R Z296 u69 69) u72 72),(R Z4171 u84 84),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5171 u84 84),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5627,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z2914,(R Z6997 u28 28),Z2914,Z2914⟩⟩,⟨⟨(R u76 Z576 76),Z4607,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R (R Z1631 u28 28) u64 64),Z5264,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R u76 Z2277 76),Z5724,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7413 u28 28),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z719 7),Z4954,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u52 Z1821 52),(R Z5358 u90 90),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2463,Z5836,Z2463,Z2463⟩,⟨Z3546,(R Z7734 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1103,(R Z5095 u84 84),Z1103,Z1103⟩,⟨(R u103 (R u71 Z2013 71) 103),Z5481,(R u103 (R u71 Z2013 71) 103),(R u103 (R u71 Z2013 71) 103)⟩,⟨(R Z2766 u125 125),Z6884,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z4249,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1375,(R Z5195 u90 90),Z1375,Z1375⟩,⟨Z2194,Z5651,Z2194,Z2194⟩,⟨(R u121 Z2961 121),Z7069,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u76 Z592 76),Z4699,(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u65 Z1698 65),Z5283,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5757,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3351,Z7490,Z3351,Z3351⟩⟩,⟨⟨Z800,Z4993,Z800,Z800⟩,⟨(R u52 Z1837 52),(R Z5375 u90 90),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2504 u128 128),Z5869,(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3635,(R Z7762 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3864,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u7 Z1141 7),(R Z5127 u84 84),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z2055 u39 39),Z5587,(R Z2055 u39 39),(R Z2055 u39 39)⟩,⟨Z2827,Z6901,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z427 65),Z4335,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u76 Z1430 76),Z5214,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2232,Z5675,Z2232,Z2232⟩,⟨(R u121 Z3046 121),Z7193,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z652,(R Z4913 u84 84),Z652,Z652⟩,⟨Z1743,Z5307,Z1743,Z1743⟩,⟨(R u126 Z2384 126),Z5782,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3390,(R Z7568 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z859,Z5027,Z859,Z859⟩,⟨(R Z1869 u116 116),(R Z5394 u90 90),(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R u114 Z2592 114),Z6757,(R u114 Z2592 114),(R u114 Z2592 114)⟩,⟨Z3675,Z7827,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4079,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1206,(R Z5150 u84 84),Z1206,Z1206⟩,⟨(R u57 Z2093 57),Z5608,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u103 Z2854 103),Z6939,(R u103 Z2854 103),(R u103 Z2854 103)⟩⟩,⟨⟨(R u76 Z481 76),Z4519,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5246,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2250,Z5699,Z2250,Z2250⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R Z7297 u28 28),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z685,Z4934,Z685,Z685⟩,⟨(R Z1787 u39 39),(R Z5340 u90 90),(R Z1787 u39 39),(R Z1787 u39 39)⟩,⟨(R Z2425 u39 39),Z5808,(R Z2425 u39 39),(R Z2425 u39 39)⟩,⟨Z3469,Z7614,Z3469,Z3469⟩⟩,⟨⟨Z958,Z5054,Z958,Z958⟩,⟨Z1924,(R Z5416 u90 90),Z1924,Z1924⟩,⟨Z2639,Z6805,Z2639,Z2639⟩,Z3725⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3795,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u93 Z1054 93),(R (R Z5080 u84 84) u90 90),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1966,Z5461,Z1966,Z1966⟩,⟨(R u52 (R Z2689 u50 50) 52),Z6853,(R u52 (R Z2689 u50 50) 52),(R u52 (R Z2689 u50 50) 52)⟩⟩,⟨⟨(R u7 Z304 7),Z4207,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1341,(R Z5176 u84 84),Z1341,Z1341⟩,⟨Z2164,Z5631,Z2164,Z2164⟩,⟨(R (R Z2929 u116 116) u128 128),Z7012,(R (R Z2929 u116 116) u128 128),(R (R Z2929 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z580 76),Z4623,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R Z1653 u94 94),Z5268,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u76 Z2281 76),Z5733,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3319,Z7437,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z725 7),Z4963,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1825,(R Z5362 u90 90),Z1825,Z1825⟩,⟨(R (R Z2478 u46 46) u64 64),Z5845,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,⟨Z3563,(R Z7740 u28 28),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3830,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1114,(R Z5101 u84 84),Z1114,Z1114⟩,⟨(R u103 (R u71 Z2021 71) 103),Z5486,(R u103 (R u71 Z2021 71) 103),(R u103 (R u71 Z2021 71) 103)⟩,⟨(R u126 Z2800 126),Z6888,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z387,(R Z4271 u90 90),Z387,Z387⟩,⟨Z1379,(R Z5199 u90 90),Z1379,Z1379⟩,⟨Z2207,Z5656,Z2207,Z2207⟩,⟨Z3018,(R Z7097 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R u76 Z596 76),Z4715,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u65 Z1704 65),Z5288,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2330,Z5761,Z2330,Z2330⟩,⟨Z3357,Z7498,Z3357,Z3357⟩⟩,⟨⟨(R u1 Z814 1),Z5000,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1848,(R Z5380 u90 90),Z1848,Z1848⟩,⟨(R u57 Z2518 57),Z6713,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3644,Z7769,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3880,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1148 7),(R Z5131 u84 84),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u103 Z2061 103),Z5591,(R u103 Z2061 103),(R u103 Z2061 103)⟩,⟨Z2834,Z6919,Z2834,Z2834⟩⟩,⟨⟨Z436,Z4359,Z436,Z436⟩,⟨(R u93 Z1485 93),Z5220,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2236,Z5679,Z2236,Z2236⟩,⟨(R u121 Z3056 121),Z7243,(R u121 Z3056 121),(R u121 Z3056 121)⟩⟩,⟨⟨Z657,(R Z4919 u84 84),Z657,Z657⟩,⟨(R u114 Z1750 114),Z5311,(R u114 Z1750 114),(R u114 Z1750 114)⟩,⟨(R u126 Z2391 126),Z5786,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3417,Z7585,Z3417,Z3417⟩⟩,⟨⟨(R Z887 u50 50),Z5033,(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1888,(R Z5399 u90 90),Z1888,Z1888⟩,⟨(R (R (R u114 Z2608 114) u116 116) u122 122),Z6780,(R (R (R u114 Z2608 114) u116 116) u122 122),(R (R (R u114 Z2608 114) u116 116) u122 122)⟩,⟨Z3691,Z7837,Z3691,Z3691⟩⟩⟩,⟨⟨⟨Z262,Z4095,Z262,Z262⟩,⟨(R (R (R Z1231 u72 72) u84 84) u87 87),(R Z5156 u84 84),(R (R (R Z1231 u72 72) u84 84) u87 87),(R (R (R Z1231 u72 72) u84 84) u87 87)⟩,⟨(R u121 Z2115 121),Z5613,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2862,Z6955,Z2862,Z2862⟩⟩,⟨⟨Z512,Z4543,Z512,Z512⟩,⟨Z1563,Z5250,Z1563,Z1563⟩,⟨Z2259,Z5703,Z2259,Z2259⟩,⟨Z3231,Z7303,Z3231,Z3231⟩⟩,⟨⟨Z693,(R Z4940 u90 90),Z693,Z693⟩,⟨Z1793,(R Z5344 u90 90),Z1793,Z1793⟩,⟨Z2430,Z5814,Z2430,Z2430⟩,⟨Z3475,Z7627,Z3475,Z3475⟩⟩,⟨⟨(R (R (R Z968 u67 67) u84 84) u87 87),(R Z5060 u84 84),(R (R (R Z968 u67 67) u84 84) u87 87),(R (R (R Z968 u67 67) u84 84) u87 87)⟩,⟨Z1937,Z5434,Z1937,Z1937⟩,⟨(R Z2660 u116 116),Z6813,(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3805,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1072 u69 69) u87 87),(R (R Z5085 u84 84) u90 90),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,⟨Z1972,Z5470,Z1972,Z1972⟩,⟨Z2735,Z6859,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z312 7),Z4221,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R Z1363 u28 28),(R Z5186 u84 84),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2177,Z5637,Z2177,Z2177⟩,⟨(R u57 Z2941 57),Z7026,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u76 Z584 76),Z4643,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5273,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2285,Z5746,Z2285,Z2285⟩,⟨Z3324,Z7457,Z3324,Z3324⟩⟩,⟨⟨Z773,Z4981,Z773,Z773⟩,⟨Z1829,(R Z5366 u90 90),Z1829,Z1829⟩,⟨Z2485,Z5851,Z2485,Z2485⟩,⟨Z3575,(R Z7749 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3840,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1123 u94 94),(R Z5118 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2041,Z5493,Z2041,Z2041⟩,⟨(R u126 (R u114 Z2809 114) 126),Z6892,(R u126 (R u114 Z2809 114) 126),(R u126 (R u114 Z2809 114) 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4287 u90 90),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1388,(R Z5204 u90 90),Z1388,Z1388⟩,⟨Z2213,Z5663,Z2213,Z2213⟩,⟨(R u57 Z3022 57),Z7158,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z620 u29 29),(R Z4904 u84 84),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1723,Z5293,Z1723,Z1723⟩,⟨(R Z2342 u125 125),Z5769,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3375,Z7515,Z3375,Z3375⟩⟩,⟨⟨(R u65 Z843 65),Z5012,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1855,(R Z5385 u90 90),Z1855,Z1855⟩,⟨(R u121 (R u114 Z2538 114) 121),Z6718,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩,⟨Z3651,Z7798,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3884,(R Z162 u12 12),(R Z162 u12 12)⟩,⟨Z1189,(R Z5136 u84 84),Z1189,Z1189⟩,⟨Z2068,Z5596,Z2068,Z2068⟩,⟨(R Z2846 u39 39),Z6925,(R Z2846 u39 39),(R Z2846 u39 39)⟩⟩,⟨⟨Z460,Z4451,Z460,Z460⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5237,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2240,Z5685,Z2240,Z2240⟩,⟨(R u121 Z3060 121),(R Z7254 u28 28),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4924,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u114 Z1754 114),(R Z5316 u90 90),(R u114 Z1754 114),(R u114 Z1754 114)⟩,⟨Z2401,Z5791,Z2401,Z2401⟩,⟨Z3427,(R Z7591 u28 28),Z3427,Z3427⟩⟩,⟨⟨Z917,Z5039,Z917,Z917⟩,⟨(R Z1897 u39 39),(R Z5408 u90 90),(R Z1897 u39 39),(R Z1897 u39 39)⟩,⟨Z2613,Z6788,Z2613,Z2613⟩,⟨Z3707,Z7850,Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z269,Z4115,Z269,Z269⟩,⟨Z1235,(R Z5161 u84 84),Z1235,Z1235⟩,⟨(R u121 Z2123 121),Z5617,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R Z2873 u87 87),Z6968,(R Z2873 u87 87),(R Z2873 u87 87)⟩⟩,⟨⟨Z519,Z4559,Z519,Z519⟩,⟨(R u93 Z1583 93),Z5255,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R Z2268 u12 12),Z5707,(R Z2268 u12 12),(R Z2268 u12 12)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7337,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R Z702 u94 94),(R Z4944 u90 90),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u103 Z1802 103),(R Z5349 u90 90),(R u103 Z1802 103),(R u103 Z1802 103)⟩,⟨(R u103 Z2438 103),Z5820,(R u103 Z2438 103),(R u103 Z2438 103)⟩,⟨Z3503,(R Z7648 u28 28),Z3503,Z3503⟩⟩,⟨⟨(R u52 Z974 52),(R Z5065 u84 84),(R u52 Z974 52),(R u52 Z974 52)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5439,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2664 u116 116),(R Z6829 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩,Z3753⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3759,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 Z983 52),(R Z5072 u84 84),(R u52 Z983 52),(R u52 Z983 52)⟩,⟨Z1956,Z5447,Z1956,Z1956⟩,⟨(R u52 Z2674 52),(R Z6841 u28 28),(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z293,(R Z4155 u84 84),Z293,Z293⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5167 u84 84),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2136,Z5623,Z2136,Z2136⟩,⟨(R u52 Z2897 52),Z6988,(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨(R (R Z545 u67 67) u79 79),Z4591,(R (R Z545 u67 67) u79 79),(R (R Z545 u67 67) u79 79)⟩,⟨(R u30 Z1609 30),Z5260,(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2273,Z5718,Z2273,Z2273⟩,⟨(R (R Z3258 u125 125) u128 128),(R Z7359 u28 28),(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z713 7),(R Z4950 u90 90),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1818,(R Z5354 u90 90),Z1818,Z1818⟩,⟨Z2454,Z5831,Z2454,Z2454⟩,⟨Z3524,(R Z7693 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3821,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u30 Z1084 30),(R Z5092 u84 84),(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u103 (R u71 Z2007 71) 103),Z5478,(R u103 (R u71 Z2007 71) 103),(R u103 (R u71 Z2007 71) 103)⟩,⟨(R Z2745 u61 61),Z6875,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u7 Z338 7),Z4243,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1372,(R Z5191 u84 84),Z1372,Z1372⟩,⟨(R Z2187 u122 122),Z5647,(R Z2187 u122 122),(R Z2187 u122 122)⟩,⟨(R u121 Z2955 121),(R Z7058 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u76 Z589 76),Z4667,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u65 Z1692 65),Z5278,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2295,Z5753,Z2295,Z2295⟩,⟨Z3337,Z7470,Z3337,Z3337⟩⟩,⟨⟨(R Z783 u12 12),Z4988,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u52 Z1834 52),(R Z5372 u90 90),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2498,Z5866,Z2498,Z2498⟩,⟨Z3620,(R Z7755 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u7 Z1135 7),(R Z5124 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2052 u39 39),Z5505,(R Z2052 u39 39),(R Z2052 u39 39)⟩,⟨(R u126 Z2818 126),Z6897,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4307 u90 90),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1393,Z5210,Z1393,Z1393⟩,⟨Z2224,Z5671,Z2224,Z2224⟩,⟨(R u57 Z3033 57),Z7183,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4910 u84 84),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1739,Z5303,Z1739,Z1739⟩,⟨(R u126 Z2377 126),Z5779,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3385,(R Z7527 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u65 Z853 65),Z5022,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1866,(R Z5390 u90 90),Z1866,Z1866⟩,⟨(R u121 Z2548 121),Z6739,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3671,Z7823,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),(R Z4059 u90 90),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1200,(R Z5145 u84 84),Z1200,Z1200⟩,⟨(R u57 Z2086 57),Z5603,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R Z2851 u39 39),Z6932,(R Z2851 u39 39),(R Z2851 u39 39)⟩⟩,⟨⟨Z473,Z4487,Z473,Z473⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5243,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2245,Z5691,Z2245,Z2245⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7280,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z680,Z4930,Z680,Z680⟩,⟨Z1760,(R Z5324 u90 90),Z1760,Z1760⟩,⟨Z2411,Z5799,Z2411,Z2411⟩,⟨Z3446,Z7598,Z3446,Z3446⟩⟩,⟨⟨Z940,Z5050,Z940,Z940⟩,⟨(R u103 Z1908 103),(R Z5413 u90 90),(R u103 Z1908 103),(R u103 Z1908 103)⟩,⟨(R u52 Z2623 52),Z6799,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3763,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1044 u29 29),(R (R Z5077 u84 84) u90 90),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1961,Z5452,Z1961,Z1961⟩,⟨(R u52 Z2684 52),Z6848,(R u52 Z2684 52),(R u52 Z2684 52)⟩⟩,⟨⟨(R (R Z297 u69 69) u72 72),(R Z4187 u84 84),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5173 u84 84),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5628,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R (R Z2925 u116 116) u128 128),(R Z7000 u28 28),(R (R Z2925 u116 116) u128 128),(R (R Z2925 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z4611,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1637,Z5265,Z1637,Z1637⟩,⟨(R u76 Z2278 76),Z5725,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3263 u125 125),Z7416,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨(R u7 Z720 7),Z4957,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1822,(R Z5359 u90 90),Z1822,Z1822⟩,⟨Z2472,Z5837,Z2472,Z2472⟩,⟨Z3547,(R Z7736 u28 28),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3826,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1105,(R Z5097 u84 84),Z1105,Z1105⟩,⟨(R u103 (R u71 Z2016 71) 103),Z5483,(R u103 (R u71 Z2016 71) 103),(R u103 (R u71 Z2016 71) 103)⟩,⟨(R Z2767 u125 125),Z6885,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z4251,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1376,(R Z5196 u90 90),Z1376,Z1376⟩,⟨Z2196,Z5652,Z2196,Z2196⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u76 Z593 76),Z4703,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u65 Z1700 65),Z5284,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2319 u46 46) u61 61),Z5758,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3352,(R Z7491 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u76 Z803 76),Z4995,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨(R u52 Z1838 52),(R Z5377 u90 90),(R u52 Z1838 52),(R u52 Z1838 52)⟩,⟨(R Z2505 u128 128),Z5870,(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3637,(R Z7763 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3866,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u7 Z1143 7),(R Z5128 u84 84),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u103 Z2057 103),Z5588,(R u103 Z2057 103),(R u103 Z2057 103)⟩,⟨Z2829,(R Z6907 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u65 Z428 65),Z4339,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u76 Z1439 76),Z5215,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2233,Z5676,Z2233,Z2233⟩,⟨(R u121 Z3047 121),Z7197,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z653,(R Z4914 u84 84),Z653,Z653⟩,⟨(R u114 Z1744 114),Z5308,(R u114 Z1744 114),(R u114 Z1744 114)⟩,⟨(R u126 Z2386 126),Z5783,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3412,(R Z7578 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z864,Z5028,Z864,Z864⟩,⟨(R Z1870 u116 116),(R Z5395 u90 90),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u114 Z2596 114),Z6761,(R u114 Z2596 114),(R u114 Z2596 114)⟩,⟨Z3677,Z7831,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4083,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1207,(R Z5152 u84 84),Z1207,Z1207⟩,⟨(R u57 Z2095 57),Z5609,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2856,Z6940,Z2856,Z2856⟩⟩,⟨⟨Z484,Z4523,Z484,Z484⟩,⟨Z1553,Z5247,Z1553,Z1553⟩,⟨Z2253,Z5700,Z2253,Z2253⟩,⟨(R u126 Z3207 126),Z7298,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨Z687,Z4935,Z687,Z687⟩,⟨(R Z1788 u39 39),(R Z5341 u90 90),(R Z1788 u39 39),(R Z1788 u39 39)⟩,⟨(R Z2426 u39 39),Z5809,(R Z2426 u39 39),(R Z2426 u39 39)⟩,⟨Z3470,Z7615,Z3470,Z3470⟩⟩,⟨⟨(R (R (R Z964 u67 67) u84 84) u87 87),Z5055,(R (R (R Z964 u67 67) u84 84) u87 87),(R (R (R Z964 u67 67) u84 84) u87 87)⟩,⟨Z1925,(R Z5417 u90 90),Z1925,Z1925⟩,⟨Z2652,Z6807,Z2652,Z2652⟩,Z3729⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3799,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1056,(R (R Z5081 u84 84) u90 90),Z1056,Z1056⟩,⟨Z1968,Z5462,Z1968,Z1968⟩,⟨(R u52 (R Z2690 u50 50) 52),Z6855,(R u52 (R Z2690 u50 50) 52),(R u52 (R Z2690 u50 50) 52)⟩⟩,⟨⟨(R u7 Z305 7),Z4209,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1355,(R Z5183 u84 84),Z1355,Z1355⟩,⟨Z2166,Z5633,Z2166,Z2166⟩,⟨(R (R Z2930 u116 116) u128 128),Z7022,(R (R Z2930 u116 116) u128 128),(R (R Z2930 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z581 76),Z4631,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1654 u94 94) u128 128),Z5269,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2282,Z5736,Z2282,Z2282⟩,⟨Z3321,(R Z7446 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z758,Z4964,Z758,Z758⟩,⟨(R u52 Z1826 52),(R Z5363 u90 90),(R u52 Z1826 52),(R u52 Z1826 52)⟩,⟨(R (R Z2480 u46 46) u64 64),Z5846,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3564,(R Z7741 u28 28),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3833,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1115,(R Z5115 u84 84),Z1115,Z1115⟩,⟨(R u103 (R u71 Z2022 71) 103),Z5489,(R u103 (R u71 Z2022 71) 103),(R u103 (R u71 Z2022 71) 103)⟩,⟨(R u126 (R u114 Z2803 114) 126),Z6889,(R u126 (R u114 Z2803 114) 126),(R u126 (R u114 Z2803 114) 126)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4275 u90 90),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1381,(R Z5200 u90 90),Z1381,Z1381⟩,⟨Z2209,Z5658,Z2209,Z2209⟩,⟨(R u57 Z3019 57),Z7098,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u76 Z597 76),Z4723,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1706,Z5289,Z1706,Z1706⟩,⟨Z2334,Z5763,Z2334,Z2334⟩,⟨Z3359,Z7500,Z3359,Z3359⟩⟩,⟨⟨(R u1 Z817 1),Z5001,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1849,(R Z5381 u90 90),Z1849,Z1849⟩,⟨(R u57 Z2524 57),Z6715,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3645,Z7777,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3881,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1149 7),(R Z5133 u84 84),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u103 Z2062 103),Z5593,(R u103 Z2062 103),(R u103 Z2062 103)⟩,⟨Z2836,Z6920,Z2836,Z2836⟩⟩,⟨⟨Z440,Z4363,Z440,Z440⟩,⟨(R u93 Z1487 93),Z5221,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2237,Z5680,Z2237,Z2237⟩,⟨(R u121 Z3057 121),(R Z7251 u28 28),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u30 Z658 30),(R Z4920 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨Z1751,Z5312,Z1751,Z1751⟩,⟨(R u126 Z2393 126),Z5787,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3422,(R Z7588 u28 28),Z3422,Z3422⟩⟩,⟨⟨(R u114 Z897 114),Z5034,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R Z1893 u39 39),(R Z5400 u90 90),(R Z1893 u39 39),(R Z1893 u39 39)⟩,⟨(R (R (R u114 Z2610 114) u116 116) u122 122),(R Z6783 u28 28),(R (R (R u114 Z2610 114) u116 116) u122 122),(R (R (R u114 Z2610 114) u116 116) u122 122)⟩,⟨Z3692,Z7843,Z3692,Z3692⟩⟩⟩,⟨⟨⟨Z263,Z4103,Z263,Z263⟩,⟨(R (R Z1232 u72 72) u87 87),(R Z5157 u84 84),(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨(R u121 Z2117 121),Z5614,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u103 Z2863 103),Z6960,(R u103 Z2863 103),(R u103 Z2863 103)⟩⟩,⟨⟨(R Z514 u12 12),Z4547,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1571,Z5251,Z1571,Z1571⟩,⟨(R Z2264 u12 12),Z5704,(R Z2264 u12 12),(R Z2264 u12 12)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7314,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z696,(R Z4941 u90 90),Z696,Z696⟩,⟨(R u103 Z1796 103),(R Z5345 u90 90),(R u103 Z1796 103),(R u103 Z1796 103)⟩,⟨(R u103 Z2432 103),Z5815,(R u103 Z2432 103),(R u103 Z2432 103)⟩,⟨Z3491,Z7631,Z3491,Z3491⟩⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z5061 u84 84),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R (R Z1945 u46 46) u54 54),Z5435,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R Z2661 u116 116),Z6814,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3806,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1076,(R (R Z5086 u84 84) u90 90),Z1076,Z1076⟩,⟨Z1973,Z5471,Z1973,Z1973⟩,⟨(R (R Z2740 u54 54) u61 61),Z6864,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z314 7),Z4223,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1364 u28 28),(R Z5187 u84 84),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2180,Z5643,Z2180,Z2180⟩,⟨(R u57 Z2945 57),(R Z7043 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u76 Z585 76),Z4647,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R u1 Z1663 1),Z5274,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u76 Z2286 76),Z5748,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3326,Z7461,Z3326,Z3326⟩⟩,⟨⟨Z774,Z4982,Z774,Z774⟩,⟨(R u52 Z1830 52),(R Z5368 u90 90),(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2489,Z5852,Z2489,Z2489⟩,⟨Z3579,(R Z7750 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1124 u94 94),(R Z5119 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2042,Z5500,Z2042,Z2042⟩,⟨(R u126 Z2812 126),Z6893,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4295 u90 90),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1389,(R Z5205 u90 90),Z1389,Z1389⟩,⟨Z2217,Z5665,Z2217,Z2217⟩,⟨(R u57 Z3029 57),Z7173,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z621,(R (R Z4905 u84 84) u90 90),Z621,Z621⟩,⟨Z1730,Z5294,Z1730,Z1730⟩,⟨(R Z2344 u125 125),Z5770,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3376,Z7518,Z3376,Z3376⟩⟩,⟨⟨(R u65 Z845 65),Z5014,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1857,(R Z5386 u90 90),Z1857,Z1857⟩,⟨(R u121 (R u114 Z2541 114) 121),Z6720,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩,⟨Z3661,Z7799,Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3885,(R Z163 u12 12),(R Z163 u12 12)⟩,⟨Z1191,(R Z5137 u84 84),Z1191,Z1191⟩,⟨Z2070,Z5597,Z2070,Z2070⟩,⟨Z2847,Z6926,Z2847,Z2847⟩⟩,⟨⟨(R Z461 u12 12),Z4459,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5238,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2241,Z5686,Z2241,Z2241⟩,⟨Z3071,(R Z7256 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u30 Z666 30),Z4925,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u114 Z1755 114),(R Z5317 u90 90),(R u114 Z1755 114),(R u114 Z1755 114)⟩,⟨Z2402,Z5793,Z2402,Z2402⟩,⟨Z3430,(R Z7592 u28 28),Z3430,Z3430⟩⟩,⟨⟨Z919,Z5040,Z919,Z919⟩,⟨(R u103 Z1899 103),(R Z5409 u90 90),(R u103 Z1899 103),(R u103 Z1899 103)⟩,⟨(R u52 Z2614 52),Z6790,(R u52 Z2614 52),(R u52 Z2614 52)⟩,Z3708⟩⟩,⟨⟨⟨Z270,Z4119,Z270,Z270⟩,⟨(R u57 Z1239 57),(R Z5162 u84 84),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u121 Z2125 121),Z5618,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z2878,(R Z6972 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u76 Z522 76),Z4571,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1586,Z5256,Z1586,Z1586⟩,⟨Z2269,Z5708,Z2269,Z2269⟩,⟨Z3254,(R Z7343 u28 28),Z3254,Z3254⟩⟩,⟨⟨(R Z703 u94 94),(R Z4945 u90 90),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u103 Z1803 103),(R Z5350 u90 90),(R u103 Z1803 103),(R u103 Z1803 103)⟩,⟨Z2439,Z5821,Z2439,Z2439⟩,⟨Z3505,Z7659,Z3505,Z3505⟩⟩,⟨⟨Z976,(R Z5066 u84 84),Z976,Z976⟩,⟨(R (R Z1950 u46 46) u54 54),Z5440,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z2665,Z6832,Z2665,Z2665⟩,Z3754⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3760,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 Z986 52),(R (R Z5073 u84 84) u90 90),(R u52 Z986 52),(R u52 Z986 52)⟩,⟨Z1957,Z5449,Z1957,Z1957⟩,⟨(R u52 Z2675 52),(R Z6843 u28 28),(R u52 Z2675 52),(R u52 Z2675 52)⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4159 u84 84),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u121 Z1276 121),(R Z5169 u84 84),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2145,Z5624,Z2145,Z2145⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6992 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u76 Z573 76),Z4595,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1614,Z5261,Z1614,Z1614⟩,⟨(R u76 Z2275 76),Z5720,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨(R (R Z3259 u125 125) u128 128),Z7373,(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R u7 Z714 7),(R Z4951 u90 90),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1819,(R Z5355 u90 90),Z1819,Z1819⟩,⟨Z2459,Z5833,Z2459,Z2459⟩,⟨Z3528,(R Z7694 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3823,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1088,(R Z5093 u84 84),Z1088,Z1088⟩,⟨(R u103 (R u71 Z2010 71) 103),Z5479,(R u103 (R u71 Z2010 71) 103),(R u103 (R u71 Z2010 71) 103)⟩,⟨Z2761,Z6877,Z2761,Z2761⟩⟩,⟨⟨(R u7 Z339 7),Z4245,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1373,(R Z5192 u84 84),Z1373,Z1373⟩,⟨(R Z2188 u122 122),Z5648,(R Z2188 u122 122),(R Z2188 u122 122)⟩,⟨(R u121 Z2956 121),Z7061,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u76 Z590 76),Z4671,(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u65 Z1694 65),Z5280,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2310,Z5754,Z2310,Z2310⟩,⟨Z3339,Z7476,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z796 76),Z4989,(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u52 Z1835 52),(R Z5373 u90 90),(R u52 Z1835 52),(R u52 Z1835 52)⟩,⟨(R Z2501 u128 128),Z5867,(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3632,(R Z7759 u28 28),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u7 Z1137 7),(R Z5125 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2053 u39 39),Z5506,(R Z2053 u39 39),(R Z2053 u39 39)⟩,⟨Z2825,Z6898,Z2825,Z2825⟩⟩,⟨⟨(R u65 Z422 65),(R Z4309 u90 90),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u76 Z1426 76),Z5211,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2226,Z5672,Z2226,Z2226⟩,⟨(R u57 Z3034 57),Z7190,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4911 u84 84),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1740,Z5304,Z1740,Z1740⟩,⟨(R u126 Z2380 126),Z5780,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3386,(R Z7528 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u65 Z854 65),Z5024,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R Z1867 u116 116),(R Z5392 u90 90),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u121 Z2550 121),Z6745,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3672,Z7824,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u84 84),Z4071,(R (R (R Z190 u67 67) u72 72) u84 84),(R (R (R Z190 u67 67) u72 72) u84 84)⟩,⟨Z1203,(R Z5146 u84 84),Z1203,Z1203⟩,⟨(R u57 Z2089 57),Z5605,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2852,Z6933,Z2852,Z2852⟩⟩,⟨⟨(R u76 Z477 76),Z4495,(R u76 Z477 76),(R u76 Z477 76)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5244,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2247,Z5692,Z2247,Z2247⟩,⟨(R (R Z3120 u122 122) u128 128),Z7293,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z682,Z4932,Z682,Z682⟩,⟨Z1765,(R Z5325 u90 90),Z1765,Z1765⟩,⟨Z2413,Z5800,Z2413,Z2413⟩,⟨Z3449,Z7602,Z3449,Z3449⟩⟩,⟨⟨Z942,Z5052,Z942,Z942⟩,⟨Z1914,(R Z5414 u90 90),Z1914,Z1914⟩,⟨Z2625,Z6801,Z2625,Z2625⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3787,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1046,(R (R Z5078 u84 84) u90 90),Z1046,Z1046⟩,⟨Z1962,Z5453,Z1962,Z1962⟩,⟨(R u52 Z2685 52),Z6849,(R u52 Z2685 52),(R u52 Z2685 52)⟩⟩,⟨⟨(R Z298 u69 69),(R Z4191 u90 90),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u30 Z1294 30),(R Z5174 u84 84),(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5629,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R (R Z2926 u116 116) u128 128),Z7003,(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z578 76),Z4615,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1640,Z5266,Z1640,Z1640⟩,⟨Z2279,Z5729,Z2279,Z2279⟩,⟨Z3317,Z7418,Z3317,Z3317⟩⟩,⟨⟨(R u7 Z722 7),Z4958,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1823,(R Z5360 u90 90),Z1823,Z1823⟩,⟨(R (R Z2475 u46 46) u64 64),Z5843,(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3550,(R Z7737 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3827,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1108,(R Z5099 u84 84),Z1108,Z1108⟩,⟨(R u103 (R u71 Z2018 71) 103),Z5484,(R u103 (R u71 Z2018 71) 103),(R u103 (R u71 Z2018 71) 103)⟩,⟨(R Z2769 u125 125),Z6886,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4263 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1377,(R Z5197 u90 90),Z1377,Z1377⟩,⟨Z2198,Z5654,Z2198,Z2198⟩,⟨(R u121 Z2963 121),Z7075,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u76 Z594 76),Z4707,(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u65 Z1701 65),Z5285,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2320 u46 46) u61 61),Z5759,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3353,Z7494,Z3353,Z3353⟩⟩,⟨⟨(R (R Z808 u72 72) u79 79),Z4997,(R (R Z808 u72 72) u79 79),(R (R Z808 u72 72) u79 79)⟩,⟨Z1845,(R Z5378 u90 90),Z1845,Z1845⟩,⟨(R Z2506 u128 128),Z5871,(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3641,(R Z7765 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z87,Z3868,Z87,Z87⟩,⟨(R u7 Z1145 7),(R Z5129 u84 84),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u103 Z2058 103),Z5589,(R u103 Z2058 103),(R u103 Z2058 103)⟩,⟨Z2830,Z6913,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z430 65),Z4343,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5218,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2234,Z5677,Z2234,Z2234⟩,⟨(R u121 Z3048 121),(R Z7217 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z654,(R Z4916 u84 84),Z654,Z654⟩,⟨(R u114 Z1746 114),Z5309,(R u114 Z1746 114),(R u114 Z1746 114)⟩,⟨(R u126 Z2388 126),Z5784,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3413,Z7581,Z3413,Z3413⟩⟩,⟨⟨Z866,Z5029,Z866,Z866⟩,⟨Z1871,(R Z5396 u90 90),Z1871,Z1871⟩,⟨(R u114 Z2605 114),Z6764,(R u114 Z2605 114),(R u114 Z2605 114)⟩,⟨Z3689,Z7833,Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4087,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1223,(R Z5154 u84 84),Z1223,Z1223⟩,⟨(R u57 Z2099 57),Z5610,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u103 Z2857 103),Z6942,(R u103 Z2857 103),(R u103 Z2857 103)⟩⟩,⟨⟨(R Z491 u90 90),Z4535,(R Z491 u90 90),(R Z491 u90 90)⟩,⟨Z1558,Z5248,Z1558,Z1558⟩,⟨Z2254,Z5701,Z2254,Z2254⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),Z7300,(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z689,Z4936,Z689,Z689⟩,⟨(R Z1790 u39 39),(R Z5342 u90 90),(R Z1790 u39 39),(R Z1790 u39 39)⟩,⟨Z2428,Z5810,Z2428,Z2428⟩,⟨Z3471,Z7623,Z3471,Z3471⟩⟩,⟨⟨(R (R (R Z966 u67 67) u84 84) u87 87),Z5056,(R (R (R Z966 u67 67) u84 84) u87 87),(R (R (R Z966 u67 67) u84 84) u87 87)⟩,⟨Z1928,Z5431,Z1928,Z1928⟩,⟨Z2657,(R Z6808 u28 28),Z2657,Z2657⟩,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3801,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u93 Z1058 93),(R (R Z5083 u84 84) u90 90),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1969,Z5465,Z1969,Z1969⟩,⟨Z2719,Z6856,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z308 7),Z4211,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1358,(R Z5184 u84 84),Z1358,Z1358⟩,⟨Z2173,Z5635,Z2173,Z2173⟩,⟨(R u57 Z2939 57),Z7023,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u76 Z582 76),Z4635,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R (R Z1655 u94 94) u128 128),Z5270,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u76 Z2283 76),Z5744,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3322,(R Z7448 u28 28),Z3322,Z3322⟩⟩,⟨⟨Z762,Z4979,Z762,Z762⟩,⟨Z1827,(R Z5364 u90 90),Z1827,Z1827⟩,⟨Z2482,Z5848,Z2482,Z2482⟩,⟨Z3572,(R Z7743 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3835,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1118,(R Z5116 u84 84),Z1118,Z1118⟩,⟨(R u103 (R u71 Z2023 71) 103),Z5491,(R u103 (R u71 Z2023 71) 103),(R u103 (R u71 Z2023 71) 103)⟩,⟨(R u126 Z2806 126),Z6890,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4279 u90 90),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1384,(R Z5201 u90 90),Z1384,Z1384⟩,⟨Z2210,Z5661,Z2210,Z2210⟩,⟨(R u57 Z3020 57),Z7115,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u76 Z598 76),Z4727,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1712,Z5290,Z1712,Z1712⟩,⟨Z2336,Z5765,Z2336,Z2336⟩,⟨Z3372,Z7508,Z3372,Z3372⟩⟩,⟨⟨(R u1 Z823 1),Z5010,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1851,(R Z5382 u90 90),Z1851,Z1851⟩,⟨(R u57 Z2525 57),Z6716,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3647,Z7781,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3882,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1182,(R Z5134 u84 84),Z1182,Z1182⟩,⟨(R u103 Z2064 103),Z5594,(R u103 Z2064 103),(R u103 Z2064 103)⟩,⟨Z2838,(R Z6922 u28 28),Z2838,Z2838⟩⟩,⟨⟨Z450,Z4367,Z450,Z450⟩,⟨(R u93 Z1490 93),Z5235,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2238,Z5682,Z2238,Z2238⟩,⟨(R u121 Z3058 121),(R Z7252 u28 28),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u30 Z660 30),(R Z4921 u90 90),(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u114 Z1752 114),(R Z5314 u90 90),(R u114 Z1752 114),(R u114 Z1752 114)⟩,⟨(R u126 Z2394 126),Z5788,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3424,(R Z7589 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u114 Z909 114),Z5035,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨(R Z1894 u39 39),(R Z5401 u90 90),(R Z1894 u39 39),(R Z1894 u39 39)⟩,⟨(R (R u114 Z2611 114) u122 122),Z6785,(R (R u114 Z2611 114) u122 122),(R (R u114 Z2611 114) u122 122)⟩,⟨Z3694,Z7845,Z3694,Z3694⟩⟩⟩,⟨⟨⟨Z267,Z4107,Z267,Z267⟩,⟨(R (R (R Z1233 u72 72) u84 84) u87 87),(R Z5158 u84 84),(R (R (R Z1233 u72 72) u84 84) u87 87),(R (R (R Z1233 u72 72) u84 84) u87 87)⟩,⟨(R u121 Z2119 121),Z5615,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u103 Z2865 103),(R Z6961 u28 28),(R u103 Z2865 103),(R u103 Z2865 103)⟩⟩,⟨⟨(R Z515 u12 12),Z4551,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1574 u29 29),Z5253,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2266 u12 12),Z5705,(R Z2266 u12 12),(R Z2266 u12 12)⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7322 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z699 u94 94),(R Z4942 u90 90),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u103 Z1797 103),(R Z5347 u90 90),(R u103 Z1797 103),(R u103 Z1797 103)⟩,⟨Z2433,Z5816,Z2433,Z2433⟩,⟨Z3498,Z7639,Z3498,Z3498⟩⟩,⟨⟨Z971,(R Z5062 u84 84),Z971,Z971⟩,⟨(R Z1946 u46 46),Z5436,(R Z1946 u46 46),(R Z1946 u46 46)⟩,⟨(R Z2662 u116 116),Z6815,(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3808,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1077,(R (R Z5087 u84 84) u90 90),Z1077,Z1077⟩,⟨Z1974,Z5473,Z1974,Z1974⟩,⟨(R (R Z2741 u54 54) u61 61),Z6865,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R (R u7 Z317 7) u39 39),Z4227,(R (R u7 Z317 7) u39 39),(R (R u7 Z317 7) u39 39)⟩,⟨(R Z1365 u28 28),(R Z5188 u84 84),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2183 u122 122),Z5644,(R Z2183 u122 122),(R Z2183 u122 122)⟩,⟨(R u57 Z2946 57),Z7048,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u76 Z586 76),Z4655,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u1 Z1666 1),Z5275,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u76 Z2287 76),Z5750,(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3328,Z7464,Z3328,Z3328⟩⟩,⟨⟨Z778,Z4983,Z778,Z778⟩,⟨Z1831,(R Z5369 u90 90),Z1831,Z1831⟩,⟨Z2491,Z5863,Z2491,Z2491⟩,⟨Z3609,(R Z7751 u28 28),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1127 u94 94),(R Z5120 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2044,Z5501,Z2044,Z2044⟩,⟨(R u126 Z2813 126),Z6894,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4297 u90 90),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1390,(R Z5206 u90 90),Z1390,Z1390⟩,⟨Z2220,Z5667,Z2220,Z2220⟩,⟨(R u57 Z3030 57),(R Z7178 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z625 u29 29),(R Z4906 u84 84),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1734,Z5295,Z1734,Z1734⟩,⟨(R Z2345 u125 125),Z5771,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3380,Z7521,Z3380,Z3380⟩⟩,⟨⟨(R u65 Z847 65),Z5018,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1859,(R Z5387 u90 90),Z1859,Z1859⟩,⟨(R u121 (R u114 Z2542 114) 121),Z6728,(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩,⟨Z3663,Z7804,Z3663,Z3663⟩⟩⟩,⟨⟨⟨Z164,Z3886,Z164,Z164⟩,⟨Z1193,(R Z5138 u84 84),Z1193,Z1193⟩,⟨Z2073,Z5598,Z2073,Z2073⟩,⟨(R Z2848 u39 39),Z6927,(R Z2848 u39 39),(R Z2848 u39 39)⟩⟩,⟨⟨(R Z462 u12 12),Z4463,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5239,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2242,Z5688,Z2242,Z2242⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z7258,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u30 Z669 30),Z4927,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨Z1756,(R Z5319 u90 90),Z1756,Z1756⟩,⟨Z2404,Z5794,Z2404,Z2404⟩,⟨Z3441,(R Z7593 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z926,Z5041,Z926,Z926⟩,⟨Z1902,(R Z5410 u90 90),Z1902,Z1902⟩,⟨(R u52 Z2616 52),Z6793,(R u52 Z2616 52),(R u52 Z2616 52)⟩,Z3710⟩⟩,⟨⟨⟨Z272,(R (R Z4127 u84 84) u90 90),Z272,Z272⟩,⟨(R u57 Z1244 57),(R Z5163 u84 84),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u121 Z2126 121),Z5620,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u52 Z2884 52),Z6976,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u76 Z523 76),Z4579,(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u93 Z1592 93),Z5257,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨Z2270,Z5710,Z2270,Z2270⟩,⟨Z3255,Z7347,Z3255,Z3255⟩⟩,⟨⟨(R Z704 u94 94),(R Z4947 u90 90),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1805,(R Z5351 u90 90),Z1805,Z1805⟩,⟨(R u103 Z2441 103),Z5822,(R u103 Z2441 103),(R u103 Z2441 103)⟩,⟨Z3506,(R Z7690 u28 28),Z3506,Z3506⟩⟩,⟨⟨(R u52 Z977 52),(R Z5069 u84 84),(R u52 Z977 52),(R u52 Z977 52)⟩,⟨Z1951,Z5441,Z1951,Z1951⟩,⟨(R u52 Z2671 52),Z6836,(R u52 Z2671 52),(R u52 Z2671 52)⟩,Z3756⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37307 ok37307)
