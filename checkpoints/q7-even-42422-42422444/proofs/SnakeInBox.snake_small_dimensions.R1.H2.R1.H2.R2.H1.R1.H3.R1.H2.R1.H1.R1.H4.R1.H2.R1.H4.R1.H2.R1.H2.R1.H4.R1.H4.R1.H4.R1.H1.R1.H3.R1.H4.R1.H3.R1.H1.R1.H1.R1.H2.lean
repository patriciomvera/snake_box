import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s36157 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 125905692565637) (lf 131953878057000) (lf 125905692565637) (lf 125905692565637)) (node (lf 55531042086981) (lf 1103509462121775126) (lf 55531042086981) (lf 55531042086981)) (node (lf 15504007331) (lf 1044939574134423572) (lf 15504007331) (lf 15504007331))) (node (node (lf 9887797112474035109892) (lf 3285391) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 1053944579064430763) (lf 1008922876843819060) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 1053955576194228418) (lf 1103500668310323256) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 129758144512202) (lf 7305658340891777351716) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 10671546515) (lf 131953475354635) (lf 10671546515) (lf 10671546515)) (node (lf 3691421747) (lf 8634112166567665778764) (lf 3691421747) (lf 3691421747)) (node (lf 1531272257522401300) (lf 6125057697579801018376) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1121531563521933528) (lf 8560199081786545356862) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 990895282651873420) (lf 1026906483658653724) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 16711622839) (lf 1103464381204840456) (lf 16711622839) (lf 16711622839)) (node (lf 1558297154224275482) (lf 6051252709085342334988) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3391773))) (node (node (node (lf 1204359) (lf 3539277) (lf 1204359) (lf 1204359)) (node (lf 88859811120685952352403462) (lf 126458870415400) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125908377182341) (lf 1103492970118201376) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497435301) (lf 882787995705966614) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 385035) (lf 126452897726475) (lf 385035) (lf 385035)) (node (lf 97318390292621) (lf 1080990366486544436) (lf 97318390292621) (lf 97318390292621)) (node (lf 121509793800333) (lf 1103500669249847366) (lf 121509793800333) (lf 121509793800333)) (node (lf 61030076833839) (lf 7453340379872779288612) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 14563942537) (lf 131955086163979) (lf 14563942537) (lf 14563942537)) (node (lf 1387139475112869924) (lf 1117018066141347924) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 103367511432038939215151174) (lf 765686710825992200) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1818814)) (node (node (lf 14966595743) (lf 1008906382558543900) (lf 14966595743) (lf 14966595743)) (node (lf 855787295844221098) (lf 134699302109192) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 14832853205) (lf 6494001588452941152268) (lf 14832853205) (lf 14832853205)) (lf 3260711))) (node (node (node (lf 4630814725) (lf 3277145) (lf 4630814725) (lf 4630814725)) (node (lf 31338833174537) (lf 7896026213243641315372) (lf 31338833174537) (lf 31338833174537)) (node (lf 15637995717) (lf 1103503965503078436) (lf 15637995717) (lf 15637995717)) (node (lf 135805324288167) (lf 6272640667264605274138) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 927837191354318982) (lf 98959536488459) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 8707709976289488437388) (lf 1117012566569861174) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 7449731143) (lf 6124949611188743929864) (lf 7449731143) (lf 7449731143)) (node (lf 1666396739890462770) (lf 7305739406784581795878) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 102815008792731) (lf 123159932780555) (lf 102815008792731) (lf 102815008792731)) (node (lf 34638441930775) (lf 1117021364810498134) (lf 34638441930775) (lf 34638441930775)) (node (lf 9076798002144061571222) (lf 693631310173995020) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3260681)) (node (node (lf 123705863938193) (lf 1026943870812586012) (lf 123705863938193) (lf 123705863938193)) (node (lf 11732412989545260630046) (lf 1103503963892465676) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 123710025195735) (lf 7453376395475658784780) (lf 123710025195735) (lf 123710025195735)) (lf 3506477))) (node (node (node (lf 1122313) (lf 3457381) (lf 1122313) (lf 1122313)) (node (lf 1400875) (lf 1053965469650599980) (lf 1400875) (lf 1400875)) (node (lf 58829979623499) (lf 1103500667370799146) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638257893) (lf 7969903251635556663322) (lf 15638257893) (lf 15638257893))) (node (node (lf 14161240211) (lf 918828887084204043) (lf 14161240211) (lf 14161240211)) (node (lf 12819226795) (lf 131956429242426) (lf 12819226795) (lf 12819226795)) (node (lf 14430150867) (lf 909801896485748744) (lf 14430150867) (lf 14430150867)) (node (lf 2023543) (lf 8560181056392919564330) (lf 2023543) (lf 2023543))) (node (node (lf 15944730714125) (lf 136354743771236) (lf 15944730714125) (lf 15944730714125)) (node (lf 100617327796375) (lf 1053968771675144294) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885015) (lf 6124994649384040972300) (lf 16711885015) (lf 16711885015)) (lf 3195157)) (node (node (lf 15235080355) (lf 123156845396008) (lf 15235080355) (lf 15235080355)) (node (lf 4765294659) (lf 134704670638100) (lf 4765294659) (lf 4765294659)) (node (lf 123709958095064) (lf 891800691847462932) (lf 123709958095064) (lf 123709958095064)) (lf 3359035)))) (node (node (node (node (lf 155655) (lf 3211591) (lf 155655) (lf 155655)) (node (lf 1026915284114751620) (lf 123159530078248) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11953940565911115702276) (lf 1103483074110750746) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 1876069) (lf 127550328799252) (lf 1876069) (lf 1876069))) (node (node (lf 112710479126669) (lf 3359091) (lf 112710479126669) (lf 112710479126669)) (node (lf 26941055131685) (lf 8486466143189543338036) (lf 26941055131685) (lf 26941055131685)) (node (lf 1679437) (lf 1103489673596534846) (lf 1679437) (lf 1679437)) (node (lf 129207784521898) (lf 8560036937906308562980) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 14429708439) (lf 981884780365135883) (lf 14429708439) (lf 14429708439)) (node (lf 12282405043) (lf 1008923978502946900) (lf 12282405043) (lf 12282405043)) (node (lf 1098999269854716114) (lf 7453223270889304653832) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 1121530463204868280) (lf 8560199085085080240196) (lf 1121530463204868280) (lf 1121530463204868280))) (node (node (lf 2214846487) (lf 7527046286976412385308) (lf 2214846487) (lf 2214846487)) (node (lf 34638576050203) (lf 1103473177297993736) (lf 34638576050203) (lf 34638576050203)) (node (lf 122610379350219) (lf 7305631306099873546252) (lf 122610379350219) (lf 122610379350219)) (lf 3522845))) (node (node (node (lf 1597587) (lf 3260753) (lf 1597587) (lf 1597587)) (node (lf 819750800901554310) (lf 131956696973352) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 1103509462792863776) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9003074083391570215076) (lf 6051252716781923729434) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 647215) (lf 810733698323546123) (lf 647215) (lf 647215)) (node (lf 130303739125925) (lf 136355549446196) (lf 130303739125925) (lf 130303739125925)) (node (lf 1062962225558880396) (lf 134704670638160) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 1648378493627121710) (lf 7969885242734605287460) (lf 1648378493627121710) (lf 1648378493627121710))) (node (node (lf 118757994446984) (lf 123159530078219) (lf 118757994446984) (lf 118757994446984)) (node (lf 1387139475112755220) (lf 136355549708372) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 122610110881943) (lf 792708306576998408) (lf 122610110881943) (lf 122610110881943)) (lf 3195139)) (node (node (lf 12819095703) (lf 8412634117704157593628) (lf 12819095703) (lf 12819095703)) (node (lf 855786745484361882) (lf 1103469879031496716) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15101305037) (lf 7969741114352389636108) (lf 15101305037) (lf 15101305037)) (lf 3424553))) (node (node (node (lf 11074117765) (lf 3473755) (lf 11074117765) (lf 11074117765)) (node (lf 26940786647049) (lf 1008918478260371500) (lf 26940786647049) (lf 26940786647049)) (node (lf 15637995657) (lf 1103483074916057126) (lf 15637995657) (lf 15637995657)) (node (lf 1108013067185963206) (lf 6494019610548032061466) (lf 1108013067185963206) (lf 1108013067185963206))) (node (node (lf 10805715081) (lf 116553870016523) (lf 10805715081) (lf 10805715081)) (node (lf 4228259887) (lf 136354475720758) (lf 4228259887) (lf 4228259887)) (node (lf 14966972615) (lf 7305541231908302716936) (lf 14966972615) (lf 14966972615)) (node (lf 2007219) (lf 8191183122324250886182) (lf 2007219) (lf 2007219))) (node (node (lf 120409073885339) (lf 136354072313867) (lf 120409073885339) (lf 120409073885339)) (node (lf 93696104730989123407855638) (lf 131956429504602) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1777753) (lf 765688905285664780) (lf 1777753) (lf 1777753)) (lf 3195149)) (node (node (lf 2617548835) (lf 8634103132980131954716) (lf 2617548835) (lf 2617548835)) (node (lf 12819325087) (lf 134700509380628) (lf 12819325087) (lf 12819325087)) (node (lf 123710025162911) (lf 909804097925365772) (lf 123710025162911) (lf 123710025162911)) (lf 3244337))) (node (node (node (lf 1188972292462395396) (lf 3408231) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90068884532267569981440010) (lf 1117018063456993324) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 99740291233317385788735498) (lf 1103489672657010736) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136905372803301) (lf 7453223284083444187168) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 46732801122309) (lf 1053936877918584843) (lf 46732801122309) (lf 46732801122309)) (node (lf 3288719401) (lf 1117021362931449914) (lf 3288719401) (lf 3288719401)) (node (lf 14698602707) (lf 6051207670890045292552) (lf 14698602707) (lf 14698602707)) (node (lf 2040055) (lf 7453313364872084783152) (lf 2040055) (lf 2040055))) (node (node (lf 1279038238836817932) (lf 131956831207435) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 135801968320663) (lf 136355147153514) (lf 135801968320663) (lf 135801968320663)) (node (lf 136904298930389) (lf 675616915288408076) (lf 136904298930389) (lf 136904298930389)) (lf 3162391)) (node (node (lf 1351717) (lf 819754091852234792) (lf 1351717) (lf 1351717)) (node (lf 13624713411) (lf 1103466581167652886) (lf 13624713411) (lf 13624713411)) (node (lf 123709823844512) (lf 792723697592205332) (lf 123709823844512) (lf 123709823844512)) (lf 3506491)))) (node (node (node (node (lf 286739) (lf 3342663) (lf 286739) (lf 286739)) (node (lf 30239724216359) (lf 1026938369496236072) (lf 30239724216359) (lf 30239724216359)) (node (lf 125908377182403) (lf 1103500666297057306) (lf 125908377182403) (lf 125908377182403)) (node (lf 13134550210374361710628) (lf 7231862349700968775702) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 112711552835717) (lf 3506547) (lf 112711552835717) (lf 112711552835717)) (node (lf 11068262641749675245580) (lf 1117012566435643444) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 44535388872717) (lf 1103490773510832196) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726061) (lf 7305703376888051138596) (lf 15906726061) (lf 15906726061))) (node (node (lf 7896026205551422750854) (lf 136351656763446) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 12550856883) (lf 1117012568583127124) (lf 12550856883) (lf 12550856883)) (node (lf 1761367) (lf 6789149491433807593480) (lf 1761367) (lf 1761367)) (node (lf 1941725) (lf 1044943972181082182) (lf 1941725) (lf 1941725))) (node (node (lf 4228112411) (lf 1116987276057215004) (lf 4228112411) (lf 4228112411)) (node (lf 1414162721943142426) (lf 1103486371437723656) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 122610245066907) (lf 6272631652368769122316) (lf 122610245066907) (lf 122610245066907)) (lf 3277089))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 8486322024707295297670) (lf 136355146186792) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14430036163) (lf 1103478676735262756) (lf 14430036163) (lf 14430036163)) (node (lf 61029942616103) (lf 7305631313796454940698) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 1433745) (lf 981870486713761803) (lf 1433745) (lf 1433745)) (node (lf 130304007577741) (lf 1117004869988352054) (lf 130304007577741) (lf 130304007577741)) (node (lf 5436465227) (lf 1103503968992739416) (lf 5436465227) (lf 5436465227)) (node (lf 16175169768) (lf 765703201487142950) (lf 16175169768) (lf 16175169768))) (node (node (lf 118759605141640) (lf 131955623100427) (lf 118759605141640) (lf 118759605141640)) (node (lf 103916265447589) (lf 1035951073959657558) (lf 103916265447589) (lf 103916265447589)) (node (lf 122609976631447) (lf 8560117987306438590472) (lf 122609976631447) (lf 122609976631447)) (lf 3285391)) (node (node (lf 1318945) (lf 8043735265026314502172) (lf 1318945) (lf 1318945)) (node (lf 12685058221) (lf 1103478675124649996) (lf 12685058221) (lf 12685058221)) (node (lf 14832738461) (lf 6789194529629104635916) (lf 14832738461) (lf 14832738461)) (lf 3195179))) (node (node (node (lf 73735) (lf 3277151) (lf 73735) (lf 73735)) (node (lf 57727112224777) (lf 8634031084182186917932) (lf 57727112224777) (lf 57727112224777)) (node (lf 15638143113) (lf 134701315129382) (lf 15638143113) (lf 15638143113)) (node (lf 1108012517094375590) (lf 7453250302382673575962) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1204243) (lf 126452897726504) (lf 1204243) (lf 1204243)) (node (lf 7449468971) (lf 1080992565644050486) (lf 7449468971) (lf 7449468971)) (node (lf 22549241934) (lf 630578722004631560) (lf 22549241934) (lf 22549241934)) (node (lf 1859795) (lf 7453367402570055188518) (lf 1859795) (lf 1859795))) (node (node (lf 837756402579759250) (lf 16107962503) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 101717107957911) (lf 1080990369036681306) (lf 101717107957911) (lf 101717107957911)) (node (lf 23086178388) (lf 882782497342128140) (lf 23086178388) (lf 23086178388)) (lf 3326221)) (node (node (lf 6644097059) (lf 1117019161894895644) (lf 6644097059) (lf 6644097059)) (node (lf 4228325425) (lf 134701583253524) (lf 4228325425) (lf 4228325425)) (node (lf 14967070927) (lf 765696601867108372) (lf 14967070927) (lf 14967070927)) (lf 3391797))) (node (node (node (lf 1187977) (lf 3359083) (lf 1187977) (lf 1187977)) (node (lf 102815948431523) (lf 7896026217641687826484) (lf 102815948431523) (lf 102815948431523)) (node (lf 120410282221763) (lf 1103500667773452336) (lf 120410282221763) (lf 120410282221763)) (node (lf 1117024664621465828) (lf 7453232291282698944544) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 1237015) (lf 819754091852234763) (lf 1237015) (lf 1237015)) (node (lf 132503030833297) (lf 1117009269511323724) (lf 132503030833297) (lf 132503030833297)) (node (lf 14698569875) (lf 7305586267904576503816) (lf 14698569875) (lf 14698569875)) (node (lf 2023655) (lf 972874282441506864) (lf 2023655) (lf 2023655))) (node (node (lf 103914386186381) (lf 136355146186759) (lf 103914386186381) (lf 103914386186381)) (node (lf 9076653868811560468630) (lf 1117021365750022244) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16711885013) (lf 6272586616372495335436) (lf 16711885013) (lf 16711885013)) (lf 3293463)) (node (node (lf 55528894341157) (lf 136351521865768) (lf 55528894341157) (lf 55528894341157)) (node (lf 14161600707) (lf 1103475377260806166) (lf 14161600707) (lf 14161600707)) (node (lf 7181492323) (lf 1044928579017981972) (lf 7181492323) (lf 7181492323)) (lf 3309887)))) (node (node (node (node (lf 1106053) (lf 3375437) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 1053962166686400552) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 14295801989) (lf 1103483074513403936) (lf 14295801989) (lf 14295801989)) (node (lf 130307497681093) (lf 747680006884605974) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 918828891648401540) (lf 3187075) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1351104630041640972) (lf 136354475704372) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 130305886871749) (lf 1103503967650562116) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906676941) (lf 8560081973902582349860) (lf 15906676941) (lf 15906676941))) (node (node (lf 12416376969) (lf 136351925198906) (lf 12416376969) (lf 12416376969)) (node (lf 12550824083) (lf 131956429455444) (lf 12550824083) (lf 12550824083)) (node (lf 65426915254343) (lf 7969741112153366380552) (lf 65426915254343) (lf 65426915254343)) (node (lf 16577716415) (lf 8560262138778398425162) (lf 16577716415) (lf 16577716415))) (node (node (lf 6375858207) (lf 8486313007608072929308) (lf 6375858207) (lf 6375858207)) (node (lf 103916399583387) (lf 134699301863432) (lf 103916399583387) (lf 103916399583387)) (node (lf 999920078253801626) (lf 7453223273088327909388) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195173))) (node (node (node (lf 1409392645) (lf 3359063) (lf 1409392645) (lf 1409392645)) (node (lf 57727112241189) (lf 1008905284120641580) (lf 57727112241189) (lf 57727112241189)) (node (lf 15503909063) (lf 1103490771363348516) (lf 15503909063) (lf 15503909063)) (node (lf 108203214755541699262988326) (lf 6125057707475405668378) (lf 108203214755541699262988326) (lf 108203214755541699262988326))) (node (node (lf 1695879) (lf 131951864545291) (lf 1695879) (lf 1695879)) (node (lf 8707709976289488486564) (lf 1080981570527608886) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 5302214727) (lf 134705744560232) (lf 5302214727) (lf 5302214727)) (node (lf 132506990739632) (lf 7969786164642314584102) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 85231410240267290920763402) (lf 1035945568885194763) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1098981675319574692) (lf 1080989269256601686) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 135804653068439) (lf 909801896888844296) (lf 135804653068439) (lf 135804653068439)) (lf 3383707)) (node (node (lf 123705863954589) (lf 1008923974744850460) (lf 123705863954589) (lf 123705863954589)) (node (lf 1564735) (lf 1103490769752735756) (lf 1564735) (lf 1564735)) (node (lf 12913148743045081579550) (lf 7453313345080875483148) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3326251))) (node (node (node (lf 1122439) (lf 3514795) (lf 1122439) (lf 1122439)) (node (lf 57728185999369) (lf 1117010366875484204) (lf 57728185999369) (lf 57728185999369)) (node (lf 1044953874094915720) (lf 134701315375142) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 1621353597059760168) (lf 792718202181648410) (lf 1621353597059760168) (lf 1621353597059760168))) (node (node (lf 10403111059) (lf 16643325963) (lf 10403111059) (lf 10403111059)) (node (lf 11879702699) (lf 1117009268303364154) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 747672307484491784) (lf 6107603027) (lf 6107603027)) (node (lf 2040053) (lf 972868784883367974) (lf 2040053) (lf 2040053))) (node (node (lf 981886983952621714) (lf 1035953265466703883) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 135802102669479) (lf 1035953273654001764) (lf 135802102669479) (lf 135802102669479)) (node (lf 14564384981) (lf 972854491231715340) (lf 14564384981) (lf 14564384981)) (lf 3260687)) (node (node (lf 12013838499) (lf 810742494416699432) (lf 12013838499) (lf 12013838499)) (node (lf 3825606689) (lf 134703328296980) (lf 3825606689) (lf 3825606689)) (node (lf 8265145767599913156766) (lf 972862187813158932) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3522869))) (node (node (node (lf 614411) (lf 3539307) (lf 614411) (lf 614411)) (node (lf 129205167055019) (lf 1116994974249336884) (lf 129205167055019) (lf 129205167055019)) (node (lf 129206509461699) (lf 1103489673193881656) (lf 129206509461699) (lf 129206509461699)) (node (lf 1630363545429098538) (lf 8560262115688654241824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 10256777031044682629126) (lf 981883680853491723) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 1080961229026328720) (lf 1053965471798083660) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 48933972254741) (lf 693629114774667272) (lf 48933972254741) (lf 48933972254741)) (node (lf 16577781943) (lf 8560181064089500958776) (lf 16577781943) (lf 16577781943))) (node (node (lf 846764701413228684) (lf 774704900767809564) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 3825655849) (lf 136355549855846) (lf 3825655849) (lf 3825655849)) (node (lf 2040025) (lf 7453178237092054122508) (lf 2040025) (lf 2040025)) (lf 3244315)) (node (node (lf 125905692565667) (lf 131953609588776) (lf 125905692565667) (lf 125905692565667)) (node (lf 8338874188302428700867) (lf 1103489670912180246) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15369789635) (lf 972874282441244692) (lf 15369789635) (lf 15369789635)) (lf 3440961))))) (node (node (node (node (node (lf 155653) (lf 3260741) (lf 155653) (lf 155653)) (node (lf 125906229436549) (lf 136351924568104) (lf 125906229436549) (lf 125906229436549)) (node (lf 55531042021381) (lf 134700241633302) (lf 55531042021381) (lf 55531042021381)) (node (lf 15772442819) (lf 1044943972181000212) (lf 15772442819) (lf 15772442819))) (node (node (lf 9887797121270128132100) (lf 3309935) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 1053944578930204834) (lf 1117009267900710964) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 1053962173398221003) (lf 1103503966845255736) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 129758144512170) (lf 7453232293481722200100) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 12282159251) (lf 136351522545716) (lf 12282159251) (lf 12282159251)) (node (lf 3959857203) (lf 1117019165116121164) (lf 3959857203) (lf 3959857203)) (node (lf 119311307530437) (lf 6493992579054663139336) (lf 119311307530437) (lf 119311307530437)) (node (lf 1121531563521933496) (lf 1044939574134571070) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 990895282853224588) (lf 131951864643612) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 16711622837) (lf 1103466580228128776) (lf 16711622837) (lf 16711622837)) (node (lf 1558297154224209946) (lf 6125039685380314759180) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3440925))) (node (node (node (lf 1335431) (lf 3178833) (lf 1335431) (lf 1335431)) (node (lf 100617059360931) (lf 16107962408) (lf 100617059360931) (lf 100617059360931)) (node (lf 8412670172895966150788) (lf 134700912476192) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9003074085041039229124) (lf 909809593470238742) (lf 9003074085041039229124) (lf 9003074085041039229124))) (node (node (lf 647179) (lf 85770966990876) (lf 647179) (lf 647179)) (node (lf 130304007577771) (lf 1117019163505508404) (lf 130304007577771) (lf 130304007577771)) (node (lf 130305886822541) (lf 134703462858822) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648378493627318350) (lf 7305793448880598712356) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 14564139169) (lf 136353133158476) (lf 14564139169) (lf 14564139169)) (node (lf 1387139475112869908) (lf 8634112170965712289876) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122610110882003) (lf 6789194527430081380360) (lf 122610110882003) (lf 122610110882003)) (lf 16510599358)) (node (node (lf 10671579287) (lf 8633895967397272535068) (lf 10671579287) (lf 10671579287)) (node (lf 855787295844221082) (lf 134699569807372) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 14832853197) (lf 6789149493632830849036) (lf 14832853197) (lf 14832853197)) (lf 3309863))) (node (node (node (lf 9463472261) (lf 3342681) (lf 9463472261) (lf 9463472261)) (node (lf 57728185999399) (lf 8412535047308448284716) (lf 57728185999399) (lf 57728185999399)) (node (lf 13356277897) (lf 1103509463061299236) (lf 13356277897) (lf 13356277897)) (node (lf 128108608413863) (lf 6789149501329412243482) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 9731940489) (lf 100059182333963) (lf 9731940489) (lf 9731940489)) (node (lf 1433647) (lf 1035951071812173878) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 6272523563778688778248) (lf 7449862223) (lf 7449862223)) (node (lf 2023669) (lf 7453313359374526644262) (lf 2023669) (lf 2023669))) (node (node (lf 120407194837147) (lf 1035947767908483083) (lf 120407194837147) (lf 120407194837147)) (node (lf 31339772698647) (lf 136355549724758) (lf 31339772698647) (lf 31339772698647)) (node (lf 9076770979996205891734) (lf 720652908340871180) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3293449)) (node (node (lf 15100813457) (lf 1035951070067343388) (lf 15100813457) (lf 15100813457)) (node (lf 105015911309471) (lf 1103509461450686476) (lf 105015911309471) (lf 105015911309471)) (node (lf 123710025195727) (lf 891789697402585100) (lf 123710025195727) (lf 123710025195727)) (lf 3522861))) (node (node (node (lf 1188972292462395396) (lf 3506533) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 58827831877675) (lf 131956429127724) (lf 58827831877675) (lf 58827831877675)) (node (lf 58829979639883) (lf 134701583810602) (lf 58829979639883) (lf 58829979639883)) (node (lf 136905372803303) (lf 6125057710773940551712) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 945853788618670227) (lf 123156845395979) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 12819226791) (lf 136354475753530) (lf 12819226791) (lf 12819226791)) (node (lf 14698586323) (lf 972852292208459784) (lf 14698586323) (lf 14698586323)) (node (lf 7986798679) (lf 8560199070791429079082) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888187405) (lf 136354743484427) (lf 18143888187405) (lf 18143888187405)) (node (lf 105015642742935) (lf 131956832206950) (lf 105015642742935) (lf 105015642742935)) (node (lf 1777879) (lf 6272568601973985820684) (lf 1777879) (lf 1777879)) (lf 3227925)) (node (node (lf 12013887651) (lf 1026915279751708712) (lf 12013887651) (lf 12013887651)) (node (lf 5033730115) (lf 134705073340436) (lf 5033730115) (lf 5033730115)) (node (lf 1013431976714764448) (lf 87966299193364) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3391803)))) (node (node (node (node (lf 155659) (lf 3227975) (lf 155659) (lf 155659)) (node (lf 1026919682161262724) (lf 131955623100456) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 14295802051) (lf 1103489671180615706) (lf 14295802051) (lf 14295802051)) (node (lf 57731139018789) (lf 1044953867785797652) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 112711552868493) (lf 3391859) (lf 112711552868493) (lf 112711552868493)) (node (lf 26941055131661) (lf 8634040095779488186420) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921925) (lf 1103490773108179006) (lf 44535388921925) (lf 44535388921925)) (node (lf 16175177963) (lf 7453250307880231714852) (lf 16175177963) (lf 16175177963))) (node (node (lf 14429905047) (lf 123157516566539) (lf 14429905047) (lf 14429905047)) (node (lf 12550840499) (lf 1117010369559838804) (lf 12550840499) (lf 12550840499)) (node (lf 1098997070630109380) (lf 7969732104954111623176) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2007277) (lf 972885277557784644) (lf 2007277) (lf 2007277))) (node (node (lf 4228128799) (lf 7822194192156302082076) (lf 4228128799) (lf 4228128799)) (node (lf 32439015923739) (lf 1103475376321282056) (lf 32439015923739) (lf 32439015923739)) (node (lf 122610379350171) (lf 720652911562194956) (lf 122610379350171) (lf 122610379350171)) (lf 3178785))) (node (node (node (lf 1597603) (lf 3293521) (lf 1597603) (lf 1597603)) (node (lf 1035923583015338118) (lf 136354743484456) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504854511622) (lf 134700912721952) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9003074085041038983332) (lf 6125039693076896153626) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 9961593105864873558022) (lf 819740897712504843) (lf 9961593105864873558022) (lf 9961593105864873558022)) (node (lf 130303739125901) (lf 1080966177364590646) (lf 130303739125901) (lf 130303739125901)) (node (lf 1062970472097464460) (lf 134705073340496) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 1648378493358686254) (lf 909817290051633188) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 118759605141654) (lf 1026937269984591883) (lf 118759605141654) (lf 118759605141654)) (node (lf 103916265447603) (lf 1080983771698380886) (lf 103916265447603) (lf 103916265447603)) (node (lf 135804250415303) (lf 7969786148149640167432) (lf 135804250415303) (lf 135804250415303)) (lf 3227907)) (node (node (lf 14966579351) (lf 8633995046589074866204) (lf 14966579351) (lf 14966579351)) (node (lf 12685107381) (lf 1103472078054785036) (lf 12685107381) (lf 12685107381)) (node (lf 15101304989) (lf 7231889365801174908940) (lf 15101304989) (lf 15101304989)) (lf 3457321))) (node (node (node (lf 13221601413) (lf 3490139) (lf 13221601413) (lf 13221601413)) (node (lf 57727649128485) (lf 1117004869317263404) (lf 57727649128485) (lf 57727649128485)) (node (lf 15638143173) (lf 1103489671985922086) (lf 15638143173) (lf 15638143173)) (node (lf 1108013067185963174) (lf 6789167515727921758234) (lf 1108013067185963174) (lf 1108013067185963174))) (node (node (lf 11879456905) (lf 117656804573224) (lf 11879456905) (lf 11879456905)) (node (lf 7449485359) (lf 1117018064128081974) (lf 7449485359) (lf 7449485359)) (node (lf 122059683872966) (lf 7453115184498247565320) (lf 122059683872966) (lf 122059683872966)) (node (lf 2023651) (lf 8560118003799113007142) (lf 2023651) (lf 2023651))) (node (node (lf 102815008776339) (lf 125359358771211) (lf 102815008776339) (lf 102815008776339)) (node (lf 93696104703966975552176150) (lf 136354476015706) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 189121973370964) (lf 792710503452540940) (lf 189121973370964) (lf 189121973370964)) (lf 3244301)) (node (node (lf 2885984291) (lf 1080989265364287516) (lf 2885984291) (lf 2885984291)) (node (lf 12819292335) (lf 134700912082964) (lf 12819292335) (lf 12819292335)) (node (lf 15101321423) (lf 792716001010696212) (lf 15101321423) (lf 15101321423)) (lf 3309873))) (node (node (node (lf 145138219294726) (lf 3228009) (lf 145138219294726) (lf 145138219294726)) (node (lf 96218878664867) (lf 1117019162968637484) (lf 96218878664867) (lf 96218878664867)) (node (lf 113813212455107) (lf 1103490772168654896) (lf 113813212455107) (lf 113813212455107)) (node (lf 16175145189) (lf 738678305187987488) (lf 16175145189) (lf 16175145189))) (node (node (lf 10182836931262867980292) (lf 131952938418187) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 3288703017) (lf 136355549495354) (lf 3288703017) (lf 3288703017)) (node (lf 14430134467) (lf 6124994647185017716744) (lf 14430134467) (lf 14430134467)) (node (lf 16712130791) (lf 8560118009296671146032) (lf 16712130791) (lf 16712130791))) (node (node (lf 1279039888305586188) (lf 136354877988966) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 9076653869361651925158) (lf 16644964576) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101272277) (lf 7969669056758351577100) (lf 15101272277) (lf 15101272277)) (lf 3211543)) (node (node (lf 29140078370853) (lf 963869282075574312) (lf 29140078370853) (lf 29140078370853)) (node (lf 14161584323) (lf 1103469879702585366) (lf 14161584323) (lf 14161584323)) (node (lf 1859683) (lf 792724797103849492) (lf 1859683) (lf 1859683)) (lf 3522875)))) (node (node (node (node (lf 548883) (lf 3162443) (lf 548883) (lf 548883)) (node (lf 56628003282983) (lf 131955757334568) (lf 56628003282983) (lf 56628003282983)) (node (lf 14295867589) (lf 1103472079396962336) (lf 14295867589) (lf 14295867589)) (node (lf 1603336999258325028) (lf 738672807629848598) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 112711552966797) (lf 3539315) (lf 112711552966797) (lf 112711552966797)) (node (lf 1351106279510458404) (lf 1026943872423198772) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1495239061920104460) (lf 1103492972534120516) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 16175177957) (lf 7453277329477995986980) (lf 16175177957) (lf 16175177957))) (node (node (lf 10805764233) (lf 981886979388424203) (lf 10805764233) (lf 10805764233)) (node (lf 12282388643) (lf 1026943874570682452) (lf 12282388643) (lf 12282388643)) (node (lf 48934106587207) (lf 7305658325498614562824) (lf 48934106587207) (lf 48934106587207)) (node (lf 1941693) (lf 8560262136579375169606) (lf 1941693) (lf 1941693))) (node (node (lf 6375596059) (lf 7527082315773431414812) (lf 6375596059) (lf 6375596059)) (node (lf 105016045559987) (lf 1103489669972656136) (lf 105016045559987) (lf 105016045559987)) (node (lf 122610245001371) (lf 6493992581253686394892) (lf 122610245001371) (lf 122610245001371)) (lf 3326241))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 26940786663461) (lf 16644964392) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503777987) (lf 1103483074781839396) (lf 15503777987) (lf 15503777987)) (node (lf 57731273252903) (lf 7453205266386399789082) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 1695889) (lf 123155771523083) (lf 1695889) (lf 1695889)) (node (lf 103915460010125) (lf 1008922876978036790) (lf 103915460010125) (lf 103915460010125)) (node (lf 5436465223) (lf 1103509466550960216) (lf 5436465223) (lf 5436465223)) (node (lf 132506990739632) (lf 6789194543922755797030) (lf 132506990739632) (lf 132506990739632))) (node (node (lf 1269787) (lf 136353670029396) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759972) (lf 131956429471830) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 118211661586583) (lf 7453367386077380771848) (lf 118211661586583) (lf 118211661586583)) (lf 3318163)) (node (node (lf 2214846493) (lf 1008922875233206300) (lf 2214846493) (lf 2214846493)) (node (lf 12685058205) (lf 1103483073171226636) (lf 12685058205) (lf 12685058205)) (node (lf 8265136760400524181660) (lf 7453277316283856453644) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3244331))) (node (node (node (lf 188423) (lf 3293535) (lf 188423) (lf 188423)) (node (lf 31339370061833) (lf 1117009267363840044) (lf 31339370061833) (lf 31339370061833)) (node (lf 127557845958852) (lf 1103500667102363686) (lf 127557845958852) (lf 127557845958852)) (node (lf 1908841) (lf 7969759136447480545306) (lf 1908841) (lf 1908841))) (node (node (lf 1543675923) (lf 16107233320) (lf 1543675923) (lf 1543675923)) (node (lf 4228243495) (lf 1117021362663014454) (lf 4228243495) (lf 4228243495)) (node (lf 22549241932) (lf 675614712372822024) (lf 22549241932) (lf 22549241932)) (node (lf 1859763) (lf 882796791798988838) (lf 1859763) (lf 1859763))) (node (node (lf 981871590655615122) (lf 16107962379) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 105015777091751) (lf 1117019166055645274) (lf 105015777091751) (lf 105015777091751)) (node (lf 123709622509781) (lf 891789696731086860) (lf 123709622509781) (lf 123709622509781)) (lf 3162383)) (node (node (lf 87650737709102135901454371) (lf 1080992563899219996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (node (lf 4228325409) (lf 134701985955860) (lf 4228325409) (lf 4228325409)) (node (lf 14967070879) (lf 882790193923571732) (lf 14967070879) (lf 14967070879)) (lf 3424565))) (node (node (node (lf 106507) (lf 3441003) (lf 106507) (lf 106507)) (node (lf 129204227498147) (lf 8412535051706494795828) (lf 129204227498147) (lf 129204227498147)) (node (lf 129206375243971) (lf 1103509463866605616) (lf 129206375243971) (lf 129206375243971)) (node (lf 1925227) (lf 7453250305681208459296) (lf 1925227) (lf 1925227))) (node (node (lf 47830836371475) (lf 837768490630152203) (lf 47830836371475) (lf 47830836371475)) (node (lf 97318457409680) (lf 1117010369022967884) (lf 97318457409680) (lf 97318457409680)) (node (lf 8043744303020015894674) (lf 675614716265152520) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2023639) (lf 1044931877553176624) (lf 2023639) (lf 2023639))) (node (node (lf 121506572230797) (lf 136355146186763) (lf 121506572230797) (lf 121506572230797)) (node (lf 1515577) (lf 136355549839460) (lf 1515577) (lf 1515577)) (node (lf 16711950553) (lf 6789095450437302304780) (lf 16711950553) (lf 16711950553)) (lf 3326231)) (node (node (lf 88253503491431971867082756) (lf 963870381587218472) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235342531) (lf 1103478675795738646) (lf 15235342531) (lf 15235342531)) (node (lf 6913024035) (lf 828759092217905172) (lf 6913024035) (lf 6913024035)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3440973) (lf 1204357) (lf 1204357)) (node (lf 88859811084653856798556166) (lf 131956025802792) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15369543813) (lf 1103486373048336416) (lf 15369543813) (lf 15369543813)) (node (lf 125909316706469) (lf 8560054944608236683286) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 918828892453732493) (lf 3219847) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 1351106279510409228) (lf 8634103146174271488052) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 112713566560397) (lf 1103509465208782916) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 7305739405685070168100) (lf 15906676909) (lf 15906676909))) (node (node (lf 14563860617) (lf 136351924568075) (lf 14563860617) (lf 14563860617)) (node (lf 6863008549520194945170) (lf 136354475966548) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 48934106488855) (lf 8560036922513145774088) (lf 48934106488855) (lf 48934106488855)) (node (lf 2015454) (lf 1044953867785797712) (lf 2015454) (lf 2015454))) (node (node (lf 10805829787) (lf 8633886960198017777692) (lf 10805829787) (lf 10805829787)) (node (lf 105015911276715) (lf 1103500665089097736) (lf 105015911276715) (lf 105015911276715)) (node (lf 990912328639266970) (lf 7969732107153134878732) (lf 990912328639266970) (lf 990912328639266970)) (lf 3162407))) (node (node (node (lf 4630618117) (lf 3178841) (lf 4630618117) (lf 4630618117)) (node (lf 31339370061863) (lf 8633886968994110799916) (lf 31339370061863) (lf 31339370061863)) (node (lf 127007486173379) (lf 1103492970386636836) (lf 127007486173379) (lf 127007486173379)) (node (lf 128108608643271) (lf 6272631660065350516762) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 1433759) (lf 136349911056395) (lf 1433759) (lf 1433759)) (node (lf 8707655931444491223180) (lf 1117010367546572854) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 6375989323) (lf 630578715964833800) (lf 6375989323) (lf 6375989323)) (node (lf 811091) (lf 8560081975002093977638) (lf 811091) (lf 811091))) (node (node (lf 85232590831888008332066826) (lf 131955757334539) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1098981675520925860) (lf 1117018066275565654) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 135804116066455) (lf 7969903241739952013320) (lf 135804116066455) (lf 135804116066455)) (lf 3178761)) (node (node (lf 15100813471) (lf 1117010365801742364) (lf 15100813471) (lf 15100813471)) (node (lf 4228341815) (lf 1103492968776024076) (lf 4228341815) (lf 4228341815)) (node (lf 1576312102422429726) (lf 7453340366678639755276) (lf 1576312102422429726) (lf 1576312102422429726)) (lf 3375405))) (node (node (node (lf 1237127) (lf 3375461) (lf 1237127) (lf 1237127)) (node (lf 89464347826477860678582308) (lf 1117012565898772524) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 127557845958792) (lf 1103478677137915946) (lf 127557845958792) (lf 127557845958792)) (node (lf 197919140266024) (lf 7010591495007622332442) (lf 197919140266024) (lf 197919140266024))) (node (node (lf 12013723795) (lf 810742494416699403) (lf 12013723795) (lf 12013723795)) (node (lf 11879702695) (lf 1117010367815008314) (lf 11879702695) (lf 11879702695)) (node (lf 5704933443) (lf 765686706262409224) (lf 5704933443) (lf 5704933443)) (node (lf 2007269) (lf 7453277332776530870314) (lf 2007269) (lf 2007269))) (node (node (lf 1286173) (lf 1053967664244621323) (lf 1286173) (lf 1286173)) (node (lf 135802102669463) (lf 1053967672163516516) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272279) (lf 999876089398591500) (lf 15101272279) (lf 15101272279)) (lf 3293455)) (node (node (lf 15235063971) (lf 819749693805658152) (lf 15235063971) (lf 15235063971)) (node (lf 401441) (lf 134703462531092) (lf 401441) (lf 401441)) (node (lf 123710025212121) (lf 738678302235164692) (lf 123710025212121) (lf 123710025212121)) (lf 3359031))) (node (node (node (lf 1155085) (lf 3162479) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 1008918478797242420) (lf 129205167022243) (lf 129205167022243)) (node (lf 129207314800843) (lf 1103490772705525816) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630361895557480490) (lf 6494001601647080685604) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 10256777044238822162438) (lf 1026919677798285323) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 131953275027600) (lf 131956429389900) (lf 131953275027600) (lf 131953275027600)) (node (lf 1531272257522516036) (lf 6051252706886319079432) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 16577650871) (lf 891813888671662136) (lf 16577650871) (lf 16577650871))) (node (node (lf 990879889489084556) (lf 810733698323644444) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 3825639465) (lf 136355549888618) (lf 3825639465) (lf 3825639465)) (node (lf 1794139) (lf 693631313797922828) (lf 1794139) (lf 1794139)) (lf 3277083)) (node (node (lf 125906229436579) (lf 136351656099880) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 1103490770423824406) (lf 1613893) (lf 1613893)) (node (lf 15369789603) (lf 1044931877552914452) (lf 15369789603) (lf 15369789603)) (lf 3547567))))) (node (node (node (node (node (lf 286725) (lf 3342661) (lf 286725) (lf 286725)) (node (lf 810742502000967812) (lf 131955086164008) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 11953868503918561476612) (lf 1103469879971020826) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772442787) (lf 111056043720724) (lf 15772442787) (lf 15772442787))) (node (node (lf 112709673787525) (lf 3342703) (lf 112709673787525) (lf 112709673787525)) (node (lf 1053944579064422562) (lf 1008923976355463220) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 1053962173263995074) (lf 1103509464403476536) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 129758144315562) (lf 747687703466000420) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 14429642899) (lf 136351521865739) (lf 14429642899) (lf 14429642899)) (node (lf 3557187619) (lf 1117021364139409484) (lf 3557187619) (lf 3557187619)) (node (lf 121510330785989) (lf 6789140484234552836104) (lf 121510330785989) (lf 121510330785989)) (node (lf 1121531563521802424) (lf 8560262132181328658494) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 1302559) (lf 136349911154716) (lf 1302559) (lf 1302559)) (node (lf 136351858475188) (lf 1103469878763061256) (lf 136351858475188) (lf 136351858475188)) (node (lf 1558295504352788506) (lf 6272613637970259607564) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3473693))) (node (node (node (lf 1597575) (lf 3211601) (lf 1597575) (lf 1597575)) (node (lf 127005875298467) (lf 16644833320) (lf 127005875298467) (lf 127005875298467)) (node (lf 1630279) (lf 1103500666699710496) (lf 1630279) (lf 1630279)) (node (lf 9003074085041039229092) (lf 8560199059796312801302) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 385055) (lf 85764591550475) (lf 385055) (lf 385055)) (node (lf 103915460059301) (lf 1080992565509832756) (lf 103915460059301) (lf 103915460059301)) (node (lf 1062970472097464516) (lf 134703731048522) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1648378493627318318) (lf 7969876235535350530084) (lf 1648378493627318318) (lf 1648378493627318318))) (node (node (lf 14564139145) (lf 136353132675083) (lf 14564139145) (lf 14564139145)) (node (lf 11363446580124630417428) (lf 1117019165652992084) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 119311441748167) (lf 7305703361494888349704) (lf 119311441748167) (lf 119311441748167)) (lf 3162371)) (node (node (lf 12819095707) (lf 1116992773615435804) (lf 12819095707) (lf 12819095707)) (node (lf 855787295844155546) (lf 1103464381473275916) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 14832853149) (lf 7453232280287582666764) (lf 14832853149) (lf 14832853149)) (lf 3326247))) (node (node (node (lf 11074084997) (lf 3359067) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241161) (lf 1116992774689177644) (lf 57727112241161) (lf 57727112241161)) (node (lf 15638143175) (lf 134701181157412) (lf 15638143175) (lf 15638143175)) (node (lf 127008828350631) (lf 7453232287984164061210) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715085) (lf 102258474024971) (lf 10805715085) (lf 10805715085)) (node (lf 3288719403) (lf 1053965470321688630) (lf 3288719403) (lf 3288719403)) (node (lf 13893198023) (lf 6493884492663606050824) (lf 13893198023) (lf 13893198023)) (node (lf 2007267) (lf 828753596270444582) (lf 2007267) (lf 2007267))) (node (node (lf 102814874558611) (lf 1053962166686400523) (lf 102814874558611) (lf 102814874558611)) (node (lf 34638307581975) (lf 1035951074228093018) (lf 34638307581975) (lf 34638307581975)) (node (lf 9076798002144061472918) (lf 738667307118788620) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3326217)) (node (node (lf 1008894837821505680) (lf 131956428996636) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 12819325111) (lf 134699570544652) (lf 12819325111) (lf 12819325111)) (node (lf 15101321435) (lf 7969885229540465754124) (lf 15101321435) (lf 15101321435)) (lf 3178801))) (node (node (node (lf 145136138895364) (lf 3539301) (lf 145136138895364) (lf 145136138895364)) (node (lf 90067113590792198824411146) (lf 136354475638828) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 99739700883462732043010058) (lf 1103483075587145776) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175145191) (lf 6493992592248802672672) (lf 16175145191) (lf 16175145191))) (node (node (lf 46732801122323) (lf 1026915279751708683) (lf 46732801122323) (lf 46732801122323)) (node (lf 855780697969082534) (lf 1117018064396517434) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 14295916739) (lf 1044909887320129544) (lf 14295916739) (lf 14295916739)) (node (lf 7986798647) (lf 1044928579018293290) (lf 7986798647) (lf 7986798647))) (node (node (lf 1279039888305635348) (lf 1053968763756265483) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 135802505322663) (lf 136354878718054) (lf 135802505322663) (lf 135802505322663)) (node (lf 16711885015) (lf 7231799293808627335180) (lf 16711885015) (lf 16711885015)) (lf 3277077)) (node (node (lf 15235113123) (lf 131952938418216) (lf 15235113123) (lf 15235113123)) (node (lf 5033746499) (lf 134705744510996) (lf 5033746499) (lf 5033746499)) (node (lf 123709958095008) (lf 972865486348091412) (lf 123709958095008) (lf 123709958095008)) (lf 3440955)))) (node (node (node (node (lf 286731) (lf 3260743) (lf 286731) (lf 286731)) (node (lf 8412526040113556504708) (lf 136353669611560) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15369543875) (lf 1103490770692259866) (lf 15369543875) (lf 15369543875)) (node (lf 1603338648727339076) (lf 6125057705276382412822) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 95118293049477) (lf 3424627) (lf 95118293049477) (lf 95118293049477)) (node (lf 24741897609229) (lf 1117010367412355124) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535388921869) (lf 1103500668712976446) (lf 44535388921869) (lf 44535388921869)) (node (lf 15906726117) (lf 6789194542823244169252) (lf 15906726117) (lf 15906726117))) (node (node (lf 100615985488019) (lf 131953610252342) (lf 100615985488019) (lf 100615985488019)) (node (lf 12148170915) (lf 1008926177526235220) (lf 12148170915) (lf 12148170915)) (node (lf 1098999269653364932) (lf 8560027915313891016712) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2007261) (lf 999906875724660804) (lf 2007261) (lf 2007261))) (node (node (lf 6375612447) (lf 8412490002516081475612) (lf 6375612447) (lf 6375612447)) (node (lf 1414164371814629418) (lf 1103478674856214536) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 121510733373595) (lf 7969714092754625363980) (lf 121510733373595) (lf 121510733373595)) (lf 3211553))) (node (node (node (lf 873787397950718084) (lf 3342673) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1035927981061849222) (lf 131956831207464) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 98531217821735768159698950) (lf 1103473179177041956) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1892455) (lf 6272613645666841002010) (lf 1892455) (lf 1892455))) (node (node (lf 1187975) (lf 837755296490422283) (lf 1187975) (lf 1187975)) (node (lf 103915728511141) (lf 1116994974383554614) (lf 103915728511141) (lf 103915728511141)) (node (lf 1062970472097415308) (lf 134705744511056) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 13503516619794991923246) (lf 972867685371740196) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 118759605059720) (lf 1053958868151468043) (lf 118759605059720) (lf 118759605059720)) (node (lf 101716973740197) (lf 1117012568717344854) (lf 101716973740197) (lf 101716973740197)) (node (lf 119311441649815) (lf 8560081958509419560968) (lf 119311441649815) (lf 119311441649815)) (lf 3252619)) (node (node (lf 14966841503) (lf 1117004868243521564) (lf 14966841503) (lf 14966841503)) (node (lf 12685107373) (lf 1103473177566429196) (lf 12685107373) (lf 12685107373)) (node (lf 14832804045) (lf 7453250294686092181516) (lf 14832804045) (lf 14832804045)) (lf 3522857))) (node (node (node (lf 13221798021) (lf 3539291) (lf 13221798021) (lf 13221798021)) (node (lf 31338833158153) (lf 7896161321232462676012) (lf 31338833158153) (lf 31338833158153)) (node (lf 14564237449) (lf 1103490771497566246) (lf 14564237449) (lf 14564237449)) (node (lf 1044962122311188646) (lf 7231889373497756303386) (lf 1044962122311188646) (lf 1044962122311188646))) (node (node (lf 11879587985) (lf 15032713227) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 1080990366620762166) (lf 3154468903) (lf 3154468903)) (node (lf 184723389923404) (lf 630578719991365640) (lf 184723389923404) (lf 184723389923404)) (node (lf 2023635) (lf 828753598283710502) (lf 2023635) (lf 2023635))) (node (node (lf 120409073901723) (lf 126458870415371) (lf 120409073901723) (lf 120409073901723)) (node (lf 105015777091763) (lf 1080989269525037146) (lf 105015777091763) (lf 105015777091763)) (node (lf 189121973370964) (lf 828739301008375820) (lf 189121973370964) (lf 189121973370964)) (lf 3260685)) (node (node (lf 2886000675) (lf 1117018062383251484) (lf 2886000675) (lf 2886000675)) (node (lf 12819292319) (lf 134701180551188) (lf 12819292319) (lf 12819292319)) (node (lf 15101321375) (lf 738675003700232212) (lf 15101321375) (lf 15101321375)) (lf 3326257))) (node (node (node (lf 9731907717) (lf 3309929) (lf 9731907717) (lf 9731907717)) (node (lf 102816082665643) (lf 1117021361991925804) (lf 102816082665643) (lf 102816082665643)) (node (lf 120410416455883) (lf 1103492971191943216) (lf 120410416455883) (lf 120410416455883)) (node (lf 16712016101) (lf 6494001599448057430048) (lf 16712016101) (lf 16712016101))) (node (node (lf 10182981046450943836164) (lf 136350985674796) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1369121227842879528) (lf 7896161338824648720460) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 14430134419) (lf 6272568599774962565128) (lf 14430134419) (lf 14430134419)) (node (lf 16712130775) (lf 8560181059691454447664) (lf 16712130775) (lf 16712130775))) (node (node (lf 88521223397517) (lf 136354877718539) (lf 88521223397517) (lf 88521223397517)) (node (lf 9076653869361651925142) (lf 1080990369707769956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 16711885013) (lf 6051225687487578062860) (lf 16711885013) (lf 16711885013)) (lf 3227927)) (node (node (lf 55528357437477) (lf 123157382332456) (lf 55528357437477) (lf 55528357437477)) (node (lf 15235326147) (lf 1103472078725873686) (lf 15235326147) (lf 15235326147)) (node (lf 6913040483) (lf 828753594659684372) (lf 6913040483) (lf 6913040483)) (lf 3244351)))) (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (node (lf 56628540153895) (lf 136353803845672) (lf 56628540153895) (lf 56628540153895)) (node (lf 15369609413) (lf 1103473178908606496) (lf 15369609413) (lf 15369609413)) (node (lf 1603338648727093284) (lf 6494001593950499291158) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 774704907479523460) (lf 3252619) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 11068262641749675245580) (lf 1053965470187470900) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 1495237412451287052) (lf 134703328395332) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175177933) (lf 792723699739787300) (lf 16175177933) (lf 16175177933))) (node (node (lf 12416458903) (lf 1026922976333217803) (lf 12416458903) (lf 12416458903)) (node (lf 12282388627) (lf 1035951073825439828) (lf 12282388627) (lf 12282388627)) (node (lf 52232775721031) (lf 7453232278088559411208) (lf 52232775721031) (lf 52232775721031)) (node (lf 1810621) (lf 1044943972583931974) (lf 1810621) (lf 1810621))) (node (node (lf 4228112407) (lf 1008905283046899740) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 1103490769484300296) (lf 105016045559979) (lf 105016045559979)) (node (lf 999920078253867210) (lf 6789140486433576091660) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359011))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 31338833174565) (lf 6715425585324827770924) (lf 31338833174565) (lf 31338833174565)) (node (lf 14430101703) (lf 1103486373316771876) (lf 14430101703) (lf 14430101703)) (node (lf 61029808136231) (lf 720660608143589402) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 1302663) (lf 1026906483658555403) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 8634031089679745056822) (lf 130303739076749) (lf 130303739076749)) (node (lf 6376005711) (lf 134704670818392) (lf 6376005711) (lf 6376005711)) (node (lf 16175169712) (lf 7305703377987562766374) (lf 16175169712) (lf 16175169712))) (node (node (lf 50031738724379) (lf 136353669611531) (lf 50031738724379) (lf 50031738724379)) (node (lf 1098981675520925874) (lf 136354475982934) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 135804653068487) (lf 882780299124572168) (lf 135804653068487) (lf 135804653068487)) (lf 3326211)) (node (node (lf 158331889238044) (lf 1117009266290098204) (lf 158331889238044) (lf 158331889238044)) (node (lf 12684992669) (lf 1103486371706159116) (lf 12684992669) (lf 12684992669)) (node (lf 1826911) (lf 792710505600253964) (lf 1826911) (lf 1826911)) (lf 3260715))) (node (node (node (lf 319495) (lf 3318163) (lf 319495) (lf 319495)) (node (lf 57728186064937) (lf 8412679162496524402732) (lf 57728186064937) (lf 57728186064937)) (node (lf 118760544960648) (lf 1103503965637296166) (lf 118760544960648) (lf 118760544960648)) (node (lf 57731273498665) (lf 765696606430642202) (lf 57731273498665) (lf 57731273498665))) (node (node (lf 1812111379) (lf 16106455051) (lf 1812111379) (lf 1812111379)) (node (lf 7449468967) (lf 136355549462582) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 693629111150739464) (lf 1728595) (lf 1728595)) (node (lf 1728691) (lf 891803991053746214) (lf 1728691) (lf 1728691))) (node (node (lf 981886983952629915) (lf 16644833415) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 105015777091735) (lf 1117021365078933594) (lf 105015777091735) (lf 105015777091735)) (node (lf 14564384981) (lf 909804095509004300) (lf 14564384981) (lf 14564384981)) (lf 3211535)) (node (node (lf 11208532131) (lf 1117021360918183964) (lf 11208532131) (lf 11208532131)) (node (lf 4228259873) (lf 134702522892308) (lf 4228259873) (lf 4228259873)) (node (lf 14967038159) (lf 891797393312530452) (lf 14967038159) (lf 14967038159)) (lf 3473717))) (node (node (node (lf 221195) (lf 3457387) (lf 221195) (lf 221195)) (node (lf 129205167038635) (lf 1116992775226048564) (lf 129205167038635) (lf 129205167038635)) (node (lf 129207314784459) (lf 134701986463792) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 8560145022098342395936) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 47832447049751) (lf 918833285130780683) (lf 47832447049751) (lf 47832447049751)) (node (lf 131953275027628) (lf 1117012568046256204) (lf 131953275027628) (lf 131953275027628)) (node (lf 1744981) (lf 6051225685288554807304) (lf 1744981) (lf 1744981)) (node (lf 2023607) (lf 8560262124484747264048) (lf 2023607) (lf 2023607))) (node (node (lf 103914654638221) (lf 16644964487) (lf 103914654638221) (lf 103914654638221)) (node (lf 3825655861) (lf 1080992568865276006) (lf 3825655861) (lf 3825655861)) (node (lf 1843417) (lf 7231817308207136849932) (lf 1843417) (lf 1843417)) (lf 3162395)) (node (node (lf 88255274378863047984037892) (lf 123157516566568) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 14161633475) (lf 1103483073842315286) (lf 14161633475) (lf 14161633475)) (node (lf 15504023779) (lf 891809487940616212) (lf 15504023779) (lf 15504023779)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3457357) (lf 1335429) (lf 1335429)) (node (lf 88859811120682653817520134) (lf 136354072313896) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125908377247941) (lf 1103489671583268896) (lf 125908377247941) (lf 125908377247941)) (node (lf 130307766132933) (lf 7010591492808599076886) (lf 130307766132933) (lf 130307766132933))) (node (node (lf 918828892453707908) (lf 3416479) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 97318390292645) (lf 1117018063993864244) (lf 97318390292645) (lf 97318390292645)) (node (lf 121509793849485) (lf 134703328641092) (lf 121509793849485) (lf 121509793849485)) (node (lf 15906480301) (lf 8560118002699601379364) (lf 15906480301) (lf 15906480301))) (node (node (lf 14564139159) (lf 1026932871938015243) (lf 14564139159) (lf 14564139159)) (node (lf 1482805) (lf 8634103163766457532500) (lf 1482805) (lf 1482805)) (node (lf 47834326425623) (lf 6494019600652427411464) (lf 47834326425623) (lf 47834326425623)) (node (lf 2015422) (lf 127550731649104) (lf 2015422) (lf 2015422))) (node (node (lf 10805829783) (lf 1080962877084827676) (lf 10805829783) (lf 10805829783)) (node (lf 105015911276699) (lf 1103503963624030216) (lf 105015911276699) (lf 105015911276699)) (node (lf 999919527894007962) (lf 738667312084975628) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211559))) (node (node (node (lf 2483200005) (lf 3211609) (lf 2483200005) (lf 2483200005)) (node (lf 26940786663433) (lf 1080962878158569516) (lf 26940786663433) (lf 26940786663433)) (node (lf 8486466157489704943750) (lf 134701180911652) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 128108608643239) (lf 6493992588950267789338) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 1695903) (lf 94560953106443) (lf 1695903) (lf 1695903)) (node (lf 8707709976289488486540) (lf 1008926175512969270) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 7449731147) (lf 5534653800828964536328) (lf 7449731147) (lf 7449731147)) (node (lf 811059) (lf 7010591501604692099110) (lf 811059) (lf 811059))) (node (node (lf 85232590957989897410068490) (lf 136353804247126) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1499191) (lf 1080990368768245846) (lf 1499191) (lf 1499191)) (node (lf 9076798002144061571270) (lf 972852292208951304) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3211529)) (node (node (lf 10805813393) (lf 1008926173768138780) (lf 10805813393) (lf 10805813393)) (node (lf 4228309023) (lf 134699570298892) (lf 4228309023) (lf 4228309023)) (node (lf 1576312102153994270) (lf 7453367388276404027404) (lf 1576312102153994270) (lf 1576312102153994270)) (lf 3440941))) (node (node (node (lf 1368199) (lf 3391845) (lf 1368199) (lf 1368199)) (node (lf 89464347826474012186542088) (lf 1026943871886327852) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 127557845942408) (lf 1103483075184492586) (lf 127557845942408) (lf 127557845942408)) (node (lf 197919140249640) (lf 7453313352777456877594) (lf 197919140249640) (lf 197919140249640))) (node (node (lf 14161207443) (lf 819749693805658123) (lf 14161207443) (lf 14161207443)) (node (lf 12819243183) (lf 1008926175781404730) (lf 12819243183) (lf 12819243183)) (node (lf 5704933395) (lf 792708304429285384) (lf 5704933395) (lf 5704933395)) (node (lf 2007253) (lf 7010591503803715354666) (lf 2007253) (lf 2007253))) (node (node (lf 18143888236565) (lf 131956697260132) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015642841255) (lf 131956697989220) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930391) (lf 1044912086343385100) (lf 136904298930391) (lf 136904298930391)) (lf 3326223)) (node (node (lf 11476983971) (lf 954857684640038952) (lf 11476983971) (lf 11476983971)) (node (lf 1441185969377509408) (lf 134703730999316) (lf 1441185969377509408) (lf 1441185969377509408)) (node (lf 123710025212065) (lf 747685501624123412) (lf 123710025212065) (lf 123710025212065)) (lf 3408183))) (node (node (node (lf 42334217805837) (lf 3244399) (lf 42334217805837) (lf 42334217805837)) (node (lf 837765199746654370) (lf 8633995059783214399540) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 129207314768067) (lf 1103492971728814136) (lf 129207314768067) (lf 129207314768067)) (node (lf 130307900137643) (lf 6789149506826970382372) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 10256777044239291965446) (lf 1053941275965161483) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 131953275011216) (lf 136354475901004) (lf 131953275011216) (lf 131953275011216)) (node (lf 1531272257522515988) (lf 6125039683181291503624) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 136905775456441) (lf 8560262128882793775160) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 990895282853224602) (lf 918820090991149084) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 12416639157) (lf 1103458883646619656) (lf 12416639157) (lf 12416639157)) (node (lf 52232909840411) (lf 7969687071156861091852) (lf 52232909840411) (lf 52232909840411)) (lf 3326235)) (node (node (lf 99517413499013) (lf 963872580610506792) (lf 99517413499013) (lf 99517413499013)) (node (lf 46734412128323) (lf 134700241387542) (lf 46734412128323) (lf 46734412128323)) (node (lf 15772475619) (lf 882806686598234132) (lf 15772475619) (lf 15772475619)) (lf 3178821))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 1026919682631049378) (lf 136353132675112) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 11953940561512599404548) (lf 1103472078994309146) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8634112179769926238370) (lf 972888576092618772) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 95118293082253) (lf 3482023) (lf 95118293082253) (lf 95118293082253)) (node (lf 1417261) (lf 8412679166894570913844) (lf 1417261) (lf 1417261)) (node (lf 1053962173398212802) (lf 134702523334712) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1062978719843958954) (lf 7969741127546529169444) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 12282224791) (lf 954863182198259723) (lf 12282224791) (lf 12282224791)) (node (lf 3959873587) (lf 136355549642828) (lf 3959873587) (lf 3959873587)) (node (lf 9003002018649834406084) (lf 7305649318299359805448) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 9187586568371679461560) (lf 909834882237677636) (lf 9187586568371679461560) (lf 9187586568371679461560))) (node (node (lf 2214846491) (lf 6641602571436743295004) (lf 2214846491) (lf 2214846491)) (node (lf 1531963) (lf 1103472077786349576) (lf 1531963) (lf 1531963)) (node (lf 12765570287405265141786) (lf 7231844329804901122060) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3490077))) (node (node (node (lf 1335443) (lf 3244369) (lf 1335443) (lf 1335443)) (node (lf 127005875364007) (lf 1035953265466703912) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664488512300269574) (lf 1103503965234642976) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9003056068993060733092) (lf 1044917584304865302) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 647199) (lf 774704900767711243) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 1117021362528796724) (lf 95119232770189) (lf 95119232770189)) (node (lf 990904631520952460) (lf 134703731294282) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 13503516619794991923246) (lf 891802891542118436) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 101165808402568) (lf 981901273039798283) (lf 101165808402568) (lf 101165808402568)) (node (lf 1387137825643986964) (lf 1117021364676280404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 122610110881991) (lf 7453277314084833198088) (lf 122610110881991) (lf 122610110881991)) (lf 3187075)) (node (node (lf 14966579355) (lf 1116994972638724124) (lf 14966579355) (lf 14966579355)) (node (lf 846779546229620890) (lf 1103466580496564236) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 15101305045) (lf 747674509326467084) (lf 15101305045) (lf 15101305045)) (lf 3408169))) (node (node (node (lf 13221568645) (lf 3440987) (lf 13221568645) (lf 13221568645)) (node (lf 31339370061861) (lf 1116994973712465964) (lf 31339370061861) (lf 31339370061861)) (node (lf 14564253833) (lf 1103478676869480486) (lf 14564253833) (lf 14564253833)) (node (lf 135805189808295) (lf 747682205907861530) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 11879456909) (lf 116557292929064) (lf 11879456909) (lf 11879456909)) (node (lf 3288719399) (lf 131956429209654) (lf 3288719399) (lf 3288719399)) (node (lf 14966972619) (lf 7231754255613330292744) (lf 14966972619) (lf 14966972619)) (node (lf 2007251) (lf 7969822193439333613606) (lf 2007251) (lf 2007251))) (node (node (lf 120407060603027) (lf 131956025802763) (lf 120407060603027) (lf 120407060603027)) (node (lf 93696104730989123407855654) (lf 1053965472737607770) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 9076798001593970114710) (lf 747674506507747340) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3178765)) (node (node (lf 1335331) (lf 136354475507740) (lf 1335331) (lf 1335331)) (node (lf 12819325103) (lf 134700240912404) (lf 12819325103) (lf 12819325103)) (node (lf 15101321431) (lf 8560199054298754662412) (lf 15101321431) (lf 15101321431)) (lf 3211569))) (node (node (node (lf 1188972292462395396) (lf 3359079) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 90068884478223274941366282) (lf 1080989266438029356) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 99740291179273090748661770) (lf 1103486374122078256) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16712016103) (lf 7231862355198526914592) (lf 16712016103) (lf 16712016103))) (node (node (lf 46732801187861) (lf 1035922479140667403) (lf 46732801187861) (lf 46732801187861)) (node (lf 1450033) (lf 1117019163908161594) (lf 1450033) (lf 1450033)) (node (lf 14295916691) (lf 74774172827656) (lf 14295916691) (lf 14295916691)) (node (lf 7986667575) (lf 8560262121186212380714) (lf 7986667575) (lf 7986667575))) (node (node (lf 1279039888305635340) (lf 131956831477862) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 135802505322647) (lf 131957100642410) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101272277) (lf 7453160222693544607756) (lf 15101272277) (lf 15101272277)) (lf 3326229)) (node (node (lf 8338730055520019054755) (lf 136350984929320) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13356277955) (lf 16442572820) (lf 13356277955) (lf 13356277955)) (node (lf 123709958062240) (lf 747687700647411732) (lf 123709958062240) (lf 123709958062240)) (lf 3473723)))) (node (node (node (node (lf 548875) (lf 3293511) (lf 548875) (lf 548875)) (node (lf 1026919682631049348) (lf 123159664312360) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 117111747289283) (lf 134700509823002) (lf 117111747289283) (lf 117111747289283)) (node (lf 1603338648727339044) (lf 6493992586751244533782) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 112710479093893) (lf 3473779) (lf 112710479093893) (lf 112710479093893)) (node (lf 26941055082509) (lf 1080983769416679476) (lf 26941055082509) (lf 26941055082509)) (node (lf 42336231399437) (lf 1103509464806129726) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726093) (lf 7231916400593078714404) (lf 15906726093) (lf 15906726093))) (node (node (lf 118209782145171) (lf 131953609588747) (lf 118209782145171) (lf 118209782145171)) (node (lf 12148170899) (lf 1080983771564163156) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269854716100) (lf 6494001586253917896712) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 2007229) (lf 1044942873072304196) (lf 2007229) (lf 2007229))) (node (node (lf 2080595991) (lf 8633850931400998748188) (lf 2080595991) (lf 2080595991)) (node (lf 1414164371814629402) (lf 1103483072902791176) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 122610245066955) (lf 6125057699778824273932) (lf 122610245066955) (lf 122610245066955)) (lf 3244321))) (node (node (node (lf 1089541) (lf 3375445) (lf 1089541) (lf 1089541)) (node (lf 1035927981531652230) (lf 136354877718568) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893165251) (lf 1103475378200330276) (lf 13893165251) (lf 13893165251)) (node (lf 61029942616135) (lf 7231844337501482516506) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1302673) (lf 954848888546885643) (lf 1302673) (lf 1302673)) (node (lf 97318390243469) (lf 8633995060882726027318) (lf 97318390243469) (lf 97318390243469)) (node (lf 1695823) (lf 16442572880) (lf 1695823) (lf 1695823)) (node (lf 132507057856689) (lf 6789167522324991524902) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 972878685320429704) (lf 131955623518292) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 103915996995749) (lf 1026943874704900182) (lf 103915996995749) (lf 103915996995749)) (node (lf 122609976631495) (lf 792708308590264328) (lf 122609976631495) (lf 122609976631495)) (lf 3260675)) (node (node (lf 8191210140627843104918) (lf 7896161312436369653788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12685107357) (lf 1103475376589717516) (lf 12685107357) (lf 12685107357)) (node (lf 14832803997) (lf 765688909849247756) (lf 14832803997) (lf 14832803997)) (lf 3162411))) (node (node (node (lf 882795696314450053) (lf 3162463) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 57728185999397) (lf 1008922876306948140) (lf 57728185999397) (lf 57728185999397)) (node (lf 15637979273) (lf 1103492970520854566) (lf 15637979273) (lf 15637979273)) (node (lf 1108013067185733798) (lf 7305676349792728727578) (lf 1108013067185733798) (lf 1108013067185733798))) (node (node (lf 792721505079361672) (lf 125351036780555) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 4228243499) (lf 1117019163639726134) (lf 4228243499) (lf 4228243499)) (node (lf 184723389923404) (lf 7969624018563054534664) (lf 184723389923404) (lf 184723389923404)) (node (lf 2023603) (lf 7453340380972290916390) (lf 2023603) (lf 2023603))) (node (node (lf 120409073868947) (lf 128657893703691) (lf 120409073868947) (lf 120409073868947)) (node (lf 101717107957927) (lf 1117018066544001114) (lf 101717107957927) (lf 101717107957927)) (node (lf 23086178390) (lf 855760899175251980) (lf 23086178390) (lf 23086178390)) (lf 3293453)) (node (node (lf 3422871587) (lf 8634112140179386712092) (lf 3422871587) (lf 3422871587)) (node (lf 860289795624386718) (lf 134701314785300) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967070935) (lf 747682203089190932) (lf 14967070935) (lf 14967070935)) (lf 3375413))) (node (node (node (lf 1122437) (lf 3342697) (lf 1122437) (lf 1122437)) (node (lf 129204361732267) (lf 136355549380652) (lf 129204361732267) (lf 129204361732267)) (node (lf 129206509478091) (lf 134701986218032) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712081641) (lf 6789149504627947126816) (lf 16712081641) (lf 16712081641))) (node (node (lf 10182981059645083369476) (lf 136350984929291) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 132503030849709) (lf 8634031101774372962380) (lf 132503030849709) (lf 132503030849709)) (node (lf 14698569923) (lf 6493929528659879837704) (lf 14698569923) (lf 14698569923)) (node (lf 16712130743) (lf 909823887121399856) (lf 16712130743) (lf 16712130743))) (node (node (lf 103914654638235) (lf 131957099675659) (lf 103914654638235) (lf 103914654638235)) (node (lf 9076626847213796245654) (lf 1117019166726733924) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1777877) (lf 6125012663782550487052) (lf 1777877) (lf 1777877)) (lf 3277079)) (node (node (lf 55528894308389) (lf 131953475354664) (lf 55528894308389) (lf 55528894308389)) (node (lf 13624729795) (lf 1103473178237517846) (lf 13624729795) (lf 13624729795)) (node (lf 7181475939) (lf 1044926379994693652) (lf 7181475939) (lf 7181475939)) (lf 3277119)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342667) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 56628540203047) (lf 123159932780584) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369674949) (lf 1103475377931894816) (lf 15369674949) (lf 15369674949)) (node (lf 128108474425541) (lf 6789149499130388987926) (lf 128108474425541) (lf 128108474425541))) (node (node (lf 918820095555379332) (lf 3449251) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 1351106279510458380) (lf 131956429193268) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 121509793849541) (lf 1103500669115629636) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175177901) (lf 7969786163542802956324) (lf 16175177901) (lf 16175177901))) (node (node (lf 14563942551) (lf 131953878056971) (lf 14563942551) (lf 14563942551)) (node (lf 12550824099) (lf 1053965472334954580) (lf 12550824099) (lf 12550824099)) (node (lf 52232775720983) (lf 747672310303211528) (lf 52232775720983) (lf 52232775720983)) (node (lf 134156258083004) (lf 1044946171204337738) (lf 134156258083004) (lf 134156258083004))) (node (node (lf 6375596055) (lf 8412526031313100505116) (lf 6375596055) (lf 6375596055)) (node (lf 105016045559963) (lf 1103492968507588616) (lf 105016045559963) (lf 105016045559963)) (node (lf 999920078253867162) (lf 7305649320498383061004) (lf 999920078253867162) (lf 999920078253867162)) (lf 3178789))) (node (node (node (lf 4630585349) (lf 3539285) (lf 4630585349) (lf 4630585349)) (node (lf 22542605918217) (lf 7896017206044386557996) (lf 22542605918217) (lf 22542605918217)) (node (lf 15503843527) (lf 1103489671851704356) (lf 15503843527) (lf 15503843527)) (node (lf 108203214782563847118798886) (lf 7969714100451206758426) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 1433735) (lf 131951865421852) (lf 1433735) (lf 1433735)) (node (lf 6936768500368374268044) (lf 1117009268034928694) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 7449747535) (lf 134705073471582) (lf 7449747535) (lf 7449747535)) (node (lf 16175136944) (lf 7453277330577507614758) (lf 16175136944) (lf 16175136944))) (node (node (lf 50029859659795) (lf 123159664312331) (lf 50029859659795) (lf 50029859659795)) (node (lf 1098979476296319140) (lf 8486529212276024311894) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 122609976533143) (lf 891787498379329544) (lf 122609976533143) (lf 122609976533143)) (lf 3350935)) (node (node (lf 10805829789) (lf 8043744272225569259548) (lf 10805829789) (lf 10805829789)) (node (lf 851282596235411612) (lf 1103489670241091596) (lf 851282596235411612) (lf 851282596235411612)) (node (lf 1576312102422495310) (lf 7969786150348663422988) (lf 1576312102422495310) (lf 1576312102422495310)) (lf 3309867))) (node (node (node (lf 581639) (lf 3342687) (lf 581639) (lf 581639)) (node (lf 57727649128457) (lf 1080981569856520236) (lf 57727649128457) (lf 57727649128457)) (node (lf 127556637982856) (lf 1103509463195516966) (lf 127556637982856) (lf 127556637982856)) (node (lf 197919140266084) (lf 7453277323980437848090) (lf 197919140266084) (lf 197919140266084))) (node (node (lf 1812127763) (lf 16644104232) (lf 1812127763) (lf 1812127763)) (node (lf 7449600047) (lf 1117004870256787514) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 738665108095533064) (lf 5839167571) (lf 5839167571)) (node (lf 1108019663920054450) (lf 909818389563260966) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 981886983818403986) (lf 16644833291) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 101717107859607) (lf 136355549757530) (lf 101717107859607) (lf 101717107859607)) (node (lf 136903762043093) (lf 76971182817292) (lf 136903762043093) (lf 136903762043093)) (lf 3244303)) (node (node (lf 11476967587) (lf 136355549249564) (lf 11476967587) (lf 11476967587)) (node (lf 516129) (lf 134702925594644) (lf 516129) (lf 516129)) (node (lf 14967038111) (lf 84667764260884) (lf 14967038111) (lf 14967038111)) (lf 3506485))) (node (node (node (lf 352267) (lf 3506539) (lf 352267) (lf 352267)) (node (lf 129204361715875) (lf 8633913994989921583156) (lf 129204361715875) (lf 129204361715875)) (node (lf 120410416439491) (lf 1103486374658949176) (lf 120410416439491) (lf 120410416439491)) (node (lf 1630363545429098570) (lf 8560181050895361425440) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 10256632915856606773254) (lf 954862082686615563) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 1080961229026328720) (lf 1035951073288568908) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 46734814781461) (lf 7453178234893030866952) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577781975) (lf 7305766438277950718008) (lf 16577781975) (lf 16577781975))) (node (node (lf 121506840682637) (lf 16644964363) (lf 121506840682637) (lf 121506840682637)) (node (lf 31339772813353) (lf 1117021365884239974) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711950553) (lf 7305604284502109274124) (lf 16711950553) (lf 16711950553)) (lf 3195163)) (node (node (lf 99517413499043) (lf 1026920777309929512) (lf 99517413499043) (lf 99517413499043)) (node (lf 15235375299) (lf 1103486372377247766) (lf 15235375299) (lf 15235375299)) (node (lf 15772459235) (lf 96762392346644) (lf 15772459235) (lf 15772459235)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3490125) (lf 1597573) (lf 1597573)) (node (lf 88859811120685952419553286) (lf 125359358771240) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 117111747289221) (lf 1103490771094913056) (lf 117111747289221) (lf 117111747289221)) (node (lf 128108474179749) (lf 7453367393773962166294) (lf 128108474179749) (lf 128108474179749))) (node (node (lf 253963) (lf 3383707) (lf 253963) (lf 253963)) (node (lf 103915728511147) (lf 8634112153373526245428) (lf 103915728511147) (lf 103915728511147)) (node (lf 130305886871693) (lf 134703462613062) (lf 130305886871693) (lf 130305886871693)) (node (lf 8855504637150434525356) (lf 828752498772082724) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 12416458889) (lf 1053954470104891403) (lf 12416458889) (lf 12416458889)) (node (lf 31339638464533) (lf 1080989269122383956) (lf 31339638464533) (lf 31339638464533)) (node (lf 52232641372183) (lf 7453250292487068925960) (lf 52232641372183) (lf 52232641372183)) (lf 16510599358)) (node (node (lf 12819112095) (lf 1116991674103791644) (lf 12819112095) (lf 12819112095)) (node (lf 105015911211163) (lf 1103509461182251016) (lf 105015911211163) (lf 105015911211163)) (node (lf 15101305051) (lf 6272640659568023879692) (lf 15101305051) (lf 15101305051)) (lf 3227943))) (node (node (node (lf 4630683653) (lf 3227993) (lf 4630683653) (lf 4630683653)) (node (lf 57727649128487) (lf 1116991675177533484) (lf 57727649128487) (lf 57727649128487)) (node (lf 14564253893) (lf 1103500666968145956) (lf 14564253893) (lf 14564253893)) (node (lf 135805324288199) (lf 7453223280784909303834) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 1695919) (lf 98965106622504) (lf 1695919) (lf 1695919)) (node (lf 8707709974640019669132) (lf 1080983769550897206) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 6375989319) (lf 5682227753418909384712) (lf 6375989319) (lf 6375989319)) (node (lf 679987) (lf 7231952430489609371686) (lf 679987) (lf 679987))) (node (node (lf 87421711769747) (lf 136353803845643) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638441930791) (lf 1117019165787209814) (lf 34638441930791) (lf 34638441930791)) (node (lf 8191327264458147414166) (lf 675616911396077580) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3227913)) (node (node (lf 15100813469) (lf 1117012564825030684) (lf 15100813469) (lf 15100813469)) (node (lf 34638576148527) (lf 1103500665357533196) (lf 34638576148527) (lf 34638576148527)) (node (lf 12913148743045081579550) (lf 882782500161093644) (lf 12913148743045081579550) (lf 12913148743045081579550)) (lf 3457325))) (node (node (node (lf 1630343) (lf 3424613) (lf 1630343) (lf 1630343)) (node (lf 89464347826477860678565896) (lf 1035951071141085228) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1663051) (lf 134701583564842) (lf 1663051) (lf 1663051)) (node (lf 132506789404901) (lf 909811792493494298) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 12013756563) (lf 837764092583575563) (lf 12013756563) (lf 12013756563)) (node (lf 11745452199) (lf 1117012566838296634) (lf 11745452199) (lf 11745452199)) (node (lf 6107619411) (lf 891787497707831304) (lf 6107619411) (lf 6107619411)) (node (lf 2007221) (lf 8560172049193664806954) (lf 2007221) (lf 2007221))) (node (node (lf 18143888236557) (lf 131956696973323) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015642841239) (lf 136354744500324) (lf 105015642841239) (lf 105015642841239)) (node (lf 15101272279) (lf 76973196083212) (lf 15101272279) (lf 15101272279)) (lf 3178773)) (node (node (lf 12013854883) (lf 963864884028997672) (lf 12013854883) (lf 12013854883)) (node (lf 1597507) (lf 16442327060) (lf 1597507) (lf 1597507)) (node (lf 123710025179297) (lf 882793492458504212) (lf 123710025179297) (lf 123710025179297)) (lf 3424567))) (node (node (node (lf 9887652997285959254020) (lf 3260783) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 1053937981860438178) (lf 1117004869854134324) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 981897982156300482) (lf 134702523088952) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 129207851638955) (lf 7010510435711887654948) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 84023517546408279781031942) (lf 131953476034612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1466419) (lf 1117018065604477004) (lf 1466419) (lf 1466419)) (node (lf 1531270608053633044) (lf 6493974564656153624584) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 136904835801273) (lf 8560181067388035842110) (lf 136904835801273) (lf 136904835801273))) (node (node (lf 8117414157133615939724) (lf 123155771621404) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 136901614297269) (lf 134699301371912) (lf 136901614297269) (lf 136901614297269)) (node (lf 1558297154224275530) (lf 693631315811188748) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3375389)) (node (node (lf 125906229502117) (lf 123157785034792) (lf 125906229502117) (lf 125906229502117)) (node (lf 55530505150531) (lf 1103500666028621846) (lf 55530505150531) (lf 55530505150531)) (node (lf 15504007363) (lf 909828284765110292) (lf 15504007363) (lf 15504007363)) (lf 3195205))))))
set_option maxRecDepth 524288 in
private def p36157 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x142e36e850a8a0f1b74283450d8dba143219ac6df06690cee36f833a86671b7c19947038db21c0a382c6d90e093e463758f909ebb1b7c7ae4f2180ba3c82837c2b30e2d41b6301802ca0d71a3c38b50698faa1efe44387be82f71a6438b417982f61c540bc50678d3a0ae2832c5610dda1c0280dc69d09491dee03a877a9ce30f547384fc38ee21fc41e0443d80be10f23bdc13d04d2406c3bd47f190aa1fc23cfc2d303220e247e183c10f3e22543f648178fe6205a3bac8990ee903de06980f6a0c700a42115061833a030282fc02b08453f860ea82088eb310e42a140ab8eb202aa3b6c5750bd11d9644087648eaf014405580510eae22543b68fe0a0bb201c39d473380a201e43999040a07715d42f0480b87ca40d23a9c0ab0eae2254405875311321cec81d903e80d701440354fed9fda02aa82dc2cd1f85205644d8814a0b30b64060406780a202ac3a988990e76019c002902ca0af0bc4060505380a2414a7f8c0ab1fe203e282ac0ab0ea61d5c44c88950e76202c829c065000e109a828c55f0bd13cee79d84d0a09f017416d80c0a08f064403a9046a09b014481d504b819a17a2824c3450f45411e06b8345200d411605982faa08700c40415041896201441f28428a07f0144214503d9046133a81dc00700c91d763ae80aaa073014407c5037820e0db281ac67508d140ce39f88268e5b014439650318e6610aa817c753015540b67e2821a9117227444586c080c7014411b803500c53fe639f87c89fcb3f940354fd380a200dc03247a380a23fe442a87a3043200440028fd29ff301443a187711ff13fb67f6821e8fdf22043f7502b850e0bca3dbc8550f6d200644a880090231fcc408502980920a9c813c1d704091d563aa80aa9fb70e240558fdb02713ce605584d11e721d4a812c0c705e5408e2068f369fc707547f1502180a201fc032901f8e7e1d2a132c38904c93eee02e8fbaa03b01dc13247e3913a1f8a80dc8810f69406641687f30ea11d3e3db88550e9d405e06382af05e53fee06382af1ff5405616d8228a0271f543d5c8870f553efe0558fbf00c93eee16d8fbaa0233fcc3d9475b8eb602aa807c30306454036181838e9fb30c0c19047618ec2226c39e473781861cda3d8c0ab1fb21ec23d7c8990f5d402e0e686350441402644a879e8e7f225439f500780a602ac7f880fe8fc3227c3f047c78f621f1c176474991361d223e2c7c505d940163078fcb8d823f2c42d4ffb809202527f7c89b0f613fb67f7879e8f3701547fd473780860252399c81101561cdc3ae47278f361e8c39387330e76203c7f650038eae02aa396c0ab0ea61d5c393872d0e76202c7f6cfed00cd400605584290eae3ffe44a880a9ffb1e8c42a880e9ff7073410d473180a61cc27fcc063000603da3e3c89b0f8d3fde02980f69feb3fc405547318e6202aa7f9c8950ed93fc63b68fef912a1d5a398c7310eb11f2e39987ca9fdb001c214476991321da27f5c0531fd300d47f3c0631fcb02ac7dfcfbf0e753f8e171805d06a608a2597c8810ef51dbe0f78b2e8e631cc43b780f69fc308a419e80f69f9f3f3c3cd4fdf831e03da7eec8990f351dde44d8776900f22644034fdb8eee3f6644d87549faf02bc179478b81561d4c393878b03693f563b788810f413f4e07b80631fa31da47e7c8990e751e363c68fcd91361d827e5c89f11113f260e581f3863e00f40f94fc78e661e8a7e2c7a301561ccc3ad420f85c20a02103c207003a083a7e1c1cd04313f0606c81588f8b02ac3e28fbf91321d4a7dec05d05c63eee0ea82289f73007c01582049f6f1b7420985ad0a0d3e7e7cf87e09f6b1b742ab87049f67077c0f086d69f631b642b686670e013ebe085836e9f5b04d40b247d1913a1f427d5c6df06120cd27d4cf5700593e9e02482089f4b0ebc7d247db913e1f6a7d2c6d906160e0c19a4fa38cde1ac27d0c6dd09c215642d785089f3f227c3e74f9d89b213f27cdc301042a0d1a446c88d0d8120c644b8830908b211444f877e9f331ba438e47398e7221142bf4f978b020e3c7cac84b10b21fa27c9c89f10893e4636c86630e013e3e06682f29f1b1b6433787009f1703047c4c1c30bd120e63608847112e2232290c521105e227c41c4f879f021b5a7c2c7830fa7225c3e94f8389be16027c0c0270052181a7bfc5b1011207040bf4f7d85c209f27bdc2df04fd3de636d86230e22141a7bbc4d709f53dd60ec81d7074d3dce1d183a71ee3075c7b7c2e104fd3db60eb82a504f93dae29b852f01c515161f785449ed313141f784869ecf0bb43cd88990f893d961d683a69ec73d2c7ad85429ec320347afc8810edd18fe31d863f0dad3d761d5830b06653d6e3798f4a9eb302e40164f5783b2076c36b4f55898e121a7a9c05f0e021bac376843c9ea329bc1d68aea9e9f16a42554f4d8d961b442a04f4b83421762383c6eb0e0d3d263798b34909f22644274f478b5212b2384c6d90e113d1636c86e90e093d0e17d8f418176071279fc0cd05f53cf62668f3b900e3ce644c88228a8b131423f453f8a8a1b3429f4f37840607ec0164f358a62148c0954f338b620ed438b4f318b621c5a797c1dd04f9217644e885c9e5b16a438b4f2b88c21612794c0e102a53c9e36886cd0c913c9627284e700593c8e18383bb07193c860ee82df04613c7e10a837904b5) (ReplayFast.packedGroup 6 0x45a67cf900ea2cf1bec085836ca0af09d47b24f798bee1a024b6c5a512b125a6438881892b305242cb494d882e3de249cc5fb0bf200b2473c4e30b29161e2c3896891430bbc82b458792da25342e585cd0b0e212443a89590f7e228403980770d6a0b9c49c871d05ba0304178829711cd45961d68716a2c71b0c38d4587929a161c4b6c9390e3507060e081b90181250e2b585e092731ba44b6458780ea01e42da85c50b8e250c49c84df0b0d4586366871a82d3039c0b4515f8f860a628aec3970e2d456e2e2871aa2b31f843bf515784ea1a0a8aac2750741454e1818390a2a315b47c6514f83ae09fa8a6c07900ee452a4b2c7190745256603c80770d261a2c4ac8965229717bc33d514989b216128a3c055101e3ffc7e39003001a086a8a2c0c50181450e2d1859aa283012c04b513f87120f0289ec483090e0fa47a3513b885244e682e8068a26f13240cd852f223e16440e085d8a26b00e4029913301ee1da43a3513382c601fa898c6df0db6082a897c03704ae01a2896c5fd0d0144ae2d58182a25300dc2149127a0ba01926e0cdc90c6a3702892c043012d448e2e585c5018200840a95121834603640a8511f8b223ca288ec6f30e39446e1a08ff6a23315d42f35117832a0d147fb5115822214a40985113840e0ecc1038209061a0cd2837c2cd039a41ba888c03b0922020a856c68d2159443e0a8815501c216523e3c28903961f1a7f6c2cd039a0e241a28feca0db1814836510d8c0e1b5a885c7130d61442611b905aa20f16bc38b51058dea1c6a881c3f307e21b5a7edc077059e3f6a7e7cfcf043542d685a905aa20321442de50ff90f6211c2bf5011a02209a27f6cfed04d143f616e8f8ea1f713642bf4779a0f21de2448c031112143e60e480631f9e086287bc4b321eb1d44879c82d099943c61848332a1df132421e50ed896a2162875c05b03520302874c2dd05e5439e37985c70e3d4396018849121c7019480f8080a1c31d1486fc82d09a1437625b8fbea1b7000c03250d98d1e1a1a86bc491099d43560d482dd21a70d541e750d18d161a12867c4510255433625b903ca0c3016c83050cb80620192864c2d12005431e2bd813ca18b00d403250c3a0ea01a2860c1ad079d42fe39d8068a17b0e240c88138a17715547dbc4e11f6d42e61f08426a16f1a5438b50b59f9e01a2859c03d063e03aa858c015085142be16386310d4d42b62fb8686a1571d8c3a550a9830e057c0da50a780ca41d683a8740871b0c0c1c650a589220202851c03100d14286196820aa13f03e47ea82208e5f3d7c397509d9eae082284dc6d90e2d3d9e16386311ece086a84cc51f01fd425e0c3815d0f1542563f586c0a12713e40764feb850e3faa848c8550d51423e19e83cea11b0f9c21e508b8a2218b421e50898b5a1c5a843cfd9210b1cd43e74fed9fda1eca841c63321030f84214507f817e0f3a15dc6f30e350ade15d8713056d41f620a84a48567012406282b320f705d404a503d90b240f23e3c2c50f8d41e639f8064a0ef0e1c1e750758f2206d2839c03100fe3ff43a550718e7e01aa837c07f0e9e099a832c16111211f1e3e38266a08f3d7c821c74100c940fe0ba81770e2d40e62d481c487db0fb41f586d6856b0ad4837503583262162817c0691fa23f7a816c4b7099d4086379900b8b8e1c6a7fec73f00d13fb6804905a9fd7056c04a4f539f8e1d0c0354f439ffa10a23abc05d0ead227e02a902c913b01547f6473389721cca393c0570e4d226e0c48fea8f3f01543cf426580ee099244cc4b509a1225e03c9034901701e4405489585a6411a449c057201522460399020911f1b647a9488d819a3d0a07bc18901ed221e0c49038910b12cc81f488380e6410a034c05100d101960288064827301d409c421980aa0862041c0730105099e03b8266827701d409d413d80ea04f2214c057085101fe039807e88cf01e4233442780ae109a216c057085910ae02b842a843b015410e422180aa088210dc0550435087e02a821e81ff014c07f40f980a603e207dc05301f503f602980fc88cb01e4232408180e60202134c07704d111a603c846891031b64832487b912e22323efc8970fbd1ea644b87a890bf225c42f4781913a1e02395c8950e5521ae44a886a907f225441f4763912a1d8a42cc899205d1c9644c87249027226443d47fb9132204a3f5c7fb0fd51f663fd87d88f871fec3e147ad8ff61eb23c4c7fb0f11212e42c884a906b216441a481f90b2207a3c3c8590f0d21d64438874903b221c40e4861910e218239ac89f0e69074e44f81d290e3227c4384867913e219a3f9c7f3110921be3f9886e90af1fcc42b48438fe6210a416c7f3105920163f9880490ab2154441486d90aa21b2428c88110a1210644088408f2322043c8472991361ca23ffc89b0ffd1e6644d87988d83224c360488991221b023cac88f0d811cd644486c083a71e540e940178e6a005a397c72f002d1cae39580168e531ca400b47258e4a005a82dc05520b53f7e06b80531fbd405602e90149f631bac7d84fb58dda3ed2383c6d90e0d189636d8624866f1b7c19b43398dbe0ce2114c05d045108c602e8230845b0174116422b80ba08aa117c05d045d1c0636c87008a131b74284411180b60442311c6db0c4518ae36d862a8c4f1b6c31346298db618a2287c6dd0a1d)) (q (ReplayFast.packedGroup 6 0x3dea869c1a5073e0b8486952bba57608f49765315a20a0f3a4c3c68f0c0611cc340498193024c544c381ef13194c560f581ed132d26064bc898103e225ea989c2f30d2e0bea96ac5ab076a4b521b4c05b06d20d847d986d707ee00b2988c64f0c920da437b8110a61f0754118530d8d961b143688fb326170b6c115530980960252949c63525254c1e2d88182a60b05b404b53038b8e497a27dc4d909f54b4e0e492d2a60315ec2ec52ff8b26054a7b6c3951ed94bf610286288f6f40743db91f2a5f70cf48cb52f98fe61aaa463c87d0d5522fe03980791b49228e46388a301ce22fa97bc16302ba35f296dc51f25b64bca97ac05b02594bce0cb92f18a3e03e281cc0b5015a16c481c52ef8b4612aa976c2371d214bae02f8019004644c461c52e982c60202973c077039a1ca2972c6fb06e14b8e2d7916ea5c30b1c1668d1c99cf336431a8ce6a203440440652df84c63c8a96ec8370fb20ca296dc77310ae16f296cc63525294b5e0e6889e8c2b488430a479b859a1e6a87cc23721f14b5634b8716a5a708cc94e52a78dd21c02666cd39091e333283ac6f5254d074683a8062839f07440e78734a5a31bc432847ab901a3ffc7af9003001603e212ec7d50f560972967c5f50c4934b66968d1a9e631b7c79852cd85a64122718c7d10651193e32786cb0c9936269668e3102c23622966c16302ba35da965c4750d014ac637892b0a3d7063c8f552c983de3f62963c1f10c2942ae85580eca2770054002913aa58b1f4c19052c38912108a960c5ed0c194afe031873b042e216295ec6ef07021c12706c51b1c1944a61f09128a5773a041248eb4a5733e3417d4d2b846608dc6954ff99ff20bb295bc30103de17b48c886e51f954ad63ff8404a5671ba438d4d2d846634b2958c05f00ba193a957c3ab0e2d3cc61d98f30a55b0a7417952ab8b4a1c5a954cdfb19ba09146f552a780ba016c1e2831106e14a9611e82371d194a8e00c802304160ec410452058e1e4812950c741101a414a94fc67f0c914a76163889e8e4f1c9c10d529b8da21b540f35299850a09fc1889297875a0e8a94ac1c925270b5410d5291899a3ff67fe8826a51f190c8f8528d89364a2e1f4847ea51303340e285df02594a1e37a871ca50b16440ac52839f6608a2940c095013249fe1d78f30a4fb15f409e527b83320b5c1e0474f858a1d3a93cc18f01ae03fa93bc053032e1d6a93ac0c502da025288dc19501a6446a939c4eb24e30fdc36b526f8b261512936c2cd044149ae06e8533022149a60ca80fea42f01e433a92170d4d156e2ad85e0a4cf070492b526590ea2122931c8710f9d498602e80c0a4bf1bc438d525d89c2496e37d86d6a4b317bc30652578b56179292ac37d2335494e0cf91b6a47717d491d5251903e218a927c5f704de1a0a926c30f0671106e206841b0059418e00d9062a49707b4175829aa493012c04e52479d5e3b0c33a8ecca48b17bc921c60f2303460443252418af21c2291fc5710e09116620b84589f9f3f3c034523d8d261ac291dc6610c4548e6378871ca46f0ee438e4e2190be1f926b4c7e5071d35967108d6909163592710c48d091e388291ac6e9246715e438252318dd248ba900c55d240148be2bb8704a45b1004444922b906a13ea914c8351111489e3498716a44b16c425552238c1e488643087d4a43f0c04191521d8dee1d622a9c5a70aa645ba90dc4bd24331aac90bc8550eb548566ed815f1a89484e2f7860ea42311842bf520f8bde098c906c4610cf5482e3ec8836a4131604903c5b50e3d481689882bea40707b48c8501f8fc61f72441c03100ca407c44152018dda1c126bdc16302ba35ea6c6c1611b1947fe37685650e0947f616f81dd04553f467e88ff6a3f70b6c17951f985b647c28fbc04b0131078e0f181e50dad47d636b81e5074d47ce03b82c50eb547c60ea822aa3df01540e48724a3db18d421551eb81ae3fc28f4c079097621628f3c25723aa3b2a8f2c2d30332400a8f1c53307e210f28f0c0c7054202628efc1a5073e05428d4c0cd2351477606691db834203028ecc2d9053a475e0eb827c87170e2c44551d5a3aa34b41208ebaa3ab095411d82531a35474e2748958a3a317bc30951cf891a122c6a851cda24e109a8e5c6890d1e11fa8e4c0c51aad1f1e33a87c6a38f00c424680808e9f0a2c3a74d9f858a0b1c6cf51c58fe61ee23a7c07f0e9e407209cc18f01ae04e28e1c2dd079d470640986a8a0cb00c483251bfa0f21d2a8dec065237743cc3a25093807e424a8dcc6750d5146de17080c0a36b3da42a291b38d1e1a0a3b0c4f90ec201928d8c0df073a173c0ac51af81a6035c6a051ad85ba03023b0c76101d946ae06f8158a353067c06051a7806601927f8c0531fe14696026802ca3471be436b51a181160af28cfc4c10c5e10a28cec1a301b204427fac1891fea03f28cdc30923330ecc19a5197834a0e7c17083cea32b0e7c7be519385620bf6063809885eb0bf405882f4a32317b430750058bda40128c7c5770b56178a8c6c5a70e2d462e2d38506a3131bbc3348702a30f13a42cb51858d161c5a4b4c9690929460e38086cb0c4946063ec8320a2ff16842718508a2fb138c286517b83fe0ce28bcc66b0c4545de37d836ca2eb105c8b9c4e10a1545c620b850ea2df1384284516d86120cda8b5c8710f75) (q (ReplayFast.packedGroup 6 0x1bd4379890f233a0d146b3449380e601dc03c8dad11c2028c05082870d360aa4151895f1b32124c6d9464d8562141c03980790d2e1a4c47e864d040e3662326c6930d2e25ba283c2b111fa251447084890e2201d403c892d0c9a23ac46a87850fce212473889171a3e22e44ac8ecf128e12142c2914907d20fd426f89310a0e155449d4d1f80ea01cc0b381b10bca254a4adc4830902138c1f4850c92b301d40398f7b12b202fc262827f050200ac0f284850292165c6b78d7f1aee1b349a249598906120401583f512b20a0a326c64d056201cc03b88fd128a24b4349820712de3642326c8fd128a24b447084890c9a007400f827f11bf02fc240464d91fa25144968f7b0d260ac4470848900e6193405f82d909021adc01583ef0cca08344b785871b2e367431a8d8e8c9b3dec34988e1091201cc13f802b03ae079424084c512de365c6ce8d8f0c6a161c332864c90f31c4438d87210d9a0e7c2cb47cd8c6a1c9a158c8fd128a1c4446f87cd018a17944a987cd0e2203142f288e9056201cc03b869311c621e44a548779ffa22623e6c8e905622384244871100ea01e48fb809b10ee23ac46a87e7109239c448b87cd128e16148a484d50a1a24c243bc8e10d26122404c80490086026c0ad8001013e01d403c807710ee39447458d1f02da256c8618e7290ef122404c8049003a026c13f82e105b225bc03a80791c7e3a4c750816d07aa39a23e6c1490b310ac647087110e16028c050807900e601dc143869b0d2e0ad415882ab12be3a2c76d8493a29a07bc43b82ed103e1f3486f849291bf23f44a288e109121c4403a80771c8a02cc062848309021794015801f07d20fd499e8dc7013a3b3c286919311fa2384244809d0d26083446f533d8d2e254a722c8e109121c4403a8077125a47dc04d8099003a007c0248e45090a120405f827f1d9e237c8c9c8eb122e235418187e707213b3e38987111b930524494c5970daa0e9a46fc8e10e2201d403b869311be25bc71d816d0bca252c200892892df3b3c4adc1ef03d6239246fc07500f201cc03b84951c9a206441081490fc21f0c73888de925b23a4470807900e61a6c34b895f229a21dc40f8495080224c46e4895291d3238403c807300ee25bc474869312b607c414c87c1103e1254200892d129f37244a74e7180ea01dc8a94e45803e45f42424dc98e22250a6e3c0b1016609fc0158480928b23f4470871100ea01e403980770b6a371c4b788e90d26256c0f882990f761f047c9881f0b0612544a283fb080245f44964dc791fa16d4470933f26861a4c9a38dc7040e01e403b80731b5a1a4c47085b5267e12247458dc90d5e464c77180431a3e09447674dc980ee01e474580731b5a1a4c47085b5267e122476d8dc90186347c1248ece9b9301cc03b80791b5a01d4728809b02da0f6c7394dc7a68e23f49a1869311c216d499f807900e63dec6e480b104fe0a0400e81d71c8a1abc0638dc7117e366411c8ece9c8b1a4c03c80731c8a22fc9a48d989c8b1a4c470848900ea01e4061809d1c8a0e7c7384dc991fa23842da933f1ef64d1c9a18693267a3724103934a9b9301d403980791af2069c7bd88bf0d5e0b646e38dc904fe18c401181e50b0e4164264864ca69701cc03c8d99117e1a4c9a4cdb304663b3a99ecf7b0d262384244807500f2026c04c801d0086012413f82e105b239c4722ce451c7e34247674e7180f201cc03b816d1ce2342446788bd267a3b3e46781f1117934267678d09047a3a4a767c233046e349a738cecf1ce23ada9a3c8fd11c216d499f84890e2601d40398077098e1204241802b003e0fdc1f78593268e35c404c9193018a39241ed8e2ca68f01d40398f7b050609fc05882e101320e8c6bf8d771ade1b3c9a2c6350ca2161a9a1c8e10b6a4cfc24493430d3d235603980770f7e0a640f588d4a68725dc9a0c57912394cfe388807500f201cc34d869712be453443b881f109612542c183fb0802251c49884e30a0e159c4a948e992de1a5c47449158d9e0e8246fc07300ee245446f933b83e20a624a7c8e10e2201e40398077129e1a4434688e3129607c414c87bb0f823e4c40f849507f61004494850d00ea01e426a84e30b0a250298dc5670bd1457e0a4931a92430754114491f8ae6247633692a691c32384349869912412386470891d0d2a257a470c07300ee4cec47086950d1e25bc4758879a29a07c48af887891c34cec03980771242238434581f1123e4cf614c916b22994cee34b869d12414ce6188836a91fb240434588fd0d2623ec8a68877103e01e4039869511ea125434b88db00ee21e43e193390c160a6299cc69711b61a4c47d868b11fa4534439885f0bde183c0f688c0a66f158c29f533587560e82901c65524054cce16d822ea66321743d3532f89f203ba996c0270036082a82ad0550002003c8e6507b818a41ea995c34f045944ee0ea822c843b44ec10e53298bee1a3431251cba3961a0a993c30b07560e8a393d13b0e4d4c960e48235043149b60e6926ca5ef1bcc27485cf0a79461e2e791869c6f10048e84d8da5ee363471b53238b4e1422990c0cd0bcd4a1637c85f50c9144961d3829d1ee5263607092849317030c892498993122634200898aa63f0a7430f931d83ae082298dc4e30b2d4c6636b83ed262f180401652ed87c6122c2324f7b83ba) (ReplayFast.packedGroup 6 0x26b24cac6bf133e4e144ca46bf8b4a0ebc9274323a34229ec19186be9037125492886128d7f117c9a180e70d7e29042008a4900fa4dec24a859f10362b143e991e4949329b49c28a6094834d0c92f8aaf16022c1457c830123ca1b942f6913f0b3e1f64360909b09aa4de235fcb71270a2d6a280c40100fa4dea191d1a114f6039c7a4934323ce292420093890faa20cc28084ff0a921afc26b92f706460c9c1ba81f114814e264309388949317bc9a1925f149207c4959938795622bf4581830106ea1b9419087cf0e6a135c8108af29493292c5249385a6ea44fc2cf848121360fd49bcc3970b2d3d2692f9343234229ec0738a9f26f201f40ad8a7d0db24dd4374913f090200ac00f83f507ee083404e86d71a8a0e4c0f5909b0b3e287a53ec0e726ee2dbc5658f490be21b94180921f0b3e29f29bcd2b314d12a7e9598afe95371ba4545c5731f1929f63e787d70e6a1e1c9bc4a7ba4be117c53d8a3b94fa28ec54d8a9f080201f42f684951036217c418860d0ca62a9c95388810a923ddc5454a7b88be4e1453d8401270e01f424a881b10be4e269b39258a70f28fc9ba913f09024e1c51c4a7b94fe4dd489f848114f64e1e1fa859f0b2e0e5c84d5385953a1b649ba86e9227e2a4c240859f07ea0fdc84d83930dad4e0e24a925124b14e069ba8480a6ff012404e537d8af23e326e4c5a5075e3722938c3f524e127860f789e0a6f7039c24a881b104220c43c484ff26f305a426a81330b2d4dde1ba8acaa5fb00ac00f92fca6eb02fc059936aa6e701f424a53718d8e1c5a9b7c59f15014db617386b892d328fc54e8a7f00fa10044b4914aa6d70bcc35a52fd87ee0fa497e51a1a5660eb48d0936b163546861d691a126d62da28d0c3ad23424d0c9b58a99138e497c7a4c0e716ca2b242f886e506020dd490f87cf0e6a135c7a4871aa6d3218c43287d9106a4da4193536b8b3e493a9b4c6bf09fd4d9e32986b0a6cb039c4e353638c620d1a9b0c66b0836188c31583f7040200b29afc29d0d694d76278814f0b2d4d6e0f79190a6b31bdc32451e787de131424051a18b4a05248f3511fa23e46841d6924f0d624d6424e82bf0cd64cb28d0d11f0b4645941d686c9074224a40a6909b08da0f1c8d0903b12a94d661d689150792054c38d86cf074d245648a871ea6af3d941d081a502a5468645091a1018145660b491591ce121164229148a6a302bc9a853558de61b5a9a9c6f70ca14d460a980b3267f00a4243530d8b5a107c286511fa23e4cfc98643919f2a0e4299fd33f075a4acc38d86c31e5a2c6a99fc3ad267e0eb4130845f2566497c38d86c30dc21bd4796934f96d22d2c5b28ac909b217c4180867aa69b0c0441c533fa5664cfc54c534b803e082a05cc02501714d26275802ca68f1afc1905345836e030205cc0b9090d4d0e1e2932ea67f458c796533d91421ad299ac6ed0a794cbe37a8722a65713fc98fc83510c54c3639082e1050a00ac24380bd26294bfe20a923aa5db068c06c815289fb1afc27e52e982a64a5a939d273090d4b9e1bd837513f14b762bc8452a54b00b418c927d89da1b5a92ec37b146121164228168a23f497488f526785c2499a92ec5a3076a493e8b18716a40b17c484a467b90f621cc33d511fa23e168c8b08596a3db199c32551e78b2e1b1c8b251e586ea487a8e9c66b082a115a8d8c9d701ce2ca28d4c19b0181464e20a86289feb014c7fa515f825611340935123a5ba140288fd11f08da457c891518f83ba0b7c142515f816202bc142802702a144fe374871ea247448c39051338336071288fc5a3075a0e7c88f512385c2477c0d280210181447e38b86c30e3d445603091e6a18706ac88a4fdb83223f6a7bcc03f265d3db638592049ecf01548f24f2f896a16f2750c1ad23613a2e167913e9ce7069c8914e45847e3d9a71fc0cd038938ee12092a49b8f01549734dbb8e263de26d9c19324f9367636e925c9b2f06fc8c74d91898247b268fc2dd2351263601c913292df1a5435c4265859e09924afc4bd112d202e25c880a91270b4444949598b42457a4a7c1df2655251e026931e928b12c4976493b834e4bfa496c03925d1245e348924e921f16948e940f780a603da47ec6350b0d23a6185933491c31a347bc48d5834e263245fc63d26191f9e1708f6c8a0f069c88f449385be3cba158c8fd0e2201d403c807300ee2384158868b0d221a34475895f03e20a643dd87c10fc2207c7388495122e0fec20089310a0e124c6d68d79073e1434326c6cd0e39124e28382b10d161a344af88fd11c201cc03c80770d2223ac0f882990f82207c24a840112621eec3f08e71122e3e4c339848900ea124c7288e8b129e01242da809d0b0605244a344938a0e0ac4345868d12be23f4039807900ee1a4447581f105321eec3f08e71122e01d413d84931c7e0e7c7cc89768a0f0ac4345868d12be23f4470807300f201dc34888eb03e20a643e0881f092a100449887bb1f2619cc03a867d0a0e35c44a785b50b26160c4a34507856219f4345868d12be23f4470807300f201dc34888eb03e20a643e0881f092a100449887bb0fc239c448b8f930ce61c4c03a894f0b6a160c4a385931c763dd4249c04904190ac647e807500f201cc03b894511d20ac42838dad1af219342498f7b11d622fc46a87e71ce2245c1cf8dbb0e3e)))) (q (q (ReplayFast.packedGroup 6 0x2a644cd898f090a1c6c36783e907ea02e4916848509060fa41fb8029017a117c0a989c90d2e3d9435886b504c2194c14e862916be17bc8a5887310be183c88fc1ef144927261f483f50056447c7b7498f9532266c05c86950dba16b48b2898f26862d7c34a8a65159207c44e452818c021b5a7b7c3a71ede0e8a916c5af0a19447e38a850c9287169c4a14ab58da60e824cdc99b0d2602e42d08ab4933702e44cd85a10d2a2ad24cdc0b912b216844a189c70172138c2d08943250217bc4cd922d08be299457e81f100fa447c40d5281817216844a18b5ea49f1bdc36b522d92862a6288fc3fb0a19266e34b80b90b421b748b248218ade1422191c5a109c6013428640b9a45a1a5405c899b0646493c36c927f223e208458b524f8172266c593522d8172266c191848507d23da49408b26a3434cc412d499ba566266a53ec6d906221bbc36b4a4d89be29324cdc0b90646266c36d8693131e46848b28483090a02f438d86b500520fdc1f486cf0c520a749a88b1a9337266c05c83232459272653e89c8a45b4d0c22f871b0d9e1b843798b1116422adc58585ef06020dd426f88890d8221ec42587d910e61614190914b026607c41308f6514a537f618883a893372a0c05cc3230172266c36d8693131e46848b28483090a02f438d92b30d6a00a41fb83e90d9e18a414e935116d1266e95980b92686266c34a91a11bfa16a42f285e10362152492783af154e2b4c5368b7126c22752767c6cf0751266e05c934324be0c8c2418485017e02f438d802b00521b3c36186e10de6266c13f8dfd26a217842a48aa716822ddc5698b71160a135c2f68301245937f605c8b68933712141f4869722ca0e145b485ab154e49745b88b0513aa10040738dfc81730c8c05c92b313361b6c349898f075a46848b28483090a16ac05e871b0d6a00a41fb83e90d9e054c892862893370c8c05c899b0d2a16a48d085e526ea3b3a9b0c1f106ea26aa915d2592456218a4cdc3230172120c24280bf017a1c6c01580290d9e266c13f93510bca4dd438983a7037e054a9a8c7150b56054c1d3534f880246029a6c4d925bb135c596499b8646120c9a1925f017e121401582310e361b0c36780b907d200a405e845f0d2e459435885ab0ca6054c1c28f6504c2266c96e85ef229621cc42f92590c1e10040f78a06a5bb2dbc56589cd26ee28ac07382151bd9266e1c28a9d154629d453f89f106f2100410a8ebe81730c8c96e898f234202e24c7c693133502e696e8693064602e4242898f005600a49b0524186e6194c92052dd86464b748d0934d0d2a4dd29a6c48707d200ac34a80b90e421c6c1e383c90d9e1b0c13f80c124fe4d4435a83a7018e1c5425651a18d2a0eb48d0924ea5bb4d0c191845f0906121405f871b256600ac36786e115324b74389869704fe0e9c0998b5f0bde2d2c56484d9269a452296ec32309064acc54c84850056007c22f92dd0d694bf60b982bea5bb4d0c38d86e10d861b3c95980b3017e497c17983ad22ca16cc10592dd057e09849a752dd875a05cc15083a6a50319bc96e526784521942928c377064146862d8911e9d9f02e4243913d003e031483d928124ea025436483a724ce0e8a51dc261057d20869ba88210905266e97e9375090d20862d488210bc925a605980bf05e520862d493752136121c410913c90f31b0c36286489043007c83d45018b521782191c3230d2e1a4c34a850126864acc43c89b524be2a0c5928ab715e2294c59081f100fa29043ea8861104224a6329919090431efc14d82e70d6d140619186950d261a5c388845f24be4acc43c8821125227545828b710a0229b2494ca3b13352086191869510f24acc9a18693104224a44b489cd135a26940f88a9f9c6e29f69108a4092d31a5c43c899092534acc4cf887990f23b3a410c3230e221c841dc869525664d0c92f86930d2e117c410892912d217bc0f88501270d25a654f807d14f924a60738a691496291453585ef08020c048f286e506ea1f543e7886110ea1f6c92c93630ced208634a86930d2e1c4c3888a3f153229fc54e896900fa1004130849512522084099878902ce06c42f2518990da203a8c0c0e726d247428aec6e926f9448e0a683c90b2e3d26366871e86470c8c2d18ab4964715249534b1d860242148f24aef86021b9439a4ab58e421c6c36686c322ba165a557c301064129ee3698f7294a30e048c44a4f9592268c53249c98bde2722524c089037a05fa27ec7d3106213f419349cf8df6042c2a049ab81ce0ca489187d707f61e1c256807b02d5265633187028d7f0e0438143938cca1ac2191d1a10d7e263c1918393256626d21c9d1a1131e0c8c9a1925f132a0e4c5288aef16462ad458e81f100fa17b452087d510c21efc307829b0ca64db21c9d343072626ac0f889cf0faa290455b93851565290618083750641273e2f7886113934d9c30749ab94a64e1452749a386020dd40f8832087272c8436c93750dd244fc24083f507ee1b5c1c9909b0b3e2c4a4cad1a1131e0c8c54186d926ea1ba489f848107ea0fdc36b839326de426a4c7d2fd27010c8e8d086bf2686497c1918995148226ac4c789cf1346272420081f10bda0c041ba91810c2529069a186bf149217bc520840127121c6c37086e90de626944dd830109ae1e52524c6bf139a4e144e04a41a566) (ReplayFast.packedGroup 6 0x348a35fc6ef0d7d5026512821516c9501e2788596a80b0dec5195403847e095c68854018bee455e3489156a7ff1a441da93faa7fb4e1c53a837913e14fee2d58716a7f3137c2c240258032009402c805f084611527a7c2d905ed11ae7a7913d08d63d529fbd19d025110c6218845a8c2b1854190498fa76a263a9fac1490b354fce147907294c3298479553f194d607c455153ef83e207bc4f353ed8bc217a42e581c0a7d70fe49c953e988c22bca595c4d909ae2caa9f3c31723eb16ac8fa53e58aee1c029f0c1ef13b9365e2e38d96a7bf17144b653dd94de07c4554455b8b8e16ac2ad53db8aea11729ecd3c905354f5e37585730cce1c029e3c5730bd14ee690193c9249505061d783c902820e8a92bc1bf24ad4e8e37393d713454e462d5857324cb06fc2f451f5837e1db27d3c5cb0e35293626c8a4c962f136426f8b0a95f30f1c38e47958b5e142218bc795062d293e9328f2a92b3075c7d347958f2a25645b4495b95f20c824acc79512b247d41858a99162e293a4acca4f23ea1b542d783af12b205242cd85d10b5e14340c0849b12b547d63ca8b69149e47d49c88795162f3e845a585ef166a4e6426f8b16a62f17fc98b440f881e14329c8c79515321e541d78a4f06723dcc0a48b4b026607a436e8b691f422cd426f939110b63e4c7958b6b158a2bf29c8d39123a14e7e1bd8a1ca3eb05241d783a30dba138c4ac871923e945be2aa916ea7230fec9bd524f8cca4f72599c69509592bee27585ff249d293e5278317862e1e545af4a4f96661bcc38e879516d22c6c53283c515922bec54c81f1149e4f143ea865310c238dc5b5920b15f94c7e34a8392a487194c905c6950d6145469c8885a96cf175438d47b7858a1eda5a3c2cb0f892cce3ca8afb16d22c6c54c85ef27322cd426b8b1795924f645274afb8f2a0ebc36f830b27722da45b58ac515fa2c6c5328a25067207b47b98e370266216c7c993a2958b1a5493f4a9fa41613fa530d3bd23a129269cf87ce91131b9c180888893c34c7c71b47958f2a0c5c8ae8b5c8f2b29244878fa50f2a27847d08a9f14c22b1458b4a9f953e4f345314a9f9f422bec59981f1279a2c6454f8ac696674f3454b4afba79a2bea524c795062e1b641d78a490b5e454438b4b238ae24a9a57cd22123a129267d2879513c229245308b1727c22b1657c8a95158a2d1c20081f114821f543eb8861106a4b1c59184fa949329247d289e10bde45749ed8a6294931b649ef8795875e16c49e58b6713c217bc5638fa5152e0c0453181f1248215841d785b127963e9454b8a6303e227845638b670bde254459993db0f2a292458c52418dd24a9c382865306e6490a3cac3010bde135c37386c10f2a1f6443083212482484a8a8c69f0dd24542524c5af0292138c524859b261a4f1a39cc73910b54f8e9be8b66a7c31b649efc3170b4a0ebc38b915d0d3d4f7621c864ea7b72b1c5a48a97166642160f8830109be1b9c8428a40a7b31b9c9ebc30121092c8e3298b22a7ab0c04373887aa7a7155c8b753d18cce22029e7c3191edd26560f882eb05250dfe377837f13294f3637685611f194f2e34a909a8cf317bc33c51f5a3ea3dba9e4c7c310c94f1e2389392a78b29049109212a6634cc412f4637842a18da524c5b1278a0ebc7b783a70746008c17083c914914f162e8846d0b314f0e2ea84350a7d4f0626385d8a77f00ac27953bd9f26216a9ddd1030879140e200922a862f4d042818b6b12aa0c5a9dcc3af061605247b98338a76f16d495953958cda22029c7c6f10c91408e2759354862f19ac1d7830b271e4e54349831714f6408c31253b5898e120a811c14520454ece27586d6a7633f34404539f9f2616029c8cf93273d4e3e1018338a4a30c040f59250a58b106c31149e1878a2782281c50316d616941d79226a2f3131c24045038a062a6253dc69322f1140e9bb939915920c0453289550a060ebc5b5938f062e04cc96293a2862f19ac349939114f60c5c18c841aa75f20e479553ad83ae4e329d5c5f50c4d4d6621c9358a7531b3c38e53a78b6a1c6a962ca25108e07ac96253a58b6a15fa9d1cafd27162d2c7958b68a5cb042c972539f89b23caa9ccc3c5250d4e469c88f730c49468e36d85f523454e562fd85f92731243e2e7890ea7231b4c2fd8f6ea7172d2c26c8b1aa70f0dd49c8538586f628927acd393074118762418619898e4aca281c5af2716140c2718959029217449c3859a8a074e2c2108411083a0ebc2d786db273e1ba438b861d0c324a9c28186d70aae4e1418c93951eb23d2c95953a1a7260e8a9cfc3af0b5e4e769138b6aa73713849aa5399875e4e4c01681451edd4e5e05985d8a72b0ebc0c1817d23ee0514056802ca7270c5c18c802ca7230dec4fd538f86ea2b229c6c2d904fd4e2e1d785af244e4dd45b5538981da1e340da52278db6489a9c3c41d07d212029c2c6db062e17ec36b53758b5e4dd29bdc5af0ade143a281c6cd0a061c029bcc1eb064129ee3118a7b0c554bfe34c92fea6ef1b6c34c927e93c31bbc18883af07423dec4f053758ae2143a524ca4901814dbe18883c507454db618883c507414d8e3789318a6c30fa4242499b89c2266a9a8c0b912864acc4c78b68a6731a5c8b25335a44246424c7d2b3131d27861c09338939307c44f0499b8aae4cd24c7c0b91286)) (q (ReplayFast.packedGroup 6 0x18de3728636a8571a2c3585013a02650aaa9dc5fd0d0554e636e83b5220d54de0f7837706024912a9ac6512a620d7436b553385c63ef47ae83ceaa630b8c941552f87ea163c243552da74e1ce2a95c2711ec914862008520a59f1a6c0ff92cea4fb49f4016465f8cbe48f2a94c6f30bae1c7aa93c4c72259501e0d39406aa4b1bc43255523842a0c1c1a344a38db640fc251869b23ed34b6a918d2d1a19548ea91823d046e3a62a91ce8904923aeaa90c567084533c6028805300ae33c2a8fc02b004600741d78f58aa3b138437d810b0a85546e36e85a10e2d4e260698189271154662cf85ab02a5545e38887150579517e021945eaa2b0a8c17a473989b217bc200860d08c21ce2290cf7709ae1482a89c4df242154461c0810b02591a1e3488275074a0e8436980df12761a1aa87c5fd28f1521634c862a9c5f1c3c386817c9bcb058c0ae8d6e8f9b13043e64de18a3647326efc18b0eb9377637282152909361e2d6850e980b361c6028163174d361e0b0815d175135d66ba816102ba361a6bacd7502c638ba6eacdd51aa5373e6e78d469bb335646ec815f1bc9374e6e9815f1bbd37566f0815f1ba9373e6e7815f1bb95436a868a3294e728ac4f881f113cd290e0f581ed153928d651a8a7303d6290a51ac1ef03da28d2a86cb730caa2de2a85c03529ed542612b806aaa0f00c403f550581ae03e2a81c1e304f954062638593251553fe263928aa9fb15ec0a954fb83c63df2a7cc63d0dad53de1248068a9eb0f9425c8428a9e70374088531b8b4e4c6a1c7c307071d53c60d381509ae301dc03a8d709b8712dc2608dc29fdb353c69f8d411a8e3fb46a454ef900a1d42a76c0450416081434d8622a8db0464088946d265953ae4d0897f042a270aa74c1dd05be08a2a73c0cb29cb0b6c17d54e3898a0fbc21e54e1a28e10a4a6fc00f002a227aa6ec3e922f152663469498a9b7130c356472f86965324029872ea9b31c4c35c54d788ea450aa6ac59f0b8a165a2e1c5c30bc1487e073921e9ff33fe403454d3809a417c10654d18962133a843c303210d533e2ab8700a8ab0eac19c517786fa0c24a2a9176a99b15bc28554cb8da2165c2cd83f722f153261a3834b032a03e2a63c4c708fd531636a86cf0a81530e2fe864aa9831c5428454bf88fa1652a5ec4ed0a8545de1be9176a9773e542c054b984f209b418b50bd833605427f5d0bd1fd6099200bc811002d52de0288fe6a96b3ecc11654b3840a4afc7be4779806603540ae87790275253e4a7843d277600ac1ac822ca963065c28b9442a95f12fc85c54ad8966146c85c54ab819217a2a54c3ef1ed246d42fe843ca94f12e41f28426a94b03540c3813a83cb0a0413e81e50d01528e0c681b4a943036449d476180661d82a4fc18f01f142660cb9098a93b0f84a4dc4f9080952662fb8682a92f52044aa52078772481aa43c237290d52560f7895aa92717f48ab49658d9e1b340a4896d075e2592a48c3bb2019523e26081c9254152362d78820a91715bc8bf548986061cd2a43c03523de42fa4a8c95112aa19bca0786e912a9521618383bb068d45561d69154a90715e4953548186e648d2a3fc5890d012ad68ab827515694ac633292b0a8fb082c104947b87620c241be83349d17064474554798d161a0aa3bc3b3067551262d493c6a7eb16949fa41478b4a051a2fdc69b0bf54afe1d59448a45f1bbc1c0922ea513015495f521b833e4a223d5c079243512a602987aa894f12a438884a6a54318d47a19292a39b0624a214887a5423d7c4438013000647328f5c07523d53ea60228fa8a89f513c18b5475887251ce2b1845aa8cf167ca33547181ce403aa37c3b10e2d51b6088830f06692b4656986e926fa2b42a35c5cd0bc951a62b59322a8cf17142f254658d06124c32842f7a89a0bda93ed41f24f9518e081836ea8c31b3436780e2a8b34e4c016814509da5162a2fc0c30131517637d8542a8b7136427f5431a72616bc7929431005917ee2fd81f90c49516608280e2a7671bec9d9542f840650baa2bca7f06f6281a9cfd39f152151560ea9414a8a7513435a429384c60a4aa28c1bf2255513e1d793fa89cb1044272850ca80f06b41d14147828e501aa26c2d90d05512e16c827c9faf02ec7eb50a580764292a24c30b06694fa60d28158965b2cb49f48b40a88f0fa4016544581f2002c42c544381a603e2a20c2e1050950fe33a8266a87b0fd423f534980b606a406e9349022150ee2b5850ea7d71b5436993eaa85f0ecca175177821650548bb943985c608aaa1bc16d026150d61b88384827f04fc0be819d01c5496e184925aa5bb2c5c96e8b10a86718d48945431a8320ebc0a280e3022e05f2a17d423066938ee37c941f0dad06de0db8d051c7639f2a16c37b142950ae0f5825aa85307ac7ec5427a186049a93ec6fb24f950960b88716a8470c34187802ca83f0c4ca0f5421870a348e0818128836f06dc691541f862a00b2a0ec2d5242d4e169c28a98836f09241198d108287050c0db817c9dd734c4775823d1d95506e37d84ed062a1b5aa0cc5af1e4a1422a0bc183030206dc0ac54158df63eba912c0932449504e0df85e69a473acc71d8d22a0ab015c82a5411941a0dec54151d5a3aa096412a82431a1d503e2bc8700a81b1a4438b540b81c21b5a9a2c1bd2689500ea018eb3048a) (q (ReplayFast.packedGroup 6 0x108c5c9848b09222e5c5be84c72a92025a5f2cba116fe00a401086c50d921b1c1438fef0e9226345be82a10d062e2c16881cb04ce19d45cb84c71eaa03042c98be38202038a43bcb7f170a1c342f28b9d1132209c4148ff30f221b6436f9385031a03440da815d10ee30245c780d917ea04ac979844718f521de36f86db265a1b641c2833d020603dc5f68a8101ce2a62269c6df0db64cb426980352af9134e36f86db265a006c143887700ca1cf43a28749105a2264613898d1782025c24484d290ef2f945e68be304a221da610c48d02c63082abec033179955b68fe91f9057d4c9e261889aa373046c1b74f6d8056007c7b64e8985a246e20a6c14d264d34c67f884a91a0b004c213423984723a7476582371a6108e6744824504723412744ce7d04a2344268dcd1b1d1209646804d1b849a093c68d52a99eca06941d051d58376179a775d1d528063baa6f7c1a70b160552672d2a92ada339411e8deeaae3037c0a8556daae208fc66c4d2d9a5a55fcab6957d1a5a55fcab68d02aaff34b412582510472343aabec23f1a0155ee24b858929fd45b61be916caaef16ac3b64dd980fa039c0b54d8d9b1a37628b8c5a70ace45c2ab9c2cf0e6155c612282571bd548562bc8f338dd61c0276dc2631db538a634e8f329bb71b3c36986489b9b48546e64d819b0238a40b08ddaaadb091412b82511cf550a6a148dd5a0d20a4a6c1c1611b0536266c48dd4aad735143058d50aacf0f146fe55659ffe10a212ec25d064925be38a8713082a19ac256862b1ff625ba439c02b00520c6a33bc4df08c24f544398676a5031bc49405547857e50b60638096a823173c15d50518e221ac24e7d051063e005c36c837b139e30fc2b18a14939f50b44e7905106f6551c36c86dd0dbe5042aa3c70d0e1e039caa795470305553e36c8984aa8f1b6c36f956aa85b273c00b86d9285a158c2ba8b34aa7f31a42208c6aa0a31b6436f8a8d139e1b7c36c8a990e1a4142a16cc7107b230929e4c40124b147ae14d93c90c252fe65fc8a82a2cf11bc3404faf81a6065c07c49cf8db2273ca1686d90dbe2a325fcc40114fd273e2b186c30db21b7c364837327fa3ebc02e954f139d29765fd8a39a2522fe24dcc6c30e39005e2a4801714ba55944dc91eb139f273caa383730db21b7c9fe81c50216032409649cf86e61b0c36486d90dbe1b1c0de93fd0216459c7d789cf0a860b8c26495489373559452e953f0a921b0c363854d137204b46428a39089213e42a19566aacb152436c9545127926e62a680170a921b0c36389b923d6551c2a184352ae52a1636f8a849373297436f89b92aee2a124dcc54d0a921b0c36389b923d610d42a151eb94ba55b24dcc0170d8626e40d08aed833e1c7a4dcd5772ae2005c08f89b90066019439d876923d6110457651eb8066019439d8769100e55c42a686db0db21c2c8f5956517f612cc215862d2af1559636c86df01a655928f5c54d14ba005c64f8bfd294e034c979949f194a32ac6078b098b263d2a576c54d0db21b7458586d90dbe13e4072956517f126e638686dd0e162e645848b7d13722e4c25684f909222bb24dcca5d002e1b6c387870b0dbe1dbc4dc8b87268a081c026820b04d60af2584cb990a9a2e0452e8017018a45141618b0908822e5425991eb170605b48994b0994ba1b745c984f9161155e635a8670aaef1b6436d85490a9a1b1c3618543087255c433895758e161ad2ab8c017023e1534a9f86d90dbe2e7c600803301a655c2ab9c0cd286955c6032873b0ed2559607d9551867a0e12a1ac6c30d921b6436f8d1f209e50d2aa6c0d301f5153600b811502262e3c019953f18fe01943a08745108220b42a684f92aa231ec549c4b309a129768108017037e553251cc12d18f2113c64249ed93da2a4c0f68a38802f152400b81310db21b7cab283849393272452e81eb143d55be0f78984aacb152400b8129021655923b7c76f141d5596ab2956d8db22cd2ab5c2af040d1af635e8320aad308f43e655678dba2c2200bc0170a921c3436c86df185317a49c248438db21b7c9c24017aa7e152438686c30d8e005c27c88431852321464d8119180217a48e681891fe61e3c0da815b1372110c2a14c29aa7e005c27c88430a921c3436186df0d8e11242278c790bd204645fc8543239a06245428ff301ce1e3c0da48439852113c60e4017aaca2a04ab2953f002e54fcab38c85023230048e6877310861532ab3c449089e559c08c8c7918fe31ec259854d2172201c41d55678a921b0c36e86c70a862c2200bc6db0dbe30646148c13023201145f58c230416014c06981c703ae305c03b8449183e113c60e803f295a0f8400b55658a922c4e38685e895031b6c36e86df162628240f78a80aac74174a5355618bda3f2e7e5860caabf022c160555d900e1ff2aadc49b0845556636d86d91399555e2f68aeeaaab0654a2155538db22daaaa8cc85088231e2aa6c6d90dbe5532aa7c6c70b8e273aaa6ca8d0db21b7458580e71375552e08a8540aa934d1406081a71c5d551e36186c7034206742a055458d861b1c02d805f0a85550e38586b0aa7f54fc32986d90e161ac45a1553f8ca61c2c35886530db61b1436186d92a7e5432aa0c2dd0e3954fe21c8648a93b00fca4e49b98dba1b7c4dc8a8501ce2c22a9dc6912a7554f613a827b0411) (ReplayFast.packedGroup 6 0x18d47ff873f209b41344424dc78db61b742448dc722c701342114dc7976e3f4c3a2882d178a310625b84d0986f30bc43b8c1d053a3db436f81010e1a1b1436e86c70d2e0a1c61b84ad110612342488c931122056c34180b8986f1b6c36e804d188130be43b8c1d053a3db436d86dd050e30bc02684230912220c5de4c2f90ee2ef40808c1d10ee0a747b68287185e220c2448c37192a123c6524c378e1a1b7436f86c70172056c4484c2f853a1b1434b8682817312048bc8485017a02e40a88596983b30f443b8bab006201943a2882d050e220c2488c37183a2a4c61c4c1d8d2e1104358487790ee307415782a10d2e371c04986b1088230ba6e3c877183a0abc15086971b8e02440258c2f986e30bc3628683188a479c25b8c3b07c646fa6e3c87700be307415782a1185e01dc59b80510e1a0bc41778697012e12246e38c430882311425284b705a2131481e81852289371e34b936690ef30741578c3909660a846178b3705e20bbc34b86b1188a458c62a8c3b0cea0f9443b8489180f32ac267487790ee4504332816d0456301c5e68c2d006603540328dc70e79315602586db0dba31528b1c2af054230bc6228c1d187212cc59b82ef186e0f848df8c3b22c60174a198c2ca2c7458c26391dca37f122c65b86751957209440a8466983b0abc61e4b37966e1b6c36e82ef050e307461e8c95202e0a740268bbd1eda31069618882983b2cdc1438c41195646fc60e8bb71122058c5ec51bf853a3db438686db0dba1a5c143804d0846122425591bf11062ea28dfc6db0dbe013410581d5038e008c36e829d1eda108c244828711062ebc5d68ba3059a00cc032873b0e8a1ebc41682671132133c8df86731782029c5d38f550af61de28dfc899099e2f0482fc4af034e2282655cc13175622440b18bcc98832cdc36d86dd055e30dc0258c4118ab0fa4aad4c41855e30ec620957d00c9310625890e0966f0bbc1438037166e31541578c3d00ca1cfc3a28827188232dc61d4c41855e30f41508697105a226462084c71956417c24484cf096e311282fc6c50d06120a655c57b0b26301c0c387791799315614382ef166e00dc1fd870d0d2e12b462a8bbd17560a747b680650e8a20b444c8cab178132de24594d099571b145e28683096e45e4267848b17753156143803700ca224439e81630e9244445ef4b37806e304c6119017175246fc8884a5d978e26345d248778db61b7400e905e89a70b54122806683a31a5c1c9413fa84231fa080c87700c21b7c36d932d01a21b2436c86c703a2061408080e30336049c1c2833d027e2f345f680332b0504fe43b803503a21b24363810101c61b7c36c887700c2066c0938385067a0614068813f00ca3f445fe43ff8c861ac209fc2ef004e074436486c70202038c0d286c30dbe1b6443b80610336049c1c283710456069c387870d027e0bc433284d283a32cdc43b86df0db64cb401386d905de0ffc0818117023a03649fe8229183230246198bd5189205740c381d087ff034436f86db265a21dc59b8021114212bc014801b0dba1a5c1ff8c3d179a2fb4019958700ca30e439d87450ed220b497984cf1882122426384231876122c61b43ff966e00844508cab10ee00d4257806101a200a400d80270db61b741778697050e561c032873b0e7a1d143b48fdd105a133c244842308ae199411583ff18062fec5f7863514b90ffe1ff8c4d18964bcc2458c55098e313a1ffc799006a014436e8237039207d465b8c9108020ffc4648728996f4bcc9498c9d196e122c2638ca6995721dc01a80d1166e0bbc01088a1004e1a5c5fe95850e761da4ac38c9f25e632ac35884c70cca3294115807907ca47bc6285587888a1ac2ac2d0c510ed2cde59b887700c21b7c36d932d01a230fc01a911f067a040c0968bff291e560e8238ff6a91f0cf4052819521f232341a98c52a23f1b6436f838527fa320259bc87705e20bbc2a486df0db64cb4010870d050e2cdc2f485e123ba132426384af223e0454a438bcd17be00d4a1054878066005ca108c9f0a362ff2a10c4d12066019288fc54900c21b7c36d932d01a2009c36c812d020603649fe8229181230cc63d8c7d189201d41f29486966f018459b86df0db64cb436486d90d8e447c0718103022a4ff4abf511fa266056c0b68891150a2eaa59bc5490dbe1b6c99686d9150a4e14a108c3290ef1b7c36d932d0042009c38686d905de21dcaa484490cca1144227822b291e2284257911f166e040c08993fd2b031db4abfca851865447e36f86db265a034438686c30db21b1c1c2811f02320cf43b685430ede32845ff8cb518a6309431a82d50312161c398476f8ede2a145f6851b18712a1654286d90dbe2a62542c6db0db2447c5af476f8db6005c542876f1799523e36f86db265a1b0c36486d90d8e040459b83852afe0dc259bc6c30d8e150c36d86c90db21b7c1b793fd186631e46438c8117ea31ec62483e10a3618d4a478a8903de2cdaabfc1a501c521de5cc8be502062e0443b95490882112c5ca8b9b0a36005c5bf55498d2e1ac243bc87705de1a5c3588be502062e0401080270d861b24332822b06e20dbc68f812308aa2e6c5bf84c9002e145c5ce4be58db21b7c1c293fd171d21de5c286df0db64cb45c382f1003600a401086dd05de1a5c43b8ba1096e2f9441284cf0912))))) (q (q (q (ReplayFast.packedGroup 6 0x4fe0d880b90d2e04fc5c4879918a62c4c08c8bcf17de005c28d8c4d166f11243584b1381722e243cc86d90dbe3124540cb1327091e6636186c90db21b7c0928c4923724ff209fc1b101721c3409f879914ba04745c7876d1085297602d80b917ca041c45084af03620a1c5898b9909a220943a48b7f131a2a145be82af170d1e6609f81b10db21b7c08d811916261e649c28bd48f3306c409f811b1626046405c86d90dbe0bbc9c281b10e1a1c3c1738287150a30cc80b829d03062ecc62e8163131a00e483795590e96402482d926d0caa4cc4909413f850e04fc540879914ba04945d39135166d2e9e36186c90db21b7c1b793fd17e92cde36186c90db21b7c092836f27fa2f5252ec6c30d921b6436f812506de4ff45d94799966e04fc14387b10f3229745dc8bfb226a2f6a52eca93104e20947f9874914ba2e960c4851b01f92a0609f80b9050e2a0259bc13f01720a1c43b8a8197022df489a8b7e90ef1124aa447b1977e2ffc89a8be08f332ef45ef913517f907ce02f870d0086110c0168e2f07de12944c5413faa9206c40f982a1027e0abc05c87b1089204fc0d8870d0d861b1c3b687b108a2150c3b787988f632e045c58b9916fe062403b84b701a61cc23ccc05518c232846548bff00ee224c25981891f8907ce15780b90e1a1b0c3638ba1089211443b685430ede32d209fc2cd05aa318a05cc1f3027e1b7c36c83850f320d541a9833d01720a8443b90c50e761da47ee87b121f20b5411b905b18c51ec65f780f7179d07ce09f86df0db20e143cc835303e60cf405c82a110ee00d460b8c15046e42d23ccc1f3027e1b7c36c8799023a1ec45f58bcb01a6306c0ca8a81070a0cf46118c2b096e232a3d8ca8100ee04fc3cc811d10ee00d402887b117ee062c1678bfd21ba300a3d8c8771502072c05c828703121ec45eb82cf00ee01445ef8be7096e1d548018fef0e7e099c7e9867517b231545ee47b190ee1b7c36c813f070a0cf401a87b095031b7c36c813f070a1e6408e81f3067a02e41508877006a2fc45e88c170f63411c07b479983e621dc38685e9150907ce36f86d9027e0e1419e80b9054221dc080870d0d861b241788287024604540f981bb037e1e643d88371209e12bc2f084c9290e2ffca478c8d01a63184465c0772ae51ec636186dd0dbe0d4c3d888a31f4e347a3d8c035046e314462c84b728411e6638686c90e1e2f845e88bc70f322f2485e81530742170c1a99435179e017caa2823717b6146c465479983960cf47ef876b0ee23fbc7e3826517ae0d4c8848bce83e72a1443b413f81722a04150887705e20bbc143813f03e6045c830819d175212bc12680350e1a07142f084c90f624504244806925221cf43cc8b368f63018422a41f38dbe1b649fe80610d861b241b6836f03e6486c38d41f38dbe1b649fe833d049a00d40b695430cca08ac03481c70e761cf43b4879903e62f1c7ef8bc8827f2a0443b8ba9150221dc01a82f105de1ec483084af027d1ec605c8a810542317443b82f117ea018409681cb00ee01441438c7f174a071489981850342067c6048c8318ee12d416787b104c92e9602885df190612d45d38c83032e01dc42c82d1190d2a06386876d1086306443b80b9054231740e58051150208dc624805d18fe321c25b8ba5174f1cec8624ba585a201dc14387af10b2099c0c2818d0cea228464184c718f92a06421887701720a8462e81cb006a1a5c14380690e7a1e640fa803500d21d14416806102622e9c63c8ba508022a025d3c44b0d612e9663f902d190d2cde62f8fc917bd02e643b803503d20404386870f0db21b7c1788697057e303c032873b0ed202e45d38b37176609345d2954f18522ea60df8a84974b00d40328745105a1cf47e68575292e2ed45d4811717462e9406990b2976b22641e98bc1176a06b48db86b1095e131c22584cf1776122c5db4b378db21b7c1c2833d17462cdc091811d175203dc5d24b378e1a2a142f481bf166d2e9e05c8c0f10ee00d40328745105a1cec3b486970e1e07a415f810105e2056c5f48ba3166e301444c8bc112762eec25884d0966f1b7c36c8385067a045459b8ba51fbe2e9a5f4c0b910ee2ecc12686d90dbe30345d140b9981e21dc01a80650e7a1d2434b870f03d20afc03081010db21b7c143888311224444244848d17d202e41268c0b181b0c7c4f84be985e20a1c4488c0f10ee00d4032873d0e924444441873b0d2e1c3c0f482bf00a204045f48c0b850e303c43b803500ca1cf43a491110e763f7434b870f17b21ac45f384410cca2f6cab68bcf046e4b625f4c15b00e6058c0b08be91842301449d91df184e306c25a819910b20b5c6154be98246045459b8c0b18222fa400b95430a3611046064b37a3be066c8998b3702a502e60ad870d0dba1b7c363869718f231f41f480b904ea1ac45ea844b02c204c485e8c08981f2f7c34b870f10ee07a415f810105e20a1c6074c1d8a36005a607c6d90dbe2ef4448815b02c605846118c0f23be066c0a99133166e31fc18f824d13e12cde38686c30d921b6436f8385024604541b885c3209d21de6178877183a0a747b68b3705de30dc6e391ef176e3f4c3a2882d099e12bc25a84b317824bac8ee51ef8d2e21dc60e829d1eda30bc61b8dc70db61b7c026820b03aa2eb45e286b1096e11042678bb9104e) (ReplayFast.packedGroup 6 0x47143534bbfa776354a5dec4c72a5d2eee7ef8d40976f0f941f18d53088635425dac07725ad2ece19e8b139a92465c6a0489d843e22747ee8001217d29de6ab88c785aa18d42608ba71976231c11d8d4d024a047c6ac8d431526209c4158fff10aa10a421586a707be0f9453b85150ce635546ad84c716261202463c2d50c6a13044638ba98c6a13047ff9009085200549494ba785aa55a25cec18d05012e5e2598d56971f044c69f436786ce35243cd87a50fe61a9c33986751aaa1f262c98f6886cf13240d6805917460b848db839f019223546a181891a7e14dc7e09121233a162c1b3852b2a051a96318823f0f361e943f986a50cea2e3c6aa40058c6208fc1638055038e003400a8005039a3524170827f050a0a1c1cf82ed1a821f247ff873f233e01a46a98cbb172e356c26181930f892e5e02f84c9035a46dc6ab80c9096e2d1c0c38d428d4b18c416386a4850318c411f82c70f8a01dc03a800d1a923504722821b073e0b8414387a505021fcc5c1c6730d4d1f161638055113e1d6c96987c5038e073442a8d45050e352435387e7232a3df4339839b1edd134e3188b8309a52e3e11f8b858c62029c0c282c71aae28446a9805f098a0fbc5c78b971a9e2e148db8d490f361e9441687f3099e1a9c2448b9b8ce612025cbc1990322356c2c98d40971f0fbc2628545090e122433984cf215e21544154b859aae28446a984c500be0b9c32986b7058e2e146a08187031e064c6a18d3f1ab614dca718115022e1c1c5194b858c62029c2c98d5b032e063469f8d4301b22e148ef8d490f362e2e97c87a4970b02c49a24b83800200347e74b8180f212c40334b7f80d632ea59bd0491a7d2c4e0c281b10312061c69f8d4101b2164ca508159075e4c1a540d4e91a9129de00782cb0966015c79c4a119422095c12a823f049632ec6a68d471a8a047c7f18d4314bb0f546a74a11859618bc25988c70c5e21ac32d49cf90462a4a4dcc98d030e06340c58d411ab6353c8ce85310a722e8c4dc95311a8d26e68ce853721a635246a98119197614446af89b91b22001c89349b9898218d40e6807705aa016c02a8ba3254210a411b880f1ffe20446a28fc70e8a224c19e9003022a44a40328d431aa200bc0c3818d031635046ad8d4f01b2467429c85311eae3a841f6802c931b04546a1487f931a3574121887e931b113c6a884491aa6370c31a83e11e86224c1bc887f8232353243bc6ab1e5e214443f4843a2d240322e1c395076a3df22a6c4b704a64384035452b876a021c0c145258a56149436b431f8a5e14d47d9413f875a4aa2080c53b0dad03de05c8e05091e355a05cc4910916355201ecffd196d005e05c80f7027e2e1401e8123022a2dfc5cd8b81002e146c28b8b95173a017c2a6403d817204fc5f2833d01ee2e1436186c9171e00f4080836f1712016c0ce88a1095e2e8416a831f0992131c5ca8b970c6a0f94214880f1f8e4c949368b87053a2e2a18fc70d0db21b7c2f09384820300f407b80b9027e2e1408082f105de1a5c18f83ff10850c7e5c78be50e1a1b14364870f0dbe47f48fc8b8b170e04b45bf8a85063e067483083630bc206fc2e18b910742131c0a98ba10d062e5c5c18675071229da421c13f007a199422d403d827e02e45c780f7170a2f9436186c905de1a5c08b8b7f06de0db402e819f1142273cac38b95007a2e1c1c991f8807b2e3c5bf831f007a2e0406980530a3e2e7490d84c72a86056c5cb866501d601e41f2822b0ebe071c392413f81ee1b6436f813f070a4ff460c88430242447a421c6df0db204fc9fe838501ee30640898bf517aa016400b851b0a2e31ec641854d8342153209fc05901ee1b0c364813f023e049408c8bcb184a2fac58980170a36145c1b88c1f184e06b42a6413f81ee04fc60c884302423202421c13f17aa03dc60c8059002e044c07b8c190d861b245fa836d0a36145c0cf8c7b1906153626488a0827f1b6436f89b9027e044c540413f937221dc36186c902560dbc1b688430a9a01640cf88a10e1e0bc434b86b1089e1994ab68ba9027d153661f8bed187230745e6413f8e1a262c0e28501098e129207bc6df0db203dc19e93fd070a2f54143813f176626343a6879102c602e45f281b10e1a1b6c3878a1117ea046c88f85e90a9a55fc0da8511030a51b2508c98d0e9a1e440b187b1831206d20f9c4b321ad04fe36f86d901ee0cf49fe838503621c34157958081ef06c405c8287027e01743d881f317ca2e645c08189024e2dfc1a9913501a603dc5c88b7d0ed60a841578fef17162e1c0e588cb04ca12bc25a8b831142069c5ce41f383e626e634b84510d61210e02287988f6307cc09f80b902362f941b189b88edf147c50841f383621c342f481f30ede04fc0378799108655fa3b7c1b114ba04ba0f9c13f03621b6436f838506ae04a409f86df0db20e141ab87b1178e06241a98bd717c201740d881010d861b1c17886970ede14442a0854301fa13243b58ff311423fbc3bb878f034e06d45e4815f01ae2e8c150804303e62f440e38fea8f631b7c36c813f070a0d4c1ab805d03620a1c5898bff0f6232340c480d301ee0a84157876b0ee6318461f8fef105a072c1328c1119522264465905f19612c4e36f86d9070a0d5c34b80170a221dbe38685e900de1e6459b876e8f331b6c36f81d50415)) (q (ReplayFast.packedGroup 6 0xb4403b82e30046278c06084af0992356c0cb94b693c7067c0d68d43264e356a354c1dd03aa0b8c30086a91aa6190c2218d5d0c4e55ac0fa82f313c51aa605c8d4303ba35246af82d100ee08940ea82e30c02009c3168ba3084a1304354842b18ee34fc08c81a9262231843208fb31e6a356c0c68c2498ef02e46a1818909511aa6013851118c234fc354851f035a356a079c1dd1a9201dc0ea8d451a7e31dc171851f1ab606b40e3862d1746357c3548c7f1aaa03cc6ab4c7f816607740ef860100564a0463ec58f239654ba354cd451a7e146c6ac851f1ab6071c01180c1098e355c6aa80f3197604946a684510d5221bc6ae40f387ca015c01a90410e662024079872898ef0774631cc1d1a9131860d4811097ef0d4c5fb8d4c98bf146c7fb8d590312048c6a14bd9898e356a1ffc19517e901be69f80b91a86308416d833d00ba08ac31686f900de0ffc095915f088e35446ab8d5307c212cc214880d1ebe3fdc0688bd887ff032c16d822b067a049417d93131ab202e46a18d5718ba0ffc6a94c5d974a314e549882d0ee52f6601685ff0c912f461d88faa97930b6c8fc822f17d2351240cc0cd20c11966259803500d21d14416874310da1cec40988071abe18bc8cf84cf0cb241041f08495103221c435186ab05a2452a5a3c4b107c6119a43bc4491ab921be05c915f1aa20f845e4486b889e35441f0833d05c62e5c06580b91a86062402c86a11aaa10a44068f5f01fa3fdc28f91af29ce0bcc6ad81a7098e2282354c24f0cbb11446ae465781720f4c6a1434387ca10a205cc3431aa602e46ae8bd11aad0d0e08f865d02260d0c32b80b91aba01646a6824f04aa35146a5804523f23eec323836d0866507a32ec1130686195c6a780c90cba356c0d084c9209e1aa46a5485387a23532354c3d117b1197669f886f0c5a0d0c32b8d4f0b6a06540908d590a2e1974354885310d51aa61a191fd1a92357c26188550d5213147448d548d5321543f8834323fa352403b8d5f0986195c6a782d7032a014c0648041209e08b46a5833d24f61aa41318b4690df357c26183430cae353c16b8d3f032a04846ac851710ee355a435cf2f1aad19761a18657017602f4020822b0c8e1c8a1a1cd471abe02e46ae863105aa044c08f8d3f1a9a090c1a1821f0f4a21bc318865a8caf195c6ae80b9889202e46a946578242356408f8d4d0cba354c32b8d568cbb0164064819f05c603046ab84af18a6352c12a84d1104e21ac32e865b0c5a47c4221956a98a70324171865326261ac4a734c378c62357a617c62d05be352416d8d4b1abe014c16191f310aa1aaa615c2df1a9201dc6af8053058612dc90c4c29832a014c1a28c272006401c80480110441309e005800d213d231e17188c71a8d3096288862d0872354c02b9030984712f4a0e4c218312062c60fcd3f06c6353a60cc0cb197603346a18d57016230646a38c1f183608aa60fc0cd1a86032c65d818900ee0144862873b10b230761688d5e98372e8c25884b3096a35546a98d5b063e538a60cc077059a08dc3cb889a982f0b14144907720393056316842a982312d479c4c0f896e355a606c82710463fcca224c0b80b2032c0604c09a942164c89583af1f8130166a18beb00a20184098835706aa351c6a782d303162164000942098070b5c6af4bfd9aae35448e791bb1fa52fde12c842920ba01aa5fac077059e400a5f8c4bd1abd2fbe5cb8d5297d71e5c6ab4be9849a08dc6a683571a8d0fb61f691a497cf0f440ca8d4d06ae34fa350c3e50962113c8e786a1031606240c38d4f1a7e35042668d5f104e3ffca5384290a2218d48ce83631a8d1a862278d5107ca12c435084291ffe209c65b46a1889e473c3504be188a23562350c3e500ae12c403c84cd104a208c40a885908ce1a846af4bdf9a8e2f7631a8d5e97b7352c12482cb23fa0bb41448d48979b044469f4a1f90b21e5e25b8d5e83eb07740ea82b70892032c16d94e72626442c15f404183aa35145c781dd089235740f084430c4e55ac4f1904f1aa201042238d49038e2f3414381f50f2e1ebc50f819f0336353c1328d40943f287c2e685e6979b07540ee8d45171e11246ae81e10886189cab591fb13c735246a28d4b056e0a244f14b8f83c207746a481e90196352c15b82890892110c6ae86272ad6278e12589e293bf0b2c6af40b99abe2e3c0898d3f179a352c08f8d4d14ee351c09084c1019201642278d51217220347ff8f5f104e02e419e834129d2353c6a4819f05c63ef40608d45056e091c14493c313bd02e602c80fd030a06540cb8d4f1ab60b8c0608d57098e02e42674bcd971e13042278d51217220344078fff1ebe3f1c413811f1a9a2f346a382d50c6a0d0c110801101f52f366a6844f1aa22f3419e83412666353c333819f2a664ff25e6c0c901fa06140cb904f1ab6131c6aa8cb71aad2e3e5c7851b17992f465e686578cae2f425ecc11f1a992f4621285490ca6114a32bc0470966357c317865717a210aa32bca111a96047c6a6862f0cae004c406880f1ebe21b432d8243049e044c6a38d451a7e3eec28d8bd7867a03ea32bcd5f142218bc8cf8d4b101e047c4368d4d0cb6090c12786571a8e35143048fbb03aa51f25e8c51b171d2f360908d589797204c41184c109a12f26317956b233e462432c4bc7924235125e0c2d104ce) (q (ReplayFast.packedGroup 6 0x35046ad8d4f0a3e2252086cd570966035c6a3851b021a350c0cd819f1a8222546a7410d9aae314c08641f5905a2a4a086c0d71a8e2e9408681f49137035c6a382450cae356c035873b0e7e1da47b38d4f0352069469f8d410a2e46bca4f44d389a6357a127c0d71a8e01540c28fe700ea35040d181a5049d134e12282d509a521be0f182848caf035c6a38185035606b469f92cd1a9d093e59b8d4e83eb0d146a741af850a121c1c390c6821b06140d481a5035a34fc8d792f11ab5041e0d481a5177634fa06bc0d7021a32ec08381f4821b043406b80510356356c0d48d4f035e0614034873f049e53a46a48bf50986357a127c10701ad043606b80bb016a2e8c01a80371a8a35440ea822b04521be41b0810d07d9035e06b889b0cae093c6a9465783ea02e46a181af017a01040378d4b0cae0f661ec8d4c8caf02e46a1835314b9093e44d8d5d03ea0cf405c8d431abe34fc0c284c1049e01bc6a582cb1c5e370c6a783530cad093e6af81af03aa093c092886e913707d419e889b1a7d1aa6321822a81af34fc65d86a901ad27ce7af874100d5077e25a94b681af350c0cf8d4f0342356c0cd8d4103be357c26182d701ad077e6a1819f1a9e066c6a081af03be07746a483a9071206ec4ff46a99abe32ec0d78185181e1aa44f98001000600d43988d4505960b446548d4b18fe35224f9c1af0d5206144f9806900163f424f9c051035e0614354902f1fce350416b81a51a9d1dbe01a8d448caf06c4078812b1a9a111c6a9851f1ab606b432b8d4e849f07d405c8d43035e02f409583531a9e093c020844900de17261ea8d4a849f02e40958d591a7e06bc6a9851b049e14fc8ea8a0e849f354c0fa8359069e0d4c0d780bb034e093c0ee91fd253218b42fe8d5f18ba1922127c1a71a82353c2e48d4883eb06bc05e80bb045e08a4a74892103be01046a48d5303ea34fc12781251ab2146c3b781ad034e353c6a085c987520e244fe85c913fd1dbe0d794e9017608a40ef80bd0082354c0fa8d3f045e248412781251ab2146c05c8d43266e27cc3548d5e849f34fc05c8d4d22be04ac32b856308a2353c6ae93ab035a55ac3b78d5a83eb35240d481a30356042408d8d4f1a820ea46ad8d59071214544fe41af830a02ec0fa8d3f0356356c0d78be9045e24846a28119023635346ac824f1abe3574261844f0c8635444f18d5297d307d40838d3e83eb2fa40fa81ae984b1dcc408842a97d353a46a48077017608a41178053015e06bc05c8d4317d230946af8d571a9e0b4425b90df1bbd39160d3871e97d3354c05d8229035e53a46a4807703c208bc0c28d5f09820b449c784511d1235620fac1f50c5a2fa43218d5f1aa631762278d51067a02e46a184c107c238bc2148d4f101a06940d68f5f235e42646ad4be9844a0cf407880b91a8635740378d4b04aa092c6a68d45008a51f4092837d0bea3564a76844317d107d605c8d43015e02ec8f8822b045e351419e889b1aba093c1258d4d1a9604941798d5903ea2fa66a98c5d1aad226e05c8d4308a2113c2248d591aa2354c6ab8ba51ec252b20d7c185017632ec0d791f1045647f41178d451a920cf45f4824d1abe01dc1688d3f1a9a0d4c7228d571a86306c0cd91af0e6106be0d78d5d197601440c2862d0c86357c6a984c1113634fc0d481a31a9e350416b8ea180ea486244dc1af1aba357c3218d5309823ce444d8d5b035a06847504f39835e357465d80af017608a4a7481d51a8a09241268d4b1a9a0bec17993130cc60afc1d883849d4339146a1489b9aa6147c3168185067a03f43b98811113506be65d80bb1d42094412c82571ab635146a68d4b12420d5c1a9833d1a7e353c0d78d4303363e3c6a0829d1fbe35243b883891e6b1fc493d8d5e9d4306ac0d681a11a7e06bc6a149e38a2a4404a57489b8a3e10aa354c33d015e02ec11494e9045e07546a48d4500ee0b4444d89e30d5232ea44dc33d29d235241688077017608a40ea8d45045e061405e8d4f0682353444d8041024a354c6ac84c11d13146c698489b997606bc44d8d5d0982190c6a94e45835e357465d8d4f030a02ec0288e45067a2484a74822f1a8a35243218d531abe13045fa873f218939160d78d5d1976353c05e80bb174632a46a2824d1a9a357c16b8e2f1aa6190c11591fd129e3524288831f00ee356c2618ff49c5f061416b84c11b86147c6ad81a71a8246bc6e3c0750e61370e2548ff500ee32c60078d49085a18b48fe4ca9835e357465d80bb03aa248494791f11aa618b46af84c122523544026861f28f906be6af81af1a82069c3904c87a9d201dc6a441af990e061465d8075035e354c31784c10e5a035c12881d51a8906be0d880f1026606bc03a8c87017a32ec5d18ca9005607840ea81dd063e351421e82510c8e226c7d984bd18fa3552654cc871976303c06bc0d700ea061405d8756990f02ec65d82d105ae0b2c6a48d4f1a9607740d481a51a7e350463f8d45006a09448178c83867a08a263fcfbb07864762352c05f018246dc17182dd1a92351c6a58077039a30dc352929c98ef0b5425786aa8203009c0d48ba305c607840ef81d506c643ac6a28c61095e00d4128851118ee354c935810098ef18bc89c842a984b08945d186430c8e357c3548d5d1f6632ec6128d3f035249aa612c1d51a8a00d412881dd1a92) (ReplayFast.packedGroup 6 0x15ec7aa87228f6b01d410680d10f6a3fbc5978755027a130425e857b1aa63da46aa4e2f850a4a5c13f4dc7a4da1e843f78e8a9b87040c6e346478c8a191c36b420d841a357a435c027045508366e18c7f0586009c16882cb1a92352c106822b225a1a2ca8a420d98fe0b0c01382291b860b446a4867f0596352c16b8d4f041a354c63f80a9014a0b0c0688027067a0d8c1b28d3f045618b43248e2f197621ac6ab4e2fa2523fdc6a88f5f128e1d048628d44841b357c16b8d4f058631fc01382291aae08346aa8dc305a2352433f8c7f015202940688ba3067a0c541b183650dae34fc2788ff70a8a1dcc3b7c48921e508366e18c7f0586009c22f8c031a9e08346af82d11a923df4348912d045508361c38e2f067a31fc05280d106c634fc1068cbb1fee1dac3bb876f0992357c6ad82d11b6635241cf8d408edf0b0c01080d700e20302106c0a51c5e31fc1b18d3f067a03441a98ff71ebe1d0495f845f1abe370c00d802705a223846a4827500ca08343b74e2f98fe0b0c6e3c0270451370e63f82c3004e08a463f8d5f05a235248c782d7078a353a655c31501b20d8c654d2971ef60ea263fcd4718ef0b546af4c5d8e36314e365868097bf06644dc83551a9d16de65d84b517be352c2db8d5d088235447e9854d0e761d14427882d0b7213342bd84890a8916de2db90c500d6351412291f91a8d16de25a85b697bf32ec25a8bdf1aa21104603cd5d21c254225efcbdf1975153602f8197031a066469f8d431a9e3f4c3a2882d141e131468f854d1a952f7e25a8fd30b6f1cec3a2884f105a133424485450af616da2a6c1151abe15346a64b5b80a212d44f9410182022e8c18f8d5b03c2357c0ee8d4905a201dc25b84410892354465d80510c4e46d42748fb30a7634fc0cb89f28c4f12dc6aa80f7141e19d41f18caa820300ac21e94e3016612bc2648d551abe01e45ef8d4703ba07846a486890cea04042208d51239e0f8c603410183ba352416881d51a8a07846ad8d5d0c4e32ec128803503be065c0cc8d3f0202353a313cd5d0172110c22385e70c4e55ac5ad4bdf80f213246ad84af038e015416a8bdf1aba2fa465d80b91a8630460c68c1097d318c416a824504361e943f98c7697bf11242208cbb1aa2473c1f18037099a4a444128237102a351423381d7049f19d46a44225838e18b43008bdf067a1be4112864b1a8e112416a822119763f7439d824e97bf009c06b843902212f260ca805317be019439d873f0ed23fdc0058bc897bf0654029800100063fdc7f98bc99abe2eee25b82d720052e96120806a93c701546a480771a9e1cec7ee8859131a3534120833f20b526366a781951a7e062c4c648bf849a35121b4c18d1aa612cc45f862f06d122fe6a983e1096610a47ff882711310da66ae845113c63562027cd511aa60f84259805701ae131c6af8ba51a86013c02c80cb1816413c82c82dd1a8e35246a78635031655945fa404f898e357c6a98d5101ae2e8c65d8457177618b431a8d4723f20b6c82788bf1a8a013c8fe933304563524013802b183231f41b48d3e977712cc8944ba59aa612cc6a880d70172033465d904f2866351a59bc79709a1283e6aa80f729a11d4e26087530332065c0c68d4f1a7e350c507862d166d283e2608a0f166f045c6ac85151e7610aa507c6351a8e0d8c99947538982015c1688077015621643ae8f5f0e76204450787530c6a351c8fc93331a8a0cf401a8069179234fc28f8d0521311d4e03b82d10982015c3a94a0f80ae1d7440888590e7618b482649ff8cea1ab244ad1fd045635240e3865785a250fa254cbdd29ca351a0c2c4a9084d043625b810c820f035c16182cb020d04360c48053181a1342083cc0b1a95035e6ab87971aae061406b8d4f035206940d68d3f235e356c0838d590a2e03e44fe8772820f195c65d810d088e354a06bcd57020e195c65d889501ae351c02a818505a627fc69f81ab1822356a4ffc0d71a8e015444a818505a6400c8048345044200443984895821a354c06b8d4700ea02846a081a3034a069c69f8d4f1ab630a428b84471ab1195e06b8d470cae01d4000800b1a82068c0d28d3f1a9e411c88b46579aae035c6a388951aba091432b8d5b00d61d144fec82d1131225644a8d5e93e7400c44dc73f1fa522560868d5301ae351c02a818505aa400c39f824f9fa6066e2208d50820f04346a980d71a8e041c65d8449186e3572083c19b01ae351c16982170426353c4f98106833718b40868d5301ae351c0cd8d59112a35442208d5d048a226c000824e912b035c6a38055030a00dc7e9824f0e7608543b4885900ea002c6a08ff7034634fa0cdc10d1aa6035c6a38185088a10fc6ae8d51048a00dca5b807900ea35546a094e3034a54a2086cd5f1aae066c65d80d71a8e01540868d3f0966068c6a08075030a06a46a782d320061cfc7ff86350cbb019400384288337355c259810d1a7e068c6a08075030a035c6a380550352353c16980ab10a2400c7ff81ab1ab6066c6ac85151e5d04366ab84b301ae351c0c2810d0a3e356c0d681a71a9e35048d782d3068a371a0cdc451089a35748418d50821b066c6ab810d1a9e06b46ad84b3030a4404215419b81ae2f7a086cd570336350c2598887197604346ac80d71a8e0b4c61486330cb9066e6ab84b301ae351c0cd81a1033e)))) (q (q (ReplayFast.packedGroup 6 0x4cc06e813d0af619140d78d4708c635547b486731fda08f411f88771975118e06880051a7e065406e813d041a01dc2bd8645035e351c1a281cd00a600a4396843d0a22401c93c846320211cb63168c231abd191626484c51ab615f46aa41af80ee08340028d3f032a014c1308133035e47cc42a8d5f0d4a18b432291b50d5b27fc6aa46a5800a34fc0ca820d01a200a4013843d0a220d0e8038265867a08b20d7c4af1abe130c25e8d5b1aaa52a48da86d31ed503760028d3f032a01dc029820d165e2fac05540059abe099400280d91a8201d406e80db041a2e8c0d78d4b05b20b6c6a48d4706861e74352862d0f3621fc65d82451aba1ab431f8d528d5b351c02a84c10ea91a961a18005035e352c16d8d4700aa03646a0826500ea08346e38754868703646a08005035e352c16e8d4f05b235241c482db1a8e073413280bf041a03440148fef0eee09a409e86730cea15ec2438d54835f001405f80dd01b600a40138ba3035e351c1a18d530c8e10f4087822c868700140d78d4705c6353c1a18cbb0982009c06d80dd0d4a214c06c8d4104ca01d4106802706ae08b4316872c8d4b2e8c12b82531aba35341ab822d0c8253e21a1c005035e351c17186a51a9d06be0d7823d14ee08fc65d88771aa506be1328005041a06bc6ad84c3068632ec53b8d530d5a18c443b46ad8172350c5da8d4905c229721a1c26500aa03646a08075041a3f920cdc19b1ab906be607805504ca001406c8d4100ea037406d820d00521d6c7e381af1a9e0d0c65d86a5817211a61ea8d428687099402a80d91a8201d41069003000a02fc01483431752354a1a1c537087a18b403341af817e02c41708d49039a4a4c0d78d5284cb001405f80b101b2350406e80db041a00a401080a70326061c0c88d5b1a86353c05c8d1f05c6357c65d8d4b1a8e08f40d787cd1aa506be06b8ba30d4a14dc6ae863f0879001606c8d4101ba036c0148ba31b86351c1a184691abe00146aa877b1aa606bc6a188191a9609940c98d5b0a6e10f45c2863f1ab9099601080d7068603040d78d432392357c40c8d4b096e11a41328d4f1b86351c06c8d4100ea1e943e241af9abe303c06c8d41030e1e940028d551abe11a41a18dc31a8e015403a820d01a200a401380ab0eb62cbc42a8bb50d5a352433981ae8f4b1dec6a980051aaa357c6e18d4701b2350403a80db041a18b431894e31aba3dac22084491ab635446ab8b5b19751dee6af84691b86351c06c8d41041a18d4260877a800b357c2348dc31a8e03646a0820d097a00146a986350ef716fc6a1818729c116fe05c859d8f9a32ea002cd5f097a11a41a182651a9e370c6a3805501b2350406e80db041a00a45d1859d087a18b437886d70bfa18ec6ae87ab0d56061c43e8d432012206410d80051a9516766af84bd1b86351c02a80d91a8201d406d820d0a223dac6ad81930afa02ac42885be88d300841a182651a9e370c6a3805501b2350403a820d0cba35742348d53088211246a88d57197600dc11e8d4b1a3e350c0c38065143e1cea234c02101ae0d0c1328d4f1b86351c02a80d91a8201d410680d10052357c31a8a770982352c6058d1f1976350c6ab8241030e3534055875b0e66435459788551aaa0e1c09e857b0d5a19cc243434384ca353c6e18d4701b2036c059834308d216746a98d5f1a9229dc6a5887f197609046a690d51eca0bca2cec4691b86351c1a18d49039a12bc1328d4f00aa03646a08075041a034426484c51ab635546af81930afa19d43ae877b102e0e1c4af8bb71976090411e8d4d21aa352a234cdc31a8e0d0c6a480d91a8203743d28d53099213146ad859d1aaa357c0c9857d0cea11a450c47a59b86351c1a18d491abe073425780d91a82083494986350f4a2ed440881930f6a356c1f28b83898e35521a1c4af04ca353c6e18d4701b2350410683430326061c6ad8d43099202e46af8d53197618d439382411a9a26e61aa89b8868712bc1328d4f1b86351c02a80d91a8201d41068ba301561d6c8018b2f10aa3ffc6af8343098a354c31a87b507c235445c180d10052009c142827f070e0e5409e857b090a1a7424b87168f6b12bc214434381b2350403a820d095e370c6a3805501562cbc6af90031ffe03440138d5508d20a141c38db3068511a66aa8d5f095e01d410680550eba205c801873f1ffe19cc234857d0687356c2648d530c6a0d0a234c4af08d20f941f18d531aa2110c2208cbb1aba0914035465d81ae08fc1228d4b181632ea132cd5f0f6a041406c8d4100ea08340c88dc31a8e01546e3875d102e1d6c42a865d1ab6099431a86311aa63574a718d550882355c2be89451aa1099610694db0ce6099232ecdc31a8e015406c8d4100ea08340c88dc720063ffc3ad8fc7005243bc6a986350cba353419f90b1044119766e18d470c6a015406c8d4100ea08340c890030e7e3ffc08c865d1975371e06d80d90986130425e8d5b1aa635547b594e28f6b1bc4744426581b235040c883b91b86351c02a807501b608340688029004e38bc6a481cd0712371c3da833f04ca09a46a682870cea04646aa8cbb181e02ac5da8b2f047a04f46a5857b12d2121a744cd5f01b235040c883b91b86351c02a807501ba036c10680d10052009c5d186d70bfa38bc6a481cd07121ed413486751aaa303c0558b2f027a) (ReplayFast.packedGroup 6 0x350a1b6c0671aa603841a1ca771a8d04f605580e11a8e019c6a980051a7e08346af86351852353c16e8d4b118e355a055c0671aa6001469f851b1ab214440708d4701f2356c0558d41041a034409e818901ea350c05c85df1976087c6af8d550c6a0f946ab8885101a1f347af824118be3532132ca771abd04f6132813d1abd09960028d3f01c2351c0338d5300a608343ae87f317ba1aac6af413d80ce354c0708d470c6a03e46ad80ab1a8200a403b80790b0e35246aa84c70b26121c33f92d081c304f40028d3f01c20b8c6a78195185d04f607082db1a960b8c6a7846901c20b7c6a48077041a001469f805305c6353c0ca875d102e357c05f80f91ab602ac6a080671aa604f4288851b1ab2177c10f8f4b1aaa15ec405413d81c2001469f82e31a9e065416f8d4900ee083406880270685038607080671aa6001469f80d1004e21ac316842b101a3d7c5eb822881c3355c09e8cbb1abe02ac6a080e100ce354c0028029003600840138ba3045208ac71d863d1aba01bc5088d4a827b019c6a980051a7e146c6ac85111aae03e46ad80ab1a8208340688027027a1d5c0c481951a86353c2ef821f1aaa03e46ad80ab1a82038406f802717461c6436b822b00ce354c1f280270c5a18f46ae8bf70451087e2638b08827b03e46ad80ab1a8200a403c80011aaa0194263859308fe1dbc3a240f9804e03e46a3813d05c6320c07c8d47027a0b8c0028d3f032e019c6a9851f0156350407080df041a03440138ba321321dcc408900700ee01e40078d491aaa10b41cf862d231e08c433f83650dad06be316822a827b04f46a7419b8dea0db209ec0671aa603440028d3f027a42643b988111fe603e46a381970a3e014c106900717ea32c209ec0f91a8e0cf40028d3f032e009c1168c2f045103e609e8d4b00ce354c6af86350336001469f81970a3e02ac6a0820d01ae03e403b8c271a9230a419e8d4f073e0f3a0cdc0671aa6001469f80d105b20b746a48d4f068a191484c413d9abe019c53b8d5281f3001469f820d032e019c6a9851f01a23fc206ed14729be10b2055cd5f000a34fc0558d4700ce354c260818f041a01d4029875b10aa18d435540ab81560374013826501f103760338bee8157019c6a9802701560b8c114833d027902ae3168d4f0156357431e80dd00ce354c09ecd5f098203e60028d3f00ea063c068820d0e6103760338d531abe13040028d3f031e01d4029820d01a200a4013833d045253a43aa875b017e35243bb8855071204f42bd91cb090e1ab2055c13300ce001432994611bb6192436880e280cf066c65d80f90c5a037419e80051a7e083401080ab1a8e0d146a78067032e06240c78d5b1a86350426491971a3e35246a581cd047a3d4c10d4067800a34fc06e80ab1a8e0d146a7819b19762fac07c862d067a014c10680290036008406b8ba3035e0f3c378939300ce09146ae863b0dae357c0708ea11a81019e0028d3f01ba0d146a7820d01f218b45f5819b19760cf45da8d49232e350403a8066835f0b741708d4b1a9208f45da40ab81ba0cf401394e9045235241718d4f077602aa0cdc0f90c5a037419e80051a7e009c05c8d43031206bc0cd8d4e835f001469f80b91a8606245f580f90042035c21b844900e2357406082dd05c6357c6a582811a8d066e1a28d47045230ac6ab410da09e351a07ccd570336001469f8021035e356c0868cbb01f2029c0c48195031e350c6a78d411a3e352c10f84411aa23f4c3a2882d099e122493780f68d4b00dc01e84cf1aaa1224937421f980e32ea07cc10d19761e5c07c410d8052066c21e8511000a34fc10680b91a8604346af41af8052066c21e8511000a34fc029820d032e12d4606889881f300a40cd843d0a22001469f820d01a203e40d78ff08337001469f820d01a212bc26484c51ab635540cb80791fe2001469f8053095e13246ad8197041a13146aa807910b21cec28b8d59087e111c6a88fd31975037606e84c91ab6001469f84af032e034410684c51aaa01e439840ff9fa654240cd40dd81ba1dcc4168b371aad03760028d3f0d4a353c39680a7031203fc6a18d4b017232ec06e8d47047a087c0028d3f01a2144407d421f841a00a421e862d043e2e2c6af40dd85c60372396c0051a7e03447fb46a5800a34fc06881951fed118e122889c81ff001469f8053041a0344014846305b60b7416c8d471a9e35240ca807701fe400a322cfd524d9118e0028d3f041a034401080d70182302c0668cbb1a8606247fb8731035f3d7c000904281bb008406b80c1000a34fc0138ba3032e06240c78d5b1a86350489b80df0c8e08aa055c077000a34fc10680d1032a03746a580ab1a8e06bc5f58730835f0b6c0138c828157001469f819500ee014c106834508c612bc26480ab1ab6357c3f7927a81bb001469f819500a60834068802901ba351c1a281af095e13248f98f351ab5037606e8d4101c2037c0028d3f032a014c0138ba30c8e191405f84af099208c48f98d5b1abe0cf43f8927a8c8b2e8c06e8d4101be038432386451aaa01dc5f886a48c8b03746a080e101be00a40138ba3098a19146a38647087a144413280051a7e065410680d11f8649a2322c4c508c7001469f8195041a03440148345035f03fc3f683c081ff3fcc80480ff211649b206ec0051a7e06541dc826101a2)) (q (ReplayFast.packedGroup 6 0xa7c1568d491a8a072c3a982219782356c33a8b82820f041c6a38d5f0c6a354c0838d47017235746af82d50882355c6a8822101ae017c82c8041197600dc6ab81071a8e12dc06082dd13c60192110c4c9098a356c6aa8079026f11046a88041197615345ad41079aae18b405c8d5d23fa352406b8d5f05a201dc16d92610442354c0208cbb23f2351401a822b038e12bc02880050ea6356c25484c70d5e35541f28969050e55b444a83ad076a1ecc3dc8fef02a21cac40b87551a8204dc40540b9817218b40838d470442354c3178d5e84430b6c02082551975041e61b80b9808232ec05c805d1a8e091446880b900be0174329864e8173010465d800501ae2e8c05c824504a209646a38d451a9a413c7dd81d506b23f8c257834f07da354408391291aa5041e26487228173357c0208cbb01ae041c6a380b920b235247a9879a820f041c32980d7209e10dc6a98ddb1aae010465d8005174608846a28fbb03aa1be41f68d51063e00dc89c4107808232ec0838d4705b647e46a282211aa609561278d568443010465d86591aad041e6af80d7017241646a4879b1fba1cec07bc04116fd02e616a8041197612bc3938d53099213146ab8d5b1aaa2e045f48193033207346a08d4f1a920e7c8ec81c91a8901060208d5e80ab00b41f383ef141e3542020c3891aba016400280410c5a18c43178d471aa647f46a48d57096e01546a2804503aa00b41ef83e707de35448df8d5480ab0e246ae80410c5e354c3188d470c5a01540588b8f045501561c48d5d008218b43178d531aae12dc3188d4723fa352416880d7088635442688627105613143e5904f1a96092c027c28905d901066ab80551ab201046a983891aba28446a580b91a8611346a8831f06d23ffc6ad8827009e283a02ac0550b0e01046a984c100ae02e45498827105a3ffc214842b07ca144428a851b1aaa356c69f8469098e041c3ae40558082354c1c48d5d1422352c06584c101ae193c82780551aa211346ac8a93104e3ffc214842b07ca14545ec8d5480ab01046a983890c9e357406b8a111a96032c82780b91a860c7c1b48fff1ab6209c2638a0e8083010421b80410172132402a8b63088e179a02ac0410712015412a80b90992131411086b10d2e1a4c34a868b14be2d6457b8b6103da17bc07b91ea84ab02e42648389086e28b45108221a0a2179202ac04107120b9c35b8055086e28b202ac2e7017e0e246ae823f1a8e10dc16740418712357402c80051746010402a8d4b047e092c12a8d471a8a353402281d5005a0f9c1f883f329da0cb432386d7045a1bec4a740558082041c05c8d4300b2035c06590591816413c6a482dd1a8e01dc0e6887f1a9e015469f818b068a355c11090091775010606b82811a8e01046a580cb209d01061408d47008202e46a18a5d0172350c171822906a60f62140c0b91a860a046ad833f1a9e17241408d5b0172350c0c684c3020e016406b80cb20b22ed46a4433f89860e246ae80b91a86035c5ce8d4b05ba302a140c1070172350c14080a70316061c6a783671a810a061c48d5d0172350c19f8d4b07aa353c6078280867f041c02c80d7019641646058d4905ba353c1e0833f068a353408c8d3e87831e6c3d087ef0f3a205400280d70f3e0f046a0838702b215ec2c98d55097a2edc44b4389885a18ec6a589df071234fc6ab80b91a862f841b6c4b30312146c1b6800f1a6118ee6af844f1aa2355c05c8d430892354c1b486a11ab6013c6aa438997d6046c6ac84491aa6355c2278d5107c20e246ad8515084e16fe40389ce8713355c05c84491aa6350c3508d550712352c227804e88d3350c06b818d030e356c6a084c71812164c2ec442d8892354a1c4c0b91a8604641ec436d8312146c0c2431f89664202167cd4b098a357c6aa822b03aa07746a28d4904961f1a127c0fd1ab612d48fc8d45006a03fc6ae82510203438403440ff82021aa207ec0d70992093c2648ba31a960b3c21e85110a6e0c7c69f80ff0e761da407e434385c60b7c6a78d491abe065403b8bba81fb08b4115833d05c603f40ca8d4e859f0f7c1f383ef1aa2355425891fd1a9246fc6af424fa09e083699991f91a8a00d40668d431aae01440588c21041a353412680690e7e08ac8fe8c1b1a922fd460c8c1e841b0cf41ab83531a7e2f246a740ab8e761ebc1068d4f049e34fc1ab81150156062c6a1424f8e761ebc1068d4f0ed202cc5d1819501560cf41ac834f01fa144428d8bbe815702c4055823118364724234420d816247c46a280d706a608c479081c7182e352209ec23d20e103e626082cb01f2352403b83431ab23f8c89d8d4f06ae34fc28d81951a6103e68fe834281c317dc31440dd80b24bd2055c0511e424c3c6a48d4500ee0b3c7f4406f85b601bc6a9822b0c5a357c607912880df0b6c114836306a635341ae822b0df218b402e800517461aa48818d5d00de32ec0168259005e01943a1886d0cb5019e34882c0804306348f4400580ce354c5cb8d5f01f2356c09e80ab00ce354c0028d3f041a034406b836d1a9600846a18189110e32ec60584c71aaa01e47f8402181ba04f407c8d5b00420db46a580ab01c2351c10680671aa618d405c91dd1976131c4b48d91046e35544078d4510aa0a7412786a681bb019c6a980e11a8e18d405580051a7e083406e81890b7e) (q (ReplayFast.packedGroup 6 0x2162010c055015603346a18d5700c604f46a9852d0a6e4c846ad80ff0a22010465d80510c5a16dc6aa80210426085c4fa413d81fe201c03185111b22357a09bc0ff100e015405580630a2202c40208cbb1746083431692830a6607346a940ff80c601540208cbb015603fc6a3820d0dee1cec0568005174643147e98d451aa23eec0ea836107d903fe39d80ab1aae018c2888041197603dc1228237048235746a28d4d1fa635444a38d4908820b346a984b320aa26e44c640ab80c603fc6a985371ab6010465d8d4b0156351c09e88271132355a07fcd4b01fe02ae031805501622e8c08580ab1aa614cc29d92828157018c0858d4b00aa02c40208cbb01561ceca858bc68157018c0858d4b0a22015405880411976201c09b811d124235646a282492a1602ac31681cd972e10aa09bc80700c6042c28881371ab6015405881cd0c5a08ba0e6c4bf100e10aa09bc0630a2201540588041000a2e8c298853921863ecc8e4823109663052031c00501ae044409b8d4b00c6351c1b1835710a6353a031c0631aa62f7409b8d4b058e010465d823d00c6354c5f58726826f018c6a9800501ae04445f5833d008232ec09b8d4f06c60d546a38d4d048201ac39d8fdd17ba087209bc0631aa6001406b811117d60cf409b8d4717ba01540208cbb05a643e46a280cd1a86062c028912908c635446ae89470512352209bc055019a350c00280d702220d5c1e98d4c80c7018c08b811d1a86353409b83d31a9d04de00280d700c6010465d811117d610fc08b8bfd1aaa11146ae846906c6134c6a340639aae357c09b8d4b0596018a09bc0411976001406b811100aa02cc0568ba3019a04c41ad8351180a4eec881873b044a00b4017806480c7010465d800501ae04445f5805501662e8c17380cf022a3534129806b0e76204c37a83d10d56353c316835f277501566ab8beb00aa351c0318041197604f441384d0821b00dc03441078312350a07fc2651a8d03e65d38d5e817301447f240558172357c0318d57096e0b7c6a4807705c6353c161805d008232ec00280d7044235140ea80ff01f2354c02a8d5b01fa18b421c8227022234fc0ca8c2a80ab010465d8051000a06640ef8859005e208c02a40f9896e010465d8a111aba041c316913b01f22f9ca5b40f9a276075402e8041197600140178037005a3544206844b1fc2082c07c8bd0820f28446ae8107021903fe0208cbb00c602e416182df1a9208846a281d51aae01dc02e80051746095c1298d5d1a9a04dc6a9824f039a190407f4137808232ec321813701fa356a127cd51008232ec03182531a9a02e416f8d4905c608846a28d57084a0f8422a824f22760d6438e424f808232ec028862d110a04747ff83431a7d088601a824900d21d0c3e5804e839b01740208cbb000a2e8c12482531a8a35340ea913b06b203fe026861f21420fb205ccd5700ba018c17380d70172357406081cd059e03fc6a941cd9aba073421b8d52839b018c07fca111abd02e603180b91aa612cc07f862d1abe0b2c5e586aa821b010465d8069005e001c01b8035110a35446a2880f0c3e07543e58209050e0bb2083c4b321c103fe03182e7008232ec8f88d45006a092403487430f962f6c6af404f858a013a05cc64301fd018e0208cbb1a9602e46ae810d1aae018c6a382db0c86093a031cd570f2e352c08381cd1a920b346ab804119760144031807720064024936833d0eba215c110810d00be001406b80c105ba353c1a28d3f0222144429b8f2f1ab5018e11080411976018c1208d4d1a96043402f80d7235a2632110c1cd1a920b340208cbb00c609046a68d4b021a041c02884af099213146ad8d551abe485c5ef81971a7d07360208cbb00c608dc6a282551a95018e6a5810d00be041c06b80631a9a088482c81cd095e13242628d451ab635546af81c900f24a5416a8fc704b2227a110c0631a9a355c6a5810d00be041c0208cbb00a2035c6a48077059a1e6c8048fc70442030425784c90eb6356c12ccbdf24ee34fa110cd4900ee010465d805105ba357c6a7898d1775018e0318d45039a35246a581070f363f7439d8041174a32ea0e6cd571a96043402f80b91aba010465d80d720b2251c2628d511aaa00f601b803c80c7352c08380630e763f7494a8d5e80c701040318cba821b08846a98107017235740208cbb01ae355c25982811aaa41047ff8827021a35248278d47099e357c8e782d504b2251c11b8d44821b0a046aa8d531aae088406b810d020e010465d9041101e3f1c4048fef039a0b343cd8733048235346af898d0cae0b7481542819aa6355c2598041197608840838051000a035c8278d4705020ab46a482cd0e4e090417d8d4d05ba357c6a7898d17ea3ffc804842b1126144419e834517990ab616c82fa85132fd4804926c8503088406b904f1a8e354c0208cbb017235746af8d5705aa09641208d4d046e35143578ba304aa35243a98d5b05021c5c1568331040e3ee4a4c861f095a45e2140c04119760b5412c82371a8a09546a487531ab612cc083957b2252354212ac2d9255908866a981070172357405f82550e221c544b482fb1abe355c1108d470cca55b2110c287095e010465d82d504b208dc6a2829d1a921d4c0e6822084b301042ce42559aa625a405f9313050e041c257804119762e8c6af8d570e2e) (ReplayFast.packedGroup 6 0x19762d38569245e53cc28446598d3a459231bc5ed0c6d19063208aa48c8f1b748c6464587964a1a320ca9b154d0c8e2718323213918ee07381648c4f1bdc2a1460d8ba618342cc85950c2b06947a4460181821744300860d8e223172300c5990b2a443c36686d126861c8c8cb86888b93174438d45c38bfa180414245b7882a29ea2cec873220514ee334853a864f0c0c193454d875e05247b7453b8d26189229cc2e304610cce19986cf0e0914d609a838e8a6717b410f44d38d1e49fa070c68d01c1133e183888a895310942a144698966133a231c03b080a53bc040442d83e221743e886bd0c1d104e1c091fe87e73bbc75582331dad0bb64408384847308e417643f18bda1b8c36043d9860618521e9c6f11f4d0f4620a948482af05440ab81a70b290f0669a848d1a650e266b28e1e86d30b8c8604367818a026a1b2c66b26510956065825486c30324929435b8de21c7a1a8c1a905c60f3a1a7c1b50f1a424a1a2c0d50ec106060248180868724e40ff80a8867f13c42778f368487158c3ac42398472090c68d42ed8472346c12082351a190b7e34792ca850700ac4c3828285ab11d486842d385a60b5467f82371cd90b56124823319f90b4e7328cfb047a398a167c39f11a90a26013801b04110a069ec860e84cb06b491c42598d2209d41d682be849f1a5479642258406013a110c4012929087e200860c843b17f400f801d0ca208a4a7480bf2395086e1da817c843348843084217808a04b2109c30906fa5052106c1ef2489077e1d8917a839b12b425583e9090d07260fe804e835f070c88c4137898e476a083c1a7278103fe0d3815881fb3e9c7c540f98b4603ca07bc29120d20c82079c6df28dd035e2098d868157105c28586d114f502a634d862880df1d8c076406383fa0ce202ac3af0dba441a020c69d244900be25a819910b1008624d9360801b012ca2340058d921c5a001c005067a02a46a38003183a2a02002c00300c6000c63180f31a9e02a46a3800d004234fc0208cbb00de015400280d703ba02ac6a0902f005e00d46a28fe3053a52ca079cc03000502ae1cf91df232a05642d2852a815331dc0014067870a1bfc094400d800631fc001800d1806353a006c0030152010465d806706a6003445f8d4c80df000c02a80cd00c7277c6a5400397d6000a006c0550162075411586f9015a010465d800517460d4c1ae8d4d07da094c6a8806f1a95000e02a80ad008232ec0028ba3001a018c6a3800300ce0d4c1ae83651a9a094c1268d4b1a8a075409b806f1aa1019e0108d3f00aa02c40208cbb045208bc7de8d45049209446a58d5d019a190c6a18d5301e6221a027c30b28a9000e0108d3f0006041c00180f70e861f2c39d8807004234fc0c78d41001a018c6a380ab01fe352c00280f906ba0d9407e8d53035e35140278d4903ba0e7c8ef9195231e170c03341af80aa472405880ad000a2e8c0ea81371aa206bc18f40fd80aa47240108d3f032e356c0c78d41008232ec5d180fd226e191a07cc055000603dc39d87af004234fc0c78d41001a018c6a380ab01fe352c05880d7232e352407c8fbd1a8903e60e58c16800700340318d470156008469f8041197601447f38003006a1cc46a2833d039902ae0108d3f00aa02c40208cbb01ae01dc03a809f0002002c6a48d4100d20e7c39d8769211e3fda031c0411976035c0558d4503920154058800d00c603e439d8fdd04320cf43d781df1a96305c6a4821b004234fc10691972512063c6a040f980c603da055c1df1a96018c00680411976083405580f70e761d147ee882d042603e46a9421380aa008469f81891a8647240cb8d5b031e350403180b3015a010465d8005174644dc10986a51aa1084e02683e7005a071c7ab821b0a6a18b484640ab80c602aa106c0211a7e010465d807700ea027c6a48d4125f61e8a0efc063001a008469f8055008232ec0668d4303121e8c19e80ff00ee01d458940ff804234fc02a80cd1a860624055c041017232ea031c00d004234fc02a80b30162010465d8051047a197411b8d4b1aba35140668d571a860624031885920061cec7ff8fd30156354400380030e62085444284411aa5018e0108d3f00aa03346a1818900ee01d45d98062815701040328cba801b008469f8041197601446a78195001a352c07f8d47068a4b3412290f91aba02ac6a240ff801a352c07f8d4f008232ec7dd8d45006a008469f819500a253a46a4907917e9003607f804119760034124823d041a35140ea8d46801b010465d80211a7e353c0ca800d259a351a006c0ff008232ec00680351a8a07360ea8055016208a2006c0211a7e353c0ca8041197601447f380ff1a9e008469f8055016201dc000800d1a9207346a281d7041a077c39d8fdd042624846a34213868a0862106c0550162010465d823d0452351a0efc04100d232ea0e6c0ff004234fc6a78041197609240e68d47068a230a0e6cc8701ff03fc6a7413d8bbe087a07fc0ff1aad04de0ea83ec81ff010465d80211a7e0cf45e440ab80c62164398873b21b5018e0108d3f008232ec03b800b1a923fdc4a38f5f1aa21d047e9402180c6042c055806300aa010465d80211a8e083437b81368043015405580cd1a86018c09e8d530a6e356c0c68d57096a14b40208cbb264203fc02880210872288456185870422)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x7547f0820b07620cd21a0d47d0206106a0c4c79903aa51f4095861b0c4221dc20d8359281503ee0c4834101f601140ea80590d6e17fc1b691fd28fa1afca4c841b020638947138e1b0cea2dea2ffcfbd247244ea24cc61b271d0d060ea804507d217fca748229227602fc1a08fe1041654ec1d884810936126415e434187d20d022ffc3e903aa01141b691fd045602fca3e8341882a52642404189a3f20db47dd40fb889a110c078818901f653a47dd8fbd22763c9c31385ff1e2239dc7018f151dc23bfc08f80d3096e065477c8341119517fe35b862d00a6192425985ff0ee6146c2158fff0e0e37c41ff8e008e0f555473a811f0e0e2d0a3b9ce791c163c1408f911b1df917fe25987731fe620442ff851b085519267048f1b1e063c7428d95550982309207dc44d088601140ea8059067a03ec7048f1b1e22146caa6947d0ee6103420a8811294e3c5ca2389bd250a526446f822a81f70cf4226844303aa011402c836d23fa08aca1c80bf28fa103420a94990836120406880fb1e2a3b8477f84b7032a232a07dc64901f63fdc28d81951e09192625980530ee63fcc40885ff0a36529c77183ff1e0117fe0298ee707fe3c120c4c44d0886285c50c818906da47f20c4c443089a285c50c818923e20db637c844d08860114942889d0c923f84388869d0da217fc28484228313110c2268a1714320cf40c481b101e2011402c82c305c60b6c5078a0914220db40698f191e263b9c78284b9119528660ea8fbb04523ef41618a0f06da0f54782436d86da0f5477f4a178312113422181d51c123c6c78880d30a36285ca7482291dca0b0c03b8ff109823c7250bc4431e22113478d851b1c1237843b98811294e3c5c0d880f1008a0164508c1d5288e0c541f4879928fa04ac30d841506b226f436b949909e24d82507ceed1de60db477a489d913a0754022947c941338047058e091c0637ec164836c913b4a14221923a8bc707540228059075a23a47ac820b005217e434d889c85f3033417c45c18b3e13a490086ed0b82178c2a049ff8bd206842f049f5a1de11524f1c3810dde48fa250c4a12281277e05e847e819f070c06749cfa62a1c824e1c6910c0a27061398682937b53a48fe86f9283e4a7c8c78485195626e60a784f101c5268603a9034931b06941ce95708c2317b40f78610930f19bca15497f8dba42224accf0f1dbe19d47844047808e108a490c6cd0d96165c3888682918f171492f460188f61802449c4c122511f7e078812c85030bac0f682808e8f23546f785088def12ac98484a483670ed44eb83b5036627341f8c66b221506ce1da803b13761bdc4e881b3136a135c1d8899f075a269c18183f10fb216f44c246f7876a275c1ecc713072506ce0d983d90e2a50ea1ecc3b513ae0ec41da899f130a0dec1fd83ad134e1c4c20b89cd0d6207bc32983d88c770f2c91c46118caa18422dec37b259114ee2b780d683670ed44e3403b876a408401d89c72042504401d88c707620eb457193850e2a06cc49043d7826a403c3e787d70fc21e1c80683d71f5906ce5a5813509ea039ca3888d10f9e2b247c987e10df6256201dd41120420ed438a83ad0dee4f4c463828700762d1456e8a17137a2c341bd94710f9e1f6c4298413157900ee38a93d300764f34570403b807626cc4e184d90606104c4d086e512fe214c3ee87d1111629042f585ed03d2270429d89c4807704d401d8b1508262acca4887e514121f7c429403b826a144426c80e7112618eca3881b30f9e1f5c7c98787106a45242c0816909fe12ec247803b010616f44278746918f0ec44639021152d257e09a8894918f4f34463494f912a407c42941cd8e2a1c4c0e646f7a0420ec49e886f71531239e0d381548def239c37b48d1a3ca3e7c44a46f7a0424f441d89385129e4084a0893d111a21bdc1d68ae3201e1f3c7c987e112b204d45a54959a01a0ee45a5938b2411253e81093d111a21c540738921a2de2c6a473c71522dd23461da9021138e220433189c4918f40841d88a98917f043c071489f87ce1fba2f1c1150bc518ee09a94711f0a18ea44ec5fb2589225e09a84d9071f52ec1c7489587760e3a449c37323fd221e181820c90ff0c0c92248778da60c54962486fa2820ada435c6cf0d921b54437459b81b631820abc1570b351af626986bc84871bdc1214779830e1de2343c3ad0d0d214e1bc8ddc8acb1594a8848518d161ad23d0c23d0f4120ae2458b468d43169c35048178ade1a921b0c05906c1202e25990b881f31a7407c435186c60d423f9c2a712b1018e1d88062881f16b420747f18bfa54923f7c5592a391fb628a94ae8f9b0574a5247cb8aaa45d23e3c6951f451f163798b668f731a2c89647b580e635c20d1c1a31f811e962d3943a8f4701647d446eb8dd647b23d0c2e722291e7e36f925a8f3b1a2ca29476d8b521db20a1c5a502851e6e2e991228f2f081c10581d72a2d1e3606291408ef7031498241078b26041a3bbc18f2a091dbe2d485e88eb70a2ca83475980a606543ad47578b263d523a9c199243115a62d385690bc11cc62d4869920f91cb6171822e8e57173c2d092f723ce239a393c6ed299d1b0634b95388d7b1af418b46418c822a5235ec69d24fd1abe37295228d5b1a4c33586b88d531174846845a8d4b106428546a18ad21422344d22f0221) (ReplayFast.packedGroup 6 0x1a5423a8601166e183499e4b378d2a11d416a82df03ca1b2c5534b2f81362c5606386b48c03006405f80b3017a1802589c7210e361b3436586f50b2e465ca3c4b0d8b8a456c49987210d9a1bd4a3c919729a92c26887859895ef425444a4add80321a542e6933c958704d44a745bd8b7a48849014abd83ae51e2559c6cf0da60c3438e8f7d28f10a161428aa785c21c72552ce29152b005c540c6950d6929de2d486950a0217a423580c520f61bdc00f8f5485270a4c9094a5fa40607b417582938526219252ec0191f4e4cf2510c2e103ca25aca7d4903a1a2240ca3c47b98032497c91c81ad0de21a2c2fe87b92a1e549c2a291b728ca0bc435a4a1f8d1617f43dc95270a8a11fc015926694331b2c38e497588c2100426c89750ca64a9c2a484fb105e3e4c9db857e92eb4edc39c496d804e4efa4b5c6cd10ee1c6a4b3c5452a69258637185ed212900161d68004813b0274924804901c1257618c8105137125564aa839f29ad255634784750d0925461d792aa927b00641ac94bf005924ce365915a92471b5c48cc01920d924462d1906a921b041c34049038c06531a47fc5cf0a81235e00c8dc912da09c41ac48d38d2a3d1a45bc35329d1228e1cf8154855b033415643c18782331a326c69512fd0c9618083248c4708cc5c44611a30a0c5a22cc6910d05109e6f38cd7047a37a2102cdeb19ba08dc6f440dd9a1202de7418eb70492345205ac07d053502b632a92b680bf1954960405d8daa4c8a02dc5a122f9016611b8e14804b12cc213402390ba496200cca1f01ba016c1c088d70032037402d837d0702017c02c845507f6008c48189610c2241d443289190fb216f2011c0b501ba016c1c0896a8033037402d8381003219ac4ba401981ba016c1c088d7004607a400c402388b202dc056805d00b20f4469682fb004a254200cc0dd00b60e0422c8933016a25ac1be890306e6006401182050c461b442f58955127a1b8c26b9075210e2462311c69b00b603741be838108b20dcc02f80590c460feca398903127a193441b87d91fb241d448c464d9266017c02c8f770a92116a05ac0dd00b64ac41c0897480b7016c45180b514ba19ac22c8932816b016c45180b5268224ca05ac05b01ba116433688b70709016e32688a301ba0064011820b254608241c1893300b625d405a80ad0d2e191ca9c81c488b3017c02c856f08b1193632688a311a6193402dc05900b615bc09448d380b6016449985790251193632689230c9a259c50c80dd016a02b40e28911121a19340919171116e0e14469895d11fe07bc2f6892f86024902488c64d114624ba326c8a30c9a2974499464d8ade286405b80b5015a016c02c8911009e04a41e781c50c9a51a250cd1f512a123b633392a6916f03741c189749147228c45b88a32aee254245bc1bf12a1228e47684f5121a037450c89750af20e0c4518a21116e039c47f4a21803203741c180b7015a0bec02e80590046234c10a8ce519b219b4124820b1bcd228e05b80ad05f601744518deb042a234a451ca2100ba016445182151a1e3ae4019854f1082410a510c05f00ba016c52f8a211145297e02f805b1bf2372c28d8df49443085470a8eb50a363ae250cc8ed12ce248e4a893d712e923b652e8a2114ba2864486805f00b6016449191d31222235c10a8a1f0252235c36f8961016e02d4056805d038a40e41278a1125460eac4768919079e07b41dd8e7e94bb03741c1891094434ac44b540258aea009250cca19143f15d44a84a19891213d4012c05f00b2116c33580249223037402f8059070a15e450c490d922225442ba805f00b2243450cc66f08b5255602f805b0ac6517206ec9550aea03724aad23512a908ee11d8d02942f3a6c73e86351d3d284634b80f2941f092468c4a098756093a002c691000a415a4f6c4e31e5121ae170886a8adb19b42b687009393195478f494d8d961b342b6894c937b1a4c3348571230502ae2b780aa91bf27244f647c38f8637320afc8df02c2057c6f148df800605746c547c39b02058c0ae8d6c85271f0c14948cb80fa000a0c2c3c50e39003e698800f0309227603980791af121de2c784c728791aae25b82cb0d550106020913b0bff07542ff4773875a0e82383c8670c7119261758a6e8c4312c424684cd2032020a24cc07700e601e46d643e187c203ea1aed3b324f9066e55d837914290106020923881f7015c2609000808307540208499033601147f18fbd06ba03ea2ffd439250d126624c913b0dea075424c94390e39178e014893a893312640ea80450cc251f224ccfbd24710e2636b835989e213bc016434195960de4515422995aa0eec575419b808a082c2fa94ec831335941c48d670922388a07dc359066a1c4c91d4041889e03ec02281d500b20d04020930b227650e435b86bf2a1a1034a0f8189023e066a0c4c1d500b2113c07d804122761afc98586b72a1a106c0229439068211340c494610e3901062278443008a08a4020436da80a2aa2114c1d5250a3f84a3d820a8083113c22180450f3201647938ddb26c6113ca748fbd008a0db47f085e303aa08a47dd8341008a082c1d88443089e376c05d8f27089a038c24c90630d3a0af424d80bb0932418c02080f902a91266a46917f02a90db6221844f09310d06227844303aa011402c8119068244ec6ed849906b3)) (q (ReplayFast.packedGroup 6 0x10de21b85fd2395387ea7184529c13440c2a14b01891a18d45804d2d9c1228c266cc6df26aa408c6964cd799ae08cc66c4e1ba9d25262317c62f0c6218cc77d462f9d8218bc7664dbf8c0a08226ded31d1a5724643414d0b842a353a507ca0f1a56342c11e8e96941f3ae45078e869b57129c2d9428d9cfa368c1468eae84a736ac6de86751b7d0906129824d048239ea70ac0330062000a705c6d50a15382650384611439380e1318a528f4f1e9c12f45e595ba179207ec5a917c21bd432280fc9c031bd48ad4dfb88d614026fcc1e905310ef62ba83bc91ff13a437988fe9beb00ec34a86f30f8a352457c88a12abe03026f8c6db27f537be9a4853e9bd71e3416043bd837e16ac1d9912b077a05f217ec5f505f91cc68cb87208b371b3c2cd871c877b517c9fb43498d3215d497f84150e623d1ca71873708a903d61de80f5069106ee2d3856b03763796227850e9bc72b742804de18de2253436b4ddda9c611520ddc56b264604c409684e7037604426edc5ef1f95373e5b58dcd8d2619ac35843d18cd60f42031c1ff082e018a6e5c1ef155d305e1758a5697c73d549a8498da6661ad2163c23d058d23a67de94e911d1175e2cf8a108bab3e049aa43438bae1752054cb8104e24a6a031c3b1249a0d0c05486d300c5170618c8be287870f0c60b44d38b62134a2aec55d0b810fd626383f4929b1b3c4c648a3834a228a44ec66d12990be616e82f890d701d444e459b873621aa1afc35f0b35372625891be9b8f0b2c8664dc383ae52ca191c6dd064531f60c690ec87eb0fd463e44a3818a128a5dbcbb728ed36ce34b86469b2340845b54d8b9e5a2daa4c6c6d5131a5352641c6f117a2320a5d9c55316d5103e36a840f261a2eca6c1c3c91b030f1c0604d798792501c1ad4d718832339217ec6f107110abe15782fc9adb27b47b24d67a0ba53d2555c301155535962e689429abf15548b942c7858e3fe25d2c30b1749357620c850e8577175c15d4d5b86322e926acc45b08ba10cc2114d578b9a35560dd9118974b228414e813e82970eb4014801b17962e94136814b0181354e1d88d529953194c6544d5383fe351419c45418de6030487585d70a8135462a0843f0a8d353e6e78de51b0638aa6a6c5cf0e35352e21784ca9a930f24a944d478b461e6a6a2c6d3061a0c3c53dc41b14f5350e26c92108863158c2184d41829e4f3a4dcc31913711d4e1d98bb3066906a60d681a90a7d130e26187529a7f300c69ac2dd0d6d1aee35d86129a6710dc2ec4c15860e30524bfc69d12fd26362e2898d0e3d2f8e0a58be29a631b6c34c8f2c97cf456c5f34d2d89da2e0a68fc2630f9e1f8491b838c82af167c0ab4d1b8c8a1bd42d38be10ad603f268cc5cb01813456877871a9a1b0f3481b42dba3fa0b6a0c1c049030533fe7d38c0299fb30945b542db84560b6c15c4ce5970251a2666d1fd0d05332e8bc9350998f02cc05e81c497c31bd41e68be09977194ca154cb19f02506a655c59f0e2d32a645086b8990f00ac00f820883cb07943424c8397021b5a63fc6dd0dad31de09483550261318e1fd8f7698bf0f2c0604c378e161ae2617c6530182412c35b441f8b5a14242d68b81083e143a615c2b918320af2614c7110bd1309e2d581c10bd130961e9863b18052926524900e980715d44ff8c0298470c54a314ba98aea18321aecba906b92ad61d68ab4947707a451d4c218616072482b81451689307e26c8a9f201d11f623e8680983b509c2f2417f876a024c2d8817e98371a5479840f38b5203ca1c8c30704c60e4260cc0490415305e18881ab034e32a41b84bd98ae22f62510c68b14421c72486c68b223a1c7439086cf0d9624341d14c1584c619ea527c13509be293a1c8c46109be04d41c88584981f169c2b58c0da8d21b3460446118d821842604c9ff1811184636e85af0c21302657c80fc980f13549914add8b962b72602ca77049d293e527920e8c230ebc3084a219442240a524c135149119e642d88710cf1300e7c480c097fb16d41c74bf789be04d42da8f9697eb02c47a04bf18e42067c98a45d58baa03025f7c5af22fe1424273941697d73d5c10543c187823334245849119952fa62e6872097cf4fa40ac8be18b9a1c7a5efc2b9057e031c17d4bdd8b5e15ac9324bdb82a60a24027460d8b5618324e4c5ed050301f414047ad83da480c17588650f5a27225ecc3831e892f5e1ca890292eb25d43204019803246a21c4c01907110d6600c835886bb00641ae433f80320cfa1a1c019068504de00c813697a3006498b40fd803203f2006c01900190fb600c83ec9273006449c4bcd80324a925e5c0191eb12f2600c9458978f00649a24bc180324faa5dfc01928612eee00c9446976f0064a174bb5803250625d9c01928452ea600c941e974f00649c94ba580324e825d1c0192631106e00c841a973b00649294b97803241625c7c01923b92e2e00c91b69713006468f48a1803222825c2c0192289070600c81c09707006479b40c180320302016c01900592e0600c8f2496c309d45b04b7fa2ae09d436986cb21a23d94083871a96cf16348684a098dbe28225b0c9030e35157e00c86f30f8a171c873855f15f20f2406081c30bcd2d6e374900a96b30e0c9184b478c06408a079c69d01e52d1648c91568c1b00649f644d38cb2134c9f346018032) (q (ReplayFast.packedGroup 6 0x3b8c73a846f2395055e0dd815712420a040abc1bb025625341968f0306623c7c19b82eb0c2a07b41498156865b04ac4a681bb061a1b4c36786d515663b8c19689610b4e4c8c2868dd309ca0134a90432d837604ac5598671129a3c720ddc12b03760cb41978d311b9d0cb634c86d3232506ee09581bb1a8a2daa140c12b15662daa0ddc12b129a0a041c8937f02560cb44a68ab303750e460958391129a0a021c8c6d30d1a3ae4070436183f629ea19bcad31e622752159c5f70b6d0a066e68eee83cf3c5c4da41bb9466291451982f503760de456a41bb85d636c4583807d13ad055e57389a713922b5a095c1e7066a0cdc38987150256055c5b5892105122af45898dbd0ba601140888f41024d055e0f3815707e20cd20abcb6b0257079c19a833702560a2415981570376456c75a946683771b7c770885c82af079c19a833702560acc64382890e2a1c4c0dd85c5161a4e042cc81568377079c19a833702560acc7708f1f0722442c32981bb16123c941408f2085671c544ef836105121c5438985750eda39dc4ff85e105661bdc08885cb042e36f489e43618e2a277c7778671190e1c4c52391630aea117471280451b7e1a02095c1e7066a0fc409543318722279a095c1e7066e0cd41a4812b0e2a277c777412b84060cc41a491711b7617dc38a87131b8615d4014847913fe0444095812d29320d8471387208663171419f873083cf079c6b88f2f1e6e0cc459b892194ca248451243319e6e079c6b88a2506622994490cae314be2da2198c1e71ae23cbc79b868b1e723d0c0f08b2f06620ce438a8b13020e342a198c68b0dbe0cc46de9185003a16342c487210e363df449041e1845a53a40f094789e871a2c7a0cbf51e773e3c35a4f398d16434434086cb154d3cde6e68f2e94f724e453d494f95922d944a78ae29e5f079c6b88b6a9e3329945648b651b422bf2787c59f0b8a519c09185e09ae3167c4efc5c52075079e78c8f2f03ce293c4ef4a5f96ca297c5af4a4f8d2a1ad44b48fd70bb21c8416e931493bf1b7c13e8a4f16bd09f63458a210d9651e434089df0e42131ca6385d9005602ec13e41e79e5e3c6436f8ee103ce21762ba8c0483cf3c647978ee11e3e0e440f38b091e4a3c8414086158caa3c3a140c5ef03da0bac149828115ad079e78c8f2f1dc23c7c1c882eb06e651a42b585a71e361b34368850f0ca62a9c38d931b1ae206c438e83b906d2079c0f483dd0fee21743f186149dc31a2c7708a198b521ad44b4876d180643f450c944c9dc31a2c36f8a210d963b84a3c931d06721e7435a8e7705e53c867908ae8872328745188985142a27ec5018391140d3c867908ad29e6b04440944f319e422ba2797cdcd1e313c964df89ad1376269c4e889a513aa2c5c23086e318293c865aa8ac316ed3c7e52289e69e3b258478dd4690ad6169c366871b0b9617a408f86a8948f1c4ca34896b8da225ac3404a45948a29ac52389911586296a78ccb5714662de45758ad51586275a6d0c21500fa368278bcb11156e2c945068ac315b13bb62ba811f08a936f61448dbc9d6b42f477647318e62526260ac5f11829293e5328b3515c62d2c5b489c7149e2bf2685ca2515922d9468589c6957b1b7c75a8289157a1ad47fd91d9095a01346954eb58bee3c5a6e1d499298e370c3904abd94423ad43658abc89cb13946434f17a8f21e748eb414d8792053278acad516862dec5948535060e135c37385ef21293b9ea9d925f247209bc7734f019d122daa686c6f51a192c265728b6f16422b2c7808b71269a1b94183920492c32de45a18aeb16522dcc56a853509ae258229ac9d715d608a456a853516ad185678486152322273230acf0923222b94565895f169d166658486150b313c4e9a684fe9b171a746c54aa7954e3b5a788d18516d53c3e57389d1167e2d4c5678b03072229aa784cae713a22d4c4af8ace9c47388c5834e278b6a389a782c5491df72d7c77e8efb10c62c6c41a8f7716693c067808aca9e072bfc5b88ae5139a2b2c5a78a6907222cea780cb7115ca4b7c5344dd386761c4c34145d589da17526bacd751ba6000a77fc5a512ca05241d394cb04e20e224b0c30712c13b962e281470daa1b3c7724efd95fa100458d4efb8c2647442f68b768a7314e438e4ef98802298277ac6cb28f13bce2ef871a9ddf2dec5838ad5168629bc4eb8b5707222baa776c6cd29a93b9e2e683ce841f083c38e4ee597ce5352771cf7d0e39389e1148e269dc3007c3658eb718ba1a0c4ef87209dbf1a0c342860308fd39160aa81a51c891cc638a87310b2d277e7be82e1079e00ac4ef447988f21a0276bc71d21821c6a75cc6cf0d022534a7f871a9d6f531c3404eab89c21564755428392320a0c016447d923211f40164eb58d16288435a86cb289651e2755d4c11f5537766ee84a49d431004ab04e978de2497c1b4871c9d171bcca088a2194421c6a49ec5c50b3e38ec49e4e898d1e3cb2743c5fd26b139fe05d827f1cf139ee200932b043d39e61d081a5074d39de2ba87151f11380e5938e0315b10fe636686cb07f139d63018283850611ca736d40723a93996aa382b880bb15ac02e4e638d1e1a0271dc59f26b938be3478f4680bb017419a4e2b887a115244bc8971695389e5948ad513ae2d5c44b8aea88e711cc86c4e258a8a114a711c4011651) (ReplayFast.packedGroup 6 0x15bca66840b089e00b42e080ef1c7e4494976812881df1a5c35a406381560cdcaa4805d066e303c05583b325ba073434b804f03ee07a418581df257e07241d5831d0ca615d4736840f00c610cc22480ef085e09ca077c3b31ed215d496e869703d20dcc143802d21de10f412a80d10d6a1c8425781b1022a0b9ca16829d224a0ee424c813301de27344df89ad136a3be44ea40ef87ba1fdc3fc87f50f021ea40b3816504be096c01c80511106432c0e781890e761cf43a287251f9a20b407784d107fa3c1c7858f0d0a2e2cb2219c6971dda44642e58273974a1ad2031ca3100c628344c28a1d140e28ac73d840104e60584530440fa0c6054c89286b4876709d477a8b60866f2dac19b805d061602ac0ef8671257e0eac1d98575081e10cc014842f27b601c46c18e6d25d110ce2ba845d21de047c88c440f8aea114a1d9c30b03be0eac831829307ce0ecc9ab43f1827e054a1d9c575257e0c2c1d5826d08b6047c0388e6d1a32446219bc05d015609f602781f7039233945b5425593ea4462055c27d00ba013c19b8255015616ca1d8ccc71e950cde18583ab0dbe489c8c2830d1ee6075c196ce7f17b5095602e804f04fa0c2c1d583b11fae095419b8f7284ab01741d88969009e1a2c12a832c876321441d886ad06190ec61d5804f06163dcc0eb8e7f066f37345ed40ab80ba09f419b80ab06190cde02e827d181e0cdc7eb8e3f009e4dfc89d83ab03ae4e344868391873e342a19bc05d181e0cdc027913b26fe29944e382eb1e31095612a86b1128e3734643843d06cb15d422a433780ba013c13e89e7130a281c03e8a25181e0cdc6e6830c866f279c51781e906160eac13082990f7a217c6e68575190e4c741498a2b008a24a422e432da9320c320a1c14314650c3618583ab074e39e45ed42af95f233fa13ec05d009e4dfc89d82f5146629bc4eb8b0715aa2de41758da0828729bc56a8b7905d6085475d405f9eae443202ec05d00be16940a18a1116d6017402f85a507661b7c0df8ee522560ad419c414380be01741d98143061a09f41578b6b124248e41e782dd065a1ada197cb691dfa2562196c921061f19945b542af861a017c02e83b30b4a4e7213ec30d00be01741d985a50dbe3c420ddccd9067105f602482ae80bf017436f832d183606ec0be869725aa1b041c98a2515c62d7c57e8b1b16ca100402f885b0fb6214c564417d837601741968c1b04fa0c3c378925f24722a9c0be93b5035a0f3c16e8b6915fa2d2c2308a2515c629941758eda861f09f418681bb124109f60dd805d065a306c36f827d15663b820ddc32d00ba0ecc34981bb03be07fc367832f0b360ae41778ed68377017436f832d18360ecc34993fb04fa489c2d7865f16362da457e8b4b09b211845648ae316ca06ec60a8a6484fb3a2c13e417d87661b7c2d581bf225605f45f3830f06720ad4144432d96d60c368fa805c81e734c45b5405d80ba1bcc6a680f3061a497c2da805d204248e419683b91636271c564889715c50cb68b7871107250c3602e902106190cae16e86b4850b078c1424293a2c60ce2139ca2b140e34b49c140f381e62daa095c26108be42b2079d02100bb017409580f324be48e40d681e7879e1a5c17786b481e72dac02e88c704e6017409580f315d63c5402e812b03ce2dca139c05d0dbe09cc3788aeb16ae2b544eb8b4304521c6c09a84df17f909ce27189331bc1098e19689af09be26c20f3c661259d03ce07983b10de21b7c2fe869124be44b4655923910ee259a0cdd4990cc253a4a61412b80ba04ac91c925f035a0f3c16e86650d6d04ae5b5805d0de2456c17a812b0de2083c7228a3314de2bac4eb8b7b16ae098c09a82eb1c91035e2b380d68257497c2e686f122b648e42fe8e97079e19441708433086d018e2f785f1144d017602e82730256018c0f38ac9025609cc02e806303ce066c07c830c8337354c57183bb0335079e0e680f30bae079c96e832b066e354c1498365159e2ab44d28ab11582195409a915127910d962f781cd06ca0fc4183839110f61f9478443f1880217bc5738adb15be085432a805f0a061ce442d85150e0d0e462f884cf0fba214a1b2cad7135a2c0c5618af4865728c451789fb1406261450e85f1060e04d457b406396d601741398d71039a4b74519833716f22b5457583070be221ec3f2853480bb04ac02e8a110b421a5c1d88647061901765b5812b00c619c409583b11e360172139c12b07621b7c348832b04e632ac1c88a110c020d941f883b915c62b240cdc1cd060e2d7c5128b1b15fa10045b285ed00be216c3ed86af0caa3f2c26b819a87e31c7439086cb28fd0d960ff8364872304ac13986df07621a44198ccab16d50cb626c84d7136d09ce139832b12c204ac197832d02550cbe36986cf1dae09bca3c432d87621a4435a82ef1dae1b2ca3c829d067109ce09585f708b209cc0ff80e103be0c3c20d432b82561a441d8951b02561b7c34883b1231a0c365718b4b144a271c09a894e85272d3c5158ae5139a2dbc5618aca8503145c1a541cd839a2aec3718ace839b1b943738b3e83772b243728b6482af2d043738ad2825706ec14089210502055c36f812b0d9e0c3c4a685a905263e9c1278c0506560734779873718390a4e095894d03762584095840f02ad0a06095830d0d9e055c3698e6308ea)))) (q (q (ReplayFast.packedGroup 6 0x4742a3413f80da050c031805d06160eac0a783a7074204fc97683c702a6006c0c087c514221a5c45080c1057a022c0be85590b65053e02e806d04e209d40a180630de60c2c36f804f03be0a9c0c087c5142249cc0a783ed09da041412185d4829f357c6d5406d8dbe017418580630de6066c27486d7075601b41d3814f0b9e060c02781af190e497c02f41af844a24e20cdc05d00da050c6e7830c83070174036806328220c2c1d58157061901b602e80630de62be4036914f009d01b602e8063030235243798af90f8a03040a1830b07561b7c13d804f02ae0a2410483ed00da1bcc38d868b0d6a38fc2b181290a6e11520c0c14316d5055e2fb81ba829b37bc29e414380ba157c03141418922122c6cc40f9930a281c03e89e681e74aec68982331a49018e02e830b07561b7c03180f3067205242d28965074e3dd40c0838906b24f7c9fa867f0d7a3bfc2a640f380c6050407c80f3257e0172079c05d0282050c34b8a1101e607f40fb806306160eac0a68157074e053c8ce858b0b1a00b40be82bd1a962e920bec98b0ef604a20abc14102861a5c9af80f2829b01740a081430d2e284407981fd03ee018c18583ab023a26e4016819b074e162c2c686b10e36111422583f882872dac031814101e6167c2e2805d07560c2c36f8cab05520e840fb81fd1c7600b41ac859508ee06bc6c1414180c601741d586df0282168c85b81cf16d505060a186f1028205f407981cd00ba018c1d5830b039e2894643829305123dcc9bf88e90dbe48e47b88b5f061e497c2da91790b22193c3d1842508ba1524197814d15fa3bf41e08253048a3b4c2468ed0829b055c5828b410a422c9a0a1c14102fa03cc0e6805d00c60534144811111d2050c95f81cf0756321c1858293029a0dcc0c18969087a07ec9d683a1078e302c22b41fb990e25a421e82e703d22894329825b1df5060e35b81e9039e0eac643830b0ca607ec1d08f05030604a422480711b0617442658b5f08be2da457e8efd2426218c40f8a6526e6271a0c1ccc7023e060a0fdc1e9229e4c745fa80451e0a04a20e7cf0f257d0736a45806283130f1c1d0418386160eac1498e2a82fb0504031805d0616060c82b8691029e013c0fe817c8307018c02e83ab0dbe24440c1868b03122daa0a1c2f5028506260a081830d160bd402e806301e623a42e2925f0287543433881428307017403180f326fe23a418583ab0dbe32ac0c19185121a0f1c1c986b51f1e0e445b383a683071b7c031805d07560cc20bec05d2a7a34aa0a0c05d0616018c0798203075607fc0a08f73029e0d845b5814101e607fc02e806307560c2c7b9814f17060cfc2e2859f0b2a11dc0be83a1078e167c601417d9ee21c820a0c05d07560c2c36f806301e60cfc2fb86d72932080c0fd868d127a0bf40a0890d08fa23841cf847b257e518408e81190cd61aa20a0c0f300ba080c0fd8063127a2daa079c04f00b9018e02e830b07560ce40a081830336018c0a081830d821a5c50886df00ba2b141d5830b067203cc0c481f7039205f447481e9074e04cc0a28173005a0af45d281cd17a210ec96841cda5ba1ac42178653039e07345b48b5f15fa3be45a541cfa5ba117c26585b5039e2d2c2c0884710be46445b241cf95fe2d3c2308b70839b2c9c5908b1124264ef42c2419b853a03ba0c4cc2100b905060be80f300ba0eac18580630672321c0c183170616050436f8ac50d161ad44b485d908fe31720c1cb6b02fb01741d5830b00c60ce407986df02fa4b5464382890b5606fc5ee912b030613cc3f982091eae495c38c83a082fb018c0be86df09a601720bec05d07561b7c03185ab06160ce40be82b5075651420bec05d07560c2c031833911d203cc36f93fb0d3e0bd40c48ba881e701741d5830b00c60ce436f81ff01e62b1491386930b56513c4869499078e0e7c1d5830b06721ad40be8f8f02f103ce02e806326ee03ca0c4c3c704f20b92079cb6b00ba018c1d5830b067207fc1de406380c6062498f80f28313017402781e900c60c2c1d586df01e6282434a864d0e2e06240cd8b7f039a0e9c1d0813f02660f1c0a98f290052017c38c86b10d6a194c80b8d5b039e129c22f825484b715245b48b5f08aa484c030933084ab4b745af8b692426216c7c985851695073e22084970995073602e804f03360a740318a8101e5066e031805d075603cc0c48a090d2a013c474830d03ae1fcc0e6890d04f20e7c35a8f8f1a1506266e680f380ba018c1d586df1b160174027806307561b7c0c4805d00c60eac0794189861a075c78081cc80c7018c0c481d100ba018c0c4830b03be013c0fe88e90336073c5b586f106160eac1e98d7915f203042ba80711ab1073e02781f703fa2e0418586df19061704672864f1a66497a0cdc05d00c6062418581df009e07f437883ab0dbe09f40cd81cf16d5087633c9212839f1bc41e985751af22be406081c300e204a422a94f30c7d066e18583ab0dbe418c14983eb17450626031805d009e0174474830b0dbe06241448c87061a075c98e81cd03361fc20e6c30b07560cb47b7419b8de217f436b821d09e615142228d5d0e2244b20c4c05d0de20c2c1d586df0bea07ec36b819b1ede39fc79441658d2e1c6452e40ab8b962282031c0ab066e018caa4805d009e07dc0e48a110b662e041d9830b0756) (ReplayFast.packedGroup 6 0x183a290ca6b00ba2a8c1818503145e12fc9bc8b770f9e52643f08261071a3c8c1dc9287159d140e2818a2e82871a5c35a801705de1484573805d25aa2a8c4e8852311422f842e68acf0e421c6c0d286cd02862d4c09a88d128d20902291c0bd0b96273a290c697075a191c29086b5002e093c65593fb16062d4c02e83b31f4e172c551849716ee1bd49a8824108c20e146ff452181de22841e48be88a1b07ac517450384760de4567434184760d0227fc73f219513ae4d280e7156d016602c8a0e89cb164ca6340e38da21b4c07144d380ee4322267ca730996290c9f78a3e899728ac5218a6889870dd492882eb202512fe17581eb28510806a7f85e083f308040fc802c89333854032449784764ff223ed1d90d6511ee02b80790972400a23cc49121ed08d64168468836f08d40db433b87060cea23bc96910a111ce0a492ab0d923d92235c6550bda18e222ec4911e7a0c7a22bc0b1015e0f3a1cec39d235508ce3b488070a3e12fc68292f281e725b47ab405980b2115c22e823301e6146c675445d9a0e146c6744457a576092411e8e0c88a7067c0d0913e887702ec21d43f9a206345202cc3f90a36383c02c8cee887702bc17d4437982e284a219cf9906d24aca218c0bf2089103e938847e87fb0b747cc43f981e63a421fac72d1f310fb618a8f8682f71b6c1da817a82bf057c71a815f1af6375a1f5d4391f310f664468dea8797433c09343c19eae0d9a1dec6d91c510ec62ba8130867327b4a34424d862a0ce20bdc5b102f508ee11d805d06e6093437a8be10aea3e9c32280c1038601c40984391aa1a19c474c4389930a19544e8424d84764e12123c9d501ce2c9a120cb2501ce274211dc3730dde48ca101c23b0406279211dc1ed03e227ba11ac235048208ec6804235848e08d41268d0e86fb04d4548436fa4e212121b5c9e105b50d9e0f18e6486c30c441e2915486b31bd40c28a2086a3142c8f18454867f1a54044846a867313b445f433789d600b219ace1f20350cc60a283a686471a3c2d883af26e20c8a197d33f02b10cb65c08922864711d49fa430f80564d2a12cc68f22cd095634783ad04ea0964048808b04aa2f2c6c1846f0d09079e88e82bb03cd0b7e30082df0da21b2c4aa871c861b1a3c50c430b84da0302184c02902a50bf61818aaa85cb169c348896b10410b6e20084fe84471bd45f08222855315ec2a242a7a9263b9a14ec3010fbe0d2a149c6550c6d0a262d485e485030dd46e5427d8dba4e6a139c60308f1097e3328e8684b71b441fa42558c0611ca129cb5900b9089644e856c84471a5c52e421785ae130a109c3e31b91082613a86871229080e0f78a3c83ff01c406741fd90e649c20fdc3af26d907de34d8df083bf19ac34d86b0829f053c16d41cf89ae52220e6c68110ee1c8a0e4d2bb01e6341a0ddc629089e18920d7c44b0bd1066e34d83b51be1060e3ee82808303112c098417d81ce2a7c90f41798e2a0b020a8c131025a0674088414fa3fa088c5ef41438b3e165a07ec68b0725017602e925501f904fe3248a3281fb01741be92bf00ba0df40a780fd1d5605e492f93030b9e0544109865f24be042c1be813f02863f8431e82170a461e7a0bcc05d01fa45dc8b6415194224c7c2d940fd829e03f402e866502870df4184910b066904fe1be83d921e103f602e947b0dbe05f402e86f502f20c24643813f029e03f41be8645064617249dd8d0d018201c422a804d08461a5479d8130827f01740a780fd02f205f437a830906fa19148f8836f1c020c8c64386df0b924eec08d83350286017c26a813f02a2194c22b41518e2a1c4c2a48b1b16d22d7c9158efd1666115c7fd9578827f0c2409f8334828701741be83090dea053c322817d23e20dbc0bc80fd06460a2470081171a1a0544643814326fe458c5af8efd1aea271a09fc44b221503f60a7817902fa03f402e86f506120df432283350e2604fa07ecc870512017418486f50dbe15d407e8a2100be346c279413f827e1c6a0bcc05d029e05f437a837d0c8a47c41018c2306c1053e6c8805d02f206040a7804100ba0df437a92870e360d4409681270bbe0ec20c0c05d06fa0604878871519f9060602e814f0bfe05f68b6805c82f338045b5415792da3eca0a7c05d06fa0c2419a86f506d60f2c5b587150dea33fa0a6c6992325050e3008a4e827f4dac08ec0af272d01b61b385e880c7047c2f4405d8dbe01741d5830b00c61bcc0369199067204741d083c7027e07240ef81f717922bec27591030ac638240a6811502320d0c043852b2a2e0bc43388430827f0174185811d00c601b42ad890f0dbe0c5c5a3813f0da21f148e5413f827e01741d5830b00c601b48cc855b062e1b7c5a3811d07420f1c1d381450672243c37986d70f4624640bc8049022a4c1c3e2847f21a22daa09fc56300c50476031806d00ba0c2c8cc83ab06721bcc36f81d7027e07241538bc909d6158c7048115023904fe036805d00c60c2c8cc855b29720eac19c81d70de61b7c09f83170da213ac0ab8bcd0fe601140a781790a6204540a1417982524f0c5e3414f8de6148c091814382f20e7c38f413f8616466437986df0dae4084a5c83170bee1fcc08e81bd02460d0caa5411d82f20e7c38e406d80c60174036813f0392013c0fb85cf09d21bcc18586df257e2574016910325ee)) (q (ReplayFast.packedGroup 6 0x1cec40384068593144421f844d08963b046888ec51d96432c25982c90e7516366f6816301010cf60398ded005e034c0cb8ff128860b0c3b580190e9224b473741919bda058406a873b0e7a1dd43a4813b1bda0584017819303223b2475e84c7173a2e2419e457d81a64b6a28fc7ed2762424a08dc5150a3e046c76341ab9bda06ac0d081a71c2e39bc721815d0f6115b60908d108abf3f4c8198cb68ab7538c3e484450fe1109675f8ec51a2201a67e98745105a01a2164c80705910f3ea638489099901ae24d8ec30962110c2208d111d96029441388230e7e216403582c3084a500a1dfcc4905690296244849b014a1332040d0cb01021d04764879129450cf6757875b1d6504e60c787690eea21647ef813905860efc19e8387079e3af22acc1bf1cdd020601890cb0e7a1d043a487910102471c85484890ab11536a51878f05d320fc2a74001904e000439f90cb00d643146d182e91cfa3fec7594425a02e08e2003cecb084a34447ff873f00ca001c31788848a8f12cc23488271ffe1cfc82945378fe23da227fc03708c73f4c24583e3256a1cf2215d5632195101e76082c98c5e10aa10ed0f5010107d608b8e1683e7124423140c9892243d485240c3909e16ea041c4471d8100f624683e91d8500be01e8083005e368c0628130805f00bc0418d1105923b12053c745105a151a052c4b11d8500be059802f016202947378b8f1d66020c6888ec5091212342488ec31d7e53743398ecd096e0b2c86591c10e7502960418d11006200bc76280650e7a1d043a487912152390c0528ebf0a6e1224246854c814b020c688803100ca1cf43a48ec5092214da041c0c30192368c737808302c637b2041c0c31b463b140418ebf0922032473790a50e9a1d443c8882d099a029c0da40838106110c76040838186368c0648e6f007a3b1c0178ec5014a3afc0418489091a3b0c1f494ff09ca15ec72181f30f9a37b20f9c1f50ef9020e76280c91cde030c6d1808308d102960618da31d8a12442348827100252746f6403d814a368c01e81f31d7e3b1424880c91cde3b34041902c83e7113401e4083904a1d2429b403d814a368c01e8ec11a22020c76284b3080d020e059802f016200f476080a503e639bc5c78eb31a22368c76284911d7e020c39f844b0439020e413808283e7368c6888ec5096613fc3c7882703e63afc26690a9091212342acce430a9b540476140a5807a030c0638d111d66029475f85592a1215322accec5007a029475f80c71d661cec409844b1d963b3431786aa8a9b112c76540a581863444760803700ca1d144168a931d8900f60178ec5087e149c75f84451d9602946d180c3018e34447758eb3225e1d0c01e886d1d86538c316865a814b10fc75f8ec50922029475980cb1a220b261648547a05a3b32052c43f1d7e3b142488445088e34440528101896e3b32052cec523760872017cec9005e3b0405281011b4514c62278eca880f0b2426641019d9a040475980cb1a223b1444c82c989fe209a086c57b2515040603980571d8a0b2c6208c11104e39bc39f80c90a6102967648ec500d2031473780c31a223b140808000805f00bc0528da30203031c08040a59d9200bc0528d110196040675982cb1d9902960808ec3014a3b1425a90cb0e761d14427882d099a12242a2857b0b75040676284b50202209c412873f100220543a4810d1d66031c06585311b45043676282c905960b1475e8eaf021a368c2038ebf0882087429ec4431a21101e4a290a50af615f40ad88a31c8508763d090a2821b030c688810d2a123b2a086cec50ca6110475f8037091604341f1882b080e092410e410189a23b12017cec9005e368c06180c5010634447378ec50003014441388230e7e31f4000806481073b14034cc411d9900be7628ec9096a01cc0178e1700a6065c42c875d1046215c26684890922123475f8ec30a8a15ec2dc8517087e3b1a017c0731d8a3b2425a80b3016214f473780c9103234447598051006201a44d0802f1c863af408080d91a2200c47598ec50f42432c39e87490a8e020a034c0311d8a1cec4118069099a1e842a3c49108823afa29ec0731d8a3b2425a85470a7a31f22a3cec50e76208c26684911d7e110c298453d80a201c4688411b8236385a29bc92d1bd914d698e8eae8a63432c688408381060204145815b23be3aba295c6e92566430438e452188ae2e2a287c6d90d7914366ea8fd88a07468490140058292001220ecb8b0e390a6e8d88aa884832b4c1dd8ae8825751c43e78f930fc24524095915282d713640738b1c8287050c295852115ce01745518b6502d6303c120416b80ba2a8c535850d16ca017414d8b25154629ac29589d10a060ca43ea87d710c21efc3c3816b160615ac5b285a716f201745518a6b083a143a0b5c07d016a0f6c0b5441d87f6107492192c716dd0a6e5bc8b6500ba2a8c535852b13a2148457385030a620ca43ea87d70f7e20d429a81b107b602d414d8b0300f6157c3b788d3167e152463145358a56274428183290fae20d43c38dd902d62c0c03d86950b52234c4d583fb0a92516c28085c516a514c602e8aa30a1a29aa295d1f516c9148e369890d073651e2290c52102872d940a18b788a432de4517805d1546140c2908b6f27e23f643ea87bf10c229ac25f899516ee0984a3c85eb1976) (q (ReplayFast.packedGroup 6 0x18bc3279413166100f6024803d1d9101260408da30136126c212809b0102368c24d8ebf1d8a12247638ded00923b040c8949c82770ba470b4049813602046d1849b093e01242248ded1cfa3b1c75f84f91b0e3b2c31587090c162c82024c09b0102368c024849d077d01266f680811b46026c24d8ebf1b0e127c24480d91c8603540178c49009202540ad821d207e39ba024cded1d8e13e401f80430092344473e8fd30e7a1ffc7e684091ef207c49f0409b9bda036472180811b463b1c01781991d7e04ec04d945f02b60d14688413b9bda066475f84c701b2390c0408da3005e0a1c09d801f0086012423f91791a2239f42bd86730ef239bc09b82c304de3abc0e5826711361eca09dc1991d7e131c6f680d91c8603540408da31d8e00bc04b815b21261d7c3ba821d1cde05dc0f984830af604ec0c78761032d08766f68ec701b2390c06a8187069d07ce1da8c49281906660408da3005e31248fb957b29ba45041da940c832f385c096c1131a2103ae1e383a881b302046d1802f01d63b242638593034e030406c815b12760554013801b0052037c95f8097012a1d5c8aa849f04da0eb416e8917185503667628ec70102368c0758ec9098e164c9468ebf1bda13e401f81a7005e030406c8e1701a6424c3af87670f5e201c40294ad1d8215143e48489080a005409688e702da4e24737412d8ce60b0c1c3827904d23aba06cc0eb1d9202046d194a1286e02046d180eb1d92164c0d180d9098e4a3475f81a7005e03047628ec7008604b4244849f032e1d5c13c8d2a832f37b427c803f07be0fbc2028ec1032320044138468825b02046d1804301d63b242c981a301b2131ca2f8b45090503ae76280811b4603ac096816d1cde06340da89fd0f2504b607580811b4600f476385b51bda262c24d849d1d7e361c27c85e1136503ae0408da31d8a00f476384b51bda056c4c5848909363afc27c84cd104e20fc2a8409982b2455c04c40819bda02040238e6e810337b40408e4302c2004a040c081007a3b242c98ec7025a3b040d084c71d8a004c0ad8f2929423d8c0758e16825b020401e8ec91a220644721801302b65284096419187de37b40b08598810302042218ebf098a01ec7638ded005e3b14009849102b6058472181130032385c0c88ec924de1f242c98e2f1eb62be44734191896a145c19e40819d823b1c6f68ec50026056c0b08e430226385c075819101023b220c8c593098e141c7b140eb8a3612cc6f6802f189202047648593026e24ec2ee88e7058600a400794c71eaa065483583971d79020625981970af901be6f6804782c6004a01ecded1a2200cc76284b52841004e023806f0026013401e8d1101023acc0758eeb20e6260c143828b22263abc2068bb7204d03ae0408eb3007a34440378013009a187c4488287051614d2040c03d01d60a1c688806f002601346f6808101aa390c00480d1008e3b1401c90e321961224246873f1d860fa45dd84e503ae3b2475784b50b1a39bc17c8ecd1d7a0664269403d9d8a01bc0408ded01a6385c2218ec10966044c73780390b2a00f410e4013808e01ec0178e7d00260a1c146828f1e9e3aca009cec51bda00e403f874b1ffe07cc765806f0322020400984431d8212cc0fcc62f085107ce0c8844f00dd064602381f901d72244688408180de011c6f68039010207cc68890e321962244244873d050e3f3407680eb09ea0c740c881f929a6187c22d41919bda00e4037819103e63444865873d1f9a03ac18e80ed09ea224414390e30912011c8f381f9009a534c30d82f71d660a2c8138eae85ef1a3401782f683f30a1c03d802f03f23d3c14641f380de110c7628ec100de0204763819107d207cc28d8e170b2a0ba60898e6e83e73b1476084b301023b1c26882e9104d06466f680390a7a3b12040cec51bda00e42968d1101023b0c24690e2810314b4688806f1d8a01ec21f8ec109321cec3b480811cde064476492f303e9064603d82c9087e3b0424c8745105a12cc1f485df079e041c0c840819d8a0204037cec51d7e43946888ded007201bc763853f010501be852874b0ec613e4849801303e5011e7628ded007213a476380471d7e13e485281f30e96004c03740479d8a37b401c80470a7b3b0c24684b10439011e0238ec51bda00e42cd8ec9096a508429e459b808e3b142cd8e6f010214f22cdc04707ce14f42cccded0072432c87184890a8a13940c8c57b0322390a023c4e91d8a37b401c807b1d8212cc10e8489091a3b0c1f485951cde1664abd84e510ee53fc72185090af6011c68881910931011e1f48dcd008d16667628ec109663b24a1084d11a22208c11981131c2d16562598ded007208742468ec309122a4c4148791036a42a40c68e4309ca3b2229fc4b30a7d13a6274852d8a5a020a2a6c1211cdd14b67628ded007212cc2968ebf0a7f124410e452d889a13a67628d1121ca3afc8658745105a10fc5498ec0880f37b4288852d1f5e385a0fccd111cfa3acc0db93f28043008421f84068043126c017914125c600bc763849b2282056c288802102ee55ec737854d1d910086017804b09360fa4211914123ee16540fc80210a8a14fc4e18105001907e634d84e9028e165c0fc893902da06ec098459589360fa4272918729fd101e76085111bda11342258d111d8a3b2c01984b300ca) (ReplayFast.packedGroup 6 0x39bc70b80110012146c0908ec68013002470b80011d863b0400c94a680430e7ca2040199bda034c0008ec307ca12e46248809101a20547af846725e61ddcaaa86731d92390c75e9247059e0e7c38c8284802334440048ded006600047618ec1097246f476240099c2e3b1424480011d86001c737802f091a122c6d18ebf00961e348fb877b02b6390c0c78ec100023b0c0048ff308f63b3416582d11d660a847574009831e37b406980011d863b0425c8057000e39bc03c944325e6146c7648ec703420484688803300ca04e439d400780123b140008ec3097637b40038ec100223afc01f83e30916157c2668d11104e111c400949b1d8d00460038ec100de368c0048ec5031a000476180791bda00bc2218d1100a20064035803c800f01bc6d180091d8a06340008ec3005e0f940108ebf000e3b1c28a8025101a3ffc3c880108043000476183e500123b1425d848b0abe1334688882700423ffc012400780de368c0048ec5031a00bc226844b000e1e3c008c827002206d201ec15b2281008608d8008803300cc853400980023b0c00484bd1d990026766800900de368a004c0191d7a0b5c0c580011d8601e46f680091a2201440198fbe8013002475f80191d7a0b5c2218ec100ae3b140c580011d8601e40178ddf0f1620b4008c15b014a4502004c00d1d8e00047618ded09f2004402980091c2e00842458ec48043000476183e31bda00fc20287fd10061fec3b2846501da15ec0ad815d25da390a008c00d1d8e006475e80011d8601e40c582d7004234441f18ded09f200fc80187550ec620047f784050912123c6d180431316517c0ad828707aa424c759801123c2195c757402180a227ca00ccded1d8a00646888033284100660068ec71d8a3b240008ec31bda006476080211d7e122c0c8803c80433b147648ecd00323b040008ec307ca0084298403d89165272010c5bf233d00660178ecd035a000476184c917163abc1098080801b00640008ec3001a3b041f284b91bda11342258d111d9600cc032873b100e07e200ccebf00023b0c0068ec11d8a122c00c84511a223f4c11a874480333afc0008ec31d8a122c7608ecb08d2209c7ff862f063d00360008ec3087e3afc76284470abe3442000cded003239bc00080471b45000600c8e6f007a3b240c68ec5007a01240ad80831d8a0064737803d1d9212d40068ec10912008426684470002344201ec00d1d82006473780211bda149c01e8447088a538c7218d110ef215ec29b4049803239bc02481b4807b149c2ad400d803239bc01e8e43030e01d4006809901063b14244802f012a0b0c06081ad01b23af204ac4b300ae40f201ec083093e12746249425013200bc00681a70182164c49d88e7003602541e3814a801b020c762800d1d7e12cc00c8e6f09123b24024818d036a13340ad882700023ffc01e8d108133020c76284b3003239bc2448ded098e11b47648049031a06d4266815b02ba208c721823325da385a041c0191cde003475f8ded005e3b1404180bd095e131c7648049031a06d40ad815d1316025c7218d1100363f4c0a9873b0af6030a041cec5003239bc0068ebf004237b404180990a22149c2948ec11c2e12cc85c8f612399026604180191cde00846f680991d821514937857b088e390c3bc8d108133020c00c802118920264688898b28be0ed404d85db043650342c993b481370264688945f1316056c0218ec50966015c04180191cde37b40838e43043603542d285d9035a3af47ed8eaf23c20f5475940999d8a003475f8fd30e821e442598057010600647378ded005e06ac06082c30136390c2c984e5090600a400f83f70131026e03a9096810700647378ec51d92063402481b502b6262c6888001113101260068ebf00421e3c39f8fd31a22020c0068ebf0f1e1cfc7e98d111ffe3b2401ec11b101500660068ebf005e3b140248d1100a23f4c39d809b1d82131401e80c1026e00640cf8ec91c863af425a89a101b30b5c766403d80423b1401e804901363b0426294e3088a3b2c08b8e170c5a003475f8d111fa61d0c436873f00a20364775865a81b302ec017810105ba2e5c75e83ff1d5d026e01081f50966008401e809b001a3afc0248d111fa61cec3b4873f00a200bc9798ec90bbe041c09b8e43058601d40c79002813737b406981f480930484010403d801a3afc010803d0e763f4c2b6403d8a22003475f8021100e1da44058ec10a4e101c764400d804237b40068da3059210fc760801302c605847378e430242344424c873b022e385c119813d1d9100361f480210936012c006856f08450036010844b009600bc24d809723ee17ec006803d251a1694024403d8042112c762803d087e3b04003887d09663b2c025802f0936025c26381471d9a18bc9b086730d450126017849b23ee012c04b83e903e6120201ec44d004300f401080490103110c75f40498102056c01e80d91c86012476481931bda035476390930ebe1da4a588e17069e0ba2040c0811b4600f402180491d9203647218ec71bda00bc04b849b1d7e13e42a88ded01aa20f441d8fcd0ed2424ca58815d027500860408da3007a010c0248ec91d8e37b40178ec10a2a008404b848909363b1475f880b2aba5272010c0491d923b1c7608515007a37b406c8e4301aa02046d1815b0a3e3afc010844f1d96))))) (q (q (q (ReplayFast.packedGroup 6 0x13b4003801b004e1beca5e8441043a3544831947d021e13b490e824d19621a3c00d86fb004e084c0d3831522da348c35f821f002600ec0a792e51712086a10fc68f0d610876221844d2979001e00d802700521b6c003835c84371a741608c2b01162e2a003c617000d084e21a94bd066e150a102cbd50e2d07e623c911083eb075460c41f383b2075c1f88f7483c7185c63f41dd8db21ba41fc4199899243bc333888e8033066400c8a86833307bc0cc40f186021b943ed886715de0d2c31c84d501e212a20e6c02700363e045e641cb858201143cb41b5842a0ddc00041ab86ee0c920d0cb890e3906760e1931a833307ac52a419781623e9c6b88c27067e064e90588510896031c46941918b9a2bb4a35418d81820cac38e40dd941e072402c854b1076201ca5380dc8317081466b8249047a379a0c3c05d070648d2081c57902062b1a0c0c3b50e224bf20b6c5ed050207bc32a922282d7195417581ed0a0500fe5118a3304a600fa06ac0d51995059611d938682c706941ce415d8d9a0732099c5cd02c903d63658eb681d71b9c07a40478d2a37ea01fc18113f200fc0ae8a12807f1ba40b68a010aee35c450d8187026600fc50585a713fe03ac959403f830227e4373803f13de058c4c1921f02d6039c3eb88351f3a011c51485ed27ae28b20c3cd711436137c0c0803f13de05b45008163130627e40c38a0b243e1f3c7c993b70b01061e37485770b4e27fc959833901d7172c35085e90daa070c060841d01d505b60b189831ae2286c0c089f9026a0eec12989ef007e05b450984df276e0e3a0c0d22f146505de07384d9026a2924903884282db058c4c1884301ce154c5054163946648c40b189f90202365c50986e71ae2286c26f86e902da27bc9f28301037e194c5ee8a0b0eda4f5c9a08a05145a3a84514416d82c60e0c0804163870228ca0aec5611e8a0e0c9e689ef272a4f3451493d1145a17b43728a231b2e15742a98983143605ac505414b89b248a4a2d41478ae245fa040c081265104f6a048ac882772a5c8ae8a9882731f1415d88a110a104de1e688a0825b198ca15412b931a0002090c873168d046e9288a32822f2b848ae8ae2822707bc175842d0f4d040e33792a6820301741c240d986520c9c11d8aac81ab00345f140d18b521962061c6e702d5029e0738df2814b017424b409b89d629d201ec23b007902662fc8628810b09e41db4083826a04aa040c68b08fa5262035c0271a81014e01c874e801b003402985a30d2a01ac040820712de489a040c5a302920ebc19187170d923dca006c3d10019015e51a89e913b607c44fb400d8d2a168c00682d500ae01ac9a884710eae559c2d180811666003416a869500ae01ac9a884710eae351c23680530d6a1ac42278083019a02140c04095933e27544e689a52a6e2612042c7c70709020e06090e91d9e2be2040c0530d2a003416a80570b4601ac9a884710eae2a0406390e927520ea2037c3730e06125a034c4cf1d39015e00682d50d2a014c02b85a309562c5437b40578292513c38786c9074d003600684750b461a5403480570ba6168c34a806f0e1e003423a806900ae2ef4905805308da020416c86b4810309fc01381e301821a542d186b5171e302c0638b330896461c37a8f3480df003423a85a30d2a01a4035805327961c5c9b78497070a133c619406b8dbe4aba02bc0570b2d01a61cc85930e2e1b7c9a84057a6a21b1c957400d8d2a4bbc2d180530d2a015c4a886f70d2a015c4a885a30e2e0e648a183ab09e2014c39b84ef018e031404294d9005a129433781dd035e133c512800d05a6271c0ae842680af1a5497786c727ea450c029839f0b461a5437b84a5018e031436f86950d72168c0d788df186a304c1ea8c3080a71a542d183ad152a1c5a024c5e309c9011e2a4891c807f4b9c4f7403d9e8a01749fe40339636457458c40058b4a0012017c4b308b900664f581ed146d004e17a8497040e04fc2678e8d070a0e445b5863b184a2ea42d3829b1bd1004624b8a2516d2299457184bf1531003667a8e39047a38f2004c22f0de24a0a003d23d11023642000c0071cde004c244800d1d7e002476280011d8612346d1878d07ce012c0088d111bda00cc032873d1f9a056c3bd8e4301aa03b427a84a30845004e0088d111bda00cc76280a700c900360068ec71bda0044688803300023b0c27c84631d890046004844300223b1c76280011d8637b475f803f07c6122c27c8405100621042a84011800e1532004c0011d86004476094a710221d140038e6f001237b48d3812c80233b0400880071cde00240008ec309723b1409680071cde00047618ded0066157c0328ebf0e8a20b42668489091a1e346d14011800e39bc0048117002234440ad80190026368c762804b00d23afa00cc51100223b0400c80071cde00240ce802f022200a406887531d8e144c28c8d111bda00cc0008ec307ca015c03c8f451532019439d88070e4a53d42f9830511161f7414e8ac8805f00640ad802f0026368a017d19b000e39bc00481031d823b1c2898519002234446f6803302b6000476183e50972015c03c816d1c8603547a28ec508aa116c54c865300ca1cec39e8745100e1c947e6882d29ea071c2f9830501da106c39a885b099a087c5af4019800e1562008c0071cde044c004cec1000e) (ReplayFast.packedGroup 6 0x1e243f5914d02ce087c4b981b112364c6c49a8169120a282446c804f249623ba021c07500f245242c189350b6a250a005c07500f2002c02185ab00961eec7c987e110e2015410f8949123645241d789350dba25dc6e6918512c645344b9404b8016012c477807312ee37344b1924b11b1012e02580559ae2010a025c00b010e249402a804300f201cc4a4804b1092207443a808f12e6500413a89c312c602240468495080224d42b38bb4811f002c0ad81b3008645340fb89628113002c021807300ee0222043c0550016056c0d9804300e601dc049817b12c6021c4a4804b109221d48a6897304ea02265d792d512ed021e04981491efe05fc43587b5037211b418540558016246c0058043043e1fa442582350097002c03a8079229224d404593f9127d010e005895680432a941d9400ba722021c4a0800b00860224010807500f2238c485813b056201540199149108e1f4c92888cc8087002c0478043073e3e62021c23b00ea01e402183811cb9010e11d807500e6010c1c08d728087027c36c800b06221bbc938804b010e008418b808f0cfe29f4279827b005a010c2b2409f80160ebc0a2936e809700840058317011e09ec18886ef0db2012c5df80290659012e04f804b26e9027e00585af011e08ec0108317075e01e403983811b7219f484d408f83f6002a044cfa50015021e0c3800b0db20ac44a8400ba5663e640508021010e028c3da86190dd2061c36c81ad0016023c2e7861d24e63d540448c5f10e5023e0508021010e028c3da800b035a186437485d90b4a023ca658089093e06344a9408f84b61b6403a80770dae023c11d834d1c95023e03b80751caa0da472086eb0b0e538c31a8e4e8017021c01080a1014601dc03a8e55030e002c04782b10d05023e03a80770bfa18142c394e31c9e18d4a1c8e408017028c3da8619030e1b640ad800b013e01d403b85cf251a3934158903f0d063b7c7168605011e0a0c0718dd1069e14a472940a38c321ba436c807500e6124c107867f1f3206b4a7d8b8b10ee163c04485d91ade35fc297935311fa35da050c6e900421b6405092b31f320b3ca7d40a1810e048430c86e90db2028c050807300ee4acc2c98107034e068c8d5832f081e14446b186730b6241ac001816f1b5e36148e690910ee1021e0c380210db2021c07f8f9900421ba40c3807500f201dc728820f05c20ac40f24121830e1b6407fc17102e60932043cf990dd201cc03c80771b5a21ac36c94fb05c20694167931480434acc01081ad1f31008610986e90042021c36c807500e60ef40ac84c7276a531c2ec802924e2048407f823b1ae60d347cc41598dd21b6443581592356235401386d702c61764045818704a5058e039807900ee36b405f84c90b8608ac2c340218a1e021c039807902c601dc6d6827104ea21ac0108f9882c7058c13a82130c39058e10980870f6a058c55a861c82c7058c30c86d90dd2103a126c2b10e2d08ae6e0822b1b49084e1da86d9030e084a043c3b50db2061c1098087030e093404983b50db201d403c807704a616bca9c940d05561874728425380ea01e44a08117006604ec8a48f951ce1021e36c824d04a6021c04683b50b4a1e6c4a888d7055617446c083a484a7023413380930db201d403c80770c3a3944155903f04a5099e82b83191689094e03a807900ee18747288e3305420f6c72b424d82e60ed436c8717056a0cec15842439b9a2402027c925117601d403c807312924524426878902d224148ab804f0bd617dc0f489630802206a11acd71129108ce039807703da45348b58294843f39c40c38904843b45a4738421b80ea01cc01980e702d213f43c1421385624aaa0f3c2eb0169076e3e29411223a0aec76f83b30a41073602080008243061c09041a996c60854563410f97960c241d240c786fa29e2045cd5f09c2205c7d08555000e102c063808b0b4e16844e1810f039a06a40ed8cc71ec611049538bb283b71554094915f089e1c9c08041cd820a00b20d4c5551e9a531413e410f8816031c4e1869109c2205c2aa802d020a043c094844f0d61043e85d80c7011616842d38fa1000e331c087827503cd043e3488ede8117022c063410b8d22082c0ed89c0818f447420b84e1102e1b740c386f317d63e8485d85550e56102c20b84e1102e001c36e80c7086a10e408584572282150416e82e1056d042e37983c9039a054c08540c79f4242ec2aa872b0de6102c27088170a86041497680c7021700b45d3952a818f1bcc270855503523e8485d80070dba0a1422b91c310dd017e0f9802c800f001c2098fa121761fbc6af83e709c2042c12186dd0df6043c3e5803b1b3a031c02f414f830a0a1202fc60700be00741b3410f9abe10641898315113e00b2063c6971765001e00384191abd001e0038313062a00b444f8d5e811700ec36e940c800f1bec27086dd1abe3e8400384191245001e2b186fb021e001c2768d51049a00a400d8027297a084c220814f0e161b74386906304361d5c255808b0dee49d406385e9186e554a045c70d0e16093401487570956069c08786fb0116030447f8af91c89086e08786fb049a086c47f83611c89086e003814f0dba418c362810f004e13b490e824d062a086c8ca91b284371b1438586fb199a0dc20a7c10f09da093437d8d51029e06143a3414f821e)) (q (ReplayFast.packedGroup 6 0x2aa4378814325ba1bd456a8aef0f9e027c08d8a6e813f061c3748dcd1552066c04f417f892e0f5c556417b8dd205ec6e68b2882f705b46b881870dd21bd437886f302864b745418ab7164202b45064085818246cc137808482e71b2c8ab41718bda17c45b8416d82da061c3748a9882db05b43748b6a82db37340b686e916bd05b60b886e9144a1ba4378816d028505c637486f51591055e0ab853882df09dc6954069840e01a20b4c5a70ad608048c54167830e07f424341658dc6073a09dc13b1fb2045a0b1ca75042a27c209bd287026e1ad20aecb3d02862a6c5984159807a3e6a09ec13d0001053e53882151511012e092870080871b6c2fa86f906221b5c0a783c50086453c025414f8d1a17d418883c502ba468a005c00b07c103ee00580fa8293002c10b414780161d6205cc00b017105160058dc6825b002c397412180161ca2087c5cb083900f61bc803c820f3184093403d830e041c11d837314ea15e401e4107a902059207fc1f12446290207bc1a5034e44fa078c6e908a617342f386ff27c903660c380d9151e2d5c5a493d70ae6247c5a88b4d0bda286c0f780f1161e278c4978abe81e32d240c38a8f0dd215cc9eb8b5127ca194c9188373123e2d3450d80f1245e2afa078c5ed0502085405687cf01e22caa06ccdcd01ee261c5a78b4b0d160e4c4c38a1d0286061c54880d904464e6452d85bd15bd03660f080d881ef37340c380f70cde19945488b4f0286287402a88650fb203fc5a581870ade4e7c5488a1d03de3f6456f85a7181903fe0c3939f152228740f7814300aa21943ec8fd915be2d2c81092dd015a4e6456040f79b9a1ac48ae86970d2a1c440c38a9116aa2d3c52d81f1169603fc2b7931b128603dc2e581a10d6d03fe57a8b11269e47d44df40f78d9a1422071c26524bd03660c38a910286287408081b5158102fe32286f517c244147d38197018102ee2d48c0281474cb40a940a1875a082204fc6f10dd2050c37a86f30dc21b2c36186cf0d9a061c01f837b15aa2d0c10a8301070a06d439694e9001208b43b98459017602fc3908027005608a45758b7b29e2044421e83471cb63b742f88e1d1dee1f7428e838a81272abc04d80d8811f17445c7408781ea1c82040c1871f32125a03cc66b010101d60c38b6b16ae13ec26c882f106a3e4c87d85b515522dec03a90210e362d0c37a888915a901d62f8807480ef05540a9801b021d01d692f814280e73f64931920e80ab19549ad404f94fe267c03e8a3e80970c440fd83a90a0e0d6a021c5f5044e1984a92400b809e002c021818711b5010e005804f11c6002c027804311d63734472922f0aee23747c888bd02da161a005c04300e601dc02580550362233400587850f7e00fc6e688cf26760a6446081e900f1002e005807500e64c6c4648169030e230202ac00b00ea01cc0b3807300ee1e143df8df9009601dc04388c30efe1f8479188c500aa0dcc1ba8f5d118101563c187d3009600fc04388c30016010c0c388c1243e268c46489bd119d012e039807705d6012c0478296809701540f5804b030e04ea025c04300aa07a40f581b103da012c03cc57707060ccc38a93c680ab0bac043800b00ea01cc03b82910f821e1c04781b100f205a402a890b2636241a047c00b0f821e1c03a807302cd01e6175807300ee0a443dd8f9300ea01e40d88187027635c447c9149263623da043c087030e023c48081eb007d023e0218a51030e021c04781f103d6233a043c043010e48bc4a94087830e021c121808f918201cc0478587277223ea047c043025a0dfc32088c111f60bac119408780861bbc005922f13c60e0438285490435002e021800b010e22ac91788b2810f002c02788a7030e22a4452805586ea0c04039807705d607ac07b404f809e01544a08187009e010c043808b027601d403c893709be161442387d30ae2278c953890b119a0a044a5866912a5021e02781870276021c0278055012608ec9cc803301ce023c10e89128127021c02780550066023c04983751211024e03a807302d2023c3c189090fa6487a047c07500f201cc4224087809e002c459404f80861ba40c380550db2002c03a807900e60ac402785a722ca1c6c2da808f109a160c45888f9122639c43f48787010d023e0c382b1009e010c36c85a722ca002c03a87890fd6023c7388895245e23c2047c07500e622b4043c16703624c6a027c04300ea01e402787830efe1f4c7c980870086061c02a800b116223e449380e723ca48bc484404f830e0154005807500e6013c45888f902d2249a027c1870086002c03a8079245e013c45488af115622948a488470fa60a0445a8dcd1171013e021807500f2013c043d3b70b05013e021922f108e1f4c043804f1192241c140892b1b9a24c2043c84d0fd6061c158805500861b6403a807300ee05a44788f2311e60eb479688f51202012c1d9897480ab01540c38d71027501560218d7100aa021c03a807301261f5c3c38169011d024e1ba8d71243e023e0a3803280ab015402186d91ae21ba408b890b075a4dbc9b68361268616440a74089a6de162c9a140878016021a02ac00b00aa021e6b888b280ab010c0a3807500e6061c6b8813b22b200ca027c18711ed012e4808dcd11f5010e4bb8957046a37344b1800b117601d4039857b0086212442687bf10ea) (q (ReplayFast.packedGroup 6 0x1c2c00b870f0db6081c15e8257047a314462b862d01c2312c7e98745105a310462c40e1888231546268c4f208220440708bce806f1b7c05d870b002e1c3c36d8035014e081c15e803d00f618b46378b8d18b6311c632812b18e600dc634953f18aa31b4820881117a603863a291a6806f00dc36f862d0db2019439d8fdd2aa249b205dc0170db61b7c05d820703ae40a41439131009a03846378b8d176203d463440e1829a02ec0eb9131009a1b6c36f8207050e40a401a80e1047a31445d68c4b01eb124444140e18dbe02ec81481d72262013436d8207050e2e645be8b93222212443a8882d205a2e8205dc6d9006a28cc053c0a701762e1c11e8c2c8177092431140a7802e2e346188237188d01ee01a80170db61b64338950d173e31cc62b823d146500d600b86db0e1e1b6438586df006a19c4a8691fd00f6310c15c84ce80f7005c36d870f0e161b7c0ea80f4806b01ec01a814a80f701ec05d86db0dbe190c5cf8cad1972014401f803d04923214621816b03ea3f8c08d8c9b1786323c0708c00806b01ec31686db0db200d45d080fb02d62e1c0538b7281f72e645ca8b93063e203c42a86aa806b01ec36d86df00a200d464f8ca3007e00f41248c7b187205ac0fa8fe3023632445dc8c8b17f603862488195028900d6143807b0c5a1b6c36f803502c6038464e8037063e202440887490e8a4444a7b8bc503ea3112070c4b300f618b401f803d01c244a463c40e18db21b7c1c284b306a60d5c51c84b301c20b2c2598051032a05240a3814501f6002c3998c9910aa12241ef8c93098e2e6c3534163995e224c64a4035802e1c3c385816b05820ae462a8163187a329401a8d6729ed058e0b18c45194e00d4a7b905d2081058ea74823b059600fc1248c3b18661ccc45b8357186a06545f6407b817618b400b870f0e1631cc6378b8d0c8631ac63a816300f62ec40a582b929d208ec63288b706ae319c5f982d7032a002c399817b18d101ee00b8c6f02c630c436d870f0db21c2c36f807b0582133a0b1c0170db61b7c0b581f5040e31a45d8828703f102ee00b870d0db61c2c36f816318de05fc0b581f518d212b405d8bb082ff005c0b18b8d0db230c41288a3282f73154636416b809a1e620b1c16304ae05320b1cb990e1a1b6c38586df007e092c5c3879903ea01342568b7d172602ee24880ba829b1b64519414b8db61b6436f80128257005c122823f1719046e00b86db0e1e1c2c36f81d506ae53a407acc2b040d03865c89129191100c664688b71901005e36f86d90e1a1b6c36180e119fe03d408d801705e640942678c4501962e1c61e8bab096e00c4a10411b81c21b0c3868cff2aa503d636f86d90db6081c00b8b6a81c31b0caa040bb8db22c1a053c6d90dbe027e55481ef007d026e019807516422a2c58f402180ea4f8c5b44005800a008204ac5c9026d024e45080ee810f09bc76f40858d1e16a45408191031a06840c9876e81031c74099871a80eb061c374804900ea2a746e68aa880eb01240c386e90de21bd45548143030e025451f816313e2125c0b5404980ea021437a8e1b01361a340b68dcd0dd21bcc6b892dd02f61b2c0c3804901c24ca40dd83fb081a526422580f50bce17842d58385092e0ab40db89fb02fa2612024c16d1ae2036404d8075010a021c0b686c300ea021434693fb03d21ba40c3949911c2098402487210772125c0f486e90de2050c37a86e1030e027c04087cf012502063ed87e1071a020204fc0851b9a1ba403a817b0dea061ca0089d7070a0bd409f80a68103280c0ac8aac8093117c0b686c300ea021434693fb013605ec37a86e90d9e061c2da8719009243ec04083a3108e1f4c04940878d1a35c40c39499054a1f9c7dc80868137021403a816d0d96061c20a814d1c5e40a48d9408580ea05b436580850d161a0404d846f0f3a02ea04dc075010a1a2c365868102da027c1f4809a813f021403a816d0d161bcc37886cb0d02538c1b288510196214434586cb28f2026c1398d57172d026e365879d0d161a046b880f508fe1c846aa847702e64c52042c6e90dea2b540bd816d1ae2036437486f325ba1bc40a180750dea1b8436586c3030e026c2d48e890aea27fc73b91f504b2021204dc301160e2dcc2f684010296046c9ff829a80eb1ba437a86f10286027c0b8816d1ae21bcc96e817b0dc21b0c0c380750b52026c095869d22ca3cb40d980e701b22c740bf412b82da35c403a86e90de61bd496e809f0de2050c0b886c30136046c0b691f502da1b0c6b8885c813735c40c38aa9012a47d442e40758dd21bd43788143013e05c40b68d71030e01d454e8a9117f22aa43208a7f08c202548fa84cf009e206a04ac1430d2e0e1424b8163025501d60b686f50dd235c43788143013e05c437992dd02f6061c3708197012a2dec5b98ad516862d5c1b68b071c460c04230867700ea376c44590ff0c62060a04ac6e90dea027c04a8acb013607bc4fd409582da1b0c96a86e90dea35c43788143013e05c437992dd02f6061c57787cf092e487c4e683890129065e37486f10286027c0b8816d1ae21bcc96e8187099e125c04d8aef0f9e2aba04dc6e90dea05b46b8809f0de64b740bd818715a22b2c558836b23ea026a08dcb7315aa2d0c9d18a6e813f373437486f102862dec2f886e902da37346b886f3030e) (ReplayFast.packedGroup 6 0x47c007802f05ea0092017c5e70b9630a47a280f10dd2063406586b4804b1dbc2f487150b56169c2f385c7004a35c401494c700ae009c2e5800f28be3d1407886e903fe00bc20e815500ed015e007945f1e8a4a9c03080150ca60dcc0c3866f0cda046402f4025801e30a42f385c70b9616d42f485a70b561dbca2f8f45254e03c403080150ca60dcc6b880d90dd2061ca8c868900ae00ac017826301322604012866f11da025c02f898908be07b42bf82ff108e1f4c42f832112f626649018996805f17a42d38015254e003c0c38d8d02be35d43e18d890cde19b447683eb245e00ba02bc1871e8a17a42d385e70b8e4a9c07886892a3216ac007876f28be018400a865306e635c437494c70cde19b4476805f1b1a057c6ba87c31b1248bc0ab802f80ae353c017800309f2080c04d402f805e085401f405f85ea2604012809700be3a5475380631c25025e17a8e8f1d463844031c51b086d017e4c08989028226a44be8113132500967528d9b1d523ab425980c8802b003c0c3891f040d003e0078577030e005448f830f2566171c0cc400f8aee009422a8015009a4a9c30f81871e8a0c3c03186e9041607540eb81d9265a03c41438d710cde033c211810b0376169c2b485530cba05142e581a1016e054c02f8097017233cc69b8d391a2e33e428d84b925c2063c00740b98172369c6da823d007d02e605c8e5f20ca381205cc03f017208f47588e471daa3864162818f0972146c82a40b99bee419472c40979a7a3b647788e15058d017e2bb8187002a3d14953802508aa187c026820b03b2075c18780cf08461ba42d38145016e018c2b485cb0342154c078865d1ae2042c0dd81d5038e4cb4143805f012d02de1da860d03122fba04bcd7102a6025c6b880d919fe0b0c05b88910171025e6678ce3012e34ea05bccf101ae333c06280b681af385405c86211cc2058470340b99b5236dc6be8d6b1b8a08f40c784b30171033e00a804d030e15dc953861f041635c43748b5b01ae03ca02fc577004a115400a804d254e187c0c38f45061e018c10581d503ae07640e3932d01e20a1c6b880d90dd2108c08581bb09ea169c2b485530cba05142e58cf10342017c0ad81530aa220f44208fef0e82126405b80c5198a32fc6618d9f026a4072062c1610072188467b40b799aa338466e8cdb19a6063c09a84b10f6d02c66738cde812f00e4310405f802a15dc953866f1ae2061c7a2810b265a0c3c3298373245e06fc02f803f1396267417e820d13a5018e3b785e90b4e108a012c0150aee3d146b886e9030e047c02285e90bce169c2e380f3123e082a00ac577002a009406680cb015e1ba40c38f45254e4c843b785e90b8e169c47680631a2a0e0403340638b8e00a43448128804b00541fe86e90aee4ae200fc2a3053e046a00ac6e9002a0adc00f871b0b9a043a00fc01502f215dca5580cf002b15dc7a280150e221c5415c80f1004a007c2e592b2804b15dc00a85a90b4e16ac4c593d7018a3e6409485e70b8e3d1407892a7030e0d541af81dd00cd007e5c58f98802b15dc8fa8b5b1ae21ba495985cd0b9607dc058841d254e3d140c3922f15f210cc337866d11da0384389801f00c64a3422081af022a00fc50781c900b2025c2a780151076201ca53802507e5025e67881c900b203740c58a0f0a9e025c41d8807294e02da04bcd09029e529c07480e507ca0484404401f91da3d1400f88ed2892047c6ee401f8dd2262c04b801f1a2a1152070c1a720ce450404b87a5003a006c00f80e1063613cc09241f7970a17a20bcc71102f105560d68d7102aa0f1c73940678cda1154831868900cd059e6b880d88017002c0b341578016055a0fac00b27fd07b6005840e83c3002c1e041cf80161672004c00b001103ce00580f2839b002c1fc41bb80160dba0dcc00b07d906de0058358834f002ca0641a580163a220d1c00b144106760058e8a8337002c955419780164fea0c9c00b1809060e0058f2c82ff002c96a417b8016093a0b7c00b230905ae005852482c7002c81f414d801652d20a5c00b277505260059338828f002c881414580160ad2095c00b1ead049600586d68237002c38b40fb8016459207ac00b0116138484e40e1803a007c30340d1801638a205fc00b1589029e0c8818d016202fc76b405f875a017a03dc08b16fd010600580d0806b100435d82da806319c419a40178ad6107c3028027003a16a434789ff033a09640b780c0801700d4018811f0e1a002c2a485e9002e1c2c35a955280631b6436f8497002e1c2c35a870d0e1e1b6436e86df00f647d455491b10409002e00b870b0d6a0384005803508a200fc01e81191901002e00b870b0d6a029c65a801718e20b2c5ff80350db61b14361870f0db21c2c36f80e10892113c6508c97155219c401f862d0ca200f40058041032a30fc01881eb03de0ae453340e1814e1b6465986db2a1a005c6388cb3006a1b14361864b008230fc125803e814f03840538879002e1c2c35980350db61b6436f81252a1a125c64240e188a200d205dd11d05c20d0a053c447006901ee03d8c85002e319401a86d9144a2a1411f81cd186501ee01a844f18f21144640870d0e1e1b74385803309f2081201bc633028500d601a80172ae900d636c8a33017601ec01a870d0db2029c01b80e116d630945f240e18dbe)))) (q (q (ReplayFast.packedGroup 6 0x17bc38e8047135a05fc3068a4b0c8a4e8c5584047830e29fc07383d701862b5c1e28ab0806313d403a871d00624e9c39c865320a100c627a80751f4e17840c885b50e7230bc3298d34804747d40058b0700be061c2008aa913ae027c8c0400b89ea01d40c3805f001218242d480450e36172c01183fb1806011c009901b001618ec0184047830e010400940238b52061c00480231e2620cc41b88610fb247449ee8aa906da1a7407d900f15d50116280817b0ede011c56e817514ed008e27a876f037e0a6a00dc4971fb10046068801a80130024a0880d8801300446c8920b002240840118b1b0012050c0c38a991b2201543299191092e219402287d9022e0ca405f9364802340840118b1b0af600240a185ed030e2a643798d910f8a015457e8efd0c26218c9b4883501ce13ec4e3854900f2017c345911d0e363b7c00880bb078a06f40388101026101e69d3807880471bcc38d9021011614ec2bd80091b22008c48181b723fa01ee08080a50279008e81085b50a762bf40c3800902862a6402a805f08c2008c8c8885b10ca3e4c3ec8497268e15fa011c009028619540114009a042364402a825f0cca10e492f9239263e017c7939411249e16d457e80d905c601e458d856f0c4e0d8c00440799c6e4ef46a14055a042061c54c81ef004501365b58d7101b213640c38aa906da0a6c4eb8c1f02fa2bac1e28ad4808b3f643ea886100aa008e8108a248023006c53281871532045c1818b6b270a00446e6819d002e03f459a81f102861b8c7ec85ed0faa1f3c43081650e6a184c04c8b1a8023061c008801b82b6045c57e818715322dac34b86c1004a01d458d801b00be008c0ef80168047061c9c28b1b1532045c1818afd0442289200dc7b900f21c6c358871d0286005c4818653077209842998e21071900360118697075a0124053800d008a017c0ef83c9078a1b04045897f009a0afc732898b0036018e0808106809b0eb434b951b030e1b0400b81e9009a1b5417f806315324e144ad404d875a028a022c04900f60036024800d008a1a5c1e28090808b0eb434b80a7008a0ae415f800d0092008c0a483c9078a05b4358810111421c6c3e285c9276a13242d9804d030202340888f65024e113c5e0404580ba0034053804900461a5c0f4814907920f140b680b700be077c00b8093008a16cc2e48ca9013501161d68697009a11cc08880f304160e140228126813705b41d6869715fa2c6c04d89c708e654b406c40938f8a024a05bc6970123076c5bf404d86320cc2006c05d01a202dc05c83ad03be0034996830f03e603540168091009a129a05cc00d014e008c1e2838501721a5c6fa86b106be0f2a05cc3ad0d2e0e9c97683cb0d6102de12a83ad014e012429183ad0566003473c80a381460e9a053c05d01de125c1388049078a074408090150279012634b86b5075a0f2405b88a080470ee40cf80ef014e0eb40a480b9004636cc2ee80490e35008e05282e703621a5c71f861103be001405f801700be1ac432983dd0fee3bf401140b9830e0eb417782f101822a6405bcfa71b6601d2053c0ef033e470c37a80a71f4e2282053c19f01de061c8e182e703620ee434b8e3f076a058c54c823b0d2e0f743fb81170fc61f447ec8a3b0719026e54c8efd23022c6a044c6f5078a4cbc1e1923906220eb494b81df0292141c04481b902a5017e0c3864124ba017c9cc81870c82497402f809b13aa2b4c0538b27048e487c3eb883516d235c406c8f9d28b615245bd8d710136373400b8401160a01040c940a796d2061c3208ad30602497402f89711ae2154c2d380d91682137c3738b7b1b9a052400b8a6d03e24e8c4d181710f9e050c7c987db24be48e407585b5077228c408082070afe0d1c74f82110f55017e0c3864115d20c0c04d89d516d235c406c805f0aa62d0468d946904821b345fb871a80bf35c406c81870c82026c4ea805f164d026e8fa8b6881330fec26a922c812f138c06c40878d22021a040d4e9045a1cb4a8f40678b66046a031c3fb2999018634e8182805355bc4cf401796be0d046b880d923ea2734031807500c22b9400b81851595005e8fa89cd030e2a746b880d90682018c0308ae5005229a400b8b2115fe487c3ea87bf1456132c0f3406380ce2dc40318c0f15c9019e03385a70ad647d46b88017030e2dcc0b7868b076e25ac604807782d2314a033c01700522b9403182e516e1018e8fa89cd1ae2036409a85531676137c00b8aff1e5621343f58d1b112a2b2a00bcb5f0b52005c5ee807516e61a5405f8fa7014d005e5af89cd1ae203641a0801700c22b9403a85a9055d005e5af8d710ad6005c5b98de3032501860c38a9d1642017e03a817680af01d438e402f89be3e0c371883880530eb45af8b731b6601d4040402583661a5c0cd400f8aee003a00ac1f10651003e0148025257a0054953800f1ae2408495985cd0cde23b422782f507ea00bc27a865d0a7653fc06e803e805f003c0c38025257a4a9c9c888ed07ea19bc17a844f0cda00a41fd80151e8a0dcc6b880d9005e045402b8a4d14ae01644ec89db12f205f44ee405787ea0bd401f805902ba2ae43d68b38805f51240334029804a11049534025805e061c7a286e911da408468a922f039e10bc078802500521a2409481c301820f1c7cc402f88aa009695384491e8a) (ReplayFast.packedGroup 6 0x15ec24240218b42036200fc59f01b1006e3728158802300f412e400d80022aa2005cb6b00030004002c66f0002194c00f800b030e050c002801b001a373400b823b153229940f8933502750036002802100160042002c02102b60004329800b017e184403a80230cd600940068005002e036438f805f0b6a2c6c39c8afc804700840058611075e02fc00f81430002194c0c38317273237343458017033617b401180291635008e0118a7e8053036426c853310b62a64aab8ac88047292c07f8ab08043000433780230016007c010872d00f5008e011871c804300a40108dcd0002194c00581870cde017c00b84cf0476061c94383c5006100a60108dcd0c8a1bd4000800b030e1a2c9cc871d0e3607941db81ad098e05bc0608589023a19bc01b40218d2e008401d802f023600a438d869710a204dc14f84c721a100be010803b00521c6c38e81ad00021a5c005802f008a214409c85d91c7e11bc34282a1094e113c2258c76805f008401d80290d2e02540178021007600a438d871d035a000434b800b0b6625ac08e81c50ade53342278c76805f00ec34b800b282200ba01dc0210016011c09c8b7e80531bd40b980468043002c0b68021008e000438e866f0019008601085c90d2e04da010d15d0042036438d85b5000219ac00f814302e2061c00b808904761a5c329800b026e1f14014402f800e00ec03340218016017c4f18020805300c4014811715320c0c09a8887005e2852018c11710fe2a62000c6b10d261a2c024805f0d2e005c0c380010016011c37a823b022e29940188a988093000435f8046806f002400b4001aa920004011c00b02d9000600f939900021b540a6800b28560c5c6e686b10d2a008c39b8187040e01bc025870300d2050c00b84cf0caa03e46ca4023a906061c103810100a9000657c93992856007c0c3804f1b9a008c35c82f31fae032c0668001039a051c1768607024a05ac935812e8003013c0c38dcd040e01bc9cc801f0a72520c26781011d363a7401b800080473734a15804f2732007c29c8af900160c5c0c387131ede39fc02485c901821adc0658023040e016a025c04b0201013e0c38dcd040e4e6400f8af9045e002ca1583170e3a0f2435b8e3f12d2302c02782ed00b71c0c02ac2391449013e013811122ba0404093404982a63ca406f8048803719bc00d40499f020492023d15d0035011606882de806307c468f8fd8803737340c3800b002e006c01881ef153100c60058a248037005c00f81430016006c3ea886123221954512401b8016061c54c8017003600f414080308037061c00d8a0280633f64556401f8cca007c35b4023a906040200fc6f126fa199491c925f07260b74005801f2626032ca3a811c803f061c0e8800b0cca50ac02f931f0cbe48e492f910b05ba0b9c071808f0ba2302c2678497003e008c53f8a4b0a1a2b5a011c49700be005c0188023153100c600b83fb0802016c019402392b60c0c08b401fa82248e41e2806b00c5002e0058d71006215d4022400b9ae20364007801f0046003c6e68017003e00c40078d7115e215d400540239b9a005c01884f5004500c60188047150201041448add05de2fc2023c00f1b9a005c0188223054e050c2f681f5030e408400f8d7101b229fc57983b3135a2ac426f8ad706024f5409a83bb1ad100c63458d710062191c18680471f4e1c740d183951dbd00c603a8fa7010a1a2c03a86b10ca61c6c6b89021001e4b7400f8dcd002e061c53f8af3036e292c0d18ab103e22be43738301143e40140a1401f801e007c6b880d9001e017c230803120424b7403a871b0b6a15fc423885f0e3a3e9c6e68017030e013c39c921300922a0a027c65320a234fa024c1ef141900c6024868b0ad6003c02f8dcd002e35c4018804e8093012402a86cd28d1015638e931b21fa1ad2024c9431aca02ac35a401f8912007c81084891ae237340c381b7009201d438d871d0346240c1e3839b04f6287c11881cd0286125c10384cf0202285a024c68b091235c432380490e361c745eb81a280931a2c24480479ae225ac03b401f8d16011c365807528f2169c00f86b4808f35c41d982231dae3e9c04340319b9a005c0048d7101b217bc0188079011a011c03a92dd0e3a01540248ad8808f023403c8dcd002e00246b8867301b200c402385ef0b4e0524039408d80f2373400b80091ae219cc06c8031008e17bc0468c0f00e502366e6801725ba2c2c55b93a314a501e66e68017001235c433980d90062011c2f7807925ba2c2c55b89b5274605fc52940799b9a005c0048d710ce6036401880470bde01e45ee89bb134a42144c84079836636ca039c07315b6301c02a407388c2137c02a8aad06021b9c87f85b522c24c8a02ac303026a3cac423884d10f61fac37092372019013e004800b01b20114011804700be061c2f78a8314ea2a3437384df17ba267c0278a79018e0c1c9d7404f8012017c06c800b008a008c2308047030e2a0c5ee85a7131e0524036804f0202125c6dc404781b24a1c1e286f50476061c02f85ef0e3616d409980472a26212443a920d1a36380a023ca8d15b629640f880728047017c2f7800915e22bcc2d380231a362ac2011c4df030e29fc9ea93a30fca292c3608149135a257c56b400b8012002c06c805f004600c4579818714fe515c27a807509b2)) (q (ReplayFast.packedGroup 6 0x349bd800302510036000803b002e010c0268069001609c41d6800d0a11000600a81870002003a002c01300890006012856f008200d402b80010026011400281ef05fa013c2f68b62800b001401f400984322902001c40b0832005c28486cd09ce011c01a8069005a000c135827100b9000e205853b0052005c28486cd008e01a420c84e7030e105c01689c30046071c143803300d600d436a800709ea00c400980490096016c00f800900b2194c1c383c701520eb40068f3f03d205140ad800300e201cc058806501a6014c01c8cc10c6a332201cc039215601fa029cd2100a63342039caa1159a2db49e28b7480e334746978d271a4a343c6628d290cea2c02032cced19de014c65e40039c2a019439d873d0f5e1d247e6807f000603b40698d611ac60b3480e4019803238c2037c019025901b600c94c880670454019406b823e00ca021c043006500f600c834a807700ec0194031807a00cc0918030806b00d4019402f805e005c6f240698066061c0078069007e00d4009805f0ca62b1c261803d035101a60098a6280cf00045b14063800200fa01bc03d006d00260ee800880c3040c004405f9646002202ec52b0011016e229800880b30fd40044057a81e002202ad3410011013e9208008809b4df4004404ba54e0022024cf990011011e7c6800880871bf400440418dd2002201ec667001100ee37f8008806f4854004403587020022019d235001100c67998008805700ac5d382710ee500be2b88008801f0024000800f152d002e0058820804b3ec400440218012003c0194019a902002200bc009254e00247a2800917b216bc00b82250b5a19bc4f188ed0042169c00386fd004a1414220844f249205340178cc7022a043401f820705ea072402c843700323a4c6c9842b1a0500be094919d005d009600486fd17b2089400b85ad11da00842d785a709ea00c401288df040e00ec01b803480770aa422a4025800e382c0124037801219bc10382f507b63a4c6818e9509fe3a3a01ace6b1cce33ec27f8e688063002411285ad0cde005c5ec85af0b4e262c08f850b006203dc017403180122f6411280170cde16bc01084e729fa169c017c8df040e1f0c4e2401f8e361c7483f9300802f00245ec89e30cde089447685af0b4e16b438a8711003e1bf400b86d509ce1414017898b00e2072c1fe82fa805f001c0128129022202f41a84025998e052c22a401f80122f644f1866f044a16bc2d385ad000e1c5438887050d9a142c227815102624cb41ec401780121a945ec8017003e002410586e90255007e00480070a16169c0108025094202bc059801e804b00243888715000e169c01082c1087610c400fd3012565005e0048bd913c61c4438a86a50a16169c2d68411002e1b3c5d381e10e020c6c30f80db089e0f6409440178012142c95380090dfa078a00ac2250011004e0078008801b1b5473c89ed074d002e2b78d5d17010026004853b00190026000801300120a1c0008b290016003403a801e801300c400089d71652009400991b10012017c005800d02ce408426c83d7168600dc5759399005d004e02e8aa8801300045378025165200c418e91b10076005c9ee80150faa1f5c4308835006a2c1c0058009034a004c1db403b8062002c00690210691004e006818700820d2400940378bde17c40238016806347d40054025807a00fa00fc001030e01840b3836d036605dc7a8400d80022dac8108001168600045b591f50002061c1b68b6b02ce137c0068aa906060e1c4eb813507ae0a6ca3486cd0e3616d47cb83b9250e08a2006c00d009200ec01880a50002061c5378aa9007e07ac17a80130016007c4eb807d016a1ef43e9925106522b548d883c5268651a42d3856b0f4a141c03684211bfa409c6c9401f8016059c000818700260bd45548a6f007e07ac01880a5006e017c230804307a6009400f4043a732050c000803f030e2aa41c28ad5010206d2018c001027d007e7498ee900860e12006c001003e0034575402f95aa1b9c58e400d8062001c0c3800d075a00bc02f80012732002c58381670c8e118434d80170bde2d0c26f8ad506021b9c33d82610b4e15aca3489ff0daa35b2018c031001600bc02f804d0d36005c01d84610002061c810804b162e211c4188b2905360b6a026d39900ea061c1d6811b0e361c742e581ad0bba0f1c0608071070a0ec2025c07520421c6c58b93a4803f0a1c00081870d22012400683ad0096007c08d404b8d220eb4323800a8093000457540078aa6002c00384e10a22155c376822517b2154c9e987271f6a45cc3ca8fb70042022c33384190882113c07a9249029a266c2a1957b020a042408a94fd11be1f0ca758d8f1d0a3a0c6808e81091a151a003c9e3000e37345d94007830e001a022c00116b9001e4f180070089011e97f8142806f011c3468036803f01d40c3804b002e01244eb8b2916d60db45378e23003e05dc575804d0141012e005804b0bee013c8ab8aea809f013c02485a7013a2c1c4eb91b1119629ba027c1870019012e0c3800d030e125c00f85a70092275c0418b28809316ac0054047830e00bc022c001002500ee0008b06806f0ebc0cb800a805f002c01783c7175100be017826d0e42015c00585cb03824c6a018c167001500be1d793a9074100a604b80210a1100962bd84828047) (q (ReplayFast.packedGroup 2 0x19a000c18700aa00140008003006a004c0304003801e018c2f6865503de002405684d709b6137410a81ef0caa1b9418085ed080613dc0d5801100321f3c02887dd10d2006c036803d00de0a4c2358ff3032a074c26084d28003008402f802f0076005c01a80430002001c026806900160074013802b18c2) (ReplayFast.packedGroup 0 0x1b80010026)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36157 : (runProg 6 (evenMask 217) (s36157,get4 s36157 0) p36157).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z612 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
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
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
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
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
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
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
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
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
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
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2522 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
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
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4051 := (m.poolC true [13, 19] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6170 := (m.poolC false [10, 12] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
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
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h8 h32 h64 h69 h74 h76 h84 h96 h100 h104 h119 h127
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u36 := (R u100 Z1818 100)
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
  have u60 := (R u64 (R u62 (R u32 Z3277 32) 62) 64)
  have u56 := (R u64 (R u62 (R u32 Z3279 32) 62) 64)
  have u48 := (R u64 (R u62 (R u32 Z3280 32) 62) 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s36157 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z909,(R (R Z5112 u56 56) u84 84),Z909,Z909⟩,⟨Z1729,Z6226,Z1729,Z1729⟩,⟨(R u121 Z2548 121),(R Z7143 u74 74),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R Z269 u8 8),Z3823,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨(R Z1073 u69 69),(R Z5375 u48 48),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R Z1920 u69 69),Z6554,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2766 u119 119) u125 125),Z7494,(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4303 u56 56),(R u76 Z520 76),(R u76 Z520 76)⟩,⟨(R u57 Z1239 57),Z5743,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6793,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R Z3118 u128 128),Z7785,(R Z3118 u128 128),(R Z3118 u128 128)⟩⟩,⟨⟨(R Z703 u74 74),(R Z4915 u84 84),(R Z703 u74 74),(R Z703 u74 74)⟩,⟨(R u76 Z1430 76),Z5962,(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6932,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3679,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z943,(R (R Z5173 u48 48) u84 84),Z943,Z943⟩,⟨Z1758,Z6326,Z1758,Z1758⟩,⟨Z2605,(R Z7267 u104 104),Z2605,Z2605⟩⟩,⟨⟨(R u7 Z309 7),Z3955,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1105,(R Z5409 u56 56),Z1105,Z1105⟩,⟨Z1968,Z6638,Z1968,Z1968⟩,⟨Z2838,Z7533,Z2838,Z2838⟩⟩,⟨⟨(R u76 Z590 76),(R Z4543 u56 56),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5777 u60 60),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2210,(R Z6828 u119 119),Z2210,Z2210⟩,(R (R u127 (R (R Z3261 u119 119) u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z740 71),(R Z4959 u48 48),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1495 u125 125),(R Z6026 u119 119),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u126 Z2380 126),Z6960,(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3503⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3729,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z978,Z5213,Z978,Z978⟩,⟨(R u100 Z1847 100),Z6390,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2648,Z7320,Z2648,Z2648⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),(R Z4127 u84 84),(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨Z1128,(R Z5486 u60 60),Z1128,Z1128⟩,⟨(R u7 Z1996 7),Z6718,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7590,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z628,(R Z4623 u48 48),Z628,Z628⟩,⟨Z1347,(R Z5812 u60 60),Z1347,Z1347⟩,⟨Z2238,(R Z6885 u74 74),Z2238,Z2238⟩,Z3355⟩,⟨⟨Z799,(R Z5036 u48 48),Z799,Z799⟩,⟨(R Z1579 u63 63),Z6090,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨Z2428,Z7016,Z2428,Z2428⟩,Z3533⟩⟩,⟨⟨⟨Z141,Z3780,Z141,Z141⟩,⟨Z1023,(R Z5294 u48 48),Z1023,Z1023⟩,⟨Z1879,Z6478,Z1879,Z1879⟩,⟨(R u100 Z2695 100),Z7384,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u65 Z431 65),Z4211,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1169 71),(R (R Z5569 u48 48) u56 56),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2112 121),(R Z6742 u74 74),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3018,Z7671,Z3018,Z3018⟩⟩,⟨⟨Z657,(R Z4686 u60 60),Z657,Z657⟩,⟨Z1381,(R Z5843 u48 48),Z1381,Z1381⟩,⟨(R u100 Z2276 100),Z6904,(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3413⟩,⟨⟨(R u65 Z853 65),(R (R Z5066 u48 48) u84 84),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1663 1),(R Z6154 u74 74),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2501 u104 104) u128 128),(R Z7075 u74 74),(R (R Z2501 u104 104) u128 128),(R (R Z2501 u104 104) u128 128)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3644,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z913 u84 84),(R (R Z5150 u48 48) u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R Z1738 u36 36),Z6254,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2560,(R (R Z7165 u74 74) u104 104),Z2560,Z2560⟩⟩,⟨⟨Z288,Z3833,Z288,Z288⟩,⟨Z1077,Z5385,Z1077,Z1077⟩,⟨Z1924,Z6570,Z1924,Z1924⟩,⟨(R (R Z2771 u119 119) u125 125),Z7499,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z526 76),Z4339,(R u76 Z526 76),(R u76 Z526 76)⟩,⟨(R u121 Z1265 121),(R Z5754 u48 48),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R Z2185 u74 74),Z6800,(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R Z3123 u128 128),Z7806,(R Z3123 u128 128),(R Z3123 u128 128)⟩⟩,⟨⟨(R u7 Z710 7),Z4926,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1461,Z5978,Z1461,Z1461⟩,⟨Z2323,Z6939,Z2323,Z2323⟩,Z3458⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3692,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z964 u84 84),(R (R Z5180 u56 56) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1788 u36 36),Z6342,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2611,Z7293,Z2611,Z2611⟩⟩,⟨⟨(R u7 Z316 7),Z4059,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1109,(R (R Z5415 u56 56) u60 60),Z1109,Z1109⟩,⟨(R Z1973 u104 104),(R Z6674 u104 104),(R Z1973 u104 104),(R Z1973 u104 104)⟩,⟨(R (R Z2849 u56 56) u63 63),Z7548,(R (R Z2849 u56 56) u63 63),(R (R Z2849 u56 56) u63 63)⟩⟩,⟨⟨(R u76 (R Z594 u74 74) 76),(R Z4563 u48 48),(R u76 (R Z594 u74 74) 76),(R u76 (R Z594 u74 74) 76)⟩,⟨(R (R Z1314 u30 30) u58 58),(R (R Z5786 u56 56) u60 60),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2222,(R Z6834 u104 104),Z2222,Z2222⟩,Z3319⟩,⟨⟨(R u71 Z748 71),Z5006,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1499 u125 125),Z6042,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 Z2388 126),Z6967,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3738,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z982,(R Z5261 u48 48),Z982,Z982⟩,⟨(R u100 Z1854 100),Z6410,(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R Z2660 u119 119),Z7332,(R Z2660 u119 119),(R Z2660 u119 119)⟩⟩,⟨⟨(R u71 Z365 71),(R Z4151 u84 84),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1137 7),(R (R Z5492 u48 48) u60 60),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2021 71),Z6724,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2953 121),Z7594,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z635,(R Z4643 u60 60),Z635,Z635⟩,⟨Z1364,(R (R Z5820 u48 48) u56 56),Z1364,Z1364⟩,⟨Z2242,(R Z6889 u74 74),Z2242,Z2242⟩,Z3373⟩,⟨⟨(R u1 Z814 1),Z5043,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u127 Z1595 127),(R Z6106 u74 74),(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨Z2434,(R Z7026 u119 119),Z2434,Z2434⟩,Z3547⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3786,(R (R Z165 u12 12) u36 36),(R (R Z165 u12 12) u36 36)⟩,⟨Z1049,(R Z5301 u60 60),Z1049,Z1049⟩,⟨Z1897,Z6502,Z1897,Z1897⟩,⟨Z2703,Z7405,Z2703,Z2703⟩⟩,⟨⟨Z460,Z4239,Z460,Z460⟩,⟨(R u32 Z1187 32),(R Z5582 u60 60),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨(R u121 Z2121 121),Z6750,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7691,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z4699 u56 56),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1387,(R (R Z5848 u48 48) u60 60),Z1387,Z1387⟩,⟨Z2280,(R Z6912 u104 104),Z2280,Z2280⟩,Z3422⟩,⟨⟨Z864,(R Z5073 u84 84),Z864,Z864⟩,⟨(R u65 Z1692 65),Z6170,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2506 u104 104) u128 128),(R Z7084 u74 74),(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3651,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R Z5159 u84 84),Z922,Z922⟩,⟨Z1746,Z6278,Z1746,Z1746⟩,⟨(R Z2584 u58 58),Z7207,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨Z292,Z3840,Z292,Z292⟩,⟨(R Z1097 u30 30),(R Z5395 u60 60),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1937,Z6602,Z1937,Z1937⟩,⟨(R u126 Z2807 126),Z7515,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z545,(R Z4362 u60 60),Z545,Z545⟩,⟨(R u121 Z1274 121),(R Z5766 u60 60),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2189,Z6808,Z2189,Z2189⟩,⟨(R u126 Z3207 126),(R Z7825 u104 104),(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u7 Z719 7),(R Z4935 u60 60),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5994,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2334,Z6947,Z2334,Z2334⟩,Z3472⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z969,(R (R Z5188 u60 60) u84 84),Z969,Z969⟩,⟨(R u100 Z1793 100),Z6358,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2620,Z7300,Z2620,Z2620⟩⟩,⟨⟨(R u71 Z321 71),Z4091,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1118,(R Z5462 u60 60),Z1118,Z1118⟩,⟨(R u7 Z1981 7),Z6690,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R Z2925 u104 104) u119 119) u128 128),(R Z7573 u104 104),(R (R (R Z2925 u104 104) u119 119) u128 128),(R (R (R Z2925 u104 104) u119 119) u128 128)⟩⟩,⟨⟨(R u76 (R Z598 u74 74) 76),(R Z4579 u56 56),(R u76 (R Z598 u74 74) 76),(R u76 (R Z598 u74 74) 76)⟩,⟨Z1325,(R Z5797 u48 48),Z1325,Z1325⟩,⟨Z2228,Z6846,Z2228,Z2228⟩,Z3324⟩,⟨⟨Z758,Z5013,Z758,Z758⟩,⟨(R u126 Z1544 126),Z6058,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u126 Z2394 126),Z6982,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3754,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z986,Z5273,Z986,Z986⟩,⟨(R u100 Z1864 100),(R Z6430 u104 104),(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨(R Z2665 u119 119),Z7337,(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨Z387,(R Z4170 u84 84),Z387,Z387⟩,⟨(R u7 Z1145 7),(R Z5503 u56 56),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56),(R Z6730 u119 119),(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2055 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R u121 Z2961 121),Z7606,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z646 u69 69),(R (R Z4662 u48 48) u56 56),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1370,(R Z5829 u56 56),Z1370,Z1370⟩,⟨(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60),(R Z6893 u74 74),(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60),(R (R (R (R Z2268 u12 12) u36 36) u48 48) u60 60)⟩,Z3380⟩,⟨⟨(R u1 Z827 1),(R Z5049 u60 60),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u32 Z1611 32),(R Z6122 u74 74),(R u32 Z1611 32),(R u32 Z1611 32)⟩,⟨(R u127 Z2441 127),(R Z7056 u74 74),(R u127 Z2441 127),(R u127 Z2441 127)⟩,Z3564⟩⟩,⟨⟨⟨(R u100 (R u76 Z185 76) 100),Z3801,(R u100 (R u76 Z185 76) 100),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1054,Z5318,Z1054,Z1054⟩,⟨Z1902,Z6518,Z1902,Z1902⟩,⟨(R Z2714 u84 84),Z7417,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨Z493,Z4255,Z493,Z493⟩,⟨Z1224,(R Z5715 u60 60),Z1224,Z1224⟩,⟨(R u121 Z2128 121),Z6757,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z7723 u104 104),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨Z686,(R Z4713 u60 60),Z686,Z686⟩,⟨Z1393,(R Z5858 u60 60),Z1393,Z1393⟩,⟨(R u76 Z2284 76),Z6920,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3428⟩,⟨⟨Z882,(R (R Z5086 u60 60) u84 84),Z882,Z882⟩,⟨(R u65 Z1700 65),Z6186,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u57 Z2518 57),(R Z7116 u74 74),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3671,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z938,(R Z5168 u84 84),Z938,Z938⟩,⟨(R u100 Z1753 100),Z6310,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2592,(R Z7222 u104 104),Z2592,Z2592⟩⟩,⟨⟨(R Z296 u69 69),Z3866,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5401 u48 48) u60 60),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1956,Z6618,Z1956,Z1956⟩,⟨(R u126 Z2815 126),Z7520,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u76 Z580 76),(R Z4414 u60 60),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u121 Z1280 121),(R (R Z5771 u48 48) u56 56),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2197,Z6814,Z2197,Z2197⟩,⟨(R u127 Z3256 127),Z7838,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u7 Z725 7),Z4947,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1481,(R Z6010 u104 104),Z1481,Z1481⟩,⟨(R Z2345 u125 125),Z6953,(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3716,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z974,(R Z5201 u48 48),Z974,Z974⟩,⟨(R u100 Z1799 100),Z6374,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨Z2637,Z7307,Z2637,Z2637⟩⟩,⟨⟨(R u71 Z329 71),(R Z4111 u56 56),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1124,(R Z5478 u56 56),Z1124,Z1124⟩,⟨(R u7 Z1990 7),(R Z6710 u119 119),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z2930 u104 104) u128 128),Z7584,(R (R Z2930 u104 104) u128 128),(R (R Z2930 u104 104) u128 128)⟩⟩,⟨⟨Z620,Z4603,Z620,Z620⟩,⟨(R Z1339 u74 74),(R Z5804 u56 56),(R Z1339 u74 74),(R Z1339 u74 74)⟩,⟨Z2234,(R Z6869 u104 104),Z2234,Z2234⟩,Z3341⟩,⟨⟨Z788,(R Z5022 u48 48),Z788,Z788⟩,⟨Z1553,Z6074,Z1553,Z1553⟩,⟨(R Z2423 u48 48),Z6995,(R Z2423 u48 48),(R Z2423 u48 48)⟩,Z3525⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3763,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z990,(R Z5283 u60 60),Z990,Z990⟩,⟨(R u100 Z1868 100),(R Z6446 u119 119),(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨(R (R Z2689 u36 36) u56 56),(R Z7348 u104 104),(R (R Z2689 u36 36) u56 56),(R (R Z2689 u36 36) u56 56)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4183 u60 60) u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1158 71),(R Z5549 u60 60),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),(R Z6735 u74 74),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7623 u104 104),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R Z651 u69 69),Z4675,(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1376,(R Z5838 u48 48),Z1376,Z1376⟩,⟨(R u76 Z2272 76),(R Z6897 u74 74),(R u76 Z2272 76),(R u76 Z2272 76)⟩,Z3386⟩,⟨⟨(R u65 Z845 65),(R Z5057 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u32 Z1623 32),(R Z6138 u74 74),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨Z2449,(R Z7064 u74 74),Z2449,Z2449⟩,Z3570⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3809,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1064,(R Z5338 u60 60),Z1064,Z1064⟩,⟨Z1909,Z6538,Z1909,Z1909⟩,⟨(R (R Z2741 u54 54) u61 61),Z7484,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R Z515 u12 12),Z4283,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1232 u96 96),(R Z5734 u48 48),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2151,(R Z6774 u104 104),Z2151,Z2151⟩,⟨(R u121 Z3059 121),Z7752,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z699 u74 74),(R Z4904 u84 84),(R Z699 u74 74),(R Z699 u74 74)⟩,⟨(R u32 Z1399 32),(R (R Z5866 u56 56) u60 60),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u100 (R u76 Z2288 76) 100),Z6926,(R u100 (R u76 Z2288 76) 100),(R u100 (R u76 Z2288 76) 100)⟩,Z3445⟩,⟨⟨Z897,(R (R Z5099 u56 56) u84 84),Z897,Z897⟩,⟨Z1706,Z6202,Z1706,Z1706⟩,⟨(R u121 Z2541 121),(R Z7124 u74 74),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3637,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z910,(R (R Z5113 u60 60) u84 84),Z910,Z910⟩,⟨Z1732,(R Z6230 u119 119),Z1732,Z1732⟩,⟨(R u121 Z2550 121),(R Z7156 u74 74),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R Z270 u8 8),Z3824,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨(R Z1074 u69 69),(R Z5380 u60 60),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R Z1921 u69 69),Z6558,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R (R Z2767 u119 119) u125 125),Z7495,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z522 76),(R Z4306 u60 60),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R u57 Z1242 57),(R Z5745 u60 60),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2164,Z6795,Z2164,Z2164⟩,⟨(R Z3119 u128 128),(R Z7789 u104 104),(R Z3119 u128 128),(R Z3119 u128 128)⟩⟩,⟨⟨(R Z704 u74 74),(R (R Z4918 u56 56) u84 84),(R Z704 u74 74),(R Z704 u74 74)⟩,⟨(R u76 Z1436 76),Z5966,(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6933,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3689,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z954,(R (R (R Z5175 u48 48) u56 56) u84 84),Z954,Z954⟩,⟨Z1763,(R Z6330 u104 104),Z1763,Z1763⟩,⟨Z2607,(R Z7278 u104 104),Z2607,Z2607⟩⟩,⟨⟨(R u7 Z310 7),(R Z4050 u84 84),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1106,(R Z5410 u60 60),Z1106,Z1106⟩,⟨Z1969,(R Z6650 u119 119),Z1969,Z1969⟩,⟨(R (R Z2846 u56 56) u63 63),Z7539,(R (R Z2846 u56 56) u63 63),(R (R Z2846 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z591 76),(R Z4546 u60 60),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5779,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2216,Z6829,Z2216,Z2216⟩,(R u127 (R (R Z3263 u119 119) u125 125) 127)⟩,⟨⟨(R u71 Z742 71),Z4962,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1496 u125 125),(R Z6030 u74 74),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2382 126),Z6961,(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3732,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z979,Z5216,Z979,Z979⟩,⟨(R u100 Z1848 100),Z6394,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2649,Z7322,Z2649,Z2649⟩⟩,⟨⟨(R u71 Z361 71),(R Z4131 u84 84),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1129,(R Z5489 u48 48),Z1129,Z1129⟩,⟨(R u7 Z1997 7),Z6719,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2949 121),Z7591,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z629,Z4631,Z629,Z629⟩,⟨Z1349,(R (R Z5814 u56 56) u60 60),Z1349,Z1349⟩,⟨Z2239,(R Z6886 u74 74),Z2239,Z2239⟩,Z3357⟩,⟨⟨(R u76 Z802 76),(R Z5037 u48 48),(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1591,Z6094,Z1591,Z1591⟩,⟨Z2429,(R Z7017 u104 104),Z2429,Z2429⟩,Z3534⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3782,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨Z1032,(R (R Z5295 u48 48) u56 56),Z1032,Z1032⟩,⟨Z1885,(R Z6490 u119 119),Z1885,Z1885⟩,⟨Z2697,Z7398,Z2697,Z2697⟩⟩,⟨⟨(R Z436 u74 74),(R Z4227 u48 48),(R Z436 u74 74),(R Z436 u74 74)⟩,⟨(R u71 Z1172 71),(R (R Z5570 u48 48) u60 60),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2115 121),(R Z6744 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z3032 57),Z7676,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z663,(R Z4687 u60 60),Z663,Z663⟩,⟨Z1384,(R (R Z5844 u48 48) u56 56),Z1384,Z1384⟩,⟨(R u100 (R u76 Z2277 76) 100),Z6905,(R u100 (R u76 Z2277 76) 100),(R u100 (R u76 Z2277 76) 100)⟩,Z3415⟩,⟨⟨(R u65 Z854 65),(R Z5067 u84 84),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1666 1),(R Z6158 u74 74),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2503 u128 128),(R (R Z7077 u74 74) u104 104),(R Z2503 u128 128),(R Z2503 u128 128)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3645,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z914 u84 84),(R (R Z5154 u56 56) u84 84),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u100 Z1740 100),Z6262,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2576,(R Z7168 u74 74),Z2576,Z2576⟩⟩,⟨⟨Z289,Z3835,Z289,Z289⟩,⟨Z1079,Z5386,Z1079,Z1079⟩,⟨Z1925,Z6574,Z1925,Z1925⟩,⟨(R u126 Z2800 126),Z7506,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u76 Z529 76),(R Z4343 u48 48),(R u76 Z529 76),(R u76 Z529 76)⟩,⟨(R u121 Z1268 121),(R Z5759 u60 60),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R Z2186 u74 74),Z6802,(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u126 Z3204 126),(R Z7808 u104 104),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4927,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1464,Z5982,Z1464,Z1464⟩,⟨Z2325,(R Z6941 u104 104),Z2325,Z2325⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3694,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z966 u84 84),(R (R Z5181 u60 60) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1790 u36 36),(R Z6346 u119 119),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2612,Z7294,Z2612,Z2612⟩⟩,⟨⟨(R (R u7 Z317 7) u8 8),Z4063,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,⟨Z1112,(R Z5428 u56 56),Z1112,Z1112⟩,⟨(R Z1974 u104 104),(R Z6678 u104 104),(R Z1974 u104 104),(R Z1974 u104 104)⟩,⟨(R (R Z2850 u56 56) u63 63),(R Z7552 u104 104),(R (R Z2850 u56 56) u63 63),(R (R Z2850 u56 56) u63 63)⟩⟩,⟨⟨(R u76 (R Z595 u74 74) 76),Z4567,(R u76 (R Z595 u74 74) 76),(R u76 (R Z595 u74 74) 76)⟩,⟨Z1315,(R Z5793 u56 56),Z1315,Z1315⟩,⟨Z2223,Z6835,Z2223,Z2223⟩,Z3321⟩,⟨⟨(R u71 Z749 71),Z5008,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u126 Z1533 126),Z6046,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u126 Z2390 126),Z6974,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3739,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z983,(R Z5266 u60 60),Z983,Z983⟩,⟨(R u100 Z1858 100),Z6418,(R u100 Z1858 100),(R u100 Z1858 100)⟩,⟨(R Z2661 u119 119),Z7333,(R Z2661 u119 119),(R Z2661 u119 119)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4154 u84 84),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1139 7),(R Z5497 u60 60),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R Z2024 u104 104) u119 119),Z6725,(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨(R u121 Z2955 121),Z7595,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z637,(R Z4651 u48 48),Z637,Z637⟩,⟨Z1365,(R (R Z5821 u48 48) u60 60),Z1365,Z1365⟩,⟨(R (R (R Z2263 u36 36) u48 48) u60 60),(R Z6890 u74 74),(R (R (R Z2263 u36 36) u48 48) u60 60),(R (R (R Z2263 u36 36) u48 48) u60 60)⟩,Z3375⟩,⟨⟨(R u1 Z817 1),(R Z5044 u56 56),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u127 Z1597 127),(R Z6110 u74 74),(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u127 Z2435 127),(R Z7042 u74 74),(R u127 Z2435 127),(R u127 Z2435 127)⟩,Z3550⟩⟩,⟨⟨⟨(R (R (R Z166 u8 8) u12 12) u36 36),Z3795,(R (R (R Z166 u8 8) u12 12) u36 36),(R (R (R Z166 u8 8) u12 12) u36 36)⟩,⟨Z1050,(R Z5305 u60 60),Z1050,Z1050⟩,⟨Z1898,Z6506,Z1898,Z1898⟩,⟨(R u100 Z2704 100),(R Z7406 u104 104),(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨(R Z461 u12 12),(R Z4243 u56 56),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u32 Z1193 32),(R (R Z5584 u56 56) u60 60),(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u121 Z2123 121),Z6751,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z3046 121),Z7695,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z4702 u60 60),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1389,(R (R (R Z5850 u48 48) u56 56) u60 60),Z1389,Z1389⟩,⟨(R u76 Z2281 76),Z6913,(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3424⟩,⟨⟨Z875,(R Z5079 u84 84),Z875,Z875⟩,⟨(R u65 Z1694 65),Z6174,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2507,(R Z7096 u74 74),Z2507,Z2507⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3661,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z924,(R (R Z5162 u56 56) u84 84),Z924,Z924⟩,⟨(R u100 Z1749 100),Z6294,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z7210 u104 104),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z293,Z3841,Z293,Z293⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5397 u48 48),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6606,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u126 Z2809 126),Z7516,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u76 Z577 76),Z4391,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u121 Z1276 121),(R Z5768 u48 48),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2191,Z6811,Z2191,Z2191⟩,⟨(R u126 Z3208 126),Z7828,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u7 Z720 7),Z4941,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1474,Z5998,Z1474,Z1474⟩,⟨Z2336,Z6948,Z2336,Z2336⟩,Z3475⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z971,(R (R (R Z5190 u56 56) u60 60) u84 84),Z971,Z971⟩,⟨(R u100 Z1794 100),Z6362,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2623,Z7301,Z2623,Z2623⟩⟩,⟨⟨(R u71 Z322 71),(R Z4095 u48 48),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1119,(R Z5466 u48 48),Z1119,Z1119⟩,⟨(R u7 Z1984 7),Z6694,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R Z2926 u119 119) u128 128),Z7578,(R (R Z2926 u119 119) u128 128),(R (R Z2926 u119 119) u128 128)⟩⟩,⟨⟨Z599,(R Z4582 u60 60),Z599,Z599⟩,⟨Z1336,(R (R Z5799 u48 48) u56 56),Z1336,Z1336⟩,⟨Z2230,Z6857,Z2230,Z2230⟩,Z3326⟩,⟨⟨(R u32 Z761 32),(R Z5014 u48 48),(R u32 Z761 32),(R u32 Z761 32)⟩,⟨(R u126 Z1545 126),Z6062,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2396,Z6986,Z2396,Z2396⟩,Z3521⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3755,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z987,(R Z5275 u60 60),Z987,Z987⟩,⟨(R (R u100 Z1865 100) u104 104),Z6434,(R (R u100 Z1865 100) u104 104),(R (R u100 Z1865 100) u104 104)⟩,⟨Z2666,Z7339,Z2666,Z2666⟩⟩,⟨⟨(R u1 Z389 1),(R (R Z4178 u56 56) u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1146 7),(R Z5504 u60 60),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),(R Z6731 u74 74),(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56),(R (R (R (R Z2056 u8 8) u36 36) u48 48) u56 56)⟩,⟨(R u121 Z2962 121),(R Z7607 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4663 u48 48) u56 56),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨Z1372,(R Z5830 u60 60),Z1372,Z1372⟩,⟨Z2269,(R Z6894 u74 74),Z2269,Z2269⟩,Z3382⟩,⟨⟨Z833,(R Z5051 u56 56),Z833,Z833⟩,⟨(R u32 Z1612 32),(R Z6126 u74 74),(R u32 Z1612 32),(R u32 Z1612 32)⟩,⟨(R u127 Z2443 127),(R Z7060 u74 74),(R u127 Z2443 127),(R u127 Z2443 127)⟩,Z3566⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3805,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1056,Z5321,Z1056,Z1056⟩,⟨Z1903,Z6526,Z1903,Z1903⟩,⟨Z2719,Z7428,Z2719,Z2719⟩⟩,⟨⟨Z506,Z4259,Z506,Z506⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5723 u60 60),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨Z2131,(R Z6759 u104 104),Z2131,Z2131⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z7725 u104 104),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨Z687,(R Z4715 u60 60),Z687,Z687⟩,⟨Z1394,(R (R Z5860 u56 56) u60 60),Z1394,Z1394⟩,⟨(R u100 Z2285 100),Z6922,(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3430⟩,⟨⟨Z885,(R Z5093 u84 84),Z885,Z885⟩,⟨(R u65 Z1701 65),Z6190,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u57 Z2522 57),(R Z7118 u74 74),(R u57 Z2522 57),(R u57 Z2522 57)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3674,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z940,(R (R Z5169 u56 56) u84 84),Z940,Z940⟩,⟨(R u100 Z1754 100),Z6314,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2596,Z7236,Z2596,Z2596⟩⟩,⟨⟨(R Z297 u69 69),Z3868,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5404,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1957,Z6622,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z7524,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u76 Z581 76),(R Z4415 u60 60),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1282,(R (R Z5772 u48 48) u60 60),Z1282,Z1282⟩,⟨Z2198,Z6816,Z2198,Z2198⟩,⟨(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R Z7844 u104 104),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3258 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z733 71),Z4948,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1484,Z6014,Z1484,Z1484⟩,⟨(R Z2346 u125 125),Z6955,(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3725,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z975,Z5204,Z975,Z975⟩,⟨Z1803,Z6378,Z1803,Z1803⟩,⟨Z2642,Z7308,Z2642,Z2642⟩⟩,⟨⟨(R u71 Z330 71),(R Z4115 u60 60),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1125,(R Z5479 u60 60),Z1125,Z1125⟩,⟨(R u7 Z1992 7),(R Z6713 u74 74),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z2945 57),Z7586,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z621,(R Z4611 u56 56),Z621,Z621⟩,⟨(R Z1340 u74 74),(R Z5805 u60 60),(R Z1340 u74 74),(R Z1340 u74 74)⟩,⟨Z2235,Z6870,Z2235,Z2235⟩,Z3351⟩,⟨⟨(R u76 Z791 76),(R Z5027 u60 60),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨(R u32 Z1554 32),Z6078,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R (R Z2425 u48 48) u63 63),Z7003,(R (R Z2425 u48 48) u63 63),(R (R Z2425 u48 48) u63 63)⟩,Z3527⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3775,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z992,(R Z5290 u60 60),Z992,Z992⟩,⟨(R (R u100 Z1869 100) u104 104),Z6450,(R (R u100 Z1869 100) u104 104),(R (R u100 Z1869 100) u104 104)⟩,⟨(R (R (R Z2691 u36 36) u56 56) u60 60),Z7353,(R (R (R Z2691 u36 36) u56 56) u60 60),(R (R (R Z2691 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z427 65),Z4191,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1161 71),(R Z5557 u60 60),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2091 57),(R Z6736 u74 74),(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7637,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z652,Z4679,Z652,Z652⟩,⟨Z1377,(R Z5839 u48 48),Z1377,Z1377⟩,⟨(R u100 Z2273 100),(R Z6898 u74 74),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3388⟩,⟨⟨(R u65 Z847 65),(R Z5058 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u64 (R u32 Z1626 32) 64),(R Z6142 u74 74),(R u64 (R u32 Z1626 32) 64),(R u64 (R u32 Z1626 32) 64)⟩,⟨Z2481,(R Z7068 u74 74),Z2481,Z2481⟩,Z3572⟩⟩,⟨⟨⟨Z247,Z3818,Z247,Z247⟩,⟨Z1067,(R Z5366 u48 48),Z1067,Z1067⟩,⟨Z1911,Z6542,Z1911,Z1911⟩,⟨(R (R Z2744 u54 54) u61 61),Z7490,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R Z517 u12 12),Z4291,(R Z517 u12 12),(R Z517 u12 12)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5735 u48 48) u56 56),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6779,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z3060 121),(R Z7753 u119 119),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z700 u74 74),(R Z4905 u84 84),(R Z700 u74 74),(R Z700 u74 74)⟩,⟨(R u32 Z1405 32),(R (R Z5869 u56 56) u60 60),(R u32 Z1405 32),(R u32 Z1405 32)⟩,⟨Z2295,(R Z6927 u104 104),Z2295,Z2295⟩,Z3446⟩,⟨⟨Z899,(R (R Z5100 u60 60) u84 84),Z899,Z899⟩,⟨Z1712,Z6206,Z1712,Z1712⟩,⟨(R u121 Z2542 121),(R Z7126 u74 74),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3641,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z911 u84 84),(R (R Z5145 u56 56) u84 84),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1734 u36 36),Z6234,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2551 121),(R (R Z7158 u74 74) u104 104),(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z286,Z3825,Z286,Z286⟩,⟨(R Z1075 u69 69),(R Z5383 u48 48),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R Z1922 u69 69),Z6562,(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R (R Z2769 u119 119) u125 125),(R Z7496 u104 104),(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨(R u76 Z523 76),(R Z4307 u60 60),(R u76 Z523 76),(R u76 Z523 76)⟩,⟨(R u57 Z1244 57),(R Z5748 u60 60),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2167,Z6796,Z2167,Z2167⟩,⟨(R Z3120 u128 128),Z7792,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨Z705,(R (R Z4919 u60 60) u84 84),Z705,Z705⟩,⟨(R (R Z1442 u84 84) u96 96),Z5970,(R (R Z1442 u84 84) u96 96),(R (R Z1442 u84 84) u96 96)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6934,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3690,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z958,(R (R (R Z5176 u48 48) u60 60) u84 84),Z958,Z958⟩,⟨Z1765,Z6334,Z1765,Z1765⟩,⟨Z2608,Z7281,Z2608,Z2608⟩⟩,⟨⟨(R u7 Z314 7),(R Z4051 u84 84),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1107,(R Z5412 u56 56),Z1107,Z1107⟩,⟨(R Z1971 u104 104),(R Z6654 u104 104),(R Z1971 u104 104),(R Z1971 u104 104)⟩,⟨(R (R Z2847 u56 56) u63 63),Z7542,(R (R Z2847 u56 56) u63 63),(R (R Z2847 u56 56) u63 63)⟩⟩,⟨⟨(R u76 Z592 76),(R Z4547 u60 60),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R Z1312 u58 58),(R Z5781 u60 60),(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2217,Z6832,Z2217,Z2217⟩,Z3317⟩,⟨⟨(R u71 Z745 71),(R Z4964 u60 60),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R Z1497 u125 125),Z6034,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 Z2384 126),Z6965,(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3733,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z980,(R Z5220 u60 60),Z980,Z980⟩,⟨(R u100 Z1852 100),(R Z6398 u119 119),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨Z2655,Z7326,Z2655,Z2655⟩⟩,⟨⟨(R u71 Z362 71),(R Z4135 u84 84),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u7 Z1132 7),(R Z5490 u48 48),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2016 71),Z6720,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2951 121),(R Z7592 u104 104),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z631,Z4635,Z631,Z631⟩,⟨Z1358,(R Z5818 u48 48),Z1358,Z1358⟩,⟨Z2240,(R Z6887 u74 74),Z2240,Z2240⟩,Z3359⟩,⟨⟨(R Z808 u96 96),(R (R Z5039 u48 48) u56 56),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u127 Z1592 127),(R Z6098 u119 119),(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u127 Z2430 127),Z7018,(R u127 Z2430 127),(R u127 Z2430 127)⟩,Z3545⟩⟩,⟨⟨⟨(R (R (R Z163 u8 8) u12 12) u36 36),Z3783,(R (R (R Z163 u8 8) u12 12) u36 36),(R (R (R Z163 u8 8) u12 12) u36 36)⟩,⟨Z1044,(R (R Z5296 u48 48) u60 60),Z1044,Z1044⟩,⟨Z1893,Z6494,Z1893,Z1893⟩,⟨(R u100 Z2698 100),Z7400,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨Z450,Z4231,Z450,Z450⟩,⟨(R Z1177 u119 119),(R Z5575 u60 60),(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u121 Z2117 121),(R Z6746 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z3033 57),(R Z7680 u104 104),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4695,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1385,(R (R Z5845 u48 48) u60 60),Z1385,Z1385⟩,⟨(R u76 Z2278 76),Z6909,(R u76 Z2278 76),(R u76 Z2278 76)⟩,Z3417⟩,⟨⟨(R u65 Z856 65),(R (R Z5070 u56 56) u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u1 Z1672 1),(R Z6162 u74 74),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2504 u104 104) u128 128),(R Z7078 u74 74),(R (R Z2504 u104 104) u128 128),(R (R Z2504 u104 104) u128 128)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3647,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z915,(R (R Z5155 u60 60) u84 84),Z915,Z915⟩,⟨(R u100 Z1741 100),Z6266,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z7202,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨Z290,Z3837,Z290,Z290⟩,⟨Z1082,(R Z5388 u60 60),Z1082,Z1082⟩,⟨Z1928,Z6586,Z1928,Z1928⟩,⟨(R u126 Z2803 126),Z7512,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z531,(R Z4358 u56 56),Z531,Z531⟩,⟨(R u121 Z1270 121),(R Z5761 u48 48),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2187 u74 74),Z6804,(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u126 Z3205 126),(R Z7809 u104 104),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u7 Z714 7),Z4931,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5986,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2330,Z6942,Z2330,Z2330⟩,Z3470⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3696,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z967 u84 84),(R (R Z5184 u56 56) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1791,Z6350,Z1791,Z1791⟩,⟨Z2613,Z7295,Z2613,Z2613⟩⟩,⟨⟨(R u71 Z319 71),Z4067,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1113,(R Z5429 u60 60),Z1113,Z1113⟩,⟨(R Z1976 u104 104),(R Z6682 u104 104),(R Z1976 u104 104),(R Z1976 u104 104)⟩,⟨(R Z2851 u63 63),(R Z7557 u104 104),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u76 (R Z596 u74 74) 76),Z4575,(R u76 (R Z596 u74 74) 76),(R u76 (R Z596 u74 74) 76)⟩,⟨Z1316,(R Z5794 u60 60),Z1316,Z1316⟩,⟨Z2224,Z6837,Z2224,Z2224⟩,Z3322⟩,⟨⟨(R u71 Z751 71),(R Z5010 u60 60),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u126 Z1535 126),Z6050,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 Z2391 126),Z6976,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3515⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3741,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z984,Z5268,Z984,Z984⟩,⟨(R u100 Z1859 100),Z6422,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R Z2662 u119 119),Z7335,(R Z2662 u119 119),(R Z2662 u119 119)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4163 u48 48) u84 84),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5500 u56 56),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R (R Z2052 u8 8) u36 36) u48 48),(R Z6726 u104 104),(R (R (R Z2052 u8 8) u36 36) u48 48),(R (R (R Z2052 u8 8) u36 36) u48 48)⟩,⟨(R u121 Z2956 121),(R Z7596 u119 119),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z641,(R Z4655 u48 48),Z641,Z641⟩,⟨Z1368,(R Z5825 u56 56),Z1368,Z1368⟩,⟨(R (R (R Z2264 u12 12) u36 36) u48 48),(R Z6891 u74 74),(R (R (R Z2264 u12 12) u36 36) u48 48),(R (R (R Z2264 u12 12) u36 36) u48 48)⟩,Z3376⟩,⟨⟨(R u1 Z823 1),(R Z5045 u60 60),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1598 127),(R Z6114 u74 74),(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u127 Z2437 127),(R Z7054 u74 74),(R u127 Z2437 127),(R u127 Z2437 127)⟩,Z3551⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3799,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨Z1051,(R Z5308 u60 60),Z1051,Z1051⟩,⟨Z1899,Z6510,Z1899,Z1899⟩,⟨(R u100 Z2706 100),Z7412,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R Z462 u12 12),(R Z4246 u60 60),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R (R Z1205 u8 8) u56 56),Z5708,(R (R Z1205 u8 8) u56 56),(R (R Z1205 u8 8) u56 56)⟩,⟨(R u121 Z2125 121),Z6752,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z3047 121),Z7716,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z680,(R Z4703 u60 60),Z680,Z680⟩,⟨Z1390,(R Z5854 u56 56),Z1390,Z1390⟩,⟨(R u100 Z2282 100),Z6918,(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3425⟩,⟨⟨Z877,(R (R Z5081 u48 48) u84 84),Z877,Z877⟩,⟨(R u65 Z1695 65),Z6178,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u57 Z2509 57),(R Z7097 u74 74),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z926,(R (R Z5163 u60 60) u84 84),Z926,Z926⟩,⟨(R u100 Z1750 100),Z6298,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R (R Z2586 u54 54) u58 58),Z7216,(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R Z294 u69 69),Z3854,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R Z1099 u54 54),(R Z5399 u48 48),(R Z1099 u54 54),(R Z1099 u54 54)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z6610 u104 104),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u126 Z2812 126),(R Z7517 u104 104),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u76 Z578 76),Z4399,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u121 Z1277 121),(R Z5769 u48 48),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2194,Z6812,Z2194,Z2194⟩,⟨(R u126 Z3209 126),(R Z7832 u119 119),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u7 Z722 7),(R Z4945 u48 48),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,Z6002,Z1475,Z1475⟩,⟨(R Z2342 u125 125),Z6949,(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3477⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z972,Z5193,Z972,Z972⟩,⟨(R u100 Z1796 100),Z6366,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2632,(R Z7302 u104 104),Z2632,Z2632⟩⟩,⟨⟨(R u71 Z327 71),Z4099,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,Z5469,Z1121,Z1121⟩,⟨(R u7 Z1986 7),(R Z6698 u119 119),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R Z2928 u104 104) u119 119) u128 128),Z7581,(R (R (R Z2928 u104 104) u119 119) u128 128),(R (R (R Z2928 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z609,(R Z4583 u60 60),Z609,Z609⟩,⟨(R Z1337 u74 74),(R (R Z5800 u48 48) u60 60),(R Z1337 u74 74),(R Z1337 u74 74)⟩,⟨Z2232,(R Z6858 u104 104),Z2232,Z2232⟩,Z3327⟩,⟨⟨(R (R (R Z780 u8 8) u12 12) u48 48),(R Z5019 u60 60),(R (R (R Z780 u8 8) u12 12) u48 48),(R (R (R Z780 u8 8) u12 12) u48 48)⟩,⟨(R u126 Z1546 126),Z6066,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2401,(R Z6987 u104 104),Z2401,Z2401⟩,Z3522⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3756,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z988,Z5279,Z988,Z988⟩,⟨(R (R u100 Z1866 100) u104 104),Z6438,(R (R u100 Z1866 100) u104 104),(R (R u100 Z1866 100) u104 104)⟩,⟨Z2670,(R Z7342 u119 119),Z2670,Z2670⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4179 u56 56) u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1148 7),(R (R Z5506 u56 56) u60 60),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,(R Z6732 u74 74),Z2083,Z2083⟩,⟨(R u121 Z2963 121),(R Z7613 u104 104),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z649 u69 69),(R (R Z4666 u48 48) u60 60),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨Z1373,(R Z5833 u60 60),Z1373,Z1373⟩,⟨(R u100 Z2270 100),(R Z6895 u74 74),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3384⟩,⟨⟨(R u65 Z840 65),(R Z5052 u60 60),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 Z1614 32),(R Z6130 u74 74),(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u127 Z2444 127),(R Z7061 u74 74),(R u127 Z2444 127),(R u127 Z2444 127)⟩,Z3568⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3806,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1058,(R Z5325 u60 60),Z1058,Z1058⟩,⟨Z1905,(R Z6530 u119 119),Z1905,Z1905⟩,⟨Z2735,Z7459,Z2735,Z2735⟩⟩,⟨⟨Z512,Z4271,Z512,Z512⟩,⟨(R (R Z1230 u84 84) u96 96),(R Z5730 u60 60),(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨Z2136,Z6765,Z2136,Z2136⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7728,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨Z692,(R (R Z4722 u56 56) u60 60),Z692,Z692⟩,⟨(R u32 Z1395 32),(R Z5863 u56 56),(R u32 Z1395 32),(R u32 Z1395 32)⟩,⟨(R u100 (R u76 Z2286 76) 100),Z6924,(R u100 (R u76 Z2286 76) 100),(R u100 (R u76 Z2286 76) 100)⟩,Z3441⟩,⟨⟨Z887,(R (R Z5095 u48 48) u84 84),Z887,Z887⟩,⟨(R u65 Z1703 65),Z6194,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2535 121),(R Z7121 u74 74),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3675,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z941,(R (R Z5170 u60 60) u84 84),Z941,Z941⟩,⟨Z1755,Z6318,Z1755,Z1755⟩,⟨Z2598,Z7248,Z2598,Z2598⟩⟩,⟨⟨(R Z298 u69 69),Z3875,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1103,(R Z5406 u60 60),Z1103,Z1103⟩,⟨Z1959,(R Z6626 u119 119),Z1959,Z1959⟩,⟨(R u126 Z2818 126),Z7529,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u76 Z582 76),Z4531,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1288,Z5775,Z1288,Z1288⟩,⟨Z2204,Z6818,Z2204,Z2204⟩,⟨(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R Z7848 u104 104) u119 119),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128),(R (R u127 (R (R Z3259 u119 119) u125 125) 127) u128 128)⟩⟩,⟨⟨(R u71 Z736 71),(R Z4949 u56 56),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1485,Z6018,Z1485,Z1485⟩,⟨(R Z2347 u125 125),(R Z6958 u119 119),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3500⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3726,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z976,(R Z5205 u56 56),Z976,Z976⟩,⟨Z1817,(R Z6382 u104 104),Z1817,Z1817⟩,⟨Z2643,Z7309,Z2643,Z2643⟩⟩,⟨⟨(R u71 Z331 71),(R Z4123 u84 84),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1126,(R Z5481 u48 48),Z1126,Z1126⟩,⟨(R u7 Z1993 7),Z6714,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2946 57),Z7588,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z625,(R Z4614 u60 60),Z625,Z625⟩,⟨Z1341,(R Z5808 u56 56),Z1341,Z1341⟩,⟨Z2236,(R Z6874 u104 104),Z2236,Z2236⟩,Z3352⟩,⟨⟨(R u76 Z795 76),(R Z5029 u48 48),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u32 Z1559 32),(R Z6082 u104 104),(R u32 Z1559 32),(R u32 Z1559 32)⟩,⟨(R (R Z2426 u48 48) u63 63),Z7010,(R (R Z2426 u48 48) u63 63),(R (R Z2426 u48 48) u63 63)⟩,Z3530⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3776,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z994,(R Z5292 u48 48),Z994,Z994⟩,⟨(R (R u100 Z1870 100) u104 104),Z6454,(R (R u100 Z1870 100) u104 104),(R (R u100 Z1870 100) u104 104)⟩,⟨(R (R (R Z2692 u36 36) u56 56) u60 60),Z7356,(R (R (R Z2692 u36 36) u56 56) u60 60),(R (R (R Z2692 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u65 Z428 65),Z4195,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1163 71),(R Z5559 u48 48),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2093 57),(R Z6737 u74 74),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7643,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z653,(R Z4682 u56 56),Z653,Z653⟩,⟨Z1378,(R (R Z5840 u48 48) u56 56),Z1378,Z1378⟩,⟨Z2274,(R Z6899 u74 74),Z2274,Z2274⟩,Z3390⟩,⟨⟨(R u65 Z849 65),(R Z5063 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u32 (R Z1627 u30 30) 32),(R Z6146 u74 74),(R u32 (R Z1627 u30 30) 32),(R u32 (R Z1627 u30 30) 32)⟩,⟨Z2484,(R Z7069 u74 74),Z2484,Z2484⟩,Z3574⟩⟩,⟨⟨⟨Z267,Z3821,Z267,Z267⟩,⟨(R Z1070 u69 69),Z5369,(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨Z1914,Z6546,Z1914,Z1914⟩,⟨Z2755,Z7491,Z2755,Z2755⟩⟩,⟨⟨(R Z518 u12 12),Z4299,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R (R Z1234 u84 84) u96 96),(R (R Z5736 u48 48) u60 60),(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6780,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3106,Z7764,Z3106,Z3106⟩⟩,⟨⟨(R Z701 u74 74),(R Z4910 u84 84),(R Z701 u74 74),(R Z701 u74 74)⟩,⟨(R u76 Z1423 76),Z5954,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2310,Z6928,Z2310,Z2310⟩,Z3449⟩,⟨⟨Z907,(R Z5106 u84 84),Z907,Z907⟩,⟨Z1717,(R Z6214 u104 104),Z1717,Z1717⟩,⟨(R u121 Z2544 121),(R Z7129 u74 74),(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z912 u84 84),(R (R Z5146 u60 60) u84 84),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R Z1735 u36 36),Z6238,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2556,(R Z7159 u74 74),Z2556,Z2556⟩⟩,⟨⟨Z287,Z3830,Z287,Z287⟩,⟨Z1076,Z5384,Z1076,Z1076⟩,⟨(R Z1923 u69 69),(R Z6566 u119 119),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R Z2770 u125 125),Z7497,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u76 Z525 76),Z4331,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R u57 Z1248 57),(R (R Z5750 u56 56) u60 60),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2183,Z6799,Z2183,Z2183⟩,⟨Z3121,(R Z7803 u104 104),Z3121,Z3121⟩⟩,⟨⟨(R u7 Z707 7),Z4921,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1447,Z5974,Z1447,Z1447⟩,⟨(R Z2321 u61 61),Z6938,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3456⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3691,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z961,(R Z5178 u84 84),Z961,Z961⟩,⟨(R Z1787 u36 36),Z6338,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2610,(R Z7292 u119 119),Z2610,Z2610⟩⟩,⟨⟨(R u7 Z315 7),Z4055,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,(R Z5413 u60 60),Z1108,Z1108⟩,⟨(R Z1972 u104 104),(R Z6670 u119 119),(R Z1972 u104 104),(R Z1972 u104 104)⟩,⟨(R Z2848 u56 56),(R Z7547 u104 104),(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u76 (R Z593 u74 74) 76),Z4559,(R u76 (R Z593 u74 74) 76),(R u76 (R Z593 u74 74) 76)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5784 u60 60),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2220,Z6833,Z2220,Z2220⟩,Z3318⟩,⟨⟨(R u71 Z746 71),(R Z4977 u60 60),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R Z1498 u125 125),Z6038,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2386 126),(R Z6966 u104 104),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3737,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z981,(R Z5233 u60 60),Z981,Z981⟩,⟨(R u100 Z1853 100),Z6406,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2659,(R Z7327 u104 104),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z363 71),(R Z4150 u84 84),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u7 Z1135 7),(R (R Z5491 u48 48) u56 56),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2018 71),Z6723,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2952 121),Z7593,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z632,(R Z4639 u56 56),Z632,Z632⟩,⟨Z1363,(R Z5819 u48 48),Z1363,Z1363⟩,⟨Z2241,(R Z6888 u74 74),Z2241,Z2241⟩,Z3372⟩,⟨⟨Z811,(R (R Z5040 u48 48) u60 60),Z811,Z811⟩,⟨(R u127 Z1594 127),(R Z6102 u74 74),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u127 Z2433 127),Z7025,(R u127 Z2433 127),(R u127 Z2433 127)⟩,Z3546⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3784,(R (R Z164 u8 8) u36 36),(R (R Z164 u8 8) u36 36)⟩,⟨Z1046,(R Z5300 u56 56),Z1046,Z1046⟩,⟨Z1894,Z6498,Z1894,Z1894⟩,⟨(R u100 Z2700 100),Z7403,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨Z459,Z4235,Z459,Z459⟩,⟨Z1182,(R Z5579 u60 60),Z1182,Z1182⟩,⟨(R u121 Z2119 121),(R (R Z6747 u74 74) u119 119),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z3034 57),Z7683,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),(R Z4698 u56 56),(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1386,(R (R Z5847 u48 48) u56 56),Z1386,Z1386⟩,⟨(R u100 Z2279 100),Z6911,(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3420⟩,⟨⟨Z859,(R (R Z5071 u60 60) u84 84),Z859,Z859⟩,⟨(R u65 Z1689 65),(R (R Z6166 u74 74) u119 119),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2505 u104 104) u128 128),(R Z7082 u74 74),(R (R Z2505 u104 104) u128 128),(R (R Z2505 u104 104) u128 128)⟩,Z3594⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3649,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R Z916 u84 84),(R (R Z5158 u48 48) u84 84),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1743,(R Z6274 u104 104),Z1743,Z1743⟩,⟨(R (R Z2582 u54 54) u58 58),Z7204,(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z291,Z3839,Z291,Z291⟩,⟨Z1088,(R Z5394 u56 56),Z1088,Z1088⟩,⟨Z1931,Z6594,Z1931,Z1931⟩,⟨(R u126 Z2806 126),Z7514,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z535,(R Z4359 u56 56),Z535,Z535⟩,⟨(R u121 Z1271 121),(R Z5765 u56 56),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2188 u74 74),Z6807,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u126 Z3206 126),(R Z7817 u119 119),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u7 Z716 7),Z4933,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1470 u30 30) u61 61),Z5990,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2332,Z6946,Z2332,Z2332⟩,Z3471⟩⟩,⟨⟨⟨Z35,Z3707,Z35,Z35⟩,⟨(R Z968 u84 84),(R (R Z5185 u60 60) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u100 Z1792 100),Z6354,(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨Z2619,Z7299,Z2619,Z2619⟩⟩,⟨⟨(R u71 Z320 71),Z4083,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1114,Z5460,Z1114,Z1114⟩,⟨Z1977,(R (R Z6686 u104 104) u119 119),Z1977,Z1977⟩,⟨Z2917,Z7568,Z2917,Z2917⟩⟩,⟨⟨(R u76 Z597 76),(R Z4578 u56 56),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1319,(R Z5796 u48 48),Z1319,Z1319⟩,⟨Z2226,(R Z6838 u119 119),Z2226,Z2226⟩,Z3323⟩,⟨⟨Z754,Z5012,Z754,Z754⟩,⟨(R u126 Z1536 126),Z6054,(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u126 Z2393 126),(R Z6981 u119 119),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3517⟩⟩,⟨⟨⟨(R Z87 u74 74),Z3750,(R Z87 u74 74),(R Z87 u74 74)⟩,⟨Z985,(R Z5270 u48 48),Z985,Z985⟩,⟨(R u100 Z1860 100),Z6426,(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R Z2664 u119 119),Z7336,(R Z2664 u119 119),(R Z2664 u119 119)⟩⟩,⟨⟨(R Z386 u104 104),(R Z4167 u84 84),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u7 Z1143 7),(R Z5501 u60 60),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R (R (R Z2053 u8 8) u36 36) u56 56),Z6727,(R (R (R Z2053 u8 8) u36 36) u56 56),(R (R (R Z2053 u8 8) u36 36) u56 56)⟩,⟨(R u121 Z2957 121),Z7599,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z644,(R Z4659 u48 48),Z644,Z644⟩,⟨Z1369,(R Z5826 u60 60),Z1369,Z1369⟩,⟨(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),(R Z6892 u74 74),(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60),(R (R (R (R Z2267 u12 12) u36 36) u48 48) u60 60)⟩,Z3378⟩,⟨⟨(R u1 Z825 1),Z5047,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R Z1600 u96 96),(R Z6118 u74 74),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u127 Z2439 127),(R Z7055 u74 74),(R u127 Z2439 127),(R u127 Z2439 127)⟩,Z3563⟩⟩,⟨⟨⟨(R u100 (R u76 Z182 76) 100),Z3800,(R u100 (R u76 Z182 76) 100),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1053,(R (R Z5310 u56 56) u60 60),Z1053,Z1053⟩,⟨Z1900,(R Z6514 u104 104),Z1900,Z1900⟩,⟨(R u100 Z2709 100),Z7413,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R Z464 u12 12),(R Z4247 u60 60),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1212,Z5713,Z1212,Z1212⟩,⟨(R u121 Z2126 121),Z6753,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z3048 121),(R Z7718 u104 104),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z681,(R Z4711 u56 56),Z681,Z681⟩,⟨Z1391,(R Z5855 u60 60),Z1391,Z1391⟩,⟨(R u100 (R u76 Z2283 76) 100),Z6919,(R u100 (R u76 Z2283 76) 100),(R u100 (R u76 Z2283 76) 100)⟩,Z3427⟩,⟨⟨Z879,(R (R Z5085 u56 56) u84 84),Z879,Z879⟩,⟨(R u65 Z1698 65),Z6182,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u57 Z2512 57),(R Z7105 u74 74),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3610⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3670,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z935,(R (R Z5165 u48 48) u84 84),Z935,Z935⟩,⟨(R u100 Z1752 100),Z6302,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2589,Z7217,Z2589,Z2589⟩⟩,⟨⟨(R Z295 u69 69),Z3861,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5400 u48 48) u56 56),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1955,Z6614,Z1955,Z1955⟩,⟨(R u126 Z2813 126),Z7518,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u76 Z579 76),(R Z4411 u56 56),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u121 Z1279 121),(R Z5770 u48 48),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2196,(R Z6813 u104 104),Z2196,Z2196⟩,⟨(R (R u126 (R Z3210 u125 125) 126) u128 128),(R Z7835 u104 104),(R (R u126 (R Z3210 u125 125) 126) u128 128),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩⟩,⟨⟨(R u7 Z723 7),Z4946,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1476,Z6006,Z1476,Z1476⟩,⟨(R Z2344 u125 125),Z6952,(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3715,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z973,Z5199,Z973,Z973⟩,⟨(R u100 Z1797 100),Z6370,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2635,Z7303,Z2635,Z2635⟩⟩,⟨⟨(R u71 Z328 71),(R Z4110 u56 56),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1123,(R Z5471 u60 60),Z1123,Z1123⟩,⟨(R u7 Z1987 7),(R Z6706 u119 119),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R (R Z2929 u104 104) u119 119) u128 128),Z7582,(R (R (R Z2929 u104 104) u119 119) u128 128),(R (R (R Z2929 u104 104) u119 119) u128 128)⟩⟩,⟨⟨Z612,(R Z4595 u48 48),Z612,Z612⟩,⟨(R Z1338 u74 74),Z5802,(R Z1338 u74 74),(R Z1338 u74 74)⟩,⟨Z2233,(R Z6864 u104 104),Z2233,Z2233⟩,Z3328⟩,⟨⟨(R u76 Z785 76),Z5021,(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R Z1547 u96 96),Z6070,(R Z1547 u96 96),(R Z1547 u96 96)⟩,⟨(R (R Z2422 u48 48) u63 63),Z6988,(R (R Z2422 u48 48) u63 63),(R (R Z2422 u48 48) u63 63)⟩,Z3524⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3757,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z989,(R Z5282 u56 56),Z989,Z989⟩,⟨(R (R u100 Z1867 100) u104 104),Z6442,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R (R (R Z2687 u36 36) u56 56) u60 60),Z7347,(R (R (R Z2687 u36 36) u56 56) u60 60),(R (R (R Z2687 u36 36) u56 56) u60 60)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4182 u60 60) u84 84),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1149 7),(R Z5540 u60 60),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),(R Z6734 u74 74),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7618 u104 104),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z650 u69 69),(R (R Z4667 u48 48) u60 60),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨Z1375,(R (R Z5835 u56 56) u60 60),Z1375,Z1375⟩,⟨Z2271,(R (R Z6896 u74 74) u104 104),Z2271,Z2271⟩,Z3385⟩,⟨⟨(R u65 Z843 65),(R (R Z5054 u56 56) u60 60),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u64 (R u32 Z1616 32) 64),(R Z6134 u74 74),(R u64 (R u32 Z1616 32) 64),(R u64 (R u32 Z1616 32) 64)⟩,⟨(R u127 Z2446 127),(R (R Z7063 u74 74) u104 104),(R u127 Z2446 127),(R u127 Z2446 127)⟩,Z3569⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3808,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1062,Z5336,Z1062,Z1062⟩,⟨Z1908,Z6534,Z1908,Z1908⟩,⟨(R (R Z2740 u54 54) u61 61),Z7472,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R Z514 u12 12),Z4275,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1231 u84 84),(R Z5733 u48 48),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2145,Z6773,Z2145,Z2145⟩,⟨(R u121 Z3058 121),Z7734,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z693,(R (R Z4723 u56 56) u60 60),Z693,Z693⟩,⟨Z1396,(R Z5864 u60 60),Z1396,Z1396⟩,⟨(R u76 Z2287 76),Z6925,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3443⟩,⟨⟨Z895,(R Z5096 u84 84),Z895,Z895⟩,⟨(R u65 Z1704 65),Z6198,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2538 121),(R (R Z7123 u74 74) u104 104),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3677,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z942,(R (R Z5172 u48 48) u84 84),Z942,Z942⟩,⟨Z1756,Z6322,Z1756,Z1756⟩,⟨Z2602,Z7266,Z2602,Z2602⟩⟩,⟨⟨(R u7 Z308 7),Z3881,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1104,Z5408,Z1104,Z1104⟩,⟨Z1960,(R Z6634 u104 104),Z1960,Z1960⟩,⟨Z2821,(R Z7530 u119 119),Z2821,Z2821⟩⟩,⟨⟨(R u76 Z589 76),Z4539,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨Z1302,(R Z5776 u56 56),Z1302,Z1302⟩,⟨Z2207,Z6823,Z2207,Z2207⟩,(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩,⟨⟨(R u71 Z739 71),(R Z4950 u60 60),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1487,Z6022,Z1487,Z1487⟩,⟨(R u126 Z2377 126),Z6959,(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3727,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z977,(R Z5206 u60 60),Z977,Z977⟩,⟨(R u100 Z1846 100),Z6386,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2647,Z7314,Z2647,Z2647⟩⟩,⟨⟨(R u71 Z332 71),(R Z4126 u84 84),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1127,(R Z5485 u56 56),Z1127,Z1127⟩,⟨(R u7 Z1995 7),Z6715,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2947 57),Z7589,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z626,(R Z4615 u60 60),Z626,Z626⟩,⟨Z1346,(R Z5809 u60 60),Z1346,Z1346⟩,⟨Z2237,(R Z6884 u74 74),Z2237,Z2237⟩,Z3353⟩,⟨⟨(R u76 Z797 76),(R Z5034 u60 60),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1564,Z6086,Z1564,Z1564⟩,⟨(R Z2427 u63 63),(R Z7015 u119 119),(R Z2427 u63 63),(R Z2427 u63 63)⟩,Z3531⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3778,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z996,(R Z5293 u48 48),Z996,Z996⟩,⟨Z1871,(R Z6474 u104 104),Z1871,Z1871⟩,⟨Z2693,(R Z7383 u104 104),Z2693,Z2693⟩⟩,⟨⟨(R u65 Z430 65),Z4199,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1167 71),(R Z5564 u60 60),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2095 57),(R Z6741 u74 74),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7665,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z654,(R Z4683 u56 56),Z654,Z654⟩,⟨Z1379,(R (R Z5841 u48 48) u60 60),Z1379,Z1379⟩,⟨(R u76 Z2275 76),(R (R Z6900 u74 74) u119 119),(R u76 Z2275 76),(R u76 Z2275 76)⟩,Z3412⟩,⟨⟨(R u65 Z851 65),(R Z5064 u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1659,(R (R Z6150 u74 74) u104 104),Z1659,Z1659⟩,⟨Z2487,(R Z7074 u74 74),Z2487,Z2487⟩,Z3575⟩⟩,⟨⟨⟨(R Z268 u8 8),Z3822,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R Z1072 u69 69),(R Z5371 u60 60),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R Z1919 u69 69),(R Z6550 u104 104),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨Z2764,Z7492,Z2764,Z2764⟩⟩,⟨⟨Z519,(R Z4302 u56 56),Z519,Z519⟩,⟨Z1235,(R Z5741 u60 60),Z1235,Z1235⟩,⟨(R (R Z2161 u46 46) u58 58),Z6782,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3117,Z7780,Z3117,Z3117⟩⟩,⟨⟨Z702,(R (R Z4914 u48 48) u84 84),Z702,Z702⟩,⟨Z1424,(R Z5958 u74 74),Z1424,Z1424⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z6931 u119 119),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3451⟩,⟨⟨Z908,(R (R Z5108 u48 48) u84 84),Z908,Z908⟩,⟨Z1718,Z6218,Z1718,Z1718⟩,⟨(R u121 Z2547 121),(R Z7131 u74 74),(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3633⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36157 ok36157)
