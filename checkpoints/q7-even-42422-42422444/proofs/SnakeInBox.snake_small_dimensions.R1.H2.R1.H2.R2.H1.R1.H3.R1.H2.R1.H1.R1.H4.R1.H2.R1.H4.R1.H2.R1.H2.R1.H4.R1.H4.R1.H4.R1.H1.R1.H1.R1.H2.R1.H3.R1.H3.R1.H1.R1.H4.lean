import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1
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
private def s32975 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211615) (lf 1044943978355015748) (lf 90117)) (node (lf 53330676293661) (lf 8486511163792654336024) (lf 53330676293661) (lf 53330676293661)) (node (lf 113813212455107) (lf 126450682888250) (lf 113813212455107) (lf 113813212455107)) (node (lf 61030211084387) (lf 999900281473581064) (lf 61030211084387) (lf 61030211084387))) (node (node (lf 684626317392527492) (lf 10200743947) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 129204361715875) (lf 1026932871938015260) (lf 129204361715875) (lf 129204361715875)) (node (lf 132505178595533) (lf 954875276826345544) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192074449) (lf 1044943974596919308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 14026940553) (lf 123154631229498) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578646) (lf 16107044928) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 104576584825608357357961290) (lf 9371981929517390020684) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 69826438225983) (lf 1044931880639922198) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 101715631349909) (lf 1008889885857382424) (lf 101715631349909) (lf 101715631349909)) (node (lf 13624713411) (lf 1144014369366425654) (lf 13624713411) (lf 13624713411)) (node (lf 6913024067) (lf 7231754255613330292744) (lf 6913024067) (lf 6913024067)) (node (lf 3227943) (lf 855785095276511268) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1204359) (lf 3359083) (lf 1204359) (lf 1204359)) (node (lf 1335331) (lf 14630469660) (lf 1335331) (lf 1335331)) (node (lf 51132727140421) (lf 1144034160575987770) (lf 51132727140421) (lf 51132727140421)) (node (lf 129207784521898) (lf 1044949471886704648) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 9887797105876965343236) (lf 9328656412) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 7449600047) (lf 1117012562409111580) (lf 7449600047) (lf 7449600047)) (node (lf 14295916739) (lf 1144030862041055304) (lf 14295916739) (lf 14295916739)) (node (lf 811091) (lf 828750302298767380) (lf 811091) (lf 811091))) (node (node (lf 12013756563) (lf 139647305891904) (lf 12013756563) (lf 12013756563)) (node (lf 135802505322663) (lf 125358016593996) (lf 135802505322663) (lf 135802505322663)) (node (lf 6241869901) (lf 8855464092651374805076) (lf 6241869901) (lf 6241869901)) (node (lf 3318163) (lf 7305631313796454940698) (lf 3318163) (lf 3318163))) (node (node (lf 85231410240267290920763402) (lf 139648178307096) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 55531042086981) (lf 1053942375476953142) (lf 55531042086981) (lf 55531042086981)) (node (lf 128108474425541) (lf 8781316786604770230280) (lf 128108474425541) (lf 128108474425541)) (node (lf 3359035) (lf 936849888703545382) (lf 3359035) (lf 3359035)))) (node (node (node (lf 2483134469) (lf 3359091) (lf 2483134469) (lf 2483134469)) (node (lf 6778298373) (lf 1080963973643681820) (lf 6778298373) (lf 6778298373)) (node (lf 5436465223) (lf 126450682888256) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 1044916486805815308) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 1187979) (lf 1138760) (lf 1187979) (lf 1187979)) (node (lf 4362477585) (lf 12214337590) (lf 4362477585) (lf 4362477585)) (node (lf 117112082825364) (lf 1080989262411497544) (lf 117112082825364) (lf 117112082825364)) (node (lf 8121147495) (lf 1044926382947483668) (lf 8121147495) (lf 8121147495))) (node (node (lf 1237015) (lf 1144026463994478603) (lf 1237015) (lf 1237015)) (node (lf 11585104751532957909034) (lf 128657491050586) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 15101321435) (lf 8855473103149164445786) (lf 15101321435) (lf 15101321435)) (node (lf 3293453) (lf 1044942876024799258) (lf 3293453) (lf 3293453))) (node (node (lf 51129237020685) (lf 1116976278525132824) (lf 51129237020685) (lf 51129237020685)) (node (lf 1026932878448541828) (lf 8265123229802647207990) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 128108608643271) (lf 7674539163777948139528) (lf 128108608643271) (lf 128108608643271)) (node (lf 3227973) (lf 882806693846089776) (lf 3227973) (lf 3227973)))) (node (node (node (lf 73735) (lf 3391869) (lf 73735) (lf 73735)) (node (lf 1035927981061849222) (lf 126450682822684) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 14966972615) (lf 1117012562409111616) (lf 14966972615) (lf 14966972615)) (node (lf 140203773485263) (lf 7010483400919983849484) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 1140957193) (lf 16643981319) (lf 1140957193) (lf 1140957193)) (node (lf 1466515) (lf 14630469690) (lf 1466515) (lf 1466515)) (node (lf 8120967253) (lf 8634031101774372962380) (lf 8120967253) (lf 8120967253)) (node (lf 206716307161204) (lf 7674728321559367811092) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 13745439023113) (lf 1080990363466727526) (lf 13745439023113) (lf 13745439023113)) (node (lf 139650796011694) (lf 139653412798566) (lf 139650796011694) (lf 139650796011694)) (node (lf 6510338129) (lf 9150666050922397696102) (lf 6510338129) (lf 6510338129)) (node (lf 3293463) (lf 909828290536620064) (lf 3293463) (lf 3293463))) (node (node (lf 10805829783) (lf 1080947480969412632) (lf 10805829783) (lf 10805829783)) (node (lf 4899528773) (lf 9372026953419035902006) (lf 4899528773) (lf 4899528773)) (node (lf 9076870068535266394278) (lf 7231871349203642138632) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3211601) (lf 936856486981271620) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 155655) (lf 3342687) (lf 1071984267817238596) (lf 155655)) (node (lf 87046201075363972919820312) (lf 8855473066865280729112) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 129207314800843) (lf 139646433034298) (lf 129207314800843) (lf 129207314800843)) (node (lf 109412288176133265261609034) (lf 7305766411889671651336) (lf 109412288176133265261609034) (lf 109412288176133265261609034))) (node (node (lf 1138699) (lf 954846692946640920) (lf 1138699) (lf 1138699)) (node (lf 128654337392778) (lf 1144026463994478620) (lf 128654337392778) (lf 128654337392778)) (node (lf 132505178579089) (lf 1035940071326974024) (lf 132505178579089) (lf 132505178579089)) (node (lf 132507124957392) (lf 7010438369321756573716) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 7674638256168252833928) (lf 136348502523962) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 101717107957927) (lf 14227767368) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825607806998102042) (lf 9372026965513663807564) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 140204310388959) (lf 7453367393773962166294) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 720660063086346376) (lf 100065759117336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 14161600707) (lf 981884780365217846) (lf 14161600707) (lf 14161600707)) (node (lf 15369789635) (lf 5903624711100845686792) (lf 15369789635) (lf 15369789635)) (node (lf 3457321) (lf 1044939578160955428) (lf 3457321) (lf 3457321)))) (node (node (node (lf 1335435) (lf 3506539) (lf 1335435) (lf 1335435)) (node (lf 11208532131) (lf 15704342556) (lf 11208532131) (lf 11208532131)) (node (lf 100344827939109294114947084) (lf 1144039658134208570) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7315742797) (lf 5903624713299868942348) (lf 7315742797) (lf 7315742797))) (node (node (lf 112159850864778) (lf 119856096296988) (lf 112159850864778) (lf 112159850864778)) (node (lf 16040468655) (lf 1144037459110920220) (lf 16040468655) (lf 16040468655)) (node (lf 1728659) (lf 1053962166686400584) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 7674566191972782178324) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 116553870278663) (lf 46731190542357) (lf 46731190542357)) (node (lf 9076653869361651925142) (lf 136353133035596) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6510321693) (lf 8855473099850629562452) (lf 6510321693) (lf 6510321693)) (node (lf 3482023) (lf 828753601236353050) (lf 3482023) (lf 3482023))) (node (node (lf 86871821664394) (lf 7527091320773662916632) (lf 86871821664394) (lf 86871821664394)) (node (lf 97926681079912863791333380) (lf 7822338321638029361206) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 127558718603460) (lf 6493929528659879837704) (lf 127558718603460) (lf 127558718603460)) (node (lf 3506491) (lf 7305766428382346068006) (lf 3506491) (lf 3506491)))) (node (node (node (lf 4630814725) (lf 3506547) (lf 4630814725) (lf 4630814725)) (node (lf 1368103) (lf 4832313372) (lf 1368103) (lf 1368103)) (node (lf 6375989323) (lf 139646433034304) (lf 6375989323) (lf 6375989323)) (node (lf 110620845065368920025317422) (lf 7674521151578461880332) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1695889) (lf 14227767307) (lf 1695889) (lf 1695889)) (node (lf 16107577518) (lf 119858981978166) (lf 16107577518) (lf 16107577518)) (node (lf 14161600663) (lf 1080990361923141704) (lf 14161600663) (lf 14161600663)) (node (lf 7986798647) (lf 7010555462912068419604) (lf 7986798647) (lf 7986798647))) (node (node (lf 10256632915856673923078) (lf 1144030862645379156) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564735) (lf 125359358771296) (lf 1564735) (lf 1564735)) (node (lf 17114603743) (lf 9150666044325327929434) (lf 17114603743) (lf 17114603743)) (node (lf 3244303) (lf 6494001599448057430048) (lf 3244303) (lf 3244303))) (node (node (lf 1302559) (lf 954846689523925016) (lf 1302559) (lf 1302559)) (node (lf 56629748359235) (lf 9371927874227233570870) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407277777063) (lf 828750301493461000) (lf 131407277777063) (lf 131407277777063)) (node (lf 3211591) (lf 1071957878195994672) (lf 3211591) (lf 3211591)))) (node (node (node (lf 1122439) (lf 3506557) (lf 1122439) (lf 1122439)) (node (lf 2617548809) (lf 116553870278684) (lf 2617548809) (lf 2617548809)) (node (lf 62128917192783) (lf 1117015860944044096) (lf 62128917192783) (lf 62128917192783)) (node (lf 9372026984762366017742) (lf 828753600296828940) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 2214731785) (lf 100064886734902) (lf 2214731785) (lf 2214731785)) (node (lf 12416606373) (lf 15704342586) (lf 12416606373) (lf 12416606373)) (node (lf 8120868889) (lf 8412697194487219961932) (lf 8120868889) (lf 8120868889)) (node (lf 16712122552) (lf 7674755343157132083220) (lf 16712122552) (lf 16712122552))) (node (node (lf 1677910025) (lf 1080992562758418538) (lf 1677910025) (lf 1677910025)) (node (lf 1144019320927797406) (lf 136355548954736) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510223393) (lf 9372063014101892137072) (lf 6510223393) (lf 6510223393)) (node (lf 3244315) (lf 7453340377673756033056) (lf 3244315) (lf 3244315))) (node (node (lf 12819095707) (lf 8412634115505134338072) (lf 12819095707) (lf 12819095707)) (node (lf 4899528713) (lf 116553870213178) (lf 4899528713) (lf 4899528713)) (node (lf 9076870067985174806694) (lf 828755799051681800) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3490133) (lf 127556637884486) (lf 3490133) (lf 3490133))))) (node (node (node (node (lf 286739) (lf 3391845) (lf 1071984268622544976) (lf 286739)) (node (lf 123705863954585) (lf 9371999915328597213208) (lf 123705863954585) (lf 123705863954585)) (node (lf 8634058124478226456714) (lf 1144026463994478650) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 109412288176132714901618730) (lf 8781505937789120135176) (lf 109412288176132714901618730) (lf 109412288176132714901618730))) (node (node (lf 614411) (lf 1116976279532273688) (lf 614411) (lf 614411)) (node (lf 3288719399) (lf 1035944469373550620) (lf 3288719399) (lf 3288719399)) (node (lf 1080978823360118928) (lf 1144026463994478664) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132506722107568) (lf 6125012668180596998164) (lf 132506722107568) (lf 132506722107568))) (node (node (lf 1812127763) (lf 9328721984) (lf 1812127763) (lf 1812127763)) (node (lf 135802505339063) (lf 15435874376) (lf 135802505339063) (lf 135802505339063)) (node (lf 120410684874907) (lf 8855419056655101018196) (lf 120410684874907) (lf 120410684874907)) (node (lf 140204243271870) (lf 1044946174291296278) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 828750302635262088) (lf 112160387203096) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 1613893) (lf 1116992771199598646) (lf 1613893) (lf 1613893)) (node (lf 15504007331) (lf 828743704423596040) (lf 15504007331) (lf 15504007331)) (node (lf 3260715) (lf 828759099599880230) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1597603) (lf 3309935) (lf 1597603) (lf 1597603)) (node (lf 11476983971) (lf 100059450884124) (lf 11476983971) (lf 11476983971)) (node (lf 114912724033677) (lf 1117024657037197370) (lf 114912724033677) (lf 114912724033677)) (node (lf 1957999) (lf 6493920523659648335884) (lf 1957999) (lf 1957999))) (node (node (lf 385041) (lf 12214255627) (lf 385041) (lf 385041)) (node (lf 12819226791) (lf 1080990361923141660) (lf 12819226791) (lf 12819226791)) (node (lf 51132995625029) (lf 1026943867054456904) (lf 51132995625029) (lf 51132995625029)) (node (lf 1859763) (lf 1044925283435839508) (lf 1859763) (lf 1859763))) (node (node (lf 10268876947) (lf 123154362794056) (lf 10268876947) (lf 10268876947)) (node (lf 12416639129) (lf 125358553464916) (lf 12416639129) (lf 12416639129)) (node (lf 1826911) (lf 9150639019429028773972) (lf 1826911) (lf 1826911)) (node (lf 3211529) (lf 7010555466210603302938) (lf 3211529) (lf 3211529))) (node (node (lf 981871590588432522) (lf 8486322012608304431128) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 125907840311491) (lf 9371864823832450269238) (lf 125907840311491) (lf 125907840311491)) (node (lf 127558718357668) (lf 7305586267904576503816) (lf 127558718357668) (lf 127558718357668)) (node (lf 3408193) (lf 1044943976341749798) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13221568645) (lf 3408249) (lf 13221568645) (lf 13221568645)) (node (lf 6912663591) (lf 136347495383068) (lf 6912663591) (lf 6912663591)) (node (lf 7449862223) (lf 1026932871938015296) (lf 7449862223) (lf 7449862223)) (node (lf 140203907735787) (lf 828747003226963980) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1302663) (lf 15301640203) (lf 1302663) (lf 1302663)) (node (lf 1466419) (lf 128655075131446) (lf 1466419) (lf 1466419)) (node (lf 16577519767) (lf 1117021358502264904) (lf 16577519767) (lf 16577519767)) (node (lf 16712130743) (lf 1044931880505704468) (lf 16712130743) (lf 16712130743))) (node (node (lf 10671562903) (lf 1053962168901124186) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956091) (lf 136354475212896) (lf 69823350956091) (lf 69823350956091)) (node (lf 14967070927) (lf 9150639026026098540640) (lf 14967070927) (lf 14967070927)) (node (lf 3178773) (lf 1044926383752790048) (lf 3178773) (lf 3178773))) (node (node (lf 6375612447) (lf 1080947480969347096) (lf 6375612447) (lf 6375612447)) (node (lf 12027736542807803314182) (lf 9371972910223507357750) (lf 12027736542807803314182) (lf 12027736542807803314182)) (node (lf 131407143526599) (lf 7674566185375712411656) (lf 131407143526599) (lf 131407143526599)) (node (lf 3342663) (lf 1044939578966261808) (lf 3342663) (lf 3342663)))) (node (node (node (lf 1122313) (lf 3408255) (lf 1122313) (lf 1122313)) (node (lf 162730271342600) (lf 126450682888220) (lf 162730271342600) (lf 162730271342600)) (node (lf 62128917192777) (lf 1080989262411497536) (lf 62128917192777) (lf 62128917192777)) (node (lf 9372026984762097385646) (lf 1044931879968833548) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 5436088337) (lf 1008906381418037302) (lf 5436088337) (lf 5436088337)) (node (lf 1515669) (lf 589888) (lf 1515669) (lf 1515669)) (node (lf 8120770585) (lf 8412724216084984234060) (lf 8120770585) (lf 8120770585)) (node (lf 1007723) (lf 8191048005539336503318) (lf 1007723) (lf 1007723))) (node (node (lf 2214797321) (lf 1144050654123114616) (lf 2214797321) (lf 2214797321)) (node (lf 1441187619047604256) (lf 100060390441014) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15101313184) (lf 101166210834470) (lf 15101313184) (lf 15101313184)) (node (lf 3375389) (lf 1071984265401319456) (lf 3375389) (lf 3375389))) (node (node (lf 14966841503) (lf 8412670144302153367576) (lf 14966841503) (lf 14966841503)) (node (lf 5436416009) (lf 126450682822714) (lf 5436416009) (lf 5436416009)) (node (lf 136905372803301) (lf 7231916385199915925512) (lf 136905372803301) (lf 136905372803301)) (node (lf 3342681) (lf 127558248497246) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1138821) (lf 3359079) (lf 1138821) (lf 1138821)) (node (lf 123156108132504) (lf 524316) (lf 123156108132504) (lf 123156108132504)) (node (lf 44535388921925) (lf 1080980466318344250) (lf 44535388921925) (lf 44535388921925)) (node (lf 129207851638955) (lf 1044942874816839688) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1663115) (lf 229387) (lf 1663115) (lf 1663115)) (node (lf 4228243499) (lf 1144030862041055260) (lf 4228243499) (lf 4228243499)) (node (lf 6107603027) (lf 1035944469373550664) (lf 6107603027) (lf 6107603027)) (node (lf 974947) (lf 7305604288900155785236) (lf 974947) (lf 974947))) (node (node (lf 14161191059) (lf 119856096297024) (lf 14161191059) (lf 14161191059)) (node (lf 105015642841255) (lf 17046683720) (lf 105015642841255) (lf 105015642841255)) (node (lf 120410617757850) (lf 9150593983432754987092) (lf 120410617757850) (lf 120410617757850)) (node (lf 3162371) (lf 6125039693076896153626) (lf 3162371) (lf 3162371))) (node (node (lf 32437539397651) (lf 125354526933016) (lf 32437539397651) (lf 32437539397651)) (node (lf 46734412161093) (lf 981884780365283382) (lf 46734412161093) (lf 46734412161093)) (node (lf 13134604257418382426180) (lf 7453151213295266594824) (lf 13134604257418382426180) (lf 13134604257418382426180)) (node (lf 3408183) (lf 855785095410728998) (lf 3408183) (lf 3408183)))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (node (lf 15235113123) (lf 954863182198259740) (lf 15235113123) (lf 15235113123)) (node (lf 112713499443340) (lf 116553870278720) (lf 112713499443340) (lf 112713499443340)) (node (lf 69826572574823) (lf 7305577262904345001996) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385055) (lf 524299) (lf 385055) (lf 385055)) (node (lf 1450033) (lf 1117024657037197340) (lf 1450033) (lf 1450033)) (node (lf 117112149942421) (lf 1117015860944044104) (lf 117112149942421) (lf 117112149942421)) (node (lf 958565) (lf 7231871355800711905300) (lf 958565) (lf 958565))) (node (node (lf 117108257235077) (lf 128652189450312) (lf 117108257235077) (lf 117108257235077)) (node (lf 136351858475160) (lf 136353669906516) (lf 136351858475160) (lf 136351858475160)) (node (lf 12913153249393756454942) (lf 9372062998708729348180) (lf 12913153249393756454942) (lf 12913153249393756454942)) (node (lf 3178765) (lf 127555698114586) (lf 3178765) (lf 3178765))) (node (node (lf 15944730714125) (lf 9371765728147973521432) (lf 15944730714125) (lf 15944730714125)) (node (lf 125907840311429) (lf 8486457137089800208438) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219142) (lf 828747002958528520) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3522881) (lf 127555698245674) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 11074183301) (lf 11074183301)) (node (lf 127005875298467) (lf 116553870213148) (lf 127005875298467) (lf 127005875298467)) (node (lf 16040730831) (lf 1053958868151468096) (lf 16040730831) (lf 16040730831)) (node (lf 132507192058031) (lf 7674539165976971395084) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1695903) (lf 15704580202) (lf 1695903) (lf 1695903)) (node (lf 3959840803) (lf 524346) (lf 3959840803) (lf 3959840803)) (node (lf 135254024700054) (lf 1144050653250650184) (lf 135254024700054) (lf 135254024700054)) (node (lf 2023655) (lf 7453340371076686266388) (lf 2023655) (lf 2023655))) (node (node (lf 12282224791) (lf 1035951068658057312) (lf 12282224791) (lf 12282224791)) (node (lf 69823216672815) (lf 136354743648356) (lf 69823216672815) (lf 69823216672815)) (node (lf 17114587295) (lf 9150639028225121796196) (lf 17114587295) (lf 17114587295)) (node (lf 3162391) (lf 1044931881311010848) (lf 3162391) (lf 3162391))) (node (node (lf 4228112407) (lf 981868287690866712) (lf 4228112407) (lf 4228112407)) (node (lf 15503777987) (lf 8855491097756464660534) (lf 15503777987) (lf 15503777987)) (node (lf 135805726941351) (lf 7674584199774221926408) (lf 135805726941351) (lf 135805726941351)) (node (lf 3293515) (lf 936853188446388286) (lf 3293515) (lf 3293515)))) (node (node (node (lf 4899151881) (lf 9328361479) (lf 4899151881) (lf 4899151881)) (node (lf 58827831861283) (lf 139646433034268) (lf 58827831861283) (lf 58827831861283)) (node (lf 101553901350691461298487312) (lf 1144042956669141056) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 1657386792662171728) (lf 936849886958714892) (lf 1657386792662171728) (lf 1657386792662171728))) (node (node (lf 11879456909) (lf 1144014370239397942) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 15033172032) (lf 1499191) (lf 1499191)) (node (lf 1794139) (lf 8855464088253328293964) (lf 1794139) (lf 1794139)) (node (lf 958573) (lf 1044923084546768918) (lf 958573) (lf 958573))) (node (node (lf 88520954929289) (lf 83567715778584) (lf 88520954929289) (lf 88520954929289)) (node (lf 5033730115) (lf 1008906378532044854) (lf 5033730115) (lf 5033730115)) (node (lf 1859683) (lf 15570763893) (lf 1859683) (lf 1859683)) (node (lf 3178785) (lf 828755800930730020) (lf 3178785) (lf 3178785))) (node (node (lf 53328528793625) (lf 9150539907251877609496) (lf 53328528793625) (lf 53328528793625)) (node (lf 99739700883462732043010058) (lf 116553870278714) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136355080093924) (lf 855785093397463048) (lf 136355080093924) (lf 136355080093924)) (node (lf 3473755) (lf 1044942878440718398) (lf 3473755) (lf 3473755)))))) (node (node (node (node (node (lf 155653) (lf 3244383) (lf 1044946177378304068) (lf 155653)) (node (lf 53330676293657) (lf 8634085116382599184408) (lf 53330676293657) (lf 53330676293657)) (node (lf 120410282221763) (lf 128649974579258) (lf 120410282221763) (lf 120410282221763)) (node (lf 61030211084331) (lf 127555697967112) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 79174032212100) (lf 10201686040) (lf 79174032212100) (lf 79174032212100)) (node (lf 95668988559498) (lf 1053954470104891420) (lf 95668988559498) (lf 95668988559498)) (node (lf 132506252353743) (lf 981896874993221704) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507192074417) (lf 1071984264059142156) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 11879587985) (lf 125351036928011) (lf 11879587985) (lf 11879587985)) (node (lf 11437512780695877238806) (lf 16643981376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 104576584825608357357961242) (lf 8855491109851092566092) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 14093884496544902529118) (lf 855785094336987158) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 101715094446217) (lf 1026904284635299864) (lf 101715094446217) (lf 101715094446217)) (node (lf 14161584323) (lf 100060390490166) (lf 14161584323) (lf 14161584323)) (node (lf 6913024035) (lf 7305541231908302716936) (lf 6913024035) (lf 6913024035)) (node (lf 3260711) (lf 891813892295540772) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1335431) (lf 3391851) (lf 1335431) (lf 1335431)) (node (lf 2617548835) (lf 15033171996) (lf 2617548835) (lf 2617548835)) (node (lf 44535388872717) (lf 1117015860944044090) (lf 44535388872717) (lf 44535388872717)) (node (lf 1071985919098699946) (lf 1071984263790706696) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 9887797112474236461066) (lf 9328721948) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 11879702699) (lf 1026943867054456860) (lf 11879702699) (lf 11879702699)) (node (lf 14295916691) (lf 1008926169741606984) (lf 14295916691) (lf 14295916691)) (node (lf 811059) (lf 7010483405318030360596) (lf 811059) (lf 811059))) (node (node (lf 14161240211) (lf 112155286896647) (lf 14161240211) (lf 14161240211)) (node (lf 135802505322647) (lf 126457528238156) (lf 135802505322647) (lf 135802505322647)) (node (lf 6241869853) (lf 9150611997831264501844) (lf 6241869853) (lf 6241869853)) (node (lf 3326211) (lf 7674566195271317061658) (lf 3326211) (lf 3326211))) (node (node (lf 85232590831888008332066826) (lf 819738698957897752) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 55530505150469) (lf 1080963973643829302) (lf 55530505150469) (lf 55530505150469)) (node (lf 128108474425509) (lf 5903633718300100444168) (lf 128108474425509) (lf 128108474425509)) (node (lf 3391803) (lf 999900283486847014) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4630618117) (lf 3391859) (lf 4630618117) (lf 4630618117)) (node (lf 15369281699) (lf 1116992771199516700) (lf 15369281699) (lf 15369281699)) (node (lf 6376005711) (lf 128649974579264) (lf 6376005711) (lf 6376005711)) (node (lf 69826438324303) (lf 8781316788803793485836) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187975) (lf 13690830855) (lf 1187975) (lf 1187975)) (node (lf 7583834161) (lf 12214403126) (lf 7583834161) (lf 7583834161)) (node (lf 14295793812) (lf 1117018059967332424) (lf 14295793812) (lf 14295793812)) (node (lf 8121147447) (lf 8781397857995132813332) (lf 8121147447) (lf 8121147447))) (node (node (lf 84022336846697872777953286) (lf 1144026464867303500) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11585104751532957909018) (lf 131956025983066) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025195727) (lf 9150621008329054142554) (lf 123710025195727) (lf 123710025195727)) (node (lf 3326221) (lf 6125057710773940551712) (lf 3326221) (lf 3326221))) (node (node (lf 10477894764999764770828) (lf 1143997876692008984) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1026937276495052932) (lf 8412697182392592056374) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 128108608643239) (lf 6051252706886319079432) (lf 128108608643239) (lf 128108608643239)) (node (lf 3260741) (lf 891813893100847152) (lf 3260741) (lf 3260741)))) (node (node (node (lf 188423) (lf 3416479) (lf 188423) (lf 188423)) (node (lf 1035927981531652230) (lf 136347495432220) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 16040714439) (lf 1144034160575987776) (lf 16040714439) (lf 16040714439)) (node (lf 140203773485231) (lf 7231844329804901122060) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 2214731789) (lf 16643981323) (lf 2214731789) (lf 2214731789)) (node (lf 12282388643) (lf 15033172026) (lf 12282388643) (lf 12282388643)) (node (lf 6510256153) (lf 8855392030659290234956) (lf 6510256153) (lf 6510256153)) (node (lf 136905775456441) (lf 7674737328758622568468) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910037) (lf 1080990363735162982) (lf 1677910037) (lf 1677910037)) (node (lf 139650796011678) (lf 131957099724906) (lf 139650796011678) (lf 139650796011678)) (node (lf 6510338081) (lf 9372063008604333998182) (lf 6510338081) (lf 6510338081)) (node (lf 3326231) (lf 999900283084193824) (lf 3326231) (lf 3326231))) (node (node (lf 12819112095) (lf 1116976278525247512) (lf 12819112095) (lf 12819112095)) (node (lf 40136939708425) (lf 9372062982216054931510) (lf 40136939708425) (lf 40136939708425)) (node (lf 8781695141208057757862) (lf 7305658325498614562824) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3244369) (lf 127556503666756) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 155659) (lf 3408225) (lf 1044946177512521798) (lf 155659)) (node (lf 87046201075363972919820304) (lf 9371981900930087698456) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 129207314768067) (lf 954875276826345530) (lf 129207314768067) (lf 129207314768067)) (node (lf 109412288176133265261609002) (lf 7453340364479616499720) (lf 109412288176133265261609002) (lf 109412288176133265261609002))) (node (node (lf 106507) (lf 1008889888475185176) (lf 106507) (lf 106507)) (node (lf 1053937981793255562) (lf 981901273039798300) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353681) (lf 1053954470104891464) (lf 132506252353681) (lf 132506252353681)) (node (lf 132507124957360) (lf 7305586274501646270484) (lf 132507124957360) (lf 132507124957360))) (node (node (lf 1204243) (lf 136348770959418) (lf 1204243) (lf 1204243)) (node (lf 101717107957911) (lf 14630469704) (lf 101717107957911) (lf 101717107957911)) (node (lf 122610245066955) (lf 9372062994310682837068) (lf 122610245066955) (lf 122610245066955)) (node (lf 140204310388927) (lf 7674728322658879438870) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 828750302635278484) (lf 10201022488) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 15235342531) (lf 1008906378532094006) (lf 15235342531) (lf 15235342531)) (node (lf 15369789603) (lf 6051198663690790535176) (lf 15369789603) (lf 15369789603)) (node (lf 3522857) (lf 7674737337554715590692) (lf 3522857) (lf 3522857)))) (node (node (node (lf 1597579) (lf 3162479) (lf 1597579) (lf 1597579)) (node (lf 11476967587) (lf 16107044892) (lf 11476967587) (lf 11476967587)) (node (lf 114912724082885) (lf 1117019159478976570) (lf 114912724082885) (lf 114912724082885)) (node (lf 7584194661) (lf 6051198665889813790732) (lf 7584194661) (lf 7584194661))) (node (node (lf 112159649513604) (lf 128652189450268) (lf 112159649513604) (lf 112159649513604)) (node (lf 11745452199) (lf 1080989262411497500) (lf 11745452199) (lf 11745452199)) (node (lf 14698569923) (lf 1080983764853276744) (lf 14698569923) (lf 14698569923)) (node (lf 2023635) (lf 1044923084412551188) (lf 2023635) (lf 2023635))) (node (node (lf 10182728842672787832836) (lf 116557292929096) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 9076626847213796245654) (lf 139651667968076) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6241820749) (lf 9150621005030519259220) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 7010528444612839030810) (lf 3547567) (lf 3547567))) (node (node (lf 981871590588432522) (lf 7822239225953552613400) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 97926681115941660810297348) (lf 8043699250522946633782) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 127558718603428) (lf 828744803935240200) (lf 127558718603428) (lf 127558718603428)) (node (lf 3522875) (lf 1044939578295173158) (lf 3522875) (lf 3522875)))) (node (node (node (lf 9463472261) (lf 3539315) (lf 9463472261) (lf 9463472261)) (node (lf 3691307043) (lf 116553870163996) (lf 3691307043) (lf 3691307043)) (node (lf 7449731147) (lf 954875276826345536) (lf 7449731147) (lf 7449731147)) (node (lf 110621361578709332299202606) (lf 1044917586317459468) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1302667) (lf 14228217940) (lf 1302667) (lf 1302667)) (node (lf 131953275027600) (lf 123157516910646) (lf 131953275027600) (lf 131953275027600)) (node (lf 16577716423) (lf 1117019159478976584) (lf 16577716423) (lf 16577716423)) (node (lf 17114800375) (lf 7231916391796985692180) (lf 17114800375) (lf 17114800375))) (node (node (lf 10256632915856606773254) (lf 1144030862041055243) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 35738356244535) (lf 126458870415456) (lf 35738356244535) (lf 35738356244535)) (node (lf 15101321375) (lf 9372026973210245202010) (lf 15101321375) (lf 15101321375)) (node (lf 3260687) (lf 828753601639006240) (lf 3260687) (lf 3260687))) (node (node (lf 2214846491) (lf 1026904284635594776) (lf 2214846491) (lf 2214846491)) (node (lf 56630151028807) (lf 9150593966940080570422) (lf 56630151028807) (lf 56630151028807)) (node (lf 135805324288199) (lf 7010483398720960593928) (lf 135805324288199) (lf 135805324288199)) (node (lf 3227975) (lf 7231979457584931782704) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1237127) (lf 3539325) (lf 1237127) (lf 1237127)) (node (lf 3288653833) (lf 119852807815196) (lf 3288653833) (lf 3288653833)) (node (lf 62127843418185) (lf 1144037459110920256) (lf 62127843418185) (lf 62127843418185)) (node (lf 9372026984762366017710) (lf 7305658327697637818380) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 3288473609) (lf 100064886784054) (lf 3288473609) (lf 3288473609)) (node (lf 1466533) (lf 16107044922) (lf 1466533) (lf 1466533)) (node (lf 8120967241) (lf 8486484170782192386124) (lf 8120967241) (lf 8120967241)) (node (lf 136905708339384) (lf 1071984264596013076) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 18143619751945) (lf 1117021359777448042) (lf 18143619751945) (lf 18143619751945)) (node (lf 35738356162593) (lf 139654083887216) (lf 35738356162593) (lf 35738356162593)) (node (lf 12986944728738600452128) (lf 855758703843328008) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3277083) (lf 7674701306558673305632) (lf 3277083) (lf 3277083))) (node (node (lf 14966579355) (lf 9150503878454858579992) (lf 14966579355) (lf 14966579355)) (node (lf 5436416069) (lf 119852807749690) (lf 5436416069) (lf 5436416069)) (node (lf 132506789404901) (lf 7010528434717234380808) (lf 132506789404901) (lf 132506789404901)) (node (lf 3178841) (lf 936859785516154954) (lf 3178841) (lf 3178841))))) (node (node (node (node (lf 548883) (lf 3424613) (lf 548883) (lf 548883)) (node (lf 123705863905425) (lf 9372026936926361485336) (lf 123705863905425) (lf 123705863905425)) (node (lf 8634058123378647646346) (lf 1008922871206674490) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962059) (lf 7305793433487435923464) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1155211) (lf 1116976279800709144) (lf 1155211) (lf 1155211)) (node (lf 4228259887) (lf 1053958868151468060) (lf 4228259887) (lf 4228259887)) (node (lf 1080987069898670224) (lf 981901273039798344) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 974965) (lf 828747003763834900) (lf 974965) (lf 974965))) (node (node (lf 10134659219) (lf 116557292929088) (lf 10134659219) (lf 10134659219)) (node (lf 101717107859607) (lf 15704342600) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 9150566961834990714964) (lf 122060489244874) (lf 122060489244874)) (node (lf 140204243140798) (lf 1044949472826228758) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 1269787) (lf 116558433779736) (lf 1269787) (lf 1269787)) (node (lf 55530236715075) (lf 1144014369366474806) (lf 55530236715075) (lf 55530236715075)) (node (lf 15772442819) (lf 7010429355525432049672) (lf 15772442819) (lf 15772442819)) (node (lf 3309867) (lf 7010555472807673069606) (lf 3309867) (lf 3309867)))) (node (node (node (lf 7158066364012550996100) (lf 3342703) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013854883) (lf 100059853537308) (lf 12013854883) (lf 12013854883)) (node (lf 114362968260804) (lf 1144046255204073530) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129856929895) (lf 828743704692031500) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 647185) (lf 12214951990) (lf 647185) (lf 647185)) (node (lf 16040452263) (lf 1117019159478976540) (lf 16040452263) (lf 16040452263)) (node (lf 6241820693) (lf 1035951066443415624) (lf 6241820693) (lf 6241820693)) (node (lf 1728691) (lf 6272640663966070390804) (lf 1728691) (lf 1728691))) (node (node (lf 117108257235091) (lf 123151745351691) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622839) (lf 126458065109076) (lf 16711622839) (lf 16711622839)) (node (lf 69825498701915) (lf 9371999948313946046548) (lf 69825498701915) (lf 69825498701915)) (node (lf 3227913) (lf 1044931880908357658) (lf 3227913) (lf 3227913))) (node (node (lf 18143888236565) (lf 8633895965198249279512) (lf 18143888236565) (lf 18143888236565)) (node (lf 125908377182403) (lf 8043735279319965663286) (lf 125908377182403) (lf 125908377182403)) (node (lf 1892455) (lf 7674521149379438624776) (lf 1892455) (lf 1892455)) (node (lf 3440961) (lf 1044946175365038118) (lf 3440961) (lf 3440961)))) (node (node (node (lf 10000375941) (lf 3424633) (lf 10000375941) (lf 10000375941)) (node (lf 88859811120685952352403462) (lf 139646432919580) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14027448523) (lf 1117004865827602496) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090831) (lf 7010456379322219577356) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1433735) (lf 15301959780) (lf 1433735) (lf 1433735)) (node (lf 3959873587) (lf 131953610063926) (lf 3959873587) (lf 3959873587)) (node (lf 135254830104774) (lf 1144042956669141064) (lf 135254830104774) (lf 135254830104774)) (node (lf 17114783975) (lf 8781442893991406600212) (lf 17114783975) (lf 17114783975))) (node (node (lf 12282175639) (lf 1117012563415990362) (lf 12282175639) (lf 12282175639)) (node (lf 35738356211759) (lf 139653010145376) (lf 35738356211759) (lf 35738356211759)) (node (lf 17114587355) (lf 9150666047623862812768) (lf 17114587355) (lf 17114587355)) (node (lf 3195157) (lf 7010555469509138186272) (lf 3195157) (lf 3195157))) (node (node (lf 2080595991) (lf 1116976278525181976) (lf 2080595991) (lf 2080595991)) (node (lf 12027736546106405347334) (lf 8855473083357955145782) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 131407143526567) (lf 1044923083607244808) (lf 131407143526567) (lf 131407143526567)) (node (lf 3162443) (lf 1071984266475061296) (lf 3162443) (lf 3162443)))) (node (node (node (lf 1140924421) (lf 3441023) (lf 1140924421) (lf 1140924421)) (node (lf 162730942431240) (lf 128649974579228) (lf 162730942431240) (lf 162730942431240)) (node (lf 62128917192721) (lf 1117018059967332416) (lf 62128917192721) (lf 62128917192721)) (node (lf 9372022478413690945710) (lf 855785093665898508) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 5436219409) (lf 1116992771199516679) (lf 5436219409) (lf 5436219409)) (node (lf 12416491669) (lf 13690830912) (lf 12416491669) (lf 12416491669)) (node (lf 1549291054011318296) (lf 9150593979034708475980) (lf 1549291054011318296) (lf 1549291054011318296)) (node (lf 1007707) (lf 1044919786011836438) (lf 1007707) (lf 1007707))) (node (node (lf 88520954929301) (lf 10200776728) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926222913568) (lf 918834384642457654) (lf 175926222913568) (lf 175926222913568)) (node (lf 123709957996704) (lf 101166881873968) (lf 123709957996704) (lf 123709957996704)) (node (lf 3391773) (lf 828753601907441700) (lf 3391773) (lf 3391773))) (node (node (lf 8191210140627843104918) (lf 8486457120597125791768) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1663051) (lf 131948912050234) (lf 1663051) (lf 1663051)) (node (lf 1117024664621465828) (lf 7305703361494888349704) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3359067) (lf 130857454469230) (lf 3359067) (lf 3359067))))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 123156108132496) (lf 589852) (lf 123156108132496) (lf 123156108132496)) (node (lf 44535388921869) (lf 1117009263874179130) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139978) (lf 8781532959386884407304) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1155085) (lf 1138716) (lf 1155085) (lf 1155085)) (node (lf 7449468971) (lf 1008926169741606940) (lf 7449468971) (lf 7449468971)) (node (lf 6107586627) (lf 1053958868151468104) (lf 6107586627) (lf 6107586627)) (node (lf 974931) (lf 7674539170375017906196) (lf 974931) (lf 974931))) (node (node (lf 10403111059) (lf 123154631229504) (lf 10403111059) (lf 10403111059)) (node (lf 105015642841239) (lf 116561923440716) (lf 105015642841239) (lf 105015642841239)) (node (lf 999919527894007962) (lf 9371954912317672259668) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3195139) (lf 828750302701420570) (lf 3195139) (lf 3195139))) (node (node (lf 50031738724379) (lf 126454038577176) (lf 50031738724379) (lf 50031738724379)) (node (lf 55530505183301) (lf 1008906378532159542) (lf 55530505183301) (lf 55530505183301)) (node (lf 13134604257418382426148) (lf 7674512142180183867400) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3424567) (lf 882806693175001126) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2483101701) (lf 3457393) (lf 2483101701) (lf 2483101701)) (node (lf 8338730055520019054755) (lf 981884780365135900) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 114362968211596) (lf 119852807815232) (lf 114362968211596) (lf 114362968211596)) (node (lf 62129856897071) (lf 7453151215494289850380) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 647199) (lf 1138752) (lf 647199) (lf 647199)) (node (lf 4362477615) (lf 1144046255204073500) (lf 4362477615) (lf 4362477615)) (node (lf 14295908548) (lf 1144037459110920264) (lf 14295908548) (lf 14295908548)) (node (lf 958549) (lf 7305658332095684329492) (lf 958549) (lf 958549))) (node (node (lf 14295441557) (lf 131950724382792) (lf 14295441557) (lf 14295441557)) (node (lf 34638576115739) (lf 139652204838996) (lf 34638576115739) (lf 34638576115739)) (node (lf 105785658228184424664121374) (lf 8855446081551400173658) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3195149) (lf 7453340374375221149722) (lf 3195149) (lf 3195149))) (node (node (lf 18143888187405) (lf 83567179153432) (lf 18143888187405) (lf 18143888187405)) (node (lf 125908377182341) (lf 8855392018564662329398) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400242012121219110) (lf 7010456377123196321800) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3547567) (lf 1044942877098541098) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 13221666949) (lf 13221666949)) (node (lf 127005875364007) (lf 119852807749660) (lf 127005875364007) (lf 127005875364007)) (node (lf 13893198023) (lf 1117009263874179136) (lf 13893198023) (lf 13893198023)) (node (lf 140203907735759) (lf 6051252709085342334988) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1695919) (lf 15704612970) (lf 1695919) (lf 1695919)) (node (lf 3959840787) (lf 589882) (lf 3959840787) (lf 3959840787)) (node (lf 135254830006422) (lf 8043735291414593568844) (lf 135254830006422) (lf 135254830006422)) (node (lf 16577781943) (lf 1044939577087213588) (lf 16577781943) (lf 16577781943))) (node (node (lf 6715326495144419672198) (lf 1117015861950873696) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 140200551833775) (lf 139653278580836) (lf 140200551833775) (lf 140200551833775)) (node (lf 9371954918371161129118) (lf 9150666049822886068324) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3211543) (lf 855785095008075808) (lf 3211543) (lf 3211543))) (node (node (lf 6375596055) (lf 1008889885857742872) (lf 6375596055) (lf 6375596055)) (node (lf 15503843527) (lf 9150639002936354357302) (lf 15503843527) (lf 15503843527)) (node (lf 131407143297191) (lf 1044925282630533128) (lf 131407143297191) (lf 131407143297191)) (node (lf 3342667) (lf 127556101013566) (lf 3342667) (lf 3342667)))) (node (node (node (lf 79791760533807327459983364) (lf 9328607239) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10994520702000933650442) (lf 954875276826345500) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 101553901350691461298454544) (lf 1117024657037197376) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 1657386792662171696) (lf 127555697999884) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 14026940557) (lf 9328656442) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 15301640256) (lf 34638307581975) (lf 34638307581975)) (node (lf 52233044189211) (lf 9150611993433217990732) (lf 52233044189211) (lf 52233044189211)) (node (lf 893021) (lf 828753600967917590) (lf 893021) (lf 893021))) (node (node (lf 101715631349911) (lf 918817891967795224) (lf 101715631349911) (lf 101715631349911)) (node (lf 5033746499) (lf 1026920777309962294) (lf 5033746499) (lf 5033746499)) (node (lf 6913040483) (lf 5460866824533992112136) (lf 6913040483) (lf 6913040483)) (node (lf 3211553) (lf 828759099465662500) (lf 3211553) (lf 3211553))) (node (node (lf 35736342732825) (lf 9371900836136794882072) (lf 35736342732825) (lf 35736342732825)) (node (lf 99740291179273090748661770) (lf 119852807815226) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 136355549880550) (lf 882806691161735176) (lf 136355549880550) (lf 136355549880550)) (node (lf 3490139) (lf 7674737351848366751806) (lf 3490139) (lf 3490139)))))) (node (node (node (node (node (lf 286725) (lf 3277151) (lf 1044949475913236548) (lf 286725)) (node (lf 87045020344130017658339344) (lf 9150593950447406153752) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 129206375243971) (lf 131948912115770) (lf 129206375243971) (lf 129206375243971)) (node (lf 59930565173291) (lf 1071957875511640072) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 83572078723204) (lf 83571943997464) (lf 83572078723204) (lf 83572078723204)) (node (lf 1053937981793255562) (lf 1080976068271767580) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 132506252353741) (lf 1008918473160097864) (lf 132506252353741) (lf 132506252353741)) (node (lf 132507191877809) (lf 5903633724897170210836) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 14027071633) (lf 128649974464523) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503480342) (lf 17046683712) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 104576584825608357357895706) (lf 9150639015030982262860) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 14093884496544902529086) (lf 127555698081814) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 101715631349897) (lf 1035911484024258584) (lf 101715631349897) (lf 101715631349897)) (node (lf 15235326147) (lf 918834384642506806) (lf 15235326147) (lf 15235326147)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779)) (node (lf 3309863) (lf 127555698196516) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597575) (lf 3441003) (lf 1597575) (lf 1597575)) (node (lf 2885984291) (lf 15301640220) (lf 2885984291) (lf 2885984291)) (node (lf 59928551661581) (lf 1144037459110920250) (lf 59928551661581) (lf 59928551661581)) (node (lf 7584194667) (lf 5534689831825006821388) (lf 7584194667) (lf 7584194667))) (node (node (lf 79174300680324) (lf 112159514787868) (lf 79174300680324) (lf 79174300680324)) (node (lf 11879702695) (lf 1035951066443415580) (lf 11879702695) (lf 11879702695)) (node (lf 1794259) (lf 1026940568519524424) (lf 1794259) (lf 1794259)) (node (lf 679987) (lf 7231844334202947633172) (lf 679987) (lf 679987))) (node (node (lf 7748434236364146507923) (lf 112155286896651) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010591510958326464662) (lf 128656551526476) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 6510321749) (lf 9371972926716181774420) (lf 6510321749) (lf 6510321749)) (node (lf 3350935) (lf 1044923084815204378) (lf 3350935) (lf 3350935))) (node (node (lf 85232590957989897410068490) (lf 819738699360550936) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 55531042021381) (lf 1116992771199664182) (lf 55531042021381) (lf 55531042021381)) (node (lf 125909316706469) (lf 6051207670890045292552) (lf 125909316706469) (lf 125909316706469)) (node (lf 3440955) (lf 127555698212902) (lf 3440955) (lf 3440955)))) (node (node (node (lf 2483200005) (lf 3424627) (lf 2483200005) (lf 2483200005)) (node (lf 15369281669) (lf 1144014369366392860) (lf 15369281669) (lf 15369281669)) (node (lf 7449747535) (lf 131948912115776) (lf 7449747535) (lf 7449747535)) (node (lf 69826438291535) (lf 7231799293808627335180) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 13690830859) (lf 1302673) (lf 1302673)) (node (lf 62126769446929) (lf 112162400469046) (lf 62126769446929) (lf 62126769446929)) (node (lf 14967005383) (lf 1144039658134208584) (lf 14967005383) (lf 14967005383)) (node (lf 8523800679) (lf 6494019607249497178132) (lf 8523800679) (lf 8523800679))) (node (node (lf 10256524826167014998022) (lf 1008922873824018516) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11585104751532957843482) (lf 136354072559706) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 140202833862875) (lf 8855491117547673960538) (lf 140202833862875) (lf 140202833862875)) (node (lf 3162383) (lf 6493992592248802672672) (lf 3162383) (lf 3162383))) (node (node (lf 10478164982626875818004) (lf 83567716073496) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 1026937276964839556) (lf 8634058111277509328950) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 135805726957799) (lf 6125039683181291503624) (lf 135805726957799) (lf 135805726957799)) (node (lf 3342661) (lf 936849889374634032) (lf 3342661) (lf 3342661)))) (node (node (node (lf 319495) (lf 3441021) (lf 319495) (lf 319495)) (node (lf 8486322024707295297670) (lf 139646432968732) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16040845519) (lf 1026943867054456896) (lf 16040845519) (lf 16040845519)) (node (lf 140203773452495) (lf 7305631306099873546252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 3288473613) (lf 16644137080) (lf 3288473613) (lf 3288473613)) (node (lf 12282388627) (lf 15301640250) (lf 12282388627) (lf 12282388627)) (node (lf 8120868937) (lf 9150539935839179931724) (lf 8120868937) (lf 8120868937)) (node (lf 16712122600) (lf 8191246162823429537812) (lf 16712122600) (lf 16712122600))) (node (node (lf 18143619768329) (lf 1117019160754192486) (lf 18143619768329) (lf 18143619768329)) (node (lf 139650795946142) (lf 136355146301546) (lf 139650795946142) (lf 139650795946142)) (node (lf 53332689952801) (lf 9150666053121420951658) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162395) (lf 127555698163744) (lf 3162395) (lf 3162395))) (node (node (lf 14966595743) (lf 8043699234030272217112) (lf 14966595743) (lf 14966595743)) (node (lf 5436416071) (lf 4832362554) (lf 5436416071) (lf 5436416071)) (node (lf 9076843046387410583718) (lf 7674593206973476683784) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3293521) (lf 936857586492899398) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 286731) (lf 3514795) (lf 1044949476047454278) (lf 286731)) (node (lf 87046201075363972919787536) (lf 8855491081263790243864) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 8043708269824413548682) (lf 1026932871938015290) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 109412288176133265261412394) (lf 7674701293364533772296) (lf 109412288176133265261412394) (lf 109412288176133265261412394))) (node (node (lf 221195) (lf 1008889888743620632) (lf 221195) (lf 221195)) (node (lf 1433647) (lf 1008922871206674460) (lf 1433647) (lf 1433647)) (node (lf 1080987069898670284) (lf 1080976068271767624) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1085498367650955440) (lf 1044917586854330388) (lf 1085498367650955440) (lf 1085498367650955440))) (node (node (lf 1543675923) (lf 139647305891898) (lf 1543675923) (lf 1543675923)) (node (lf 105015777091751) (lf 15033172040) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 8265123246295321624660) (lf 122610245066907) (lf 122610245066907)) (node (lf 140203773386943) (lf 1044942875756363798) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 828746454143238280) (lf 10201071640) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 14161633475) (lf 1026920777310011446) (lf 14161633475) (lf 14161633475)) (node (lf 15772475619) (lf 6124985639985762959368) (lf 15772475619) (lf 15772475619)) (node (lf 3195179) (lf 1071984265669754916) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335443) (lf 3244399) (lf 1335443) (lf 1335443)) (node (lf 12013838499) (lf 16643981340) (lf 12013838499) (lf 12013838499)) (node (lf 114912724082829) (lf 1117021358502264890) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 6124985642184786214924) (lf 7584194637) (lf 7584194637))) (node (node (lf 139275) (lf 136348502523932) (lf 139275) (lf 139275)) (node (lf 12819226795) (lf 1117018059967332380) (lf 12819226795) (lf 12819226795)) (node (lf 14698569875) (lf 1117012562409111624) (lf 14698569875) (lf 14698569875)) (node (lf 2023603) (lf 7010501419716539875348) (lf 2023603) (lf 2023603))) (node (node (lf 83418980732527781374738436) (lf 116553870278667) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 9076653869361651826838) (lf 119860995244116) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6241820701) (lf 9371981933915436531796) (lf 6241820701) (lf 6241820701)) (node (lf 3383707) (lf 1044928582373425178) (lf 3383707) (lf 3383707))) (node (node (lf 119857371897994) (lf 8043600154838469885976) (lf 119857371897994) (lf 119857371897994)) (node (lf 97926681115943859833552900) (lf 8265060179407863906358) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1044961022799544484) (lf 7010438362724686807048) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3350935) (lf 1044942876830105638) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3252619) (lf 10000343173) (lf 10000343173)) (node (lf 3691372583) (lf 123151745237020) (lf 3691372583) (lf 3691372583)) (node (lf 6375989319) (lf 981896874993221696) (lf 6375989319) (lf 6375989319)) (node (lf 110621361574202983892762670) (lf 6051225687487578062860) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1433739) (lf 14630469643) (lf 1433739) (lf 1433739)) (node (lf 131953275027600) (lf 125356540198966) (lf 131953275027600) (lf 131953275027600)) (node (lf 14966907031) (lf 1144040757645852744) (lf 14966907031) (lf 14966907031)) (node (lf 16712130791) (lf 7305703368091958116372) (lf 16712130791) (lf 16712130791))) (node (node (lf 10268893331) (lf 1008926172627337306) (lf 10268893331) (lf 10268893331)) (node (lf 35738356244527) (lf 128657893703776) (lf 35738356244527) (lf 35738356244527)) (node (lf 140202833862863) (lf 9150612004428334268512) (lf 140202833862863) (lf 140202833862863)) (node (lf 3293455) (lf 7305658338692754096160) (lf 3293455) (lf 3293455))) (node (node (lf 2214846487) (lf 1035911484024553496) (lf 2214846487) (lf 2214846487)) (node (lf 12027628456416746422278) (lf 9371954895824997842998) (lf 12027628456416746422278) (lf 12027628456416746422278)) (node (lf 135805324288167) (lf 7231844327605877866504) (lf 135805324288167) (lf 135805324288167)) (node (lf 3260743) (lf 7453340386469849055280) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1368199) (lf 3359103) (lf 1368199) (lf 1368199)) (node (lf 3288637449) (lf 123151745351708) (lf 3288637449) (lf 3288637449)) (node (lf 62128917192781) (lf 1035953265466703936) (lf 62128917192781) (lf 62128917192781)) (node (lf 8855513644349823500462) (lf 7453232280287582666764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 5435957257) (lf 954863185889493046) (lf 5435957257) (lf 5435957257)) (node (lf 12013838485) (lf 16643981370) (lf 12013838485) (lf 12013838485)) (node (lf 6510157849) (lf 9150566957436944203852) (lf 6510157849) (lf 6510157849)) (node (lf 16712007864) (lf 7010456384819777716246) (lf 16712007864) (lf 16712007864))) (node (node (lf 2214797333) (lf 1144042956669141003) (lf 2214797333) (lf 2214797333)) (node (lf 175926223028272) (lf 139654620758136) (lf 175926223028272) (lf 175926223028272)) (node (lf 123710025113761) (lf 666609718919331852) (lf 123710025113761) (lf 123710025113761)) (node (lf 3293467) (lf 7674728328156437577760) (lf 3293467) (lf 3293467))) (node (node (lf 12819095703) (lf 9371864807339775852568) (lf 12819095703) (lf 12819095703)) (node (lf 44535120437257) (lf 123151745286202) (lf 44535120437257) (lf 44535120437257)) (node (lf 136904835916005) (lf 828759097586614280) (lf 136904835916005) (lf 136904835916005)) (node (lf 3227993) (lf 127556906319946) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3457381) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 88521290481808) (lf 9372062965723380514840) (lf 88521290481808) (lf 88521290481808)) (node (lf 8634058124478159274122) (lf 1026937269984591930) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411962027) (lf 7453367386077380771848) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1269899) (lf 1143997877296545816) (lf 1269899) (lf 1269899)) (node (lf 7449485359) (lf 1080980466318344220) (lf 7449485359) (lf 7449485359)) (node (lf 1080987069898653840) (lf 1008922871206674504) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958515) (lf 7010456383720266088468) (lf 958515) (lf 958515))) (node (node (lf 10403094675) (lf 116557561364544) (lf 10403094675) (lf 10403094675)) (node (lf 135802102669479) (lf 16107044936) (lf 135802102669479) (lf 135802102669479)) (node (lf 122060489244826) (lf 8412724220483030745172) (lf 122060489244826) (lf 122060489244826)) (node (lf 140203706269886) (lf 1044957169407737878) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 32437673631771) (lf 119856968712216) (lf 32437673631771) (lf 32437673631771)) (node (lf 55530505150531) (lf 918834384642572342) (lf 55530505150531) (lf 55530505150531)) (node (lf 15772442787) (lf 7231790284410349322248) (lf 15772442787) (lf 15772442787)) (node (lf 3326251) (lf 7305703377987562766374) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1089541) (lf 3375473) (lf 1089541) (lf 1089541)) (node (lf 15235080355) (lf 100060390408220) (lf 15235080355) (lf 15235080355)) (node (lf 936861435992506508) (lf 1144050653250650170) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 69826572574827) (lf 7010429357724455305228) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 385035) (lf 475143) (lf 385035) (lf 385035)) (node (lf 16040583343) (lf 1080992560946429980) (lf 16040583343) (lf 16040583343)) (node (lf 5704818709) (lf 1053965465221333064) (lf 5704818709) (lf 5704818709)) (node (lf 135255098540210) (lf 828753600833699860) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 14295408787) (lf 123154631229512) (lf 14295408787) (lf 14295408787)) (node (lf 136901614297241) (lf 128657088397396) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451359) (lf 9150666041026793046100) (lf 69825364451359) (lf 69825364451359)) (node (lf 3260681) (lf 855785094605422618) (lf 3260681) (lf 3260681))) (node (node (lf 18143888236557) (lf 8855256894083166552088) (lf 18143888236557) (lf 18143888236557)) (node (lf 125908377247941) (lf 8265096208204882935862) (lf 125908377247941) (lf 125908377247941)) (node (lf 65428391780423) (lf 1044917586049024008) (lf 65428391780423) (lf 65428391780423)) (node (lf 3473729) (lf 1071984265803972646) (lf 3473729) (lf 3473729)))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 100617059360931) (lf 4832362524) (lf 100617059360931) (lf 100617059360931)) (node (lf 14027448519) (lf 1144026463994478656) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090799) (lf 7231817308207136849932) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1695879) (lf 15435874311) (lf 1695879) (lf 1695879)) (node (lf 3691405347) (lf 136351656640566) (lf 3691405347) (lf 3691405347)) (node (lf 122059885166742) (lf 1117024657037197384) (lf 122059885166742) (lf 122059885166742)) (node (lf 2089207) (lf 855785094202769428) (lf 2089207) (lf 2089207))) (node (node (lf 100615985488019) (lf 1117012563684425818) (lf 100615985488019) (lf 100615985488019)) (node (lf 69823350956087) (lf 128658162139236) (lf 69823350956087) (lf 69823350956087)) (node (lf 14967070879) (lf 9372063005305799114848) (lf 14967070879) (lf 14967070879)) (node (lf 3227925) (lf 7231916398394055458848) (lf 3227925) (lf 3227925))) (node (node (lf 4228112411) (lf 1143997876692058136) (lf 4228112411) (lf 4228112411)) (node (lf 12027736546106338197510) (lf 9150620988537844842550) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 127008828350631) (lf 828752500516749320) (lf 127008828350631) (lf 127008828350631)) (node (lf 3195211) (lf 882809992917844030) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1677860873) (lf 3506559) (lf 1677860873) (lf 1677860873)) (node (lf 1400875) (lf 131948912115740) (lf 1400875) (lf 1400875)) (node (lf 101553310987325458780586000) (lf 1144039658134208576) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1974385) (lf 882806691430170636) (lf 1974385) (lf 1974385))) (node (node (lf 9731940489) (lf 1116992772475125814) (lf 9731940489) (lf 9731940489)) (node (lf 1351829) (lf 14227767360) (lf 1351829) (lf 1351829)) (node (lf 1549304248150851608) (lf 9371954907919625748556) (lf 1549304248150851608) (lf 1549304248150851608)) (node (lf 1007675) (lf 828750302432985110) (lf 1007675) (lf 1007675))) (node (node (lf 84122774184073) (lf 819738698689249304) (lf 84122774184073) (lf 84122774184073)) (node (lf 1597507) (lf 954863182198292534) (lf 1597507) (lf 1597507)) (node (lf 123709957996704) (lf 101166881923120) (lf 123709957996704) (lf 123709957996704)) (node (lf 3490077) (lf 7305658340891777351716) (lf 3490077) (lf 3490077))) (node (node (lf 1318945) (lf 8634031073187070640152) (lf 1318945) (lf 1318945)) (node (lf 50033081294923) (lf 136347495432250) (lf 50033081294923) (lf 50033081294923)) (node (lf 1117024664621465828) (lf 7674638242969750470664) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3391835) (lf 7305793463174249873470) (lf 3391835) (lf 3391835))))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 1008894837821472912) (lf 13690830876) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 42336231399437) (lf 1144030862041055290) (lf 42336231399437) (lf 42336231399437)) (node (lf 130857656139946) (lf 7674737322161552801800) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 9887580933094851559428) (lf 100064886702108) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 4228243495) (lf 1026940568519524380) (lf 4228243495) (lf 4228243495)) (node (lf 1745107) (lf 1080980466318344264) (lf 1745107) (lf 1745107)) (node (lf 974899) (lf 6051252713483388846100) (lf 974899) (lf 974899))) (node (node (lf 12013723795) (lf 131948912050187) (lf 12013723795) (lf 12013723795)) (node (lf 100617327796375) (lf 119860458373196) (lf 100617327796375) (lf 100617327796375)) (node (lf 6510321755) (lf 8486529211176512684116) (lf 6510321755) (lf 6510321755)) (node (lf 3227907) (lf 7010483408616565243930) (lf 3227907) (lf 3227907))) (node (node (lf 50031738740763) (lf 131951596797976) (lf 50031738740763) (lf 50031738740763)) (node (lf 55531042054213) (lf 1026920777310076982) (lf 55531042054213) (lf 55531042054213)) (node (lf 13134604253569890156580) (lf 8191020976244990836744) (lf 13134604253569890156580) (lf 13134604253569890156580)) (node (lf 3473719) (lf 891813892429758502) (lf 3473719) (lf 3473719)))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 1351717) (lf 1008906378532012060) (lf 1351717) (lf 1351717)) (node (lf 1695823) (lf 123151745351744) (lf 1695823) (lf 1695823)) (node (lf 69826572574767) (lf 7674512144379207122956) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 647215) (lf 1105992) (lf 647215) (lf 647215)) (node (lf 7583703087) (lf 1144050653250650140) (lf 7583703087) (lf 7583703087)) (node (lf 14295908500) (lf 1035953265466703944) (lf 14295908500) (lf 14295908500)) (node (lf 2023543) (lf 7453232284685629177876) (lf 2023543) (lf 2023543))) (node (node (lf 14295408773) (lf 139646433034251) (lf 14295408773) (lf 14295408773)) (node (lf 34638576050203) (lf 123159932829786) (lf 34638576050203) (lf 34638576050203)) (node (lf 12913288357932668928030) (lf 9150593986731289870426) (lf 12913288357932668928030) (lf 12913288357932668928030)) (node (lf 3244301) (lf 8191210137324945391642) (lf 3244301) (lf 3244301))) (node (node (lf 51129505521685) (lf 83567716024344) (lf 51129505521685) (lf 51129505521685)) (node (lf 1026937276964839618) (lf 9150539923744552026166) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 13208400238163494748198) (lf 7231817306008113594376) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3178821) (lf 1044946175633473578) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 13221798021) (lf 13221798021)) (node (lf 819750800901554310) (lf 123151745286172) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14966972619) (lf 1144030862041055296) (lf 14966972619) (lf 14966972619)) (node (lf 140203773485287) (lf 6125039685380314759180) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 7600842271574581133446) (lf 16107233392) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1499315) (lf 13690830906) (lf 1499315) (lf 1499315)) (node (lf 1108007568218308758) (lf 8265096220299510841420) (lf 1108007568218308758) (lf 1108007568218308758)) (node (lf 2023607) (lf 7305793440084505690132) (lf 2023607) (lf 2023607))) (node (node (lf 1253401) (lf 1144037459110920203) (lf 1253401) (lf 1253401)) (node (lf 140200551833759) (lf 131956831289446) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843297) (lf 8855491124144743727206) (lf 1843297) (lf 1843297)) (node (lf 3227927) (lf 882806692772347936) (lf 3227927) (lf 3227927))) (node (node (lf 6375858207) (lf 1026904284635660312) (lf 6375858207) (lf 6375858207)) (node (lf 1035941177349128326) (lf 9371999931821271629878) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 135805189808295) (lf 828753600028393480) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490125) (lf 891820490707484740) (lf 3490125) (lf 3490125)))) (node (node (node (lf 84122371432581) (lf 9328656391) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736874783047434250) (lf 981896874993221660) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 101553901350691461164236816) (lf 1144046255204073536) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 1657386792661942320) (lf 7453340366678639755276) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10805715081) (lf 9328721978) (lf 10805715081) (lf 10805715081)) (node (lf 11437260579116744491030) (lf 15435874368) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 52232909905947) (lf 9371972922318135263308) (lf 52232909905947) (lf 52232909905947)) (node (lf 1711434936395595868) (lf 7305658333195195957270) (lf 1711434936395595868) (lf 1711434936395595868))) (node (node (lf 101715094462601) (lf 954846689523630104) (lf 101715094462601) (lf 101715094462601)) (node (lf 5570617411) (lf 1080963973643714614) (lf 5570617411) (lf 5570617411)) (node (lf 7181475939) (lf 5682227753418909384712) (lf 7181475939) (lf 7181475939)) (node (lf 3244321) (lf 7305703376888051138596) (lf 3244321) (lf 3244321))) (node (node (lf 53328528777241) (lf 8412697165899917639704) (lf 53328528777241) (lf 53328528777241)) (node (lf 99740291233317385855918090) (lf 123151745351738) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 136355549880548) (lf 891813890416492552) (lf 136355549880548) (lf 136355549880548)) (node (lf 3539291) (lf 1044943977952362558) (lf 3539291) (lf 3539291)))))) (node (node (node (node (node (lf 548869) (lf 3318163) (lf 1044957172494745668) (lf 548869)) (node (lf 87046200935750735069642768) (lf 9150611964845915668504) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 129207314784459) (lf 136347495497786) (lf 129207314784459) (lf 129207314784459)) (node (lf 61030076604459) (lf 7231979435594699227144) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 83572548509830) (lf 83572212432920) (lf 83572548509830) (lf 83572548509830)) (node (lf 128654538793098) (lf 1117004865827602460) (lf 128654538793098) (lf 128654538793098)) (node (lf 123709085556881) (lf 1026932871938015304) (lf 123709085556881) (lf 123709085556881)) (node (lf 132506789224625) (lf 828744804740546580) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 14027202705) (lf 131948912001035) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730988573316399126) (lf 13690830920) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 104576584816600607743361050) (lf 9150666036628746534988) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 14093884496544902398014) (lf 8191210135125922136086) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 6789122479188201341064) (lf 1116976278524887064) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 13624729795) (lf 954863182198341686) (lf 13624729795) (lf 13624729795)) (node (lf 15772459235) (lf 5682263782215928414216) (lf 15772459235) (lf 15772459235)) (node (lf 3424553) (lf 1071957877390688292) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1204363) (lf 3457387) (lf 1204363) (lf 1204363)) (node (lf 2886000675) (lf 15435874332) (lf 2886000675) (lf 2886000675)) (node (lf 100344827939109294114947140) (lf 1117018059967332410) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7315742821) (lf 5682263784414951669772) (lf 7315742821) (lf 7315742821))) (node (node (lf 918813498284261508) (lf 116557561364508) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243183) (lf 1117015860944044060) (lf 12819243183) (lf 12819243183)) (node (lf 1728707) (lf 1035947767908483144) (lf 1728707) (lf 1728707)) (node (lf 111830139851395718072385586) (lf 7305631310497920057364) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1220629) (lf 112159514787912) (lf 1220629) (lf 1220629)) (node (lf 9076653869361651925158) (lf 131955086458956) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6510321741) (lf 8634112170965712289876) (lf 6510321741) (lf 6510321741)) (node (lf 3449251) (lf 828752501724708890) (lf 3449251) (lf 3449251))) (node (node (lf 120407194820755) (lf 819738699897421848) (lf 120407194820755) (lf 120407194820755)) (node (lf 97926090784102505085681668) (lf 1144014369366540342) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 128108474179749) (lf 6124994647185017716744) (lf 128108474179749) (lf 128108474179749)) (node (lf 3473723) (lf 1071957877524906022) (lf 3473723) (lf 3473723)))) (node (node (node (lf 4630683653) (lf 3473779) (lf 4630683653) (lf 4630683653)) (node (lf 125355399856260) (lf 4295442460) (lf 125355399856260) (lf 125355399856260)) (node (lf 5302214727) (lf 136347495497792) (lf 5302214727) (lf 5302214727)) (node (lf 69826438291503) (lf 7453160222693544607756) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 13691347020) (lf 1433745) (lf 1433745)) (node (lf 11879694480) (lf 116560447045686) (lf 11879694480) (lf 11879694480)) (node (lf 14967005335) (lf 1053968763756265544) (lf 14967005335) (lf 14967005335)) (node (lf 8523800631) (lf 828759098391920660) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256632912558071889926) (lf 1117009264881107028) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 11585104749883086422042) (lf 139652607492186) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 15101321423) (lf 9371999951612480929882) (lf 15101321423) (lf 15101321423)) (node (lf 3211535) (lf 1044925284241145888) (lf 3211535) (lf 3211535))) (node (node (lf 10478164982626875817996) (lf 918817891968090136) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1630279) (lf 8855419040162426601526) (lf 1630279) (lf 1630279)) (node (lf 131407277777095) (lf 6493974564656153624584) (lf 131407277777095) (lf 131407277777095)) (node (lf 3162439) (lf 127555698294832) (lf 3162439) (lf 3162439)))) (node (node (node (lf 581639) (lf 3473789) (lf 581639) (lf 581639)) (node (lf 3288653861) (lf 112155286896668) (lf 3288653861) (lf 3288653861)) (node (lf 1712209) (lf 1035951066443415616) (lf 1712209) (lf 1712209)) (node (lf 140203773452463) (lf 7674566187574735667212) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5435957261) (lf 17046683659) (lf 5435957261) (lf 5435957261)) (node (lf 1515699) (lf 15435874362) (lf 1515699) (lf 1515699)) (node (lf 5704851481) (lf 9371900864724097204300) (lf 5704851481) (lf 5704851481)) (node (lf 136905708339384) (lf 1044943975133790228) (lf 136905708339384) (lf 136905708339384))) (node (node (lf 2214797335) (lf 1080992562489983082) (lf 2214797335) (lf 2214797335)) (node (lf 1144019320927797406) (lf 139653681234026) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 6510321697) (lf 9372063010803357253738) (lf 6510321697) (lf 6510321697)) (node (lf 3195163) (lf 7231979448788838760480) (lf 3195163) (lf 3195163))) (node (node (lf 10671579287) (lf 8265060162915189489688) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453641) (lf 112155286831162) (lf 44535120453641) (lf 44535120453641)) (node (lf 9076870068535266164902) (lf 1044926382142177288) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3342673) (lf 999907981276201030) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 548875) (lf 3375461) (lf 1071984268219891786) (lf 548875)) (node (lf 87046201075363972785569808) (lf 9150638986443679940632) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 8634004080183119200394) (lf 1117004865827602490) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 109412288167125515646877738) (lf 1044939576281907208) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 352267) (lf 1035911486239457304) (lf 352267) (lf 352267)) (node (lf 3288719403) (lf 1026937269984591900) (lf 3288719403) (lf 3288719403)) (node (lf 1008921229322190992) (lf 1117004865827602504) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 132507124760752) (lf 6051225691885624573972) (lf 132507124760752) (lf 132507124760752))) (node (node (lf 1812111379) (lf 4832362503) (lf 1812111379) (lf 1812111379)) (node (lf 105015777091735) (lf 15301640264) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8412697198885266473044) (lf 122610245001371) (lf 122610245001371)) (node (lf 140204243271902) (lf 7674755344256643710998) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 828750302635278472) (lf 10201137176) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 15235375299) (lf 1080963973643763766) (lf 15235375299) (lf 15235375299)) (node (lf 15504007363) (lf 6493920521460625080328) (lf 15504007363) (lf 15504007363)) (node (lf 3244331) (lf 828755801064947750) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 15235063971) (lf 17046683676) (lf 15235063971) (lf 15235063971)) (node (lf 112713566560397) (lf 1144042956669141050) (lf 112713566560397) (lf 112713566560397)) (node (lf 7315693645) (lf 6272559594774731063308) (lf 7315693645) (lf 7315693645))) (node (node (lf 253969) (lf 136348770959388) (lf 253969) (lf 253969)) (node (lf 16040452267) (lf 1144039658134208540) (lf 16040452267) (lf 16040452267)) (node (lf 1744981) (lf 1144034160575987784) (lf 1744981) (lf 1744981)) (node (lf 1859795) (lf 7674584206371291693076) (lf 1859795) (lf 1859795))) (node (node (lf 10182981044251920580612) (lf 123151745351687) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 9076653868811560468630) (lf 123159530176596) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6241755165) (lf 8855491114249139077204) (lf 6241755165) (lf 6241755165)) (node (lf 3178761) (lf 828759098794573850) (lf 3178761) (lf 3178761))) (node (node (lf 119857170497674) (lf 8412535036313332006936) (lf 119857170497674) (lf 119857170497674)) (node (lf 117111747289283) (lf 8412634131997808754742) (lf 117111747289283) (lf 117111747289283)) (node (lf 125909249589412) (lf 7231799291609604079624) (lf 125909249589412) (lf 125909249589412)) (node (lf 3375425) (lf 7674737338654227218470) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11074084997) (lf 3375481) (lf 11074084997) (lf 11074084997)) (node (lf 6912598055) (lf 125351036928028) (lf 6912598055) (lf 6912598055)) (node (lf 7449731143) (lf 1008918473160097856) (lf 7449731143) (lf 7449731143)) (node (lf 132507192090855) (lf 6125012663782550487052) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1695883) (lf 15033171979) (lf 1695883) (lf 1695883)) (node (lf 16107577488) (lf 126456051843126) (lf 16107577488) (lf 16107577488)) (node (lf 16577716375) (lf 1080992560946430024) (lf 16577716375) (lf 16577716375)) (node (lf 2040055) (lf 7453277320681902964756) (lf 2040055) (lf 2040055))) (node (node (lf 100615985504407) (lf 1053962168632688730) (lf 100615985504407) (lf 100615985504407)) (node (lf 35738356244511) (lf 131956428636256) (lf 35738356244511) (lf 35738356244511)) (node (lf 140202833862815) (lf 9150621011627589025888) (lf 140202833862815) (lf 140202833862815)) (node (lf 3326223) (lf 7674593220167616217120) (lf 3326223) (lf 3326223))) (node (node (lf 4228128799) (lf 1053925882802470936) (lf 4228128799) (lf 4228128799)) (node (lf 98531217785703672605851654) (lf 9150611981338590085174) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 128108608413863) (lf 7305631303900850290696) (lf 128108608413863) (lf 128108608413863)) (node (lf 3293511) (lf 8191210149419573297200) (lf 3293511) (lf 3293511)))) (node (node (node (lf 1630343) (lf 3383707) (lf 1630343) (lf 1630343)) (node (lf 162730942447652) (lf 125351037042716) (lf 162730942447652) (lf 162730942447652)) (node (lf 62127843418129) (lf 1053967664244621376) (lf 62127843418129) (lf 62127843418129)) (node (lf 9372026984762365821102) (lf 7305703363693911605260) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 3288604689) (lf 981884783653765174) (lf 3288604689) (lf 3288604689)) (node (lf 1515685) (lf 17046683706) (lf 1515685) (lf 1515685)) (node (lf 8120967193) (lf 9371927886321861476428) (lf 8120967193) (lf 8120967193)) (node (lf 1040507) (lf 7305604289999667413014) (lf 1040507) (lf 1040507))) (node (node (lf 1677893641) (lf 1144046255204073483) (lf 1677893641) (lf 1677893641)) (node (lf 175926223028256) (lf 100059853570102) (lf 175926223028256) (lf 175926223028256)) (node (lf 15101313232) (lf 101166210785318) (lf 15101313232) (lf 15101313232)) (node (lf 3326235) (lf 7674737335355692335136) (lf 3326235) (lf 3326235))) (node (node (lf 14966579351) (lf 8265096191712208519192) (lf 14966579351) (lf 14966579351)) (node (lf 4899512329) (lf 125351036977210) (lf 4899512329) (lf 4899512329)) (node (lf 136905372803303) (lf 7010555456314998652936) (lf 136905372803303) (lf 136905372803303)) (node (lf 3277145) (lf 127557308973136) (lf 3277145) (lf 3277145))))) (node (node (node (node (lf 1106053) (lf 3506533) (lf 1106053) (lf 1106053)) (node (lf 1008894837821472912) (lf 475164) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1679437) (lf 1035944469373550650) (lf 1679437) (lf 1679437)) (node (lf 131407411765419) (lf 7674728314962298044424) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1400971) (lf 1143997876691730443) (lf 1400971) (lf 1400971)) (node (lf 3154468903) (lf 1117009263874179100) (lf 3154468903) (lf 3154468903)) (node (lf 1728595) (lf 1026937269984591944) (lf 1728595) (lf 1728595)) (node (lf 1007735) (lf 7231817312605183361044) (lf 1007735) (lf 1007735))) (node (node (lf 12013707411) (lf 119855827861568) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669463) (lf 16643981384) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489179290) (lf 8634085149367948017748) (lf 122060489179290) (lf 122060489179290)) (node (lf 1148553160883421374) (lf 6051252716781923729434) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 50029859676187) (lf 123155503644696) (lf 50029859676187) (lf 50029859676187)) (node (lf 55531042021443) (lf 954863182198407222) (lf 55531042021443) (lf 55531042021443)) (node (lf 1876069) (lf 7305577260705321746440) (lf 1876069) (lf 1876069)) (node (lf 3359031) (lf 1044931881713664038) (lf 3359031) (lf 3359031)))) (node (node (node (lf 872488965) (lf 3408241) (lf 872488965) (lf 872488965)) (node (lf 12013887651) (lf 918834384642424860) (lf 12013887651) (lf 12013887651)) (node (lf 114362968260748) (lf 112155286896704) (lf 114362968260748) (lf 114362968260748)) (node (lf 62129856929871) (lf 7231790286609372577804) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385031) (lf 475147) (lf 385031) (lf 385031)) (node (lf 8781505959783715651750) (lf 1144042956669141020) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 102762974726246480931749908) (lf 1080987063388209224) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 991349) (lf 7010510426915794632724) (lf 991349) (lf 991349))) (node (node (lf 10268876933) (lf 125353654517832) (lf 10268876933) (lf 10268876933)) (node (lf 16711622809) (lf 131955623329876) (lf 16711622809) (lf 16711622809)) (node (lf 12913288357932669026382) (lf 9372026969911710318676) (lf 12913288357932669026382) (lf 12913288357932669026382)) (node (lf 3326217) (lf 909828290133966874) (lf 3326217) (lf 3326217))) (node (node (lf 51129505521691) (lf 9150404799263056248856) (lf 51129505521691) (lf 51129505521691)) (node (lf 117111747289221) (lf 8412670160794827784246) (lf 117111747289221) (lf 117111747289221)) (node (lf 61029808136231) (lf 5903651732698609958920) (lf 61029808136231) (lf 61029808136231)) (node (lf 3506497) (lf 828759099868315690) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 127005338427555) (lf 112155286831132) (lf 127005338427555) (lf 127005338427555)) (node (lf 14966989007) (lf 1008922871206674496) (lf 14966989007) (lf 14966989007)) (node (lf 140203907735783) (lf 7305604284502109274124) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1433759) (lf 15435874315) (lf 1433759) (lf 1433759)) (node (lf 3691405331) (lf 139650191573046) (lf 3691405331) (lf 3691405331)) (node (lf 135254830104726) (lf 1144046255204073544) (lf 135254830104726) (lf 135254830104726)) (node (lf 17114783927) (lf 127555698065428) (lf 17114783927) (lf 17114783927))) (node (node (lf 12282159251) (lf 1144034160575987723) (lf 12282159251) (lf 12282159251)) (node (lf 69823216705591) (lf 131956697071716) (lf 69823216705591) (lf 69823216705591)) (node (lf 17114587343) (lf 8855491123045232099428) (lf 17114587343) (lf 17114587343)) (node (lf 3277077) (lf 7305703374689027883040) (lf 3277077) (lf 3277077))) (node (node (lf 6375596059) (lf 954846689523990552) (lf 6375596059) (lf 6375596059)) (node (lf 13893165251) (lf 9371981917422762115126) (lf 13893165251) (lf 13893165251)) (node (lf 135805726941383) (lf 7305649318299359805448) (lf 135805726941383) (lf 135805726941383)) (node (lf 3244363) (lf 891817192172601406) (lf 3244363) (lf 3244363)))) (node (node (node (lf 4899086345) (lf 3539327) (lf 4899086345) (lf 4899086345)) (node (lf 58827831894059) (lf 136347495497756) (lf 58827831894059) (lf 58827831894059)) (node (lf 101553901283135817486237712) (lf 1117021358502264896) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 62129856716849) (lf 909828289194442764) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 1144014369366392839) (lf 10805715085) (lf 10805715085)) (node (lf 101167016476820) (lf 14630469696) (lf 101167016476820) (lf 101167016476820)) (node (lf 1549304248956157976) (lf 8634103159368411021388) (lf 1549304248956157976) (lf 1549304248956157976)) (node (lf 1007725) (lf 7010483406417541988374) (lf 1007725) (lf 1007725))) (node (node (lf 101715094462613) (lf 83567178907672) (lf 101715094462613) (lf 101715094462613)) (node (lf 4765294659) (lf 981884780365168694) (lf 4765294659) (lf 4765294659)) (node (lf 15101198496) (lf 936845487368699952) (lf 15101198496) (lf 15101198496)) (node (lf 3522845) (lf 1044926384021225508) (lf 3522845) (lf 3522845))) (node (node (lf 35736342749213) (lf 8855392002071987912728) (lf 35736342749213) (lf 35736342749213)) (node (lf 58829979623499) (lf 112155286896698) (lf 58829979623499) (lf 58829979623499)) (node (lf 131957033582820) (lf 1044931879700398088) (lf 131957033582820) (lf 131957033582820)) (node (lf 3440987) (lf 7674728344649111994430) (lf 3440987) (lf 3440987))))) (node (node (node (node (lf 1597573) (lf 3539303) (lf 1597573) (lf 1597573)) (node (lf 123156108083344) (lf 14227767324) (lf 123156108083344) (lf 123156108083344)) (node (lf 59928551710733) (lf 1117012562409111610) (lf 59928551710733) (lf 59928551710733)) (node (lf 130857655943338) (lf 1044943974328483848) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 81000833945388945089052676) (lf 9328607260) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 7449468967) (lf 1080983764853276700) (lf 7449468967) (lf 7449468967)) (node (lf 14698586323) (lf 1117009263874179144) (lf 14698586323) (lf 14698586323)) (node (lf 1007715) (lf 6125039689778361270292) (lf 1007715) (lf 1007715))) (node (node (lf 14161207443) (lf 136348770959424) (lf 14161207443) (lf 14161207443)) (node (lf 105015642742935) (lf 123158993305676) (lf 105015642742935) (lf 105015642742935)) (node (lf 6241869909) (lf 8634103163766457532500) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 7231844337501482516506) (lf 3260675) (lf 3260675))) (node (node (lf 50031738707987) (lf 136349643374616) (lf 50031738707987) (lf 50031738707987)) (node (lf 55530236715013) (lf 1035927976699035702) (lf 55530236715013) (lf 55530236715013)) (node (lf 13134604257418382180388) (lf 1044916486537379848) (lf 13134604257418382180388) (lf 13134604257418382180388)) (node (lf 3522871) (lf 909828290939273254) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1409392645) (lf 1409392645)) (node (lf 6778298403) (lf 1026920777309929500) (lf 6778298403) (lf 6778298403)) (node (lf 5436465227) (lf 125351037042752) (lf 5436465227) (lf 5436465227)) (node (lf 69826438324327) (lf 8191020978444014092300) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 81605370723245044590002182) (lf 589835) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 62126769446959) (lf 12214288438) (lf 62126769446959) (lf 62126769446959)) (node (lf 117112082825364) (lf 1053967664244621384) (lf 117112082825364) (lf 117112082825364)) (node (lf 8523817079) (lf 7674593213570546450452) (lf 8523817079) (lf 8523817079))) (node (node (lf 954846693886673028) (lf 981896878281670732) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 32439015923739) (lf 126458467762266) (lf 32439015923739) (lf 32439015923739)) (node (lf 12913288357382577569822) (lf 9150612001129799385178) (lf 12913288357382577569822) (lf 12913288357382577569822)) (node (lf 3260685) (lf 1044939577489866778) (lf 3260685) (lf 3260685))) (node (node (lf 51129505521677) (lf 1035911484024504344) (lf 51129505521677) (lf 51129505521677)) (node (lf 954875284410613892) (lf 9371900852629469298742) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 131407277777123) (lf 7305604282303086018568) (lf 131407277777123) (lf 131407277777123)) (node (lf 3195205) (lf 855785096081817648) (lf 3195205) (lf 3195205)))) (node (node (node (lf 1105927) (lf 3375485) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 125351036977180) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 16040714443) (lf 1008926169741606976) (lf 16040714443) (lf 16040714443)) (node (lf 131407411994799) (lf 828750301761896460) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 1187857) (lf 16107266160) (lf 1187857) (lf 1187857)) (node (lf 1466531) (lf 14227767354) (lf 1466531) (lf 1466531)) (node (lf 6510256201) (lf 8412670172889455689804) (lf 6510256201) (lf 6510256201)) (node (lf 2039929) (lf 7453367392674450538516) (lf 2039929) (lf 2039929))) (node (node (lf 18143619768341) (lf 1144039658134208523) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015575691422) (lf 136354877866086) (lf 105015575691422) (lf 105015575691422)) (node (lf 6510338141) (lf 9150639029324633423974) (lf 6510338141) (lf 6510338141)) (node (lf 3277079) (lf 891813892027105312) (lf 3277079) (lf 3277079))) (node (node (lf 10805829787) (lf 1053925882802536472) (lf 10805829787) (lf 10805829787)) (node (lf 44535120453701) (lf 9150666024534118629430) (lf 44535120453701) (lf 44535120453701)) (node (lf 9076870068535266394310) (lf 7010510420318724866056) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3178833) (lf 909834889216999492) (lf 3178833) (lf 3178833)))) (node (node (node (lf 684626317392527492) (lf 83571943637016) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884532267569981440010) (lf 1008918473160097820) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 123709085573325) (lf 1144050653250650176) (lf 123709085573325) (lf 123709085573325)) (node (lf 1657386792527724592) (lf 1044939576550342668) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 11879456905) (lf 119856096297018) (lf 11879456905) (lf 11879456905)) (node (lf 11437512784544503578662) (lf 15704342592) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 52232909840411) (lf 8855473095452583051340) (lf 52232909840411) (lf 52232909840411)) (node (lf 2089087) (lf 7231916392896497319958) (lf 2089087) (lf 2089087))) (node (node (lf 88520954912905) (lf 981868287690506264) (lf 88520954912905) (lf 88520954912905)) (node (lf 13356277955) (lf 1116992771199549494) (lf 13356277955) (lf 13356277955)) (node (lf 7181492323) (lf 5903588682303826657288) (lf 7181492323) (lf 7181492323)) (node (lf 3277089) (lf 1044931881579446308) (lf 3277089) (lf 3277089))) (node (node (lf 35736342732817) (lf 8412724187497681911832) (lf 35736342732817) (lf 35736342732817)) (node (lf 99740291233317385788735498) (lf 125351037042746) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1925227) (lf 936849886690279432) (lf 1925227) (lf 1925227)) (node (lf 3162463) (lf 7674737355146901635140) (lf 3162463) (lf 3162463)))))))
set_option maxRecDepth 524288 in
private def p32975 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24c052517f82fa41fa8bec6cf0dc902160348183010945ee0ae907ea2f301548bbc09301ee02928bac4a50a311f6e3d687da80ff013403f51738e721d9642d8764a2e302540f5916aa2df078406e50398452091a3c6c78d04fd40ae04b902a8e97014481c40bf8e9602fa82fc04f20bd45b6083845501b945ae083845701b943ae87580a0946328c41aa8a4680ff05d403f4757905e1d5a8b4c67708ed459e1b58204a2cb023c87d51638f8e1cba8b0c0610122439c8a7515fa23e08328aec7c90fab21743ea50d7812e0a8c06e4411813210423e5c7010a7d1d2605f90d702891d1605f87450e92216c426872f0f9601ec00383cca2b70c7c1b44415813210528acc06d054a03728abc3ed08e943f687e820ca2ab0754046811105f643ea8a6d14d0829454e01b80a0a29f10fc030837b229d4546030914f87ce0f3a8a6c02501b91d3e3a780bea29701840b28144a293181c1ff51318aca44c28a3c7330fc545163a280be9087218c42186a6a2870cc419451418aca11ea89fc675059944f61a88b76a2771a1c16550c7817e431c10651398eba1da2865c015017e432c38d4793900e1e4a145c097051544de15486728f8321343e05135822644123e8c7ad0fa144ce34182cca1d743ac05f47478e8e02fa825c0bf209611d2898c0bf08f6412e8258744a25f0aa4344512d8452434a895c06101c2027403d91298e661cf213dc33d04f542d603690b4a24f0a9c1b25125811e09ea137d11104de1e2442b51118d6e4442891c35106d9448643887a390c61e8a88fc75d0ef944763f387ad0e851d063c988070e81446e07c82c6a1e3024c07c90f0a233214c3d947258e4a1f9a88bc2a504b9445637091138dfa214443188608f1320f43c450b5854a42d2888c6bf0dc11fd643187f4a21f0b0c1b650a98d861b823d0c7a110de42a2429c85510a51d363a680be8e5b0db439687a0a21b1214347510b85a60d5c1a1486d90de21b440547538ea62174398510988b20372883c0f521d1441603581ed061e056a881c27d0f1b02fc865878ca203013c83f50ff844e16dc1294781909a1e0287ec77d0e67213439950fb80c602fc86b814aa1f321bc3d04081809a020239dc85d0e7540b635386fd205a210287bc6b7101643d637e902d10d943ce80e880ea17b1a9c85e880ea1e3015405250ef90ba1e32876c1cb036a02fc04f90eb8e8a216c39c50e98126012c05250e78fa21c9605f87250e9d43963a480bea1c70ddc05f83cf0e92438642687caa1bf0dec1ea50dd809e414286dc09908a6037286cd0d7017d435686a80be8ebb21343ae50d78eba21343a450d58e9641d40a150b9812642e23acc85b0eb142ee05f90bb0e5d434e158806d061a09723b5c82f0ed543460e98142a19f0ac419550cd80d201fa3b3c85d0ecd0a2e115828a8f8f216c3e350cb90ba1d1a864c779040d431e85d8778835b02540d650c5818a0b1a3c1c11302b51d7e3af882f0f05430e3bd90c190ba1d4a85ec86f108141ae04b90bc8f0b026483547218e421e1285fc8711047218c41150bd855a0a1a0d8c095023606c285dc85b0e8942e602980a4a16f03140638368a16b08a412e50b380da0ac4114825e907719ec394c729107542c60289040a15f02540d8501f8d7e407a1b1c4610add0d861b180d706c142b606c83648f3f195c388472b8e561e7a855c233046a1ad2854c7af06dd429e0a9832aa14b066c0e2480b8d7e425a2b5c6fd0ad6202c43050a38da20ccc37447b78f6e0dba850c22d00651cb639687aea13f0b0c5ab509d80aa091a383c6c70e0d426e1b7830121331ebc3cbc86f0f2d202e431880aa12f1bbc3834845908a1a9a84ac6cb0e2137a66fc8de9067a36e2849c7fb101a1ea23f9c86f0fe542463f9886f109d423e2f786e4a11b040c16347278e4e1e6c18047f78a061a9c3fb88551089422e1568282a1130aac1424495880e10ca246c48d01921252843c6c706aa0bfa842c01b005e0efa841c22b0505420626684c5024941fe0348084a0930e1c824507d8132116c1c38414a0f70f9470f5071a0e2136283cc06f0db20f72040c06901fa05fc04050778f9a41d6417875ea0e70f742e5c5c10b961ad2838c1e50daa156a837c0cf01aa00ca836c6b90b3e08be37e881310aa2192116c22d045e1ad226ac6d909aa01bc22d83dca0d7117420a506981fa07840bc8214a0cf119406e50658d521abc26b5063887e11e2830c0fd03c205e410b505f81fa01a40c2807e8fff216c3ff421f82e6044c09f4219843e031410c505d8d961ba282dc56d20b3115c24950578bfa41562fb86cd0dd1414e03480ff010541460348082a09f040c166504d88ea1f1c825c85b0fbd412604c845b0819136e26d86ab09a9411e26b84d50db2411281bc099070240da822c455208701bc1bf83dca08301a40808082a07f07942b6903d88ae156a81dc06908aa0f7281cc0690202020281bc42b08a6103281ac6fd06da218443187b0a06709141218032a063148437983f70c5240be28086fd0fe640b6437885ea0570abc143502984620a0a813c6b70dc2166c812c8511023218c40850238de614841fb8506a0431474281501f8dc21c14427901d90de21b280dc3350dd106ae09181aa894712842518032a0331bd4169834b0681405e11882ab04c940563168527084d404e235847119e5) (ReplayFast.packedGroup 6 0x2102783c057014d3bc62088415070210ea776ceed03a63c1a776cef11dda076c79e4ef183b207540ee8ef0a35304148d44f0783ae0754783486980c621a483b814aa4bb06ec04e525b8b1a186a79dc03d07c60f3c76cd16300f539f679d8ed9037239f292cc2a72275495e02580a6a4ab0084857525383ce046c0d4450d8a1a06aa8f3c09d23ce081a928c1210351493e07f924d80a24142925c1d905f6050a924c5a70781491e25285410a2549160c8815aa4870454920c1df035148fe07380430846028291ec1a9035a048c28951cf8206473a91dc0ff010d48e608382cca46f1a1424951838b2a460a91ac2a9245d175e2e885d70d6948ce0ae8103042948c606b8214a45f1a14166522d8dae1c3a915c5490add48a6081821501ae0b1a913c38b07121ad23c6c08f05320cf43c65225a2a20efa911c45507b9488624e84baa43f0614043465b8cb61c3a862c0d7218948760be8086a277041c89d521b8886203290cc0f92171485e03581ed01b9485636a85490e25484e01b83ed0846484603d920fa252027a8e7c1e1239d48360f7815aa417198438748ab8c4222aa904c017014943263ac90c8a40f161c2d4520583da0a9c8dd52038ca2187a900c04d20a147fe1549132a2df01ac8b751fd853643928fdc0db091d47e60f8835ea3ef0a9c0f8916aa3eb07c483351f38b1a18828f8c56908e947be1bb83cca3db194c06e51eb854e0b1a8c5c1ed00d6462a8f4c207013e479e39d877aa3cb45441e151bf88ca46fa8f1c31b0d69419e15a9066a3c3161c31051c58eaa1cf28dfc70d237d04ae8e2812aa3bf1d740a24085809a02128abc0ef037600fc8ab51dd8cea17da8edc04d20fd4766211809ea3af01348bd51d5837204aa8e9c569040d474622a848ea39f05ec10a51cda1f2217a8e5c031078147261168246a38f158c103911fa23e05128e2c7590ea1470e40690c8a3831eac35351bf856a19c28dec4b5025944e60a29139034546ee187835ea35b46b41af51b98e1a0d828dbc181042946d619f902ca367118c82151b1809e43328d7c36106be1b548d6c2b50e1d46ae1bb83cea35315b410d51a78daa1c3a8d2c11302b5468e315882aa3431f7c23a519f8b4e0f0a8cec7f30a01466e39e8755025546661bf83c0a32f1cac353519581f610c4053516d8b4e45861bf83c2a2af02743a0827ca2ab1bf48a9c7b906dd45461c283830d69452e0eb880ca293078c10a51458daa45062a4870ea25705fc885c04d219943fe0ae9100a1ef1f7443250d182ca4342876c0fb01490cb636e8326864b0c94356832ca1d7022c87550df81c643b2839c06f20e541ee223916089ab135426b427b811e09ea810c0ed22ad407e2219140a02b02448a447cb88a21f2a437c29d22a921ae03390fe90d3112486f48678dde43da431c08b22552186377901e810701bc041485d80de45b242dc1cd229521562209150909b022c8a948458dea442a383c6ef0e0d20f61f8907a80f7018403d46118de21842306c6f10c19183e378860e8c171bc430546098de21822284c6f30a11141637985048a031bcc280459d8d7216720d0c08d0341028604580a084fb023c13e41a3811a068a0d2c08d03490f4603383d0879f019c1e7409d811602721fdc09107f50f3603383cc87ab019c1ea43d380ce0f4a129c06504a5052e031814a828b018c0a2414780c6051a0a4c0630291050e031814287f302441fc43fd81220ff204fc08b013d028e04580a2906711b480a44b78d7612da13fc08f04fd0ffe04883fe8dc31adc37047038dde1c0a1a0c6f50681141e37985068a071bcc28148318de640821a3c6f5068d0d1637a834486871bd41a147058dde1c122cfc6b90b3d166635c85988b371ae42cd407f80d601fa417c8551089206e42a881a8f3721543cd478790aa1e1a409c855102520ae43188608ee7218c3b9471d909a1c723f6c84d0fd91d564268754901b216c8a2471990b61c623e9c85b10551eee42d87d28f731eec3dc47ab8f761eaa3c5c7bb0f151dde3dd87768ff720343fd47e9901a1fa23eec80d0fb91dd64068774904f20f4413481d907a207240ac83d10291c8e4378722904321bc410481990de20623d6c7ad106520263d688088fe31eb43f847e78f5a1f9a3e2c7ad0f89201e4038830900b20bc40247ef905e1fba3bfc82f0efd1c6e42e871a8f7f21743df46fd90d61bf2432c8690df9218643086fc90bf217c37e484b90ce1bf2424c8650df91a9e42586a6908f21243534841908e1a9a391c8410d4d005639180148e3f1c7c00a471d8e3a005238dc71b00291c6638c8014a1a3044403190d0a30b072c8c2519381ea012c866511780da445a8c8c6cf0dd1422604b9088a117025c8455083812e420a8c7c05d20a1416e082905a881b026420640ab812602aa12ec06d04b9103e04c840e88270264209426580da0992130c06d04c1097e036825e84c701b41314283812e0a0a142c09705090a1e04b8286a053025c8144289812e0a221eec06f07b9056e035815a810f01a404340a78126029a054c093015106ae04a81aa835302540d441af812a06ba89ac1772269423e366908ea0a7013c829518d8202437280bc06d202d462e15a9108a31305c4103518780d607840bd815a8f07078403581730f054616046810f036606828c1c593006546060f08214814b)) (q (ReplayFast.packedGroup 6 0x24fa477c8070e9922be74e81b51c55228635b835710c1227604c8093090a10da2a2c6b72229145e04c80950a8a145a43ec099012a127c28c487b82820c020cbc8ef032e21ec01380cb02b603341af889d114221f419b88ae920317c437248f98b7e1ad2450d191115e0b4c04c809511421eac1a1819b22ea2552450c09510ee22844aa819b1e69228604c8095094a228428d89710a621c1a44ec0270196056c44e88f5232221f60bd817710f923be0cb887b004e032c0ad83c511ea0d2c48f48ed90961ca433c483b9076212a475c84b102a1662474c8270c1522ae18088f10dc1229e87a87049143026404a84a50aa6146a44fc099012e480a43ec093012a0c1e44f891a832f3d8c0cb830710f9227e7398ea30372398243ec87b115223bc36182d302820334065809306be24641a5889f060239cc1a186058f461e62183c0cb004e065c94d887b019a024c04a835f060e2274475819b121a485447c83511d2a394c0dd8f1d230e3cd2183c0270196056c0ae830706960d5c47688e8860f0504302819b0a461b0c16980990126022404b80951cfa0d0c74a8f2b1ca61e943d4803f03761e6c3fd889f1e3a0c1c48a887d120241a414b849909ca48546dd85031242038403d84490a6a42ea302c6c305a61adc37a8099012e229c45084990a3e0d2c18087990f46210c41590190af21814455491b9ec23c72478c72b10b1065e06580cd06be065a459c19b239a0d0a0e2c5490ae1065e7b190e71166009c065815b02ea1e0c0bb8f6310f6057444d81970336071404a8db91e6a13ac1ab891b11db485449041c58196009c0e2815a8e4f124c21b41c58276032c0138f6321ce1e0c0ad8177024e1adc43d86f50e4e227447688eb0a46066c24c88650eea1fec0e28503040214c42b888f08e4f1adc37a814105a61b0c89488a71142147c1a58727109144a67b181970a46240490a8571124214c41ab8866a1cf1e0c01380cb02b605dc47788a9032e246284dc5330a053d8e04c809522e936e604c8093012a3c6c79b8e511b72107c0718e59806e01ec894884c921b23b427088f092032454270891a91d323a42708915069623b2474c91b069623c244fc6c305a60d2c84d487b913e23a443d48ff837606cc72c48fb8ca21a3a474c0270196056c0bb817b11d203340498095066e242c1af88fb11fe08044809215121a0d547398f619d2a06ec7294e73836606d471a48ff91f6024c04a8e7312024854486835511fd39ce27588fc91ff398478e81b91d4521ee43d9191121521ee47d88e9004e032c0ad80cd06be0264049809511fe4c940cb887b094a146c1aa8553121923fe47d88e9019603341af80c1012602543c1821b242a24341aa8f351ce606e476a419781264c9443d834b032e23fa43dce73036a3d6a0cbd325032e21ec04c809301120d4c1aa890d242a24041008e5f1ec206e427f8ea11ec605d42668dc91ebe0384275837b088e439c1e65325812a3c6c79a820106960d54480921512194c8e155823104bd4c86152931aa63f08dc11c86b4a63b023c147874ca63708a412f4383870612741df531988960dec2db83d4a62f16dc1e9531582221d22989d2c108294c46048844910194c3e0b48148a61b158429e530b8bfe0a12984c6c50e094c1e081930583c60372981c68705914c0608181e501b94bfe343845509214bf6151908290db21b442752fb8b3e409681286e0a5f3129c265838b0d694bae03592eaa5ef01748f252f58836106471b5141a2820ce2979c72910ad45063679140a5e33b641e652ef82d23892976c4f70fe21cda975c06f09b54ba6231870e860b041407b8e3c85fb0bf434e8304a5cf0f9c1e952e589fe0fe2892c7ad0f291d0604e8741224945060f1835f2282031c10e52e38c0e0fea970c1d3022206828dec04723794b7e04b82ad01b94b7630e907ca5b712d4279475387de12d43a9807aa5b30484857855306c14b5e08681111c4d4b56153835e8ea71d4c09652d3824242ba968c0c706bd1d260318748a59f0174019514186be0d8415a9140a59b15241b052cb8b1e4b2636d86b48cdf0324063870d0cdd4b1e147822504f94b1606d80c92587097c00e9050a577116c95d50d9839a43640a442cf83d20ab41af42cb854a0b2a164c2cf018e0b22960c4a50a294afe31a8704a57b127c25d52bb870e0f7295cc2f10dd14ade4098824878b1b3c95543bd877a007c1e252b590961ca433f52b381f6029a958c381077d4abe17785aaa55b0bdc35885aea5570cdc37452a9893e12f2933c62724cd1836312860ca54f127c260434586a20d12952c3b509814a8e36e8328a543127425f529f9096209c307529d8d5e16ac2d4805d07060efa94dc49d09794a661da84c2a52f0b7417b5295876a16ba949c11503514a462428576a51f1b740a983288c1b18d4306528d8b0e186a945c4070a254a2636e815309ad4a1e2c58032a50b0ab41b2442988da18b421452838b1616240195281893e144a93fc1c703ea15c293ec1e90351499628f9264a4f744641b75279890a15ba93bc1f50ae549d615a866ca4e70e44219523d83d248f2938c34906dd1dc687c8770a4df161c2d552678122023c933526d90a62092935c201038d49a622b848b01b9499e2be860ea4cb126428352638daa1c5a930c0910896203292fc09301ee037279ec5bb103a) (ReplayFast.packedGroup 6 0x439400581448047157444280d501a201bc03584eb09be251c26d8db70ab64aa417880231d6601a417a8dd49d7315f4313859a9d67008c06a80c300da01a475984931d723afc3428ebc9d9f16142d54ebf9d863afa765c04121bd3b1635786a909b13b0e06980c3058d3afe75980d501861a2c2494ebda686379a75cc0d50186008c75984930d0e01b403482f1267a3772759c06903020bc46ff4eaf8a1e42ba498c08d21bd23662bd859880474dc417880228e831b64498402387d2008c2f3c06f1dcd178e2f386a90bc5008e0c080d5018601bc0118ee3092601bc77186871d9a01b41358eba804706041f180231dc21d0446c932d1d5d236603682691d7d1d060368ebf0b4e09a4757402381aa030c24784931b76008c0368eb90d0e09ac7654023882e1a1c33a842b0e8201b47618ebd01a6008c141861f1d66181c46c47418e8209ac76947418e8209ac76747418b6e0a7c22780d300460dec3a085ff0c0e0a141358ec4a6e34dc4037818101a20fa47f291a91fcd4dce1f48fe8a6e313b4442806b00d2063c9b7c4eb11214db61f18fe0a33f009400b919ea66301bc0368f9d26621a1c7f44181830201bc1f280691bfa4d74034806f1bfa3fa40368f9d04d23e0c9b5c5a7265948260619208a38b144c8574f2183764712732c1a91caf395c79081b91cc9395e0dd81b31cad4da635f8702a6cf101c30d418187e206029b2c2fb053a43620c0c3e5110a01bc03484eb09be13b42b489471122373c0c0929aa67f1b4c99f536386a2202a9b0c37b07f14c560e99314a4ab034492a4db78daa24c26bfcd7d1b1235ec0da8d869afb35f46bf81b91b6d35f60dd81b31af9471604f91c502594d7e6fe935d87ce0fb47ee4885a3220cdc3678884a6b70b0c1b94f3b86ee3cea7cac06f00da01a46f18f759eea09b47ca492b80de01b403483e507e2378a442c885126224aa442c88b110a24c426f8888a6b31b3c498c06f00d6127426c492b9256139c271893092572514276892aa6a74d4c035806926af059c6d5535582be36aa9a9c0691b914d460108017027d4d3e9a7816502d63a1a9a7cea102c23bd29a6c2530ebe052a9a5c0d1018608729a4c3550e0e4d1e1b693458f7221da9a1c2671bed4d060b2816b1d194cfe037806d0cae179a917c0d3018648ba99ec2671bd94cee36487f6a67309ac1348f7aa66301bc0348dfd04d63f0a996c0170046091a6ddc0d5018636ea93fc7350f9a0f9c1e6800700f549de0349051010e006410880dca42f42641b7517381ce075c0dc84ff23b245cc55851e386ee0f841e6515b80a241fa89cc4a3097d44a63e087d69b8341bc1ee4d5d88c60f726a2c58d0c4535062e7931a99ff0ac48ad4bd9885e2f4e1c0840c956b154c1b44ab1821e06e40d14a9f8dae1c423ecc29501ca43923b6d0ab04b91d061fd8649100e1f620d0c33d0eda068400180110e811db63b6876b0f261cfc13d8005013925a627f81a48e830a3c3a0496780c6076c3a64963894e0e3c35a49618a1e4122477c29704a5237627c819b035a37023d4c1d902951e9e0e981110366057c89c451791de192220fc6bd083e36e460c84e51809107e3608967156248548a282b50d82259c4b186c311ba2a7c1ae89611aba198406e85171a821e9c1a485490d3a1a6c34b86b703360d0c3d487ab0eea1fec37e850707e6107c5e98cfe92cf485436186c1228a237454f835d0a2e1e9c1a4869d0d361a5c35b86650cba351455a819b06861ea43d587750ff61bf428383f3242a451415a896712d203742a4841f1a062f4e243857324be10da20fc41f24fd23763618ad3228a1b0446e866516b9237646f86bd242a15248a282b50a2e17fc1ae866d17a61adc3d3863111ba2d0c9988b2691bb2f6424388dd01b92f662b9843711ba497a5e9c41520fa163c25391e309b9145e90a9145056a0d242a4869d2582064c0f483430f461ec41af85170ae607d41b78b00953f2f4c32e8bd88f4f48541a485490d821b0c34e86bd0d321bec6dc8a9f09f24b040c983430f4e1e8c41387b116024cb428b927706dd145e35e8517094a15249609145248e117c90a81e9056a485c26e912900de0e1c32e80dd090e103a90bd14508be485415a86bd0636485c24393378d6a4cd622f8613071e103a999d25309ad36e62a49145242a4a6c0e28db90ade1e0c18d849d09a612ec82285d10d692a7e54f851f0a462a5254fcd110a5a2a7a998c6970d320fdc314932f9096209c30447f9904e1fe2996d1450c622f4c5e3865d248e2f641f98608a65701b412f802901b94ca642888110b311fde29186f305a6066c3fb53278cae4c96369870ea56312748f9c6dd0d69473636885f70dc945d62be8598a253129428992bb09b943de24f856d0a2a490c95450e7880e10e27b1c5ab0b5201749584f618dba134a79ac51d0a661402419c52721ee20ca795c6330afe182278ec35506dd3c2e02b80aa9d47026404b91f29d2b37747cd83e31f393a4e7c78f9f0c0e3e9a41cc813107139f61288fa48f3f1b4c3cf4e498af61ae48164e459cfa392420c8e449cfb106c20e8f0a9ce71b343734e5386f6432a6ddc681092536e624e854912ab1b5426b491b8132025c8f080930056006448d493f8c9e1a2a490cea11d2606d4719491b878610e248ac099012e18bc31488d323c2236a486c52f0a46))) (q (q (ReplayFast.packedGroup 6 0x33de67c8d030c5a18ac67b4d0399f2355c3178d0299f31894314862719f129f6296852b14f93aee08381030ae93a067108ccd0c66334a710c6390c6a331a41ec6db0b0a177a2f3c5e7107a38822f3c3e90bcd39be36e84cd065539b603480f520cd39ae1f8856908f539963af81489c3703d492b4e15809a044c0ba813e9bc3169c6e6c22b048d371624f85149b7b07ac9494db381ce11148754db18a4642926d7c6b522a2369e2c880329b430de420c83f89b03171c6ae4d7d846242224adc5a700ba091a4a9c1e9055a46ea4a4cf7504d639ba4a2c0fd010d244e1b2922d06bd242622e850f0ab519ae2c984050c3519a633480db0cd5237631c870510e61e6c40d82ff0d4616ea456c6a90d5e42ac152825e912b015c052489187d6108c02180e708820ddc8f187c921c21efc3f183a709c611d2447c0512199222e317859883031b042bd93290dc1005e0c0801707d201ac034806d1b4e0f941f08db31b5e36d475f8da926d6099c6d2488984ce369a442c1450eb64304097487f807e3b723a0c2671b890f2e161820c81ab0734077874881a70be41674025a0ee0f52011c08b012239b200bc01707d2060200bc023024e0f2c0c083e107ca01a406a8e17112a008c093874110fe15dc03680691bca034c01280172536467c1e18dd90be2413c1338df490ff01a4068806f00d6136c2a088ad12a62374484474183020f841f2806901aa385c0368de5112a008c0b1812700de01ac27284db25361524444919f129206246ec911103ea244c42c87b904ce0dca06ac0230302049c06a8e6507974a6c442894509be13944ad40d582c60f84086812700de01ac034818909b621fc2a087411b9a07340a2875b0ec61d7439d87d10efa0f2c06a47419b6249543a0487f911622149b7474180d235f443f40d580d601bc26d83e1024e0354069806d00d236849508de11112137c272888b112215243a0888f0b6e3aec70d474181aa030c03485b30bde0f54248800706f6105c6c18e15085a36021e5c06b00de136c1f080d100da01a4012801701660f2c44787410db2222426c84df09ca1abc10388910bca06cc2f6850d078636f26dfc10d0289251e0ed81448303251c011806b00de36fc0c08069024e24ac0c6934b1ccb15b49754e01885640dc95483be9b63005c8ca418180de06046d88ec31ead36c60c0894700de01b41358f4c830336c42bb81811b7f251c1778ec31b7d06066d88947004605ac093806f00d601a47f281870302222a6d8c0d100de01ac0108db1039a072c0d48eee9b63482406a80c31b62123c20b8947004605ac01c806f00da01ac7008efd1cd604340dd919b1b05380606a80c31b62124c4a3933104d609a403782ef1d863df26dfce0100de3a026d8c0c3002e36c40528947004603a401c877b0e7601bc06a80c31b7e399404f841709224cc476182ef1c023a067ca8e6f84d23df2732c06f01a601b4735826b1cde44ec7404dbf81a201bc0108e649b6315744a3802302d603a4068806f0042081c9048e64928f251c0114d838376360a38dc08f044e1c6a6c1c0e3013d251e034806f00d636c40b1806900de03440108ee51b7e01a4037806b1b6204340a2875b2182005c0618d83021a00fc8ea4945928a13ac4a34d83814a360a790c03f037204b2773c7550ed13b96034806f00d636c4068802103a636fe0d48dbe9dc7011c8b94edd837647a2769c03f01c63c82766c5a90d5e1302765c3b51c3d3afe3438d8e9d771a043384e8b8db2137270fc5850b5138667168d9784d638c223cc72508f1362e31c85b89b0f1d8c404853c92b325646fe83ef1fb925661f483e11bf5008e011853125d524ae1f483f11fc9225603483e907ca388202fc3ef2001008e44a83e900be2254037802312560fc46c58fe48047008c02f88951b0e15b4037806b00d20fbc4ac93731fba063c9a88e19090a0ed46cb4e1981aa030c99884909c030ae41358f949b7709d480c4d8780de361a44ac05f112a0bc46dd486d90da44426ddc06f00d236566fe83e51bfd225602f80231b2a01bc036806b00d215b44ac8dfd1bba063c9a985492322225444886bf222213944278889203a1d0438185b7111d368603780691b3b387c1f08e189b371b2c3724d9982ce07341064d978e824d642f94d9580d2380406880c3236e15c26c7c0d301860b326c6c6170509362e13482f31f15361e1788fe692b30bc402f4023804622144ad895909ca25124acc023110a256c02f84f10276222a495c06f00da24ac7d745e787e2403202fc05f00de01a46cb85e707e23b8a2f3c06900de017c6cb8ee50bce0fbc76e806900de365c0358e8b02d215b40c48ea7004a005c94d8541077e49542188e9912b238e22f3c05f0bce01a40378d9700da3aec06a80c309261a1c1358ecc80bf0fa402f4959836a21fa02fc0691b3a256444286cf0dca0f941f08d8f1b36017c6ca495980d2367c01180691b3a361c6c589591d7d362e03580691da606224acc06900da3634037806b1b7636842db89590db217a435784d89b0f01a41f283e11b36367c6ca8d8f00be222c278895a80bf01a402f8025002e150494d8ed3206e467c1df8d891b32362c20b843124aa02442238d7b1d96361a6c7c06900da363406980c3053e0a446d091331b1d3b4e2b68ebf87ca366a759c2e70d6936de3e690e120ea) (ReplayFast.packedGroup 6 0x23a2a23c57f0d9218cc9d7c2510b751fe693287f90c11337666e93aea7371ae49cd544585661db2a21c4ed193d510639487b4a87f0364247543d8c6214c49dd543b894e40caa1cc2c315e150de2539392a5e74bcc33f441188ba1042a1ac4a70d6950ce1f99272a86343043e4542f8fe6140aa16c53106924a4aa15c3f72046141435085310c1218c49dd46eb8c6a4e0219ac3350dd550a6161867aa84f206441a5425905621c438154238dde1bc46b3542188ba103aa0fc857103a16eaa0ec5850b59506e2988500a8332c6c3148b34a82f12648115415803a00c41df5413898e1ad2964c5852591351e3788d46a137126484d5411969a18a458f540da81a27e2a07d07d09a5503627184e71971346e68d84eb1941237636388dca8172f2c26f8ba4a08f1e0c823540998ae13ac61c4bb5976a13945cd49f9940a278c26f89f88e4f024c04c80c1019e1c9a5ebc6bf0d861b045eb540788ba117c9dd5405893a4e4a9c4d3890871500e1518284825b04b48618206a803217c3f99022a7ff0e042074b6796ce18a45954b6396c618a43128b26a7fb2d0c3128b40a7f72d943128b68a7f32d943148b28a7ef189456953f5a68e1c129f9c6390cf14fc69c08355268d351e37786f31a8d4fbe41593ed8f620dca9f5c38f0b5136be3698dae96c72d8c3168b24a7d32d8c3158b54a7cf1b6c2c886b4a7cb4f9469e8523154d4f9628e852915414f8e41293e190a64ee29eec6af0d564f729efca5b0a3a29729eec2590bd14f6e1c884c0a7b3127c25d92a907024f5e02d83c0a7ab31a42948a62a7a716142f585a8a7a31afc3608d00a76b1b6435a4cf38c4e2bea3dbc7750f6d159e2b38a870a4e2a9a2b3c52f0a5233ca2afc3550ace157c1b793450e0d33d667a85270a522a02627d3b5189e14bc52e53b58a4e14a452b4cf599e214bc5514aa9a76a33d42978aa8a76b149c2948a88a613127c02e8059098142fe1aa90349a1b18fc9da90bf26112a36686851d0a462a32686cd0d0a522a2a9e7c63105721a3a812c627204a45d254dc52d15354f3640387ce9537147c2928a9aa797099c7165117803a445a9e4c819109d49c60fa9270a78f15ec3609026a50f16c42d583b9250d44be8978690a78b4d1c9c05137a26e1a429e1c4e114d94f0636d832a92031b3c48053bf890a15ca9dec4850d114eee365870ea65f18c499751158d921ae488a53b98d821b829dbc84b104e4ed266ec62719b94ed62bf863f0c114ece344868b054a4ec608382c6a75f2d543178b2499bb18a45904a7f877e16ba53dca7f19ba29ec2938a8c99bb14a42978cdc94ff14ac292852d14fd4eb602a80a699cb2a5c2978ce49897312c2978a58a75708048aa53a986aa45529d3c4670add4e960c992c0a74716142f585aaa743114c22f868ea73f114c207529f8c524a7a9cec38708b6103a8a9d15310ed4dbe24c936ea7371bc42be8627273308bc2cd5397856a1a3a9cac6f10afa189c9974f619ec2136a9c9c6d50d694e462298492a71f1b342f4538d840207ec4ff538b833629ba9c4c41508a610ea936d26d14bd4e1e27584ef13b942468488506a70b490c2b8538383d20d929c0c6c706aa1c129bfc38f08294df636c84d2a6df1bc42bf86c110864dba9bdc38f070216a2998d33110e54de627084e519694dde27084e5196d4dd635786a909a506c60f381b0a6e3041424953178dde4c5a9b7c8510dc14dae4b18414a6b315ec31588ea9c3f17b470f529f8afe4a7a9a9c2670b75349e69786391a4d4d4631a863f199134a631a863f1a513cd624c8f34a69712a435a53438c6634b299ec57f0c7e1842710ce21199d4cc64299110a65b18e4984532983be037298bc82b10a2444286cc06321b14a7e378929ea61b18ac37e53078c4a356a97fc4df09c2330a975c6bf204d49b60fe89ca8c1b49b430652498d72492296cc2af0d154a4e3658712a4ff080463d527783be086a92ec6250c4e2aaa92bc357108a448438252558c4a189c69052498de2189c2be929e9ab335943158d5883430a4c0d0524580ba49228f3c0e323cd48b60f79244a38f07448e3478d83aa1e327bec0471ef939ae0768e6aa42703bc92e487f81c621fa6c5c6c51b154826076927ea3b303f493b47d981161f628c4c0e923114756221930ca37707c496c486983b621a28abc28f22ad41ee076907a9cdb024c7364f21821e3c82020c04101411c6e032871a80bf0fa402f496983ae25a28dbc44f262d46a607391d8a33f041c97f519b854e4c1a8b9c03f24b944ce073921284f70a6413d501f81e2407a80ac44b20291f2e0ee87ca90d70a6c4354863806e218a430c6b710c13bf61198efc9bc301746f04da1887e3682484c1eb1211446e0f58eae9b0700fc6c14db98daa36e286fc1ed19fd3cae3128f2a859703fc16550a586aa1c1a844c1e52351419e07f8082909b038442648ad8b8622b2827c2ad210514360f5850ca0530aac814500d88ca0abc06e4fe790a61b82372c5ed0dc93f76114825c9ec33d843c14f95854a098a7bec4b5025d1d163a28001001e4bc27bac113003600bc94d83c29e9b0a9488d4efd86120982777c22904c13b9631585989dbb1acc19543d186ee0f42761c0fb01513afe22f82af0c2e19b2477c22711dd355e36a84a50aa6134a681c553258129f628f8a7c99f33fb47f986071f71)) (q (ReplayFast.packedGroup 6 0x7bc81e51d381e2474aac0c5850bda16aaab9c231055609729a3d32d05864d1a8f8c3e523e116b6ab985190a2a16b4abfc381284155f62038518aaf70acc131557982a6063aabbc43f08ed55d69a293808dcf0ccc36886e6aae71abc28a8519071e5082ab8c6d50e1e154cab7c45d081955b635986ad09ad55aeab5899709c2264aab5c4ef09d22cba400c53903461d9c40055698b1a1782ab3d3a10ca6186aab2c5231055558e35b852f262d503e3c2940eaac30174a6c54cd86625332849d0930a0523a635c88e8a2d303cc8b4555f86f2012438f555da1560982aadc5cf2085542e01c810f036603a40d1950b00f555660ed8dbeaaaf11348f155558882478aaa9c0fd0aed5546223837b0799484608781cb03450a1e1f7841d242108e614382830472186aaa7c56303a24622aa6c11b22351d4e01c8752aa97076c0a5554986ee0f8425a83a6aa8f161c30e55458ca21a2aaa1c6510c3920ce3168832aa830fcc30d553f8c2e103aa9ec2d305fd54ee3d18340aa7305840af8dd29bfb37742db8dfcaa6b0b4c1a582fea42700fc90952098882482254dc15f2a69182631386088c17189c3054a8d95362a328bac62722e939b60f88e6c80830394020517381c645caa9bc6ef29f153ee37794faa0371b4480d51df82c6477a854c6b721514d960329364a1ab018c86a4db780c636da372c6cd0dc954d60e68dbea5e30fb401e807a90b7059490483e720ea216c009800325e154ce0469314aa631484424552f80b6421409f52f3a5e61b82a96c2c3206954ae99386570f3e17ac8fb868aaa53514c3cf552780b60efaa92c6cb2555548e0f191aca4f749ec370552185524c0289bd1370d11547e2a09379a6f2326c2758d16aa3b54746b2862d1a09547631286291a0d546e2998706aa33187481485e8aa2f024c04c8438aa2b055c762551382ae1364a6384d6aa23055c195550f889213fc9b054a9a93e52a2188c3110d6954360a99289126b1acc95141258d561ab4092488d8b120ecc2d441a181ca0682443c88d09d613bc443488d911a13c449a550b8ece1cc22ecc5d90d695426298857093470d444d154d58b0e3d8ca6a5507a902061aa05c6db0bc92ed65da940aaa0b077c85754c5a98a31faa81cf9904d237e253fc58b14fd50d636e9434aa030b7496554ff862e1ad2a7ec65529d61a3a9aac54125814d3e9a78dc926aa3642a7dc6f50de230baa7cc6f30dea3082a7bc64f0c3953d634e9096a6971b649a554d5a9825352a67c275299d536604c94d8957f0d541a88abea9e70d441a154f1a93e47caa77c0c1019a0b1aa76c2a3050d47ce25291f2a9c3036ca7054eb85460aa430e54e98b0e4e8c32792fd0c39539e1518282a87f0314a1f54e580ba16a249fc5eb127d538ea5591eaa9c3032416351a9808646a2a6fc1e70236056aa6ec48f0d1d536e0f490aea9b30e0401954b1a9622ff42728c12a9631384a5854d78a6221b2a6ad28d0b0e529c53fc01d006229faa69c145001620321c6c38d08192ed65da84eb29715346a5f943ba95250eaa67c6310c3913f63d1884309fa0d0aa66c153214e4a8ca65c2b104bd532615a8672a98f11841ee54c5986a0d2c5f154c386a20dbaa60c587251a188411594a6a97f0b748f954bd88164a32a5dd2231aba1a32a5ccb97173613845d254898db6527c35a540da9125032a5bc2df0d6952d61a88b70a96704340e687489bab0a24a53928c97d32fa46ea54b189d62fe2a57cc5b06a2306aa56c32b023e1ad2a55c0c7018a0d92a54c6dd26954dbe35b936ea94f188432a8282a94b2c34170c4e116110b7e16f82e10065527e171949ea32b015c8ca54a3962e2d44a50c4df1671526606380c90ce52fa6a4c8be8a93f0b94019549d88ae123aa21c2b304bd50365fa8357172127e6a0689f928863462a4dcc2d0c7e30aaa4cc26d04ce3772a4bce031f8e52561358fa4a9271b7425482e50d6952362988ef0a917523468dd48b1a35429e36e90a6a9231acc193540ba8162ef2a47d409188e316c26f8c68a813502427284e11879523666c8d3909be3552a45c4e509c232ea99cc3510681270e1a589c297d33e4499c8dec8e8b019c3a24b8797d20d5c5c3548986aa0d445bf5487977e307480c8c5ca90b1e6c4395483822e046435a548183c60d92a3fc251210d51f61619348a6d3047426c478d844e1e326bbcd7725694cc631685449de34cc49b44401886e3bc42008784a8f718d4a3cc35510c151dea3b84e509d2263aa3bcb0909e2264aa3ad47509ca13a44ef5475993613c44fa54738932147ca1754718db217827bdc4d9241a134a45ec6bf0d862f8200bc017117918262be86089bab37547b9826b1ef551be36d85e0a8db0d541b6546b8a924c9aa17d42f10bd51a69a28704a2a70d548a99380a8cf21c4382448787420e74641447f890e11fc06e54018de21484a0054658db21ad46d3c58f1b4d518e9f38032a8c31274260945f80ba0f040188246a8bb1a94281545b80ba4722a2cc15d0671515e3138b64a8ab447423a54538cae4c9c34591f70d1151463dd8738a89f189c59a544d87420e74646519da33a203a9e2c3550c6a4f12a25c0bf100a14e28a6c09922994fa69f486250c4e2d5a305c57d0c1508be378822f22e95106a20867e96831bcc3788b40a89351041b64839907219fa474c84b0afa) (q (ReplayFast.packedGroup 6 0x1f8c23d855d1212389c0ea81d31c6a437c712486b83920dd43c2850f1c4e07540e98e3519fe38923e7ce412b2e143c713924503aa074c7158e351c4a4f2c079831f00d638ca38dc26d1c5501ce1f48d7a80d701ac714918702f6046c71381d5228238d2035c1cb03a2073c7138e3f1c6a131c267806b2b8e38b2035c4cd12a638bc71c94df02fa35ec1f4815d00d646e4721406b80d646dc0038ed880d7113c2db808f053e01ac03283cf04d609a43e487cf21c21f447188e2b0e421cdc43582f900e64394b2a815d02f63cec03d8e291c6e00d40e581d1039e389c71f8e35012a046c26784c7045a46ec8a8803280e703a40398e290e36042c8c35655a9be389c0e591cfa39e38a2b29c0ff2ca35934043564f803e4102b26c17d1c6553162db8377089e0f5247cc5c511f139463178b2a985313845a44bd189c22b1a490ce5112412e365e88c75069630a25bdcb7b171a0d5c5f74b7b86aa0d445bd4abf957e2b0456c835716092afe55f8ad706962bbaa06c4c5099642aa4e1c9a3138627524d1c9a313713bd66e481691de92fb6a0694c497172e2c1ab8bec9d0b05a40b781711d0927e6ab589f8ac97134435a5649a93e4a8ab23c151031959160ac8ec78dba135a750c3071d8e39447504ec786d639447634ee1a5ea3b82774d6451dd2107471e56458846106471d564382ca0522b20c1cd029158fe220856907ca11ea32dc01f07b915362a6865a9cb3038472c5577883255dc30387e10faa0feaabbc4192aed58f607683f108f6451c03d563ba23a11daab4c64f2ad158e63a48db72c6f004c1e656359f0a3e941348e029347268c4d24b7986a20d545bc56338d8a51a2b18c2ef1bb558be12f832eac5b0404885562b896a0f844eb54b586aa52d262ecbbf183a0d2c62e5629a9d619543455627ac4e32142978a6cac4f14a42938a668da318bc58343358da20cd2b12c3a114cd588e1018c38ac433d8c1de55cb85e212f2a00c3512b95177ea3585dea76b18a4a004f37840236c22efc5850cae4c9c3698f370bbd253624e93b4914b13e44a685211149587e11e961d86624a5a4a6c5290a46243444e894cac37009c00c813ea72b04ec94d4f378da616142f080cb01821e7c9d1868b225a1334829821b031d3c5e35c93949d3b066c79b4d458132025c6a24e918d5a1ac42ef4e8f9eb6059478148af915e3a3a72dce5b1e2e06e474e4e53888e394a0ccc5290dea08049f74195832a06648654e5d8372397272bce571d215866060801920a1585e0da8206ac2b1f448055613819a032c1af4f8b8da616347c55611819a032c1b2560fa576488c21b4c138de218a4297882a949b304c52685251495304e294852d1825315e28c95830a25296662b852914b1583654b8525154d4f7e2948525151d317e9ef85290a46317ab05c09701324782b04c553234d51a61a89469298520ee35b883aac0f0e848ba56058c5619eab01c10d028d58062de95ff05f94bee31592faabff1cac40f55fd8f8e1faa8b1d1632aa157ee85e8598abf31cec6c155f783a221faafac7c70f7957ce2188f06abe31cec04f55ef83b236faaf6c57b11d557ae07692f0a67715ec99d55e98422152c2b855e78c4e08ba93dc6c324f557962ab865aabc7348c97f8d4cabbf1394aef55e199624bfc64b55df89d63452aeed5210d1155260239548abb71b6c19755d98bfa51c2aebc6c70dde0d5c45355d58b1a18729d7c6c9275d574eabd8f950d1557462c6865d0c39573e08a911aab9b0d2cae5c6f5206957269b48f7aab8f0ac43b655c5a90600caae1c49f097a570628c8dbd0a2556fe35a85e92b7b42acade4f8b8cba177a6eccdd907d23e2a8e5c01d239556f6158831904b954a62f79528ab7711ac33f55b9876a12eaa54d4a9006554ae32b85eb2a561a22a90c4652a4154f632e93ba907320e42cf4f978daa156438948f186ae1b0c75e88f122213dfe369865d0bc13dde252838c9d7b0944a9e4ddb9eee3af46ed4f779eee09ac1348f7e9eef3ddc1368f96ab6f0b0c59b55b5960a2bf49968b00ab670184075828f017d56c624e86dd02a61362096c10d039a04b2894c37907f644a41d44b25883a2c92ad7c49d251156b635f9024a33b147c24c857d0742222c1fb919cab4b4a6c02d84baa9ef0d5c1698340a68b1634a7b4e51a68a569472855ab8d063afaad4c11502321452a48c64f24b54d160dd8e509c9f06ec0d98e4ea01f1aaca484f2d811e0234796500b839e03c43a74fb38cd219b423287129e3f1b2412895348e5b40641a5872c9d4f4d1478e4ea58ade04142b84e998d7614b44154e639f66402c2db900e9cab39540dc81b31cc5395672a81bb1e3d3a467488e389cbf397c7164e979d2e06d47524e919d4e06d474c4e5f9d2206d474f4e519cbe06cc72855a787c212d453455a583723c6a792c1bb03723c9249cc6071271568e01d807aa6af05c49ab4da982e2059c6d44da582e2059c6d255a184c6097c18a90aaab3f00ac1e0409d806e0272acec1110289566e32f82810c39566622e850f17a5565e22e8bd2ab2b08c42e4825eab2714e408584f9215d56462e186b4ab1f0bec0a4558d8efe0832ac5c37b088e0f3aac4c03700f5561e3158b0ea7ff114c9ff558585a60d0aac1c1eb0351457e0e6915f02851f163e28742954b04040434a61954a26141018a60a07b) (ReplayFast.packedGroup 6 0x38f41278151016a146c71480251c5a01940e4829d017e1dfc86c8e2503de38fc2b291310cea0b34b42820c859b031406b836b059943660128e2d12b638f4127829d1aa102d64ad8e3d049e0094716808d016a389c0f381e91c4a354471a451b92b638f412780251c5a072467f81e103be078c6bd8e251c4e4b5c71a808d053a0bec86c90d4849f03b407892c282a316cc1278d7b19fe38a44378e3912b638f40128e2d01b203141ee92bb003e0dfc1c48e3b086a433404892f502ba054471293651c6a07a40f88e270a3638fc27f8c82849f16cc4378e3901b2093c1ee837f237238da127c025049e38b28dcd0d912b638f40128e2d00ca0724978872f04a21d64406808d0016389c0a181e71c4921be4ad8e3d10de38940f08e2903de38fc2b285752d0a0f940a889da90df256c71e8441004a38b48dc8e2919fe077c0f18d7b1c4e38d4076886ea373256c71e83e5088200947168065039235b4078856902ce46e43b1875d0fa21f9c3f883cd236e11d4b1f84f309ee003c316852b21ca0a4441d495b92b639028dcc167004a38b4b2091b92c99256e0128e2d2cb635ec8c68e2b01ae099c4ad565f81ae44eab2dc0251c5a390406b826b12b5593617d8e34a7ff363471d531d81de03ac961d31d1c5146e60e481ed03d2389496b8144844346e471a41558b9e097a03bd2fd1c5d009606280d7004a38940aa80770442097400e8f3bac9a4332110c0252cb505560128e25018a035c0ae90d91af6433400e965504b900960aa80251af6436403b4155818a035c12e801d02aa057486690d91af5055606b825d003a03148288076804b05542d980c51c8217242e78e431c725a0422780c5249a38dc17c8cff1c52035c1108e3d004a38d4b3e80ef12b744ec7184221889e0ddc07883df2cfa0f3c71a87cd03d207c483a92d72a9638fa0aac0c501ae4b0a068c44f1c8501de0e480d71af6390403b931b04be4c8c1318e2b2cfe38bc17c826d2cbe390c047829b1c623894719830d2276256c71e8e292cde03b40ef92d721a901de7208d7b00c2072406b85b30b92173c2e68e431c72113c03b8e2503da079c0f08e351c4e38a4150808d01d23cec3a38e3721de034412e9573044209ec71740d181a2032c12c965f063a05549678e2a80ef39042e48e430b9e38e42278d7b00ee35ec06280d704ba08a4715826d058e38c203bce391c8616cc0e482f902921d8c3e883d307aa01dc007801321aa0a8414d93ff1c6959fe715826d1c8259fc7185685a1b235ec0ae80c5010d5a0e40287ccad03057404350d9a5de05c40f08e28859b0b34718495b9c8235ec0748e350392035c030895b05f23f74ab982631c5638bc2e785c904da38e47218e31089e598c39995a307ce44ec71e495b9c8235ec0748e3501ae256c715826d1c6259fc72182a12cfa38e42e7825f264638bca06808f1c7e114486c567f818a47fab3ec1c90542113cb3dcdb721b2023cb3cc00f1c5e0f542d9932292b739046bd80e901ae08a46a0931b1c7216cc2e48e43089e3cec4ad8e36acef0be412e56759c7a041c1368e30a7ff4ffc717551f85260a847188e43020e11648ac534d820645ba913c43f06f20fea012c2b1020233fc71481cd2162414471b801d06ee097c2d980250291487e07e921ea0b3489c1ee4d5183b2018c17d800d21ca43ec3c0801104a50036005800d2699190e72180c7088a113c228844b1c7a38e471f8e3b2baa41f494d85410aa64164847948b0c86547c6688d5109be34c2b39c5c91c8159c60838e3d0882110c71c84cd1c7d59be22084431c72503471f5131888644c2b27ce33225a38aa81dd64f2075563e71281cd209742c471b810120a243747328e2b1c72099ca628e311c821f3492c90752b1e38d2732c04f1c56099c71896531c4a38cc07f8087030a38a40e6815d1c82088c03280511c6e007c6c08e43053e412c71e9259244638d42d982fb1cca094a825ce25039a021c0ae80f120960fac2b484451c76116c95d86d92a66389ca698475082e25847bb84d6a9a71f8c3ef875d29a5412e21f809101e2493404390511c6e4bd400f8d811c8659b47168065053e38cc0be8e250ad20fac0e6904aacdb173c96283dcacd70304828566980d203fc06e5667839e0a4c40656658352389ab31c08f05324392b30c26b1c59597e1348e33062638b2967d151259d596e71983131c4919be1f280f106f6019c21f809100d2596c71895952cb21f5c3f190e5039e07440e681cb1c6a38fc7128e272c7e025421f86750cee390c8fa866f0bfe0ffc27c81b0acb703c421f924f25ea596c8f8565d88ea596e3f19659a1c25542acac28d051e0a4414a8e2f1c5a5654721565781fa09b46bd55c78e02475298ecd7b19ff03f404381851c6520b667f8e2d045203cc41690e1100e113c03395c70b664c8c98d8e2f05624c7471a81d91c4a0984b2ac3131c65571e1f394df889e0f4a88bd11720a1449614d827d224a19229ffd57323730c34719516986f2493471b505f85f238bc1678e269db3099c1358e2b1af633fc8c68e3c99ff16dc22780f30cee09ac6bd8e3320be38a4b1f83e50fc643841e9495388564ffa435c50f20f91f9640387e48fa7046c93e47cf888221ac41687d321c21f7c1e7916906ea0ddc20b87cf1c6d21ae14a867701e61104324864b0bfe1bfc43583cf21c2))))) (q (q (q (ReplayFast.packedGroup 6 0x10f42eb827b1c721f2c721918b08ca117c71e8e3f1c76075c1f2965921c91f2e76c87ca84f7176471685d704f638bc21e80c900e638d4032811b1c4e0234110846108b6118c71f8e3b1c86075c27f874f0fb640548b48d7b04d61f2e71992051c61175e0398e350bb238b412787911c7a390c22a8e391db238c492c8e4084f701cc71a827b1c660ff6187806a84f710f406485d91c5a019408d8e27011a08843a6874f100e1f6c13d8e4307fa116c71c85b71db238c42eb85ff0f1b44fc32445d7805a0a121fec11b1c4e0234110843d0bb238b4032874f0fb609ec01682851c76390c21e808d044201943a787db21ca43843a688070bfe4a341fe84ff1c7e118422b8e391c7a16dc1bd8649079e11ac1fd43fd887a00bc00d83ff07fa0de420b83c11c6d09ee21e802d08c6119422f8e391c7e38ec27f837b211501ce2ec8e2d00ca046c713808d0442042c01681d500e61e442eb876b04f610f4231846508be1d3c71c8e3f1c761f6c27f896906f60cf43e583fe84f701cc08f811d04f623e4720427b805e01cc98987910236389c046822103aa17647168065023a047c0138021004a0374336874d0f2600b43c682851c5e089c13d478d80ca17fc26786b50c2a1e32989c0730f22046c713808d044207542ec8e2d00ca00bc08e811f004e008401280dd0cda1d3c3ed85d70ed6042c0168e3f262638ec27f8969067a38bc14286150bfe1ad41ff837b09a238e2989ce272626592e28a8414a62701942ff86170f1b1e34717466d8cda38fc22684491c7238ec989964a8cdb133471c84411c7a19b42238e3a8cdb19b424493352cdf133c35a45d780e61e4408d8e2703aa17647168065011a047c08e8221005e02fc2eb8e3f2cde11042668e38acdf00bc08e811f00e6046c71381d5011a08842ec8e2d00ca1e4405f80270042009421e80dd0bae38fc71e916b0202596e718931984d635ea336c66d0ce2184c38486b48baf113471c85d71ab91e460108027004a037c12780dd08b238f2039c11b1c4e17647168021004e0094721807301be093c06e8e3d08aa115c2298e391c7e38ec27f87908f9717fc1428e2e8f234c64b4187ca80e7390c08d8e2703aa17647168065011a08843c89081017e439440290e1029a596c71c94c5236e38dc8ad8072acb7046c71381d5005e133471f870123aa488c71e5081823a046c228844f1c7e420471c47918db2390c08d8e2703aa17647168065023e047401686b50b1a0a147178227067a09ec046822102161e44877876b0e8e0694227844b09f238e483e8e3a8bb359542ec530b8baa177435a508ba6160ffa2ecc02d04b90886845828d005a097484585d91c860a8411045d9a1160a34016967304bd174e2e985d8a11738b414e8e35052e38bc016908aac9b1c2c30a86b4a627117c3099312ac830774035830f1c6914d6a068e3f046a08c4018801d07ba390c717829b011e093c064845b1c76188c30385350e4b41446bd45358ac2111403083f1196a45149238e8119a632a423d85350e4944c60e89130a7bb0b8c9ee93e6ab271114227844b1c7a38e471d809910b9563e71882b31c821724a7fd31b0e3521560ec816510aa519c39787592c85519e12793cb87e201ea42ac1d900c6093c0008007000600ec0a18e2b0ec61d7499087d10b66215471c85db1c86111415090e4a39f38d40ec8e25039e473a9b2c2e5023e53fa833c463004a0aa4b34801920cd4c560b38065012207442218569049e0094148874f262a1d2440495931c4d412e27c85388597041c043802500d258648848e43059638b467f8e2902ba2ad471f81d120950b2e34382caa2130aa488452d784ce4634715524ba49638b487192c39db238c2925c03d06ee113c1f085b3079e1f4439b90e100ce492c71880eb04da01ec71592ef225a0c4c71a957300d6598c717524b854a46e689d8e40a2bf03a40b8807aa1c718c41e393030bc543661ef90e2956b3904080845719fe38a40348025156a38c4b0c80dd22b247dc1548e2d1c6a390c0e7904baca6412c7124ab5a16246340808457059a38e403480251c6e0ddc1f08ab51c76026406e8e332b2a33fc71480ef1c56487471281cd1ada113c72182b3279535b66db83cc956b0b3471c8e3707c2565467f8e2901de040404884471c66487471281cd2c710b36166801f1c8241044adc01f20ce38c4aca8cff1c5203bc1c38e3b01220dfc71b802f1c7a10d4774843f0ad20fac23a89230fc21f7c3ea880d2cce36840e58e3509f2536c71342cda98e0b34437ce2d0a37173c720447d804a0a3414a851a859b11842668e25098a531c2d98069004a11f471e82cd049e39042e085c720e6390c14f95331aa2389c71a8e65012a04848289489215e031c55a451bacd238c2166c47d1c7a1114166447d899a0544166c0b51c85072639088ee82a333fcac78e28804b05446bd802512b638f4062924d07d638da0a8c02512b60fc471e40b59b023902012c0251c5a256c71e80b5088638fc0f88e3503de389417d81e51c5207ac96b886f1c7210fc71d824f0ad2059c925915f0ec60b343f3867508fa105c2aa9048816b256c71e824f004a38b40e48d6d02a2146c71480b521b238d40f681e903e2389496b8e3f0aca059c8e38749028a0a7c3b187e70fe2202480f847509ee13cc8ea862d1d321afca3350d992b6) (ReplayFast.packedGroup 6 0x42c0108027004a02b471f814b0392390c321846501ba020c71e830522e204047148e311af6059406a40838392390c0418e2d015a38fc0108027028e38a467f95212cb5051e0a581c91c86190c0568e3f028e001471c80731c4a0884085801b039a216c13d8748839302b471f814b028e146c71380051c7201cc71282210216006c0108027004a072471891711c7a0b3471481cd10b635ecb3480ff08ba433471d815d01221d22166c14b015a38fc01081c91c62009ca7093008393001471c8083034b3b64716414b810638b40028e3900e63894110814b059a390c2db8d511c6a0a9c961414b81b6020c71680ad1c7e001471c80731c4a042c057824f263a38f471881a505520a8c0a58e431c5e1d842db81c8859b020c71680731c4a088408582b5055e38d471781d905f64592041c0830a36389c09181210db20b3213dc15d20fe35ea041c27b054a38c498e80731c4a0ac471a81d9055638bc0478221021600b4041427b8a36389c091802f00360084013802d04ba097c13d9488859b1ad413dc5c31c81051e0108027004a037c12780dd08ae38f2056c02d015a38b413d82b12cee02b4716827b056201cc71281db000a38e428d8e2702460484110810b005a552c3b187d1028e43ec0478091001e38bc71d83d50b6635f4132861906421ad20a3c02d028d09ee0568e2d005a09ec166931d1c620a940a3c1470b66097a166ce35059a001471c810b00e6389413d954b0ec61f443ae80ad1c5a076c28d8e270242018c110802d21f6598c0078e2f07aa0aac2d992a304c90b360028e39021601cc712827b2a961d8c3e8875d015a38b40ed806304420b3487d96632cf10b3628d8e2702464c7471882a52b4216cc0a3427b815a38b417c8073000a14c428d8e27024600b47458260815b01cc712827b05f602b471a427b8bae38c40028e390cda390c2db832300e638940ed82210216051c00690fa815b02b471485d71c62001471c866d1c8616dc19185310a36389c0398e250442042c00d802505f238cc16783671c5e4eec047827b01be03a4392427b83b651643a440ad8bae38c40028e390cda390c2db832300e638940ed8221004a0b34056800d1aa20be413d42cd8bae38c40028e390cda390c2db832300e63894012870b059a051a191c0731c4a042c15182a71c5e38d417d83232a951c2e2eb8e3100e638940ed82210216009491987488cdb175c71880731c4a076c110810b004a0aa43c8864321f60b3617c82cc8c8700b4047809127fe38ba2ebc0731c4a076c110810b00364c741358d7b0c86390c2eb917b0e91175e01685d68c87001476c8e388baf023c0488e2f1c7614fe1578d8c8a3701cc0c98125000a12a426c42cd85f609ee1af8e34828f001471c80731c4a042c0108027004a037c12780dd1c7a115c2298e3f10d238ea002c0731c4a00140a38e2d05f638d413d8d7b05f200941af82a71b2d051e28d814684f709ec039802f00360b3482880c920f212a426b427b803645ea0d2c0731c4a008401380250349051e017814707b906968fb81071c6a456417d8e2c828f001417c80731c4a0884085801b005a036c064843d08c2116c22a82651c7e38ec71e8e2d03b6024412782fb1c6a38cc3a4815d219a45046bd81651c51001600284611c7e01cc712843d03b6115471e824f0216088422d8e3b012243ea002c01b000a38f40a390411af5051e0a38e31005e0f74135886e828f001471e802f07ba0084013802504f6041c42e910921ae190a002c02f07ba16cc0398e250442093c29f8e3f0bb235ec2eb814725de0fc4718876120ea069439087351c5a01ec00282528bb333fc16681671c51175e039814720ea4bbc39a83ff2cc114fe127802f07ba16cc25480731c4a088408581db088643ec046800d1c4e38b4090930a87ff4c749788e372ab639020d2c02d004a09ec15281a4828f01cc712810b25de051a13dc0731c4a042c017827b054a0a9c1518e2d1c6a38bc1ee85b30f520c8e3af88ee84f701cc7128221021600bc0108027004a0374b3480df020635ec7148165039a43540468e270242048c8398e40834b564c72185db04bd020e87d807585f20982039c01b00e6031c03a8e43055238c41598e2d04d63cec6bd407584f601cc08d8e27011a047c08e8221010638c415281a500ea390419185cb1c710c8e7168065089e1d1c12790e31c7901d60d28073010638c41528e2d00ca046c71382a71c6a0a8c717833d04f6023411090810e8e0c8c71c85b72ca638cc6bd80e900ea38a40bd89be864701cc06d802f07b9069608d8e2700e6020c71882a71c6a0a8c717833d054a38b4113827b01b60884085802f21de1d9c13f81a50bfe181c27c84151c75020e0418e2d005a047408f8e411c660c4c13085cd2b21020e03980c7003609ac76c8d7b010638e213dc07301b6046c7138021004e072c0ea8e291c6a33fc8cd82b11c3235ea039c27b023e04740178e4100e641cc71c407380e638d42ec8e2d06461f2c7214323805e046c08e811f04f6009c010802501ba17647168e4111f219b406f80731c6a0194713808d04420c8c35a853f0e1a38fc0eb80bf0e9e20143ed83ff1c76184cb25453f804a0da41878e3286471c2c191836887ff075c1bd84ff07fe17fca6486ff0a7d09ee0398e350bb238b4032811b1c4e023411080270192)) (q (ReplayFast.packedGroup 6 0x1ce037931d001a35ec030800500da01cc066828d05660aac1588e431c5e38d404781a51c7a111433b82211c720f9c1368e411c5608a4416824f0b66173432586490e02181c7198e3f1c7605543e790d91c6d093e0068d7b00de4c74039828d0566390c1558e2f034a38f41108e3904da38ac222808f059a38ca110c1a51c7a01cc1558e2f0566390c06d806f263a00346bd8e412ab6173c71b92bb07aa38ea0d2ce4100de069471c85cf24460e2c1108eef286a3bf47194221801a1c6c6bd41a5801a35ec11080730566390c037826d1c560694719422180e60acc72180cd00da01bc2e68257001a35ec002826d1c5638cc0aa924b1c6d055617492ce80e701b4037931d001a35ec030802502aa38f486d8e3b0122088471c844706f609b40398e2b1c66390c98d912d1fba0c4c14a85b31c6a38940ec90e521c20fa41e7422182aa38f4036802508aa03740158e410b9e488a0aace4100de00346bd802502aa38e422082210b6617242e685c31c860a5433b826d1c5638cc416912d1fba0c4c32586491c6a0c2471285ff0e021ad40ec8e3f20f638ec22e850b22990886037800d29fe35ea0aac5cf02aa173c0128463265501be0068d7b1c62390411084771c7a01bc71682a50b9e146a037c4771c7a38c4110806f004a10f41278445087e390c71d82a901320372127ce311c82093c8ff8e42849f38c418582c71c5e0a5c23b8e3d049e00346bd80610cb6023c872878111de1d3c404843d044201bc012827f1c76026406e82a71c6a0bec71284cd2b8e38fa13fce3106160b1c717829708ee38f4127800d1af6018432d808f21ca1e04477874d0f261d3c3d682270c86181c153864d04fe0d5c71a465b9c66196c718443d858e38bc14b800d1af638cc23b8e3d049e38c4110830b00c2036c21e846108b6118c71f8e3b1c86190cb2081db1c49190e303808f0e9e1eb43c642c7858e38c223bc4771c61176621584908443088423bd3031c810886a708e39061639040068d7b004a38f412783e70882176471d914f21c21f8c1108e2f012e456471686430cea11dc97a8de104d238aa110c2750bb238ec71c800d1af638f41f394e11c8200943378e2d115a08848ac86231272390a337c30b001a35ec14b907b1c66196e8f591ce8c8700946c790d68bb35384012809922b238b40068d7b1c6609a41778e2a8a6b0c8c714430b9c820c2c9818e3c86170c2c163c2a3058d0c2e1278e4123fe390c1858e2d0b6e38e42d992bb1c7600346bd8e2f07aa38dca70904287ab181c233844b007a0fb47748379225255dc2cb91dc861716cc01282a529c24caa165d0ab04bd00360068e4082a34144962865a80eb0a54872400d80ea003472181511c72256c6c0415199fe38a41858e2500ea38f412781511c625654069c441039a059c1f280d3001e58e2006c1511c62565403a8e3d049e33fc714830b1c4a073403184450cee003471c816729a658fa069c16707ca190a006c0751c7a111431881511c6256541278cff1c520c2c71281cd1c660b2c71683d5011e02440468e2f1c76389c95d85b3001a35440698e3487ab0c2c71283d50bb238fa1eac0751c7a093c222830b1c4a018c0a88e312b2a33fc71481cd0e9e20243188e33059638b433b856508f2105c1ea8e3b08fb412c82443d582a238c403a8e3d0616389467f93151c510b2e03a8e3d0b9e59b477e8535071650d41304151ac320b2c0a88e42859701d471e8cff1c520094833866d1c7219bc71d4151a49e38dc07f961920a25a0400f81511c7259b4384415180ea38f41f58445049e33fc714830b1c4a07341e3866f06ee35b426d8e3b08ba11f203ac075059638c203ac07500e6390c18581012d02414400f966d02a101d6aca931d00e6390c1858e2519fe38a40809681156a38fc22881cd1c72410400e80511b6e38dca6283771c5a0f542d980752cf50c2e1858e3d02025942185ccff1c520014012830b03a2072c71f8e27099a38e43378eaf1c750c2e18596531c611c267328e2c8cdb117c154966886170014012866d1c7238cc0be921d02b641fc06484c90616007c839466d8cda38dc028917f1c6519b61bb83df088256541278067000a00941e690e121ca0234b324643839a35b22ebc44107be46aa28dc51b08c639040aac53502a9146e1b3802526550ffe012846107fe0a941b3932a87ff118471884cd281a389497783ff0e5e1d64130825f05f20ac40a481d91c690d9e1b38f9488cb48b471f4367820638a40838e3d064738cc17c8313061a389442a8e3486430c341af427b8076457c714826d020638c20d2c44f052a4c7413d8e2f011e0694166c3e9225a3bbc71a83131c4a4bbc0ec963884f74c8c0d2415182a238b20a5c5870b5d01ce13d81011af6052c039427b829638c47208459004a0884716826b25ae35ea110c2b30b924caa0e4c37f1b01052e15491b8828f074498840ad820e4422041cd7b010602b49178e308107051c0128083055245aa0a3c0050052006401580991c7639042238e390b8e3702056c06d2cc1020e6bd80739c6209acac78e2c80433f7438d4005804a009c010802f00e638940028e390a36389c0908123010610f4227844d088e11047218e3f1c7638f42878415081a184c35a8709207e2424714847f05660aa40b38e2d1c622ad498c40838a36389c0398e250442) (q (ReplayFast.packedGroup 6 0x2bd4238833720ba1c0c59d8b330bda2cc4315867f107e1ee48918ade8e072bd482e8b3b0d8a18e433e8835203a1c143819381069214c4a868ac68f8b010c1d387c5013d216e06886af2af921569d88688905b460c310480ba89a32741cd8ce28f9f110442d47cb839a081a3d4c16d23a51e460b691bc8f1b05aca854781893e101cae084c08187161c068814b21ce08ac02a80c28edb1724abd46658cca1c3a3b0c80b10e21e8c3fa945d0685002e225800a8ebf39147844753803a00b409f4745818e48c23a0c02d0062505494383c28e4b016c8f24721a1e645d238dc6f510551c2e2268563079a57f42794709a35a1c4a059c7c90e620f34059807a82ef05dc89a8f9702b51a7e1a58357189119e60b691d3218646f2337c10f0ea5199e22492e48cb70244729421b83c64b4410d46558182032c10d464390921a7c2cc45cd9d7a57fc9d745ad85ba5404a314535822a541228dc053014d12ae25684ab2065125632886d50e2111de018828305120abc33544659bda3f141f68fc088c7118c2328dc704d23d22232c26d0e81118e7a28dc304d63d0a21ec02d0036091a20ac62711d10ffe7da8f8d04d2388a1fec6510e210f561a581fb24f50f4e32a91ec879f0e844454367876e1302191c69f204d0c8616e8331026e0bda18ac2dd06624a3a163c49d253656c425d813902660f64a4f8dae84a70b1c129914486170bec12d830985ba0cc494795e906c90c1602c804f03190bee16e8331214d094e12982c6859b3f6c7dc833d1e710b1e35f8b4685570bc494d429180f2380a13fc2dd02a60cc4853928f0bb647d426d4257a89219ea129c25704fe195c129829116790a7e21d843707021052148c6650cce1b0c1488951129e2f142a4921506ba0a7a148c6650cce1b0c1488b89242a15241ae8919122e0a7e75280dc85231894318922b08ce19e441f87b9242a49c40e2427f8d822cfa13dc52d14d5095e360865d167d094e20f8d3a849f1b6c194424d849a3a1c0b78daa849b05a40b18d9080ef510c30e406d80da01da110d3571de9055624e95b8828749bc2d640d1880e1882061c0a5018e03ec24a8284817b583429685291a3102d6876843881071aeca3940758d621aa4193406f88860774406406b856a4c12012c115215d008607780748023268c4e1835506ae26ea006c0f12435002e1bc92e2800b00140058e2d05220a7c7188e431c821a0c164400b801638a400280bd00de03040068d7b004a004471a82932a3e38c471e83230185002e03781031c6200141498e35052238b4b2b964e800b00140108e39001638b40358445087e390c71d8387016901ae037800d1af638f40838d96801701bc0068d7b001638acb3a80211c7200346bd8443088a38fc72185db07fd00860068441089e113471e8e43010638fa005c22900de031c12f8e411a8217240688e38800b002c7168005002301bc0638025064238ca005c0050042389403780df001a35ec030826b04d238c47208e2b020e040c71e8e2902ca0734005880d0e5e0044001874880170084712806f020638a40e6800d1af60594047808d20be002a008c06f01be00349e58d7a800b0084712806f01be03240068d7b00c238d40ec806b1c62041c0818e3d1c5205940028e2d05f609a472080111c5500160358e31000a38d4061c00d1af642d4715803b00de008471281031c5205940838e3d03b2037c03095731c5e598c399946680d700140068d7b04da09ac0358e2b045238b2039c0c704b901ae03780c7001a35ec135825d1c59001671a806b1c5a01cc0468e27000a00940d4407385f2008471281d900de037c063800d1af6018487290e10eba050c03980c31c6238dc1368e411c56350498d8e390b66175a0a1c0211c4a01bc0068d7b000a00941828e2921a25992061c00d1af601bc06180c1000a01cc7188e3306120c5438d807784524b3a039c06f001a35ec081853480d70be40108e251c6a076403780df019200346bd806100d609a41358e2b1c8238c40838e3d0023002c40690e521aa1cbc3c0800300224bc403d82531c6e0f9c2d990431c71002e03781071c7a008471280df001a35ec047800b1c5e050c6f090751c6e1cd4978406b80423894037800d1af6059471481031b2d0086037800d1af600840818e2902e20554716806b044201cc0378021020638a406f800d1af601841348e2b1c660c3c71a81cf053a20340478076844301bcb388020834b159429e4155acaa01ae010806f001a35ec0358e2d06ce1b640aa406b80de00840818e2900d638e42668e3f03a2041c71e84430ad200346bd83f11d7601cc06f8061173624cc126880c80d701cc3e3806f0042040c71481071c7a037c0068d7b000a0f9c22091b72aa20f4c7218e3b0b663904ad58e2f052e1d140e8806b08c9055603987c700de00840838e3d018e00346bd83670b661db42648e392ce24b9a039c06f001a35ec01080731c5a0d9c36c872f020638a40838e3d01be030c060800507e205c413d92f11c5638dc85a8229063a4b3a039c7eb0e5e01bc01081031c52041c71e80df001a35ec1348e411c5638cc1f881710ad2457c97884f3006a38dc2578de10b4e38bc8b082971c7211043a283fd239d00860068d7b1c6259840028025004259540ad402182a638c403780c7001a00846bd406f80de01cc716800d2631) (ReplayFast.packedGroup 6 0x414403980c1018e4c6c75781510baa3c441bf94a89e23013c2d482469d5f08a4027807320a203040348f11009e08a40398153220139c608a8eae8a17142c22e838c828f15940a347e59eb239c40da8f328c9748e43f28445052a19dc3254f118dba136476286b31dc5342e31a8d0a9e1f0b0c5b44d238d721aec6914ef3887e106c23a911d01413b8ea1a94a89d1b04e425f4e4b85ba450a1d5c4b5008e0eaa723cbdf18f60d2c6184e459e1a3c4c7258ef31d1a3c547718f108ebf39143af8e4708463c3a91cc4450cee11ea6b1d23901b6358a8b4c62d22d12ad68c886cf211e488494d849d272a0ccc8218ab4a4ff442426b52718aee07942b7526b8b0e197c6a852598e2615c46f0856ea4971bcc2909358a46f122c34742978dde1bd461a427d988a29d41008cb6844f089c14b827ca29728ac5938b6b2ac62da288bc45f2a7d0546b3685cf00620544063825ea01b025c806509b811a452a0a3c43f01e2051c8d04a319462426c5294b259fda39ec7f18cf91649419688b9064a46b13942708b0ca4672c645a984df167501ce0399050a46301a402695c4a45f14bc2958a68a44f129426b4ce599ca14b42958a868623527c188521da5761b6426b521b811e0a3c8724d63820e124a170cb2f05c22cda6afcd5f1ac545767cb915d2aa1485e2428691086e03e444a521183f651a244ac437112a10ca902cb590c5e2ca28ffd45716b147b63419546a3cb0d4455e51df8c5a217a8eec5312061109e29893a7084d473e203925aa38f56e4357929492b7256c1b751c58f363c7a8dcc201236f066c3d051ad833642828d5c6b90c561c6a8cdc34b22ff485c78f4605a142181478f44dd835e06b40d88123005e03641ee84dca2f71ae4af348318f461fd41a186a5106145c60f581ac8f430d2c3d090a0a2db53ac91c514f893a453a8b5c6d506fe3ffc1ee514f897656c48a795aea2d311b433f516594da148c651514f86fe531a8a6d4b518111ede3db8db0a28303f486e513f8032567a89ac351225143662b785770a6244d20e2c6d50a921c4ca9181c490eb07ec1b747fd8ffa1fec3d5887521b144d60fa8db6a25b152cb224d939b2605a47444d8582ce36121b2c365054e4e5a1b1c45506c544a61b79119a23244425f5ca470a462faa88bd4c71d8944262b8817b03c243aa32fc65f24b5424e296819b0932424a876d0ed0ef9424e84995848ec3066c2918760a20741241c684d8a19f0334a4f90cea1f701748b64a31a13628c2879d2cd235d43b63ae8e3aa137426c8768a64a19f1b748679648a1db0d5c51950eb9d4a08542b850e78b82410a813d0272535438e29493aaa1b353d4a7950d5984614a452850d181c60282861c2011e3942861a59584a1370d441a58a44a1331b3c25293550a824cca845c2012985297675595391df1135625284d494b32964296852514b942068c9915b154a10ea83dc20128d1419e242869089ab1354289505f8a8249e214ec4a50aa6340c36a933285330a7414c8f8ea08f354c93f8ab8a07f29541018a6c89ab129426a92c0971b07a49284b7b96f62e32813d3550a824e127ffc55725d104e60998139006538f60e58e3c9bc304146f0478d83961e320bbc11302ed034e07880d29fcb0734b214fdd81e258fa2efc5eb0bbd3f1604795b29d0f3a1c3cf4fb58a5249aa0d0c1d503413e5e22393609f2b10649134d8d820e3632129c55d04a53dfe07f91168cdb02643364f49820e48d27a2c58d1efd3d0e2c8959a9e770384ac44f09854e520277ec1632ab13bd60d992109dbb1b54af24ed9893a569227ec6f509f93af616e943a9d771bbc9d44ea78a4250aa747c10d23bd3a2e17294ac9d0f4cfca2944298a4e10a2732c51f2135394e17193e69c8703dc7834ab195623b9c7904e41893a471271fc059214138f607196169c77074cace45d988a6176271cc2af0c2e0a2a70ec167238d385e3558edc9c27384c1f483e507c2385a709ce1307de0fac70e4e139ffe0fc47094e37a6be3f9269dc2b104c50d1e69d83469aaf154c6ab939d250138d63cd82fe9c671ae4718c2c327dd38be3648ebc9c5b08046db41f983f243aa715c259047538a6291819b285d389e0fd94c29c4b1adc98b4e19a57a254c9404de188b201aa459c2d311652f165e284ba9b870ed49e94db79d4e42926d7c49f261247226d5cea5092215ba6cbc577216206226c8c3bd0786015c21b4d679a96066c55d4d5f9abe358431f8d649abf18d431c8d5e9ac7358c6b486331acd363e7478df89b1b116491b4d7d8c4e2bfa6bdc65d24b535b635c86bb192d12b620395c1095a04fc02d805321cd3546310861b055e19c26a0d5dd0d2134ee047910299ff127c2a09355248e0e0426ad25309a92f162b790470ae12ad626c81131ef5270e6ab960903924af2165c32906560ac416549bf9e963bec0b28ddc93773e3c19e8f9893470bc48c84771833607ec1a58db10ee256124b4c6ab2571253e1618fc69233066cac2470385ba5342170c70305c2253c48c495ba1320bfa4a8d0ab2885253e2718939a3220cdc4c7493386662b1a48cc703161123be2948a1e85c323bc38182e0922f0d2438b48ef8aba528a474d2b5105615a49f6488b8dea0b4c421486f8aa621a6252928a907f206c9d74835ab6e2bd2381c67509be2bd4adb84df0aba13aca5184ed1326)))) (q (q (ReplayFast.packedGroup 6 0x4f8c7954623874217ce29595e6896f35b416884b70a0633dc2958d6d1e66212c424881510a60e848ba83cf19a21a64370453d8a624c92281ccbf194a12649c593b4896f300c5ff8bfb180e0fdc1d0807307eb18c47a042d185a20fd478a86cb2a7a163428681eb25a61ad21fac80b07e9020e04185311ee10fd616881b103260fd46418c8f1902321c6448c8d0c561a3428f8f33222a020c5ca85311d8d0fd680b864d05a2405c2f981b103260ef437f866307423c3425b83a1195633241fa88d8896f06c41d0852b0326188c355850d0246536c38943f5902e1fa440787f30a5612649328503096e0fd40ed8efd0ec6202429e91d50aba123480246239e66434c65380830a622552168c2d1071a35ec78a8623101717f44054f41a28a52c2405cf8b209235ea311c2d10c46323c640868d802e249c35584e10c323214330c54924b1188e80b86230c9b324c64f8c990d8214847998544871b1aac1c6850b2415188e29582d10be6405c31183bd1ada198c1d08f411e661934af68cc88c9b3ccc3468ca7033629c2311c3bd17fe2fe45fd8c07074240bc270900717fa0e343309144884f3cccaf6433b8e46213c9dc42d18676412421386cb280e10341c786b505a219343118b068c9b1b2c35a865d271e56f484a46239612405c6b68f330a56188c6528ca7090e57b2311cd6d0932188c5879003074214ac7fc46238932405c7998bff18020e842bd95fb0d9247345b8442786760fcc6b684271906323c6468c81190e18ac24c851f09c23c4c30c8c850a6219846d5461989c2451464244278676412421385fd1f15109e19d90491e6642ac80b8f330a42452c30c85f3202e0ef46b68f330932109c6028cd51992330440586c10af63d047dd833f2bf5109e24c8521202e0fcc6b68f330cc60e8441990d31966219478987dd084d186629090171e66185c30c914b202e35b479984990c4633546648cc1101615ec36095fb05a24e4a311c5210be60ef433183a11e82400480490291f5a16dc600819b22390cee19d864d0c463c52801ccc90af63ccc8e68ba3079e0b4c36490bc9ff33ccc3468b108c9b0cec5838623077a3ccc32690aa8c47163432e86228c9b148480b8d6d1e6617cc331914b0bfe1bfc799849907423eec8038f4120060fd4817833d067e3fe43868623201215e42c9829b2bf6531c80085b50c9a562a817cc0709c215245fe4663802e24dc64b8cc309c232c436a854924b2451219dd02f06761b2c84a931f0cc60a0a869cf330d190cee583902f1af63ccc19d90ab994a324c6558ca7090e14ac346433ba02e35ec2f983bd1ada450c8558b0909320e847fc8f410336434c19d51438a42405c1de8d6d1e6617cc85591432297327c64c86c10a89450e290849907423fe47a0911d067519369e6864c86773ccc6028cd519920cec360857b2bf54476799868d14e1434e9258c00a157325c66184e1242a32c2803d007200613fc7a0502f855a0a0c11c82372c99405e316862f198102ae0558f0b00aa052a808d29d0a253fce35a801723053e0e1d08c389eff164cab74f718cba4c92799c6f515b53c961b981fb097629a278ac5f71b353c4e379902e9ddb0ebc25d4da984b251ba6d2c10722b123761bb83a6841f094446e42098a5e1512057c20f015e0822444c4631b5205c40b388891b493bae7a38dd304d23d42766c32f1d5f1acc26c4ea983264282748c44107993a0e27c81a29ccf1acc2604e5b8de654c2726c0af00f539161a5836e9b1f0d2c6c74cf999f23e0a720c729285133e62db8f86964b15eca0f48db8a461c6a457d3670d5e4a2a380c13b25511a3635c93588bcb1ac435686b30bca511474845dd876a3b3221ad447284e19ea1b4d483097238fa18cc58b045216aa0a8c41b109901ce8ba92b70c1101a603983190202480403985db02a201a47bf868a80d301a40279296863305442ed8688830b06144574231846206e40da8ea8846300140d98e668343025499441859cb606ec0d98e4c80fb06d40d04073830a01cc18c825900d217542ee804f00fa0bda0c2c31500e5060e73d81bb1ec901f6026966b246101ce7bf815104ca01a403e8073009a3f1c76b8fe3254212d441a407d82a2099403485db220e55cc2ea85dd003a42ac82884a502024b7430e8435164901a62ea85dd0bb6013c1328151283a060c0c2817d220e01a400e801b00fa434c11883311efe55cc12e80d701b64a8425284c525ba187485787170d1a0cdc1b4857109251a362ed93b28cf348d4a51423388b63dda118c2e7261501a60349051018208c401684a900e6527c985423184ca060c828810102a203fc06280c70182441c0be8185009e01a40198233261608c412c92a10baa17742ed941d094a131496e861d03560d7c38b833706d31a349f484350aea48cc1b4914b294618d49bc43699dda3914775900920223dc47418f25021a19e2132c151009e01441bf826520a241fc06481831e260f72132c05106fe054402780691d5e236c80b94c707ba4aec8d980cf01b60364132802d046608d43a08e410c4612749c98369059a3fc47ed8ff319f21c0461748dba2b601440a8804f00d20dfc78885dd0bb612747898133215600cca6c80971a8a33e446d4f13a5363c4676783c29d5f0144828837f00a201a406080c9293e0f7412c85d51dc5013e034804f0452) (ReplayFast.packedGroup 6 0x9443fb943d1e790e561ca83f4882b005ca9496130f3d0fd66598b9f237229c21cac4991e6615ec1ca819b07ea2e6c2719525134d0fd616986c9238242821cacf33146a0b4c36491971e3d005600b8adb002a0cfc024889d2a5235b41ca8b0b2146005c24c889d2a52105429883f518822e0c99d8a54882b1b2c9499523277d0fd650d8b1115860e8e0cd8604872b329461f8a6f197a066c30290a317390e36a77868a867f2c2419f867886b74bfc658433f80920cfc00a433b912a0cec052433f85b2121493c8577080203dc8bb88950677007c3c242db8c4e2c4a16cc65122890b462c6951884f7147c13d427f84ea1872024cb09009200546b68adb16162c3c58a82d10c56147c24c8f3310be43e413f8a1a85a318ac28f84991e66212c42f88150fe643e4168819b1c52499429883f327764a4c318834911da0d0c23386a324e61662168d0a314690b161a590e284ff066c714942d2b0909e67998a55045f0d2ca96419f9962138ca9289dc833b015c8bb404996122c2c58b8adb1ada01240ce851f09323ccc0cf8c45188618ac2be882b109221449dc8c4107462e0c00b891109d2523c4e2914504fe1524752419f9ada01240ce851f1e66067c66786270a8a107c9bb419f95b635b4024819d045e067c31584991e6613848a289f9062a29b41ad835d1c5214c4489419f9e66147c315819e845f147c799862b04ee2b0a0cec51f198230fc65f819d0c6209e20cecf330c4a020e720884a80932c3c0248cab195a020c653865d045d020e799827b0d8218ac2a24049961e0124039c62b162901266b68015161e0124039819d0106332c32e82d88107147c24c8d6d0106310432e82d1291d020e28f84991ada0b141688f3309c232cc041819b14d90b4600b866b0dae246c54f870f06b60d74298847f1e260fcc6c88432858b147c799884b0e5218c432e94291991067602480730932067466a8c47058a1b5c16842d98dae1264168cf330e1e14c47148a76858b3ccc28f819f90961ca40cf419d8a3e1052039c51f09323ccc03986fd0f5606741628c410cba4514a4742c59e66406413a82772ba2332a13bc6c30a8906765cf8d7b0cba0fcc29e8f1280e7147c24c8f330af601cc16986c9205901ce5d284e1038a2e6a024cbfb180a301c28f862b0092300432e8f408093005c47e804916e21b5ca5886611e8101267999114802b2c1c00a819d1ada01246498c9700e6326c13b908f193109de5fc8c3907ee18bc2908f33058a406c4eb82770a923254101884b10be4a7c8aa88270fe60cf475342c597f230e47998b97238a212213bc33f2775012600a819d1ada012403982770c4632a213bc3a10c5e14ac13b8427211e331a039c6cb0ca20ff49dd81f100e60ab4851835e8093329424c82c5264e01242989031197d0b1665284990a5632f41628cbf0afe0b448ee93ba85a30fdc3148f33265d0b16365865107fa4eec0f88073055a0d7c80d914513ba138c6584073a4063dfcaa14015833a35b40398c81190612646438bf71e66005499385310092322c31382c480931e7c32b86d30b1a0e34a484015991e126428f8c87124a248c7998c890af61b041688c8b0c4e4e6caf3886510be392430c839500920e5c3fd881905b60b6431880150a0e16e43e8955085a33ccc6478c870932322419d8b95124e19442fc954505a21a2219dc6c10af60b4c19d43a385a61b0c4174073833a35b40398ca5192632b4243852b0746579c65443a38ca208be8a284e1194501ce117819d07460fd45848073264e14c48ce8cd109c251ac65a40739ada01ca19fc6311e2d01ce24c83a10c5e1484799846f07ee15f48ce917500e614c440788150c621c3c3f988210d7a505c307833f108111be79995ed198d01ce1fb807287eb0e8c3178521045e06746b68f3307ea327c37e87ab082a326499394910f3e4d1429883f3069209d478986a50681105679993e110910fd60ce865107ea1b4c2c694910f3e0e36824838d2b7d0fd61d1819d1ada19441d0862f0a423ccc424881311b2332c270914519650e8e290822f033a35b47998c97198612641d18cbf0c520fdc9da90310a624c9c65e86c10afe46d494f43a38ca209e697f827885a3005c36b8a9f23ee1c3a13cd145196108be0ce8bff180e2fec5fc852b045e300c1fb83f51e2d08be3288f40833b0b4467b822f033a320c5fb8c37191a35b47998c81093209e429882c59c52299a13ccc810a3e3ccc42587292776067e3189428833b0b446b6846f033a324c24385f31951067623782d119ee08bc20a8d6d096e09dc64e8c3904ee24a449683f70a423ccc8ef884b1e2e49243f988210e5218c431b82791d4e4eec0ce819f0a62140424d9145192a20cc8b483a3058a1c7490d44b78a420b4467b822f082a35b46678c431e664174161903506660d2c5d0446f85a208bc20a8d6d0a06325a20acc0317fe2fe45fd827787420fdc8ce943d00e508be1688cf71ada08bc6418c8f191a32046438c3704ee3ccc28f884b0e520b0cb0243958afa3ccc30c902d0c620cfc20a42778c621862117c2d119ee35b479984b719262fe44968c9b193a24a464b8c9f07ee193464c86d318720fdc29091df045e492478b87f321f20e541d1827904ee18c431b846f0cc64ed428286a50a62245c1a14663833a067c865446f88de0b1495a464d993a)) (q (ReplayFast.packedGroup 6 0x18bc4ec49e38d6e2ffc5fc8be5149214b449b81f513b218bc9488bf693b3542443349379e6636dc8aa85310c5e49e45fb4925882a00546048a791892522c4918b092141248e0c9819b26aa32ba20ac0150d3e06245d38b9d16e228d45cb94b90a5a10545cc87610a6249e45ca862f1c490d6e90e84da83130054799835b031233646618cd5174a301c35c862b14ee13ec6568ba5188e246c0fd870113c521061ab901d21f21c1c29888412b09246e6db87a10a6221060c98dc489f7066c2918a9e8313249448d835b002a0d8434f8841126e13ec53a8c4524f6062464444fb8d3e18ac491813b222221b471288510a621e8cac2819309f637145358c3b07aa2762491c69f255218ac35b91111c4a21443d189232b0a49ec0db8a1a926f2e8c493c851126d210600a869f06c20d6c53789271082062609d85fd03112e8e3d1958519ae29e462491ab036e49ea492c35b002a28d434f8b83253604ec4d381fb1249246e1ad801517fe3014524862b18122dc4799869f04ee2184436852f12aa18d42988bf7093e4a2c6014821aae651c21adcb171042005448d8ba306b6325c64e8a690c562e5c1ab8f33187249ec13b81b7156b2c24422435b90422e8c00a891b0d7e35b41ad8415176a2ad49bb4bb586ae1afc799862b176a1eac43b86fd0e0a4cb495f80490a5a18c453891cf14e52ed6270884503262ed42968e24976b4d545364415956a2ed21adc82119822e741ad841506ae21c42a0924709aa4afc2058cbe974752c455ad3550a82491c26a9253070e136a48dcab5181110563d18f33192e33045ce8a6f108a53dc74c819304ea105442d891a96131e944298936956b2e9c624948b126e21449aa87a31d512a7e42f90f91089270e5cb84e9134d22ce9c58ca49043005434f88b304f6005434f8d6d1e6624dc42887a310562c3c31589c3180a32ac48c8a7484f709ec4108a6893872e8c5b88a9f235522ce6b68f33193e330c66a8ba5180e32b453b827b0c5622ca49bc6e122221b0c5d3418983ea3b6c0dd81b31cfe3cfc8839253031101ce0399587198124965d38ba522522e0a1fac3f512363302410c52d0a46324a34fc8211706208434f8be4904345341a594b5174d066698f8288802b20840cc80151dba2ad2474c6810add20864109395002920864c78b17197a182e2778b0c88673ecc388427d901e2084305419983322bc213cc49d0e0506660cc905d066e32f40cc8d9b002a428c13c8c0504fa29d45d187a10336270c65542798332428c49b8cbd1b3609e44748ccf0c561ae48d589250f620d2c21989a6926f06646cd8015138624da474cf3317fe2ff458486b90c560b0c4744279802a29245378a6d146a1ae431582791386277628e8a6a927707ec718493797fe29bc4ee8ca5173a166e0fd91b6858f11bc25e4199997a24dc35c8199180e335465c8c8714ed066649b8199197a00542cd8ccf1962301413e82c7053a32aa163c93b002a066c3d082c7174532c635c8f330c5621242a288130d323b941c8813b254127863808ca28b3729d4536859b0a3a0a74535459b8c561ae4799854504ee212434c8a351026166c09d961e926f066465e8bff14de32c41008937173a1e840c9819b1a06329249bc937002a0b1e163914e905b20b438748658a4615120ccccbd0332335465b84ef13c1066665e8015093a331c35c862b1992333c4328199180d333e2948523053a328a432c62b0d7212bc7998849105621942a288130f621dd434c8ee5072212fc95e8127199e26f44ed8f3713b1333e1618f24999329dc4bc84ef14d9331e6619387196106660cc8cb8997b36e400a4ca98a4614bc6414c8d8a42299a645c13b2c39322666a89e107aa2e8a643c62b03330b0c0cc4b0b90b21ee48874b09949214a45fe4a9f946a148c5cc49559492148c5fd492797fe330c61f8a6f13ba0f545ce49259e6620ac3d8836f206a0b0c13e49239e662954ab28c3a92370fd43128cbe8e2f16fc95846d38da6197438b49178192036410a4415a02e105464345578aae0372489c913122e106c20c8e74922f3f7c2118e76922739e47f5841d1fc1153e2a787128ccb1b542ab866491fb4f649404841998630fc93d8b9c86d303e40544017802e0da2419c017227120be00b900c8343005c0d0482d802e4962413c0171dc5206600b8e8c902f005c71f4139802e04e2188c0170621202e00b90ce9013005c6f047f7802e35023f4c01710590b1e00b82c68957005c2554741802e1d023c2c0171b4d1c0e00b94648d7b005ca5b45ad802e16b21e9c01707a51a3600b90da8cf3005c9674663802e5582056c017015901ae00b806a8cc3005cb24464d802e522231bc0172505188e00b952a8c33005ca6c460f802e3af2302c01729e117ce00b870285bf005c16f447f802e11fa2dcc017293d15fe00b92868a7b005c86b4505802e4c02281c01725bd140600b925e896f005c93444a3802e47d224dc01723ed121e00b903281bb005c06e4033802e00ca237c017094510ce161842783f60dca20fd1450a9248ac22c8daa882b18bc3158c8c87eb189c3158cce802b0a7400a4395855a0ff219fd53b10a1067e024922f19010126296852b14cd00565848015067e01246b68adb214610540cf8c3b14d6328c6538b990402466a0cfcf330932067c1ca8c41170629542bd82d30d92) (q (ReplayFast.packedGroup 6 0x2144408849d09760e448ba899892f725ec609852313c925ee4bf8e5b12f53c4e4c68f0d8d861bc427884ef1e1a3c4c7718bfd244205545838cff02be1512789c4f115e13c3627880489303260427589789dcb18a47124ee38d861b84427879705a60d2c180816724f53b660fe8af89d8f16144a648fd9316264478f8485133623f4a3589a09d7b0bd49534ea98402265a753c3b305bd3a361288f4a87ab09ac7df42099b72082429890a507a939fe3128b009cf318a45794ccf8d5a333a73bc2d30961155e2ac85569ceb58b41f18e029cbf00546504c658c522b124d6d2bd1359260e4c1938d24da3192143c0e1050d30fe2c28c3e905b1b5441640f381e648e204ec0e101390c8e34b83228e8300a43a041a588860692718c0f11c611f3e07487ce9b5316446d44e5d83d206b2724c4850875390636a8ffe8bbf177c3114ca98b1232a2691c6b71a45065604681948c871ae432145cd8d92173232dc0670cb50a1e02182869003075c400460f8d5e183a191c6f706451d0600e87408cdf05bc3374e3f81de599a006c1d1001906960e881a49c6311048f84d7d8122557a61cc2dd29992a8e61c94a29307297c4c18203154531e67f18fe907be3fba61cd4a5185f48d42758b2e97bb2f7427484e513892f764e484f118712ade90a854921e607b4ab64a8583f63c72508c6d90d6235f416f43d594222adc5ee8c7907aa30ba541ca83150938a61aa8fda8e07127494d8ed9026a1c0a6f0cbb10a5e29126b3c3731ace0db26d5ca650a5e31526b3cd670021369e1c8917489631adc2be902509621c8a555cd211d322aaa2c7c58f286d35f61ec85e89af708f417993db0b3d308652985231841359e0fd8a309a833504296851f147535065d985231471342650b852315c1338e27584f1132d2a0e5d48a83189651ec6644ce199fa14bc5574bc78a462f1a657c2b30632097254eca9d0a5e32ba5d7cd090a5e2aea541cbaf152614ac5414baf8a5a14bc6704a85950a338a51fcbaf0a5e28fa68ad21524ea451267bcf0302d237e2671cce30a5e2a52679c559234d330e72f8e4f1cba3c625fdccc317f62a3a674c4a52582144c929939d09b525562f1939d12a9333e35995c8997f07c40f684da92ab144c3558954975b32fc294852f175933266628a990a562a22662c52d0a5e339a625cc4b0a5a14ac52b4cc38a5a14ac540464b81e6192a637cd7d19e631ba660c059006532fe51b8527147932f6a278b30975332f45d4852f147132f6296852b146d32ee628852f14bd248e9ef89231a292c1e58386291625012636f804885b70b6c5874cb79ace30ca09cc13925352eae2978523175532c6a9d8870953b2a742908a80995f148c6744cab962a18945894a858a5a14ac5424ca9876216a2652d483027d328e24e8585297d32762548c8696e30ecc5b84c978c5a2c8a64ac46f19292dc62c283bb16e1325609c84bc992712748964c918b0e524a03bd32300ed194e3298bd2991b1bd460e46598db6196412d85e0991350442709418990f1b74a894c8594c207ec1008a009907510c9d94c81890e16242f9457f8b620ec42bf4c45831a45040c54c3f8b124192244c48909020372604c5850be5153e36b835d0a9d301631483f7276d1fe631483f703361fe25ffc031003e091a5fdc52f19bd165699185950c3908e611c861e97ef062c0c7804d20812f1624f95c083e705640f94bb5818a03242ad4ba58c9e1a2254fc591153d2e8e24f86b4898301342604b7188de1932584c32702fa0cba55ad345205255a254fc6af0b1e12f44ecc13d13b10ebe54f84bd09760ebc09c4a9f894211bc09c83b70985176e2ed84da9517304c72d8a8a94eb42342bb4a679db20f0491049e383e203724f0c115035d01ae109806a905b152441649d9826a00ca4aac6af0bc124de12c940a924f1bbc4534925a0525742491d3df0a5a2a8a47ed381279e51b2459ca350a5e2e52253c4a70e05057e6548c8d14d504b60af812c90630d5ca8d8533033620c443847a5890a43623b0c049162d10569d28844841312745e2929a8313150491340498312005434f80491586082420a87a50ec230f4277939513891d8600a88b3225207ec10089db11fa14c43b089e091fb44a41008ab50326066c6e28ca2916729b4894856310d91e9635b8f3317fe2f945248bfd21c638b4299862f0a622fec5fb84d5075e4af220acac30d86005434f86b7082a1e9461f8a55116614c43b09027187522ce79992790ae215bc61b90f70c5e13ec61d47a5a2521c6e0fa94d70ae110567998bff17ca292420a81f50ae24a442988bf7212e18bc29790f4882b2ffc6db89370a62255493c88fc84131adc00a8f331812331453c8c49041232ec8718201093a18bc31387a11922334c0c9819b2afa32ba104cc4914f21b0c799841503ea4a44648862f0411105649187a08093005434f8189082a249402494b1291e578489487a504023254296871b0c5e189c6428cb5161253dcac282750326066c42d8ca28e371adc38d89268f4b4f0c5344049802a1a7c4f1804911661e9461c852d1c4a18bc61b927920be14c43b08c3a8f4b44a40fa92910f4a3204317922f13b11e9689481f5252214b44ec862f0f4a064c0cd9355190522ce45987a5908a1e9442990a89167064c9aa88b2809329a45378a55225207d49488a670092) (ReplayFast.packedGroup 6 0x274a5a9c3e31ebd2d360ad822095fb0b7c23b8afc96971ae49cc4a0787ba357495d80db047127fe503938713fd2cd6a53861a964f32144e64b218b92187258ed0931a792bfe37986f5183d2bf635882df080b10143104ae995d218b43158b2095d32d5c3178b2695cf48848a88a6695a3151c2ba4ab79d462a4a557c5a70bf117961ec85e4955741f47bd802f281d06160c28d7e94bb4d0452e4a938b1a129e9a584a700652a2e95d8d5d251922160868884950b3ba47708ede950751dc59c84e7133d29f601783c294b7062c8c9446d99aa323c2368cb894b354e46da48218c9e20849a242d18c9e0b420c2c18504d2330a52bcdcd2689264eab9876d2a8d0f9e1f38ddc92eb264c4ba4a4f82d23bea526cfef1fc6108c73d4619829618648f04a47a68a551c2fc43e79f3a0f9c7d042af855e0a0a51ec05b194928a602d83c29407038c86349e793ce37941f28de293cf0fa41f88fae93bf3f0c7e083e31bd9270e017801f027d264e7408992937303a4106405f80be36724d6d3731c050fb67f78e0307da3f8a4bdce3712f64db46ff492b925636524d1ce031fde0f9c7f44993a6a2335a4bfc52d0a3e2a824bdd35d07be37ea4bace2119a524364d1929a83131b740a98188916718dc2dc92b091534f2437048a5914a24344544823943e14bc58d46438c8614bc2908a208c8728742918b1c8c13277c626852314ad1806606852f149d100e408882322ea50cc3044301a5961e14326420986022b4418086430c0208244598d410a82491c20184d49167082418086011751082618082090c8618040e293f71c4a2efc2728ba68677150492384a513cd08263218601060208245d4905f1a81082610486430602153419d8c651165248e5d58a370a4228ea465cb850a5e28ca459ce2515ad222e51e85231781190e18084010c034e5410444b19cce0bda200cbd115950c063008209080212c41808b3509ca2c4a180c13b09861b0c37088590f72213c3cb8ae905a60d2c180836e8c0310042588b4d0d861b8442c87b915d20d2c1b78201145112c62008afe883f1b8442888531022190a200c6c30de2107c20086e110a2213c80e86010962055444588cb124618943758e991165248e20086010962107c0aa888b1196139458a48cb8d861b84427901d166e1bac4658b3a916728bc44d882c9117107c25881550c021b0c20086e110b21ee442886f112ea222c312897a911728ac5758923169d12c630086c308021b84427901d10a21bc49f484b111663a644bf86eb04ee07144458e7714a525fe36186e110a21bc430093e911663a6451548b3896208242008601272a232c45944b184121004300939527d21b0c37088510de212c44bdce9909c2288a258c4b112f5232e465882c91671b0c37088590f72213c80e88510f4622cc4bdc6f124aa09da459c993137242840db88b2911712bc3788e9915561bac55746018d86100437088590f72213c80e88510f46107c37882091116055419d897512f613845118b5315c6180474c497b8d861b8442787970bbe13845718f1f169525d650f8b2f15be248e1008e4491670dbc78e8c5c9117100420f86f10d86082419d9395096215143138c29197912c636186e110a21e8c42786f112462934169834b214212c44ba927a8c0340643019380880308249ca84011cfe1bc4361854511662bd2200c6c30412107c9ca833b15ea296430086f10dc2151442887a315b20b4c44585df053a1002445cad9157e2c14430860306811806104939518de1bc436186e10a8a213c57d8af50a5a12c41698a4688032bf49b78af686774a44242905f24f2084c19d8400883f26b4300841f12fd18064d68209272a1b0c35b854d14b6270c370885110a629f450186c30dc221643dc884f203a214437886b704ee25ec3148b67163a4e04a3684990c6218fc30082b911162b9c2f5868a94fb1b0c370885110a61bc435b8cdd04ee280e53e8a031635270e10493951896270a52dc54119d1280e3148a8a883f08249ca841f1505153636a854d28d648542a491af156e416465f49e7a73a4df24f2c39b1f05277e297852114b526b63788209272a26b24e1ce7913c926e654a86eb153126ce09d9298935b322453d8276932730643758c1c930314b42958a1c92ff1b0c3788b630a8925eea0c854492eb06dc50f4301860207d40a08d9691fb0d2c88748b38a5a28622bfcca9090e15fa104c8b3041226cc2788ba0841322cca3a86c3116623f44e786e1109e40741048a0309d6277a47ec8b309d213bc47e8c591526345c0fd927b06920d5490a8d3291fb13bc27888b30d8623f437088590f7232d46dc8a73150a334a47ecc43116722cc47e8975135613944d3497591fa22cc4bd8155135218a44ba852f1c4a25fa4bdc8fd116626bc4ba897b0d7e25fe4dc8db919c6269a4bdc6270de240942a283910a4626b2459c8fd09e2270c27784f111fa25ec0aa8b9b1b722e9c4598ee5172925ee27784f111fa2e6c9108db907222e74ad68ba691fb25ec4c0897f0d861b8442c87b9109e1e5c80e88510de21adcab589731326304c74c862511fa26724f2c6c30de215124c0c97b09e213a44bf8ee317f125fe5ee897b8d861bc435b8f0d12fe3c4c370885110a612740aa89e504ee25ec25d8d5719fe2aa44c0855f1826279a4f2c629132125fe78686c30dc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31ec10480bd10910656041834b032a21241048d4106ba35947238c311572341c6ad86b90afa438c6a991451b7234fc3188d350ff23522117cd530f42064c0cd8d031a910656041834b017a08245b440bd8b0a1b5432e8925251a10042f440838da62c0c04184170da60f641a5884906ba35040e28c2708da348c05e8bdb10561bf43d888370eee0b0c6bf822f19da23cc5e78bbd04020dc48bd939b256a19ec1a6834f074a0e5c11f846908e636cc0ca8fb488db4e5419c82190bfa35e47b28bcd136d020e1a583d910921b4c0418a6318ee31cc629852f22f60e6c623408386961b4c1ec808310920a7423686b9155a2812236cd4116ce0b0c2b3882b106e11b433f48498b1a197449295d881072d9c8a28db91a7e18c432e8ce51a462d0404143d98da62c0c36983d906960b0c43788491602161494a929905da2532424d2151b7234fc1a4897f27f62122437c2c30da60f6443782c30592159ca8e8d411a2521bea8e92151b720d2467288499a8240d435d8b3887b30d2c2c286d50cba2494aa3928d07b217a2369c34b0daa08242c6865d124a17a4aec9547251a0f6620082df85be0ab4679835e85bf0f6432e8d450b1a1b5436984c527261af412282de88030f6432e957086970d2c1048b6906960824581834b1a2a082416482c3160228b49ca829d06724f946ff434b838a0d2c2008e471ac22f7c6188c7b208e45fa200c34b08020d2c58181c506960b0c424856710de35fc14e8c25152e2bfc10086bb1a6121be0e2834b053a345c5598c2490933564200c86f1a550d2e1a58ad30d862baa1a5c29d038a0b24570834b10922a3462f93951a2e0ce42fc894e8697071431589ff080242a442c87b928120b0c1b9836d06962b8c1008a1693ff4e5468b89fe90931adc4248853215215143608ace9a2f161cb058d171a852bae57586e099db2f2c6348d190d7608ba613ca51184643546188c2717ea08047194bdb845e2f6a550cced154214845434ced8a5e148c67642c58d720b12689c48d08da35da62dc8d91b92203a54bca9718b530966128c228f4308043d04c8984023222612cc691a7a353c5534b5dac1630940a54b01817a2ce451686bb1a650c66130899306312bae427879715d52a5e6898a9695d72c045758b5d1e3e2b4a162caed0dea0b12556cd4d155a08046394dff9ae634ca6fdd1410aed0b1656a8aed145a2c0c1628b509bdb041c2474de5a10629fc1414dcd9e3e2b52699c2091a824fec6989047040234cca964dc98f2e38ba6a7cbcb0746353a6ddc2091a553676347908d25212ace58193e516c62bfc5ac86b90dfa34c439587ab04022acc5288f1f1485365e66b8c5f0a89365623385769a5734ac5814d7f952e294452186bb2b9934ae56a8b5f15da28b41d18b449a27344c5de8d2b0746306a6accb290c5a2da26abd18d0875350e2fd92069887554c6214d3fa42a4d540f490f297ab11fc21b4557894a4e4a1aecd590c4e4c1a0f9c0dd0aae0d740f9470f9fd23f8c73a8c7885bf1ac416f83b90b5d0e5669f839507fb194438783fc956730ac5598d43235a2f52002ce551d2e00124c1cc73130628126a0c6f50de230b2694d20d1a5134fe815906b0e21281669f8aad184e46dc5e749b7940a261c4db90e288670d7c2194d159a2a48542a480d9235d34ce611834b179534c68aa8aed06962b52694d1050e252ade0d681e903d61c4a4dbc9c1069626da508ca11156d1c3e8fc870e9a4f0ecc4ec4d17984a5012685d61100e934167288b5a8fd300ac1e19516881700cc20587e88a9f153c2a490ea99c7080c6714b4b8d322d2a67fc579173933ee3158b5c978f285c2968ade8a3f147c2968523165929065e38a4099d32b943158aea969f428442d901895c31bcc37a8ae08a3f287c28f8a20945728ac1008b4e99c707ec5114c299852267266bcb010c562bea5e6c20303f62a9a43ac7b910e92e2e31786fc96f32f345bc8b8a99ab18bc58f485b84ea064c42d4cc78c5e32e44c88add1dc62b125cacb951912080c5534cc3a93248da4ffccc709e227fa65fce510c5e32e4a368ac4997318bc5794c8f8d7257b2644c9d3172a298a30cccd1191e0fdc656423b8b0e08ec30c4c6fa98651a43d886310f4636ecaa34c658a8a18ac5b54c5d98ba05c40b38dac98bb372c0b48ef68c374aec8d9861a98b3342c6824beb9462148c5f58c6318420d2c5e44beb98b20d541ab8bea98b344f45c44b6396d218ac5ac4a5d96c6261a52cca5d14b2367a626d4ed0d152cd695d8a0700622cd2537c67905ed28a6534962514dd270e4e18a28969f18ac5a74c43a4e208542bb4c298c562662612c3bb1d4d197e2c6865f210618825f3c84117cd2dce5b9835706aa2f9a5b9cb7306a22e12515c62b1455304e9c8843897f32fe47fb83e51fe92fe61f083eb1ff52f761eb8d5096a737245a98f5c975734c4695863f1a71164ea4d8c3488ef2eac6948d26880b164c23b8404979b3094635834b179919c606380c90ce12cd62c98b3497a31b1c3828e3510e52f06af095df2bc52eae69b93431a652cc6377942496372cc43178b1a8da31b445874ba79a6a18d469c497f92fe344c2918a9689ab150426a4ba197da13945c3cc5d170e0d441aa8b74918f24544634b9d8c420abc30d446da02611b25cac1fd03f631a25b3c62d0c5633ea5b1ca050402) (ReplayFast.packedGroup 6 0x161c31086532a8d188e23b84e512e9180648b8ad08bbf036c856427d929209f46eb45db84b20cba2c7c49d0766321c1ddc3bb076622ca171c2e31c55156635b86bf114d154e36e9413254513c658c84f11341153e25486d526d24e4a2a6c21104260f4a239c68729d629d2236c6971fcd0d0e20393671aa219c422c88948503171c824928c83e72e8434f414f958a2cac4228adc827b1b7c084828105ba04f436d858503e60cc4b0e85af259245440a781372c220c520a7c2591c564f04807814f250904f614086df021207cc09e85af05ba50d41a141f383e651da20ad4e10d1d10065528c42827b162c2c483312c3a0c840988137027a342a1a1c3210662054c18a880b29565204926818e83e7488414082dd03e6161495841f38502322c1d982dd093a321c1dd83b3256222cc2d080cb29de07ca1a0c681206e4a32140c6df017a02ac8e38281158e139456142818dbe02f405591c70412161c0a58281222221443d1810906821394270869f10c218c430e9367251a09d481b94f717fa43645f24341a22221443d18209170e2184318861d04ea53dc56f42818dbe02f405591c702122cec2728b18817b582c10440ab815602f2125cae919ba18bc56e8ac529ee23c413a9345164508ee888884f0d7e1bbc140854515d233745728acd06ae092a113caef0dea089a05ec109017a08ec8888abf10a221b43d1853106822ea43218415178d0d060848abf10da14c4888884f06c24e5419c86431b8a494c78183411082232c4c4816722510d0656e852f142d0a0654e860117f6210451f40bd8476389455f911110c221b4428885908a21e8c3dc8281198e32e43178cbf02ba2b7456282bb058202f4a99884485032ba41048ae5159a092e888884f0f2e21443d1886110da114433a86bf0bfe23c416994f705fe092c892423b9a0a08ec6708dab1bc2332436186e110b21ee4427879710a220449ca92210722167c5778d6704ce54d211dcaef0dea3414113c545026b1b0c56b40ab8156042409a8209157e218443686310a62551c0a58a7f1bca0c1484280d7094a1002055c109026a02ac0ae8aef15ae08242ff86c305a61b84428884f0f461e5c55f80bd06820d0c17f8e3b0eb643bc11340ab841249bc4c9814b0b0e02ac1b08339210a54bc8ad83fd17d228c486294eb211a06a44904135a72a0824937810916ba264c0a583bb07660d841fb833922b604d44ec823b05020ff45f48011218a42345a64469a9ce47b2200c1a90a290ff6a818f8087ef0ce417b43978d0e2fa21a6c68b2c524ec45d24305aa8e4a3414180db17a50a2653f828883e7030406680cf265643346ed4109810604241a681f305f6096416e858f0bbe51ac76e815306624e541cb830520710e5e32b85df2c3a0c8409b80c129de1fa4a6e434d821207cc04182fb02a60964198834d072e0c14123439781060b740f9810905f60cc40a9839704b2163cb0e8321026e030432a9051031d0d3604182dd03e6042417d8153072e0cc4964834d009e183c32a9578872f45142a485da869b161417d825905ba163c9ca86d72c3a0c842d581370b9216bc8a28727244907ce0418109272a30e4014882d154504f611a8637019a097a084c083069a04f4084946b05ba0e342e192b113f1042614e83fd13c2020c164834d027a096c332846904320e5c026805307ee006408481f287ef0ff41cb805301060b741a6858f027a40a4ae8805b271211a4246439781060d3409e83fd072e1b5c652813f0baa54521cbc083059204f41fe834d04b20b742c792b11b7227642e18219012a024c45d889b11be0b0c3f24367a53627e209ec469069a0e5c4fc80830dae0b74763849d239204f41b3439781060fdc041834d05ba4ac42c8858f253604f44ec80c129de43341788be8869b0e5c1a6846d21661002236c34d072e11b43a994cb080111b6041834d072e4a5c1868401a42a27e21a6c39701061b5c16e92b1093a08d41a7834c872f0ff417a8401072e0ff417891db0bf258d21cbc0831b720ff409e813505ba0e5c95844698a9e020a200c3f701050ff6041929b07ef153c4fc43d990aa1a2a1b3c36728c10e3632b838d1d0d0e9660783f7183d0e5e31b8395910e23921b8c5f90d150d7602e9038869f174ca21434da9961c421a5d4ef1bb50b7e1648dda858b06ac0d884d684fb25246f182671be508be7878b02826f04c409b803283d309f475c419598a631dc1fb8c6081071b5404185530e261c240f492c081070654041854d045e082416293270f3e177c2988349272a1d84a508aa71a322f2c58e8c22845f020c36a83fd092a08bc1569344832b0a7404182c528d606544fc42c59b7608be04186d507fa125432882a7055a551c2fc9544832b020c6dc822f053a0652117c0190182032c0668197113e1954866820906720d7c48f890b11ea363c4494195810636e40ca93270f3e188c2ac835f055a4d14104898323fe0b120cac49d0daa55740418ab71b720ce410c8395032a0824612822f145a08646448f1b03362d12117cbf518562dfc52882011d19065636a83fd092a19441538a470d1502f636182d31155020e1a58083017a21241048d4106ba391c55c8c7b1ab61ae487181c51aa502f604180bd17be30c455c8c7b038a08ba05ec34b017a161436a82090cba2494aa382df0bd102f6041834b032a)) (q (ReplayFast.packedGroup 6 0x1c4c63288fd18410d0e37088510f462d3c57743238dbe020c2cc8a3106a2190a13bc6b917122e3c5b78a330c56236a0dec5990645012602486ef0dbe020c2cc8bd70dc221440a78597037a365c13b835524f628ac210867e84ef16642048322837b0d0c10440498b32165c02486090aba1bbc36f808317ae1b8442c87b9109e40742fa814f04120d842028a070cd60d54a3690a5270238a493d8ffd089a18c414a833903a203bc033859502ba3eac37b8cfb11ae099c13b91c31f1206f41798eda8cd719ac2cc83230df629044438ace8c1319ac37786df010616645eb859719ae2b04370884f203a08242a28beb0c1119ae0a782090b321b7c041834386861abc945853110da1b7c0418abe8b3319d4104814f0cd616349a2882104ea19b434b8275041216342d986df0106166409a86e110a21e8c56b901915dd166610485ff2222213c42c901d0f721664a36823b06aa42949c0829506de11440e8864901de1eb445a88b70e9d1a5e36f8083160a444442887a30b3253dc56c466d8b1a193c24284730d1d19ae36f808317ae1b843368697109e1e5c2cc866b16c21b7c0418f1f15dd19ae33685990dbe020c5eb86e10d2e21643dc884f203a165c2fc8675041217fc0a78355214a4e04a36912908a207443188295057203bc33594bb0b2a1c0446b86490f5a23543a747018dbe020c1b086f79ffa16dc7d545958b2a098234bcaf109d62be2336c5970dbe17e40a78209090a4ef4833921700922cd4862866d0bcd190ea9b8b7d17022ddc31586bf10c918265828ad92b6a167e2c6823a8b332b2c2afc4eb158514be37b86fb18c9100e31884028a3b127c203878118ae0e440168cff0b31145e3dd91a08813222c29484088843108428e85231445108659e85291441102628e8a3a864738943158ad284974d9c9458631291908ee88888510f462284a6794f6829f1b7c2cb8083015608f40a7823b04961c445548bad189e157c58f424b8b2e092a11dc0ab047a0c8c104814f0dbe04242108ae90e22145c5d88a8904761b0c29186e119de214440884088a2f02ac11e842115d21c44104911110a220444118643081308f42cf839117fe1b7c204849f1b5e1c049538d7b20f201242fe870e8843053c055823d0646082436f8109049610845d88a8904ee331429193c719de34049848a56884302ac11e91111c4a2144408859f05ea0e4434b92a70c85092e36f81091ca2444442887a3049508ee5d88cc904ed053e05586df0212053c317823d04761c445d78de11b561b0c1618420847718bc11e911110a220442cf839b0091053e055814f05ea4a6a0a7c675029e1b7c0848cc90475053e31780ab047a4f1c10485ff22222144408859f07420e6c4f28a29125224b49178517172d02ae36f813d029e0c246288a81015633c4100810919fa44d460640ab861204f40a780ab0a5e182466f452f81560c2409e814f030213a44f4430986121c2409e814f0a5e2a748138cf48e13053c09e8bfb061214be36f81091c4a2d6a055c6df027a053c46980aa861304f4184852f0c130b7436e8ae68613182436f81090612053c09e8a2516922d6c100913515c918260a7813d0a5e060458d84e9133114be36f89150155107e4788bee861304f40a78afa83030c5418482b105f5053e36f810903022874595841f0a5e053c64581811c4a2bcc56e913503f6212220fc6df0212060409e8a1d1a0a18ac313841e88db1adc3d887b308da20aa297c52f14f61b7c08486091c4a346a304c6df021204f46828609222221643dc852f030232e456e908b19a914be0c0814f0a5e1c2409e8cdc8a5f06040a7852f0e131b7c084869719ce332460886f50a8a13a49e8830b13d91a5e4118e248c13060450e452f8bfe060450e86df021204f4682862b083f32e488888590f72213c80e813d0dbe2b7457488c511860d4489a9363224621840ff81f705720aec31884510e9e1eb432485b306e106de0fd9134830306dc20f852f0dbe0424517814f22222144408852f05ba18bc3218609030216642bc8ba30db6289a304c39b1435107e0db862f083e0e4491044218c5e4bcc21092fa847718bc712841f07422cea0dbc8230c5e3894384841e829f1a5c304823b10ea1b0c370885110b21e8c3dc86df01061c9c1aa886706de06dc0a748758dbe020c51b8bb11752248c888870110b22dcc43a89a884771b7c084869704761c9e4a186df015508ee712911110a21e8c09e823a8c131a5c5c2872718aa4444449884f18962f9c30448939972389234bc6970a5e219e36f889b01551a5e31786df1c4a020c113455984ea4ce228bc6b70dde3aec1aa903503ee07fc2ac8867052a114428b441f8d6e107c34c869711d5221e88888570e5220742bd818127e60f7c6c5486f9b4e4a9a424c9730a5e264232ec65d2289208e4c088228613202c18447098b2e1c2241bc2dd199d20660178c9c85c7164417144a189423bb2405d52502111fe63788c0489f71bd427d47e581e244c23cfc0db24d51dde24e8f608e4f1b7c08447139a962aec46d8c328e230c8c5a585448e130e841cd8e5e8daf0e842cf46d3ac2a0f3211dc24b047519fe35b8e2529f220aa33dc01d04c1195e43e849f257a394c5b842cb82ae0b2a2a1c0e71de510262a184092501195631895408777582c0a58c910775194e24e88188ca3) (ReplayFast.packedGroup 6 0x14942258f9f085640dc4a9886709f215042c68f29091a17843d385eb27ae3ad2292c37f018203545f4810b0f561492162c1011bba04147a58171020e3e4414a806101f639a404580df018a3e8c2b1845103a2470ca2581b509f20b14794416b9e9637744df816b234a3ad2383c9ef040225f230fc7df0ef203ac2b4820d058639aa1abc40706ae211431888af0c3e14c413a8707224253da42dd02b18991b2636483550c724fd2422c6c706ae1c1443887a329ee216c42248b3890e04f2455ceb11b3e09a476041fd83fa2c9a44fc5b9065919562998f350caa2cc244dc6ef217d224e07491c29117169c1de488789a6136c25491868e131b24384487593822854a3489d28e131b145f145f58bea1c2235bc6b70bd6056c583911285671724159931a90cf143cab74865a8a2027a400c45713c51aae3608b252771190604791fc8c0b18141f483e51ba118167b783f11b9d17d61f883e91ff5179632083fa8bb713fc40045a9836a39ea25ec02b0bca129a1e9c13b07a612f22b9d5732a8d0bfe36382ff290a1c1a288c35115b512568288321010d104e177813c881b0b247c8440ba23251b21e9c6ab25550e3684f8afa864b37641f883e51bad069e35986ab0bb5064e07e924c82b71b84888815a830f33646238351180d056e3608ccc824b06144c340d9813212549bd81250826103406480d907a5049624a869126f603441c68099024a2424288815b030e4f4c2c2805d0c9a42d4a74840f08be25520c3c18726f65354a70840e830f056c990812501a20e34484849501321a24897845f266a19cc2d491b320a644bc97e93090326090c20595a9034e046c06e82ef02060c940c3934f134617d20adc4950b564cd4344412582b616ac04c8125095614520add37b0d5e161ca108514828718140ad41258a1e142c0a1849501321a2499a85a90702017435e82f5090e133c09240d1892a1a44344912f08be4cd42d48bd326aa143c0688572892b1254332422d8d6a08b409086628ccb4e7c4a993ea892b114c9038bd30b0e588495482f524dd0e3624a838c88770e3c2d790b1249e1a3a1c7d18d20a61a3a1c6c38d07020e3c2d485f102110e36207942108be1c52170c0f72759065e6658cd90c7e33420b1c43b032e19948eb90ff02c60b84189826707191e8636e8ecc8ebf044c8a888168ccb057491d815d02da476c764443b82ba05b48ed8ed4871b05b475b42e182da3ab20fec15d14c232140fe8c66832f0574043907f23b6031400d815b02c7059c0b68e88800b21240028109032e560400a80b5066e4a6c0e2899709be0b8205ad05d0211001608481972b02212414e8005016a4172002c6cb156e199400a815d23262a9483f808722b610ec00d801f018a1e8407e840d02b642542e38005143a2a140b1875e832f17bc1c640b585ce057408495810d96212400a929b038a199414e82190e26065c694802d00361a5c9a58a930b824dfc05a8e129093366c084453f86664a5a182c53f060920ee0b381691ba5208e262907290431afc2a247f99aba488c344479fa3c21e7c84145218a421fe2201c48508061a3a3fec57b0b791fa626384cf04591eae26584c50459175e211904d0bad1e8606380c506bd1e0621f841920411c9e3ac87c7089a58dc4a34721807a01ecaf580e91e9d1c3e387898c8e273a14389816302da368a389ce851b0a3622387c2c313391c2670483e51c191c06862868325aa425237ecd9302de058c6d6469d82c605bc6da4697803629f233fcf891c1e09b47e8466d818a4942335c05b0dc616846524657818e47ea219c087018e0314219464387ca37d230acd3b2af64252304d03f03fa07ec61e45f5934e276c4e289bd0f4225e22ccc0dd22de078c49a44c19f3a11347d142cba19a223c26042318462016412182cb0be508c616e82f7048609141658826816b02d42464005800a395c1ef82311e4608c447f8e9a8b2b00141f08e5685971abc2c486dd0b720b2c01943238dba0c8a1d9cc9508de0ecc25d458f99621c1229fd02b0c2a14fc6ea452fa57a195c2c7452580ba00ca28ec22900ed12262c6902916411086244843a88130ec41dc85b8880b392490c906687a70f4c344408386a214cc041819b0ff90dce36d8ab4847708ec597852d14450d1e27684df13910d0e609848c86470b94a88423981ba0f4c9d0823884ef1c8495f424b8dde323211dc52511dd089eafa88dc837b441c6ab4075ac22170c03a414f80321fa206bc0d701b219ca09ac58d1041034608181a08107066c73240498dbe020c0de80d1026a0122068c6df010606f42cc86b92a6e03440a786c30dc2214442c87a30f72089c31584051055089e6198cb72141053e0de86df010654dc0688599041217fc35c8be111ee29145c08bc90c560b0c0cd85230dfa11b441d837306da4ad42a287110f560a840ff81cf088a1a7411f834681a3166436f808317261b0c1a140498dbe020c2cc86e110a21e8c408814f041201242c680d104ea06f4297851d290e2b5c5828b4f14a614b411341bd84960824024858d0b32165c0de823b19d2342471241bd8496444442c87b910a216640de82770646443c520424b841201242c6814f094a092a202cbeb221d0d0e63e8a6518c618ac43240498dbe020c024859917ae1b8442c87b910a208240a786b9160a14bc56b83432a6e))) (q (q (ReplayFast.packedGroup 6 0x6946ee80ff1f220a3c7c781e90fc61f84870873b08fa55447cf45259e5213e40d88efa88fb03ec7d080c70c2e11e4020828b1ee511e620b8423222e0e047cd41e986be03ec7d080df08ea11ec20b841b0cea3e942928f9e834b074407d8fa108860d7c06f80c9028e1f8c4018475082e106c2118f9f1f36412c5e94147806e0d7c399915e80df019c07d8fa108860d7c06f8fa700de3e440818f4b034a3e7c1bd841b08ea051c3f187e108f21f542f241a59f4e01bc7c880ff02063d2c033835f01f63e840f4847d203e1f8c3ef84790ffe191c0d2447d80de3e440818f4b03a203ec7d0844306be037c064863b0c7a175c7cd84790fc6200c23a853b082e13e45e9447986be4384a6f41e99bba00dc7a5808b01f63e841af800d0e5e457a037c08b00ce03ec7d0844306be037c14a80f30fbe2034037909b03b63e643f48f28801f02e47ce80671f460d7c07d8fa101f203dc7c88f4b001e3e7c04881e91f4e0a5433b87e483d33e7c1bd80f71e9603e47c880f51bba019c07d8fa11f46110c1af80df0c6207a47cd8f0b082e11d40a387e105261f547cc950f247a3ca20f4c03d0f0210643f187e1028e09b43e087d5051e0ea40f48f94801f03dc7a581d101f23e4403380fb1f42110c1af80df08f211d423d80f3082e19d47d28fa70a4a3e3c147921b001e438423e4525a22e3afc2e28962801f03e47c8806701be032400783770e8e3e6c8778057020d11f61af80fb1f42110c1e6447981ee3d2c03380fb1f42110c1af87e30fbe438423e800d001e0f3205ccfa308f214947cf80b91cd211f607a80f91f220a541478fa71f1e38e45f440b99f4611e42928f9f01f63e8422180b90e7a1d0c39987e708fe3e4408180ff0aae377205ccfa308f214947cf8387018202e46ee80ff01fa3e447a58295051e3e9c7c791170c2e105c83e80411b063dcc75a95a90456330205cc5251f3e11f47c88103017111f61c38295051e3e9c7c79117082e213205cc5251f3e02e407d8fa108860d7c06f85570e5e1cdc3ff87e708ea105c23e45579e9600dc1af915e8a4b03ec7d0844306be155c3f187e10e661f043ea873b0a4a3e4407c810301fe39a47a58ddd006e457a292c0fb1f420a4c14a828f1f323e9c7c786711cd2106c0208f7304561f4c7cd81c900ba52546ee80fd0ba214947a547d39b4213e427f8e5d1e51174606480c106fe00cc1ee90790ba2520a338c0f51bba3e947d3835f01f63e840e48f9b007a10641bc8f95075209b40f4455786be03ec7d080df08ea106c20c8e691f3603e47c8829511a511e607d8fa11f46110c1af84791cd203d407c80f71bba3e442ab80f308fe3e9c7d28f9f03921e047cd45579bba3d2c07d8fa106be037c0b8855688ff0d7c07d8fa101be11d420b847e8aaf01843f187df0e660034000807a88ff41241af80fb1f42037c23d80f30cea3e9c7d285c7266a155c338447981f63e847d1844306be037c04584791df6018c0ed847e88f3022c07d8fa11f46110c06f80c9018e030423c8f4b01fa4d346ee8f9100c2232c84d806f1e521f4c7cc48d39f4e07247d248cb86be03ec7d080df0fbe11d4079949508463e9c0e48f9a916b377401b80fb1f420d7c2a144799f46074404580fb1f42110c1af80df08f211fe406944b0fbe13e423a8417083611fa23cc1f506be03ec2ba892e86bf03ec7d080c907e20fac1f28ddd1f363e747d280ff01ea03f41bf81c91f2239a47a58fa70cee15a414a84791f460d7c0e89073116a13240318efa88f303ec7d083f11bba03fc7c883e51f3a3e941f58f9b03923e9c14a844501fa3d2c2b480f51cd2022c33b80df018a133477d806302ce073423c83c12386106c462ceb5118706fc7cf435f81f63e841f58f9b07e2377402883e51f3a0dfc06085b901fa3d2c2b48fa5039215d41af8f9924c62de245ac0fb1f42110c04580df08f2512c20b841b09f211fe8248f9e878306ec8648a9a86bf031406380c10b720d7a162c22d17d1041e1c09117081e0f047c785ff0b4e4b1c7b940fb81be03ec0808e691bba00dc1628fa708fe041c422807a820f0b147d381011bba211408348afa4fa3ca2422c3ef07d23e6c246cfa503923e72083c1051e96211408341bf836a39c47944107820e03ec73481011bba0b147d3847f1cb21cd43bf81051e9635bc6b89497082e119c3408b15091a18b42ae9189037e23b223fc1011bba04140b88f4a858b0b147cd81071f220a540808ddd00c203ec7348037011604147a580df07de457c397847f1f4611440e8880c88ff040407d8e69020a3d2c1628f9b1bba00dc1f7915f0e621cec23f8f29036a027223fc72f020e3e4414a81011bba018407d8e69011604147a580df08fe38fc4068f99039a1fa63e98efa88ff041c08080fb1cd204147a58be90e621cec06480c5018e0304227844b1f3a3e7c1c3896110d6143c20b847f1b062ed495d90791d6a13147a285c12906205a162c1071f220a540808ddd00c203ec7348037011604147a580df058a3e7422783e922be1cbc3e38e3f101a3e640e881cb039a3e8c7948efb17d2046c0808105018222bc91686dd06361fa433c48af8236030426784c7079a0dd440b4845839607343d3cf2924a63bea292cd831d690b16064837f20f241140838f91052a18c40808ddd01f639a404581051e9605c416284cd1df6) (ReplayFast.packedGroup 6 0x41e000800d0d661454336800c81e7108ca2a91a880df06ec0d2400f8f1a3ca2000c00d01f63e840078f9b000203cc6ee95eb0e5e1cdc3e387590f761f9caaa8f9d099a3bec0378e3b1f323ca4af781211d6a041c7a5853509f2143c6d08f9e820f15a43c0911b1f3d03ce000800f1f36003407d8fa101be031407a80fd01e639a47a58f9d099a3bec2b481cd07823ad4083873d0eba38ec9288f28820f03ec7d091a9036a03de6de8f288003000407e8f4b01e6082c7ce40f3801e3e6c07a8e69008603ec7d084232aaa1f243ea873b020d00060ae800f1f36003407d8fa11bba03cc7ce844101ee0474906831b11223e640008e6881ef3774079800d0d5a3aba079c4cd149d003e07d8fa1001e1114220848d1f4d00ee11b8282801f003c00680f31bba00ec0b88a4f02de3d2c18d87831d6903ce00686ad0d660d7c07d8fa1018203fc07e80511f223d2c2b480f309b20dfc2dc94c7216e16cc37f870d0c963e9a079c0fd1e9603d4734800d0d5a1acc1af831b023a13347bd81751d6a06ec50d403b801e00341af80fb1f42377401d8f4b0ad203cc77d831b099a3e7490487ef09ee1b7c08490b681e703ec7d0803b1e9615a41a4835f01be35bc6b881cd00de1d8c3ae87e70fe21df4735847509e60834316852b2a5901be01d8f4b001a3f9471d82f923763ca201dc00d06be032406280c70a0239a479d872f0eb200ec77d8e3b171a3ca201dc00d0636047490682130435003e00686b10d5a1acc1af80c9018e03047cc80011cd2003c7a580fd0a0a37747c88293007607540ec8f291df613347ce806f1e761cbc3e39551058a3e7a037c16f24863ad201dcddd00c2022c006835f01be20343978be91e7605bc1768eb4801f3e640078ddd00a2003c6ee80ff1f220dac14981cf000239a4045800d06be03ec7d080c5018215a401d815d02da059c75a8efb099a46947ce85b900ce0dd4369403b8116243c501400f839e0004734808b06be03ec7d080df00c200dc2b48171001e457c39787350eb220343bf83531c7a4c3c3d3400186be03ec7d080df01ea03e407b8ddd1f223d2c1b581cf001e00040a1400f8ad205c487e915e801b0d7c07d8fa101be00340888ddd001e39a407c80f71f223d2c2b4817100de3e6c1c1803b01e6457c7cc873506d6073cac64383888a110421f8fa71f3a3e7c26284cb085e4cda079c00f1cd201bc7cd80570222377407b8f4b02e203ec7d0856901f23e44006835f01be00ec8af963d0e6e19d433b87e71f4e3e9423a91bf082e0e0c47c403b80de3e6c0078e6901ee3d2c0888ddd001a03ec7d080c1007200ec75a8f7301e63e9c23c8f9d0f9e3bec26784c70ebd11e60378f9b001e39a407c81110392525a079c003000e00040888ddd001e39a407b8f4b02e203ec7d0856901f23e44006835f052a03cc06a87e31df6438426683cd1f39050e0b88061039e38fc30f406f822237740078e6901ee3d2c0b880fb1f4215a407c8f91001a0d7c03787210e6a1cdc3bf87e701e61e047d38f9f08fe02ec4dc836b1f321c3473790b6801f04446ee800d01f63e840a18f9b001e293c44884cd1f39003e00781111bba0d7c72c4143801e04446ee835f028639620dfc43f1f3d050e06080c9001a031c0a18f4b0a0a04446ee8a4f02de3ad408984cf098e454440b8be8801f105c00680fb1f42106c7cf84231f360e0406080c9018e050c7a585051f2204440078ddc828704446ee8037001a0d7c07d8fa10ad2457c0b887310e6a1cdc39d877f0fce38f479481bf1f3611e420b841b028511e61af80fb1f42037c0628d83013e11d475a843f118506fe0888ddd006e0d7c8af87370fce1cc439d80fb1f4215a400680c5084646a43c08d83118906960df8eb4822300341af80fb1f42037c06280f501fa39a47a58569034a3e6c2118111037606d475a8f29037e00947cf84f9087e145c6d0411181ea39a407d8fa1034a3e6c21181111f3a03f47a58569001a0d7c06f91a90e7e1d0c3bf87e708ea02ec8e9820b82ce07a62668efa834b04447ce800d01920dfc4118fa4822303d4734808b01fa3d2c07f8f91001a03ec7d080df018206947cd805103d2105c20d8f9f0702142cabf959710ce13e479481b50396082c0d1810b02223fcc2678efa8417110403385690ede1dac3b287e7017e1de47ee82bf041507a607d8fa1088203f47a5800d06be38c43f187e121c21f5439d8107000e0f32083c0f51cd203f47a58d831d6a037c062809f020e06d427c81d7804a3ca20d2c0fd1e9603d473480fb1f42108c71881478fc64384aaa4143ab323e7a083c0df018a360c04f8f97118902e62d38be880df03d46ee8f9d06be037c01e807b0e5e03ec7d087c72aa9003607d8fa11f461584006400fa92a49145f4400d9f4602e47ce800f1cd200347a580fd00de22d47cf406f81fa377403780fb1f42110c1af80df020e11d43f0873b1099041e0818f9101fa3774045806701f63e84221835f01be032406280c1082e108c23c93351f363e3c1c08bd3051e103c2ff81070f1e43bc3c987330e8e259c79d8be903ae3bec0ae805d1e52046c0a1410787024b1c7b9924529290036037808b00ce03ec7d0844306be037c06481d1034a003487287470fbe051c87784751bba105c20d842301fe3e7c7cd8f9100a2041c7d241a580de03ec7d0844306be)) (q (ReplayFast.packedGroup 6 0x1be0008173078e008c2ae803701023e840378efb09b615042a5856d004a3d2c0838f2880df028c03f809b00de10e2051c0370002146c73480f71f3e051c77d8e150145051e07b8f9f088e000428d8e6900fe3e6c20e83e1006e47bc8ae87cd09f241d471d89e11e5103de000851b1cd202047d083c70046157401b806f1df603dc260856d1e96041cae78f28820f43b471e406f81023e8403f8f9b07c2008c01b8e151bba3cec39787c72aae3e8c2b681ef2a9a3d2c03782c481ef01fc7cd83e10046157401b91ef0f9a41d44028e3b1e52045488d8fa303b60e0c29c408180fe3e6c1f080230aba110407c80e7028e11d203fc03701023e7403f8fa1232a39a407b8f9f020e028a07bc07f1f4202047ce90b11bba0fa403f8fa1216237741c0842b232a39a401b8f3b0e6a1fbc07b84af2a4d03de011855d006e13ca03fc0811f3a00dc000844107ca03dc3f187df0e6607547cf81d91cd23cec6ee807f221605fc77d8f4b039a075a0ecc42f0a3503de0408f9d01ee07641f284410046157410e8ddd01da11d420b9526843b119c0118001221605fc2bb41d987ca110400083811f3e07543f1835f0046157407683cd03b211d20eac3e52cb1051679d821c81ef3e741f284410046157400080f7070212847cf8f071cd2039c20d965c81ef12e42578f9d07ca110423380230aba00dc27987eb0fda1f1c3f195511f3e05142a080f6828b3d842ba40f788ba55bc5ec84171cd2039c23a40818102041c6ee40818102008c0a28fa1232203dc25c81d5090a56e409c41d5a08a115402d8001233212442f58fa4828b0754734837f0046042c20b841b1f3e1354824410b806e0fc472c4081806e00040858113022a3bec79481d3010239a40a287630fce0d7c1e6d1951f42000428d80230aba03b41f881be81030dfc0898efb022a3ca40e98119022e042c011855d006e05143ae90750efa1cd471e8f4b0102377479d83f107973e847d283c188aa41ca1c1c4f9035d0dae8588ddc86bf49346ee41bf882e10bc0df847486a73e841f88ddc863707343e581d70ef10b2e7d382951f210b1679480430046157401b83ef046e44cc1438f3b082e3e847cf873508a61dfc71e8f4b0ada1e0c36e8f7726aa412426942379e76038490742278ef20aec106421d83aa39a210dc28d01b906966ee80371e760692105d1951cd1076620d8e6883af1f1c3ac83cd002605120eac001217106d671e8172834b39a4a4b90f12c6903e6000841701f105ce85c8e68827317f47d24023804646445514133a4023772088c56325da457a05cc5fb0bf21a1c05c410780b6000482841038b4a58d207bc0f700b645841bf83bf000215fc45990b92c1e17b42f5822f081903de02d837f22c200a4013961b2c1637047d285ed05f608244724023806e008c7d08133020603dc7ce810706fe008c7d081431bba03b40888efb026600dc00085690ac23d2c7d181e51b7a3ca471d90750e6a3cecad18e691ee6024c3d58139042d041e0a18ddd00463e840888efb026612bc01b8f9b257a57ac397875902d615a4083416b806e57ac0a8c7350fde13ca0a1c001240104ce00083eb07e23e6c6ee805b20a104460118fa1000204441f583f11f36377425c8175059504460118fa101ee3e7401b84cd1f461584081c13b13b503de0118fa10002040c07b80231f42000477d81111bba013409d90cc822300dc90487cf20ea041e7a58e3b0a6a3ca207bc0231f4211041e38037000221f40838efb09b615542a880dd051a034c7a580811bba03b4a9980f6820f008c7d080010207040c2b485611e963e8c0f281730439040e0118fa107ca12bc01b89db09e605d43f792091bb903eeaaa80430846089a07cc4230a3639a2011c001004603e47cd80fb1f3e0de48e8949d1f463e74257803707c21c2c3bb8f4a81f7008c0008453091d03e6011800123a23e7402d8037287e195c3468f9f256639a401d90511bb9008e00084a100463e7422a922100b612e41da9079092647248288041872e58d2011d221006e10c42158e691f3e008c05181750e95008e2158f9f088e10c40118e69076a03e47a58067082e12bc0008efb01f601041f4888f1bb901067a58efb006e0004099818f231e493c7b98f9100821cf439c875d1c7e38ec4578f9881f70dec01b80150e1655448ae8fa30f9a13e422b855b20ea07ac71d8f2881f300dc9108431085639a47cf80810147377401dc3e922c63cea01bc00102ba00ec7a580370146377207ac0012301028e8c08a4e813f039cb1d809e8143108c3e2403b82e2377401bc15d001b021c000c0c5001a00dc0508e6901ea028c0508e6901ea377407c8f9100023e8c01b8f4b01f63e841af80df020600ec7c7410380c207442b28443011e0a3c7e287e50efe0f2a01dc00d018e00ea051c15d05ba05aa050c0011f4600dc7a580fb1f421594221835f01be028423a87e10e76028c0818eb5006e3d2c08380c5036a075a050c0fb1f42108c0508f9a820703ec7d080011f4600dc7a5856508860d7c06f803f037603cc7cd80a128aa027a050c10701f63e84064841708362f4c7cf403782061cf406280c70192140473480fd1bba00dc08380fb1f42037c91f815101423e6c7cf841717a5040e0818eb5018a031c06485011cd203f46ee835f0e6605bc79d4103801a0bb407e810317d1) (q (ReplayFast.packedGroup 6 0x117407080231d6a3e8405081c103565534838816b1df5026e1f9800d03423e8c0f28ddd01363ca428781ac81370e1c07080231d6a06e43378173028a3e6a006c0231d6a00dc05d81491f3612d4090809b001a3bec07d8f29022a3c8207dc0fb2a09048605d81491f36116c0118eb51f42028421181b91e5241a477d811b01ce110c0a3410b870e116c83c80fb2236489c85740fb870e116c83c92bb013200b400d81230242135c549886a8177008c7ce80bb1f3604cc7d083e5021502ee7ce81d31df6008c75a84b507c203ec05d41d380463ad401b800102f243340288f9b254258aa05dcf9d06ee008c75a84b503ea00fc01b8d6f1ae206d40e991e3017622120e9c4b5007e1f243e687bf0fde0e9c2798527084a15aa0dacefd20ee555a085cf9d00463ad401b8fa10142039c0dc81c11e5241a477d816b036a3e8c2b0810a836b143c22e850d20e105ae0118eb5006e1574085811b9f46143c8b8410b8882076c393810b0fbe1fac23d847509ee18b4712400d82f20032081c3f30342008c75a803f006e000407181d10376158c8f480a1040e105c099877d1f364384aab81031f39026e0118eb50002040c2158f9b096a105c1c3845b20f24aec04d83f3006e129408d8fa3244e4b040b584930aba06840da95f71e9506d60f3817921d506866ee80e1001d05ae7d180231d6a3e6c25a929b1c92423c9e989f917824a240248c9f1a320fbc2b18ddd02f23d2a08dc4f900463ad401b84cd0a1e3bec79481d31561040e1c3845b20921354247400f9f3e008c75a8ddd0072018401b81031f420fc42b0844300f658f439787350fde046c0078f9b096a05aa08dc7ff0f8e110c2b08f9f00463ad401b845b08be3e747d394df0b6a18e474884f309ee18ec370853706fa12cc84d9090801f040c7d085611bba0fc4221803700463ad401c807b0e6e1f9c23a84170e5e1d6477e8efb0e6a1fbc04c806100022f4c27c92a9001e0374146909b1e52046c1de94150cc60682007c0231d6a07840f3800f1e95040e6ee800108a6040c24780231d6a00e401b8001082e10b42158e691f360fbc11b81bb03723d2c0a8d2771e51040e6ee80370206105c216842b1cd23e6c1f78e5882073774011800102a240dc95481030bb105462ae80231d6a00e401b8f9b07de12d40a8807a820704e4b108103077906be0118eb5007200dc22984551f3e3e741f481a5a2c601ea09cc397004601742d38139090a0ef489f91cb058d04e62d390550271068e15193b0814302846ee803706a6218a0d0c13d09ed02860a48fa11f360fac7d08f9b006e008c75a8013a3521cf43aa80e7096a46f400980a082e7008c75a803f006e3cec11b841710ce050e0a18f28813f110421183df013d0526000924c828b00040a4924d028905261c0845b20f24aec011800102924e74119858d045a05cc7d085d9274605fe94d83bc82e7119c0118353253601441df4149800210ac9268352828f022c0118eb5006e000408681db0e9236fc146875b03421cec6c18f4a828b37740a2814708560d4a0a3d2c12091051600083f11f4240dc215850f26aa52720a1c7310e76008c75a81b9013904ae0118eb5021a06ec01f803702562a6a08cc0231d6a06cc0878037023246f46ee81331f350086000868d08a6008c75a8769230a00847c8853d054e26ea010c0231d6a043c0e58769034613e4000868d02863e9c01b81111f320ab40108f9d070e41f496e858d244500860e5808d00ce113c0104143806e0aa415a8f9102223e62099c38100a2380208cc0231d6a072c3d48fa1022e03a4aa7866f1f463e6c26690371f3a13e41f4878c822f072c0118eb5021e3bec08b8ddd01d23a3c33787691f36068c27c9036822f07d4011818b1df63ad408780370e963e6c8de811582661d42088c0ef22cd042e0868d87128d041eaab9431237903e634890530b5503de20b841b077e015c734407f80463ad401b81ef03ca07ac77d8f4b1e5206cc3e5406fa20e39a201ed5eb228e1e02017cddd2bd61cc48608f7c8047000403f8f9b005e3bec0118fa101f2488470a810a804701fc0119221005e3bec03f8f9b1c2a37741f780f6804701bc7ce8455005e3bec03f8f9b0046157401b87350fde00f49108e151bba0fbc27b8fa5005e3bec011806f1f3a1324266919120e60bb40559279027a04e201ec7310f7e1cbc0378f9d08aa00bc77d807f1f3600dc000801f06ea0e1c1c48f9f0976385410f8ddd1e9601841f780e91f4a00f428d8491233e39a43408f91083a0a1c7d38295186e07dc930403d80fe3e6c0178efb004612ec70a8ddd007a0fbc20b92910752165c82b40a3a4a63ca2017c06f1f3a00dc051802f022e046408a8f29020e04440a28fa10782050c0d241458222377405181151e5201fc7cd80372bd6050e39781338eb238ea088c0a3000204c488541078232045c017806f1f3a01fc7cd83eb0795028e03f8f9b0002028c1f781328147028c79481070222050c6ee41119e9601fc7cd80230aba00dc00080810e6a1dfc0da410b9bba042c0b9410781463ca401b80011c7641d439a80f72256377207bc0370289028e9218dbd1f46076c0a0807f1f36008c2ae803700023d2c9008ddd031e00f404081110e5e1cd43ac87ef029213cc17c84af041204fc0d784ad00b202aa040c03d22bd01be037807f2441) (ReplayFast.packedGroup 6 0x1860068f9f006e00ea028c1150097105c0068f9f00123d2c20d84191cd2390c7cd4009801202ea01fc05700020292005c41d10fd00260118eb5001a3e7c004800b1f36014479480910892074402580811bba494c01f4051821e06cc27f87911dce3bd2025c00b009637747cd81f500463ad401b8191096a0fbc26189d68097012c77d80231d6a014408780a280a3012c77d80511f22414c7b980b70162002c7cd800903a200347cf80231d6a00dc00080611f1e0a6414d82251f323e9c6be918b1b1a1dfc04a80930aba393c103406180963bec0288f91051a002c7cd800900463ad401b809700c23e9c1508f9903da21747ce810700463ad40dd806e80c300347cf80090892008c75a80ad1b1a079c2ae8f290366176a028c00105260a3c14a8f991f1e3e9c04b918a8097008c75a8a9b00963774095806e809741d439a875d0efa02c414680231d6a002c7cd80470012074401b800100e201ec74a8fa508aa00bc249855d041a0aec025402f8d0e1a04165400b8012008c75a800b005e3bec086805101623872028c009005e3bec0118eb5021a00347cf844903a2024401b874901aa03a47c8924f1bb900be00590b11bba00bc794809503ce03a4030800d1f3e002422481d1012200dc0008563035e086c449404ba2763e42017cddd01d2008c75a8061001600347cf800908920744048803709fe3bd43b58765017e1de4146820505764ec47c8400b80463ad40dd820a801307d40068f9f00463ad47d18009088e112c7ce8fa7005e002c6ee803922be1cbc3ac84cd15363bea005c1f51f4600347cf8009088e3e7421f8fa10046002c7cd84cd007f008c75a84b503ea00347cf80371df6062c086919301f639a2017c023000221146ee8fa51b02133400f818b2199002e025874a80133e8c0fa80091f4e002c4228ddd007e3e8401780a11cd100fe0048fa7001621146ee803f21623e6a01fc0091f4e002c4228ddd1f460f847ce91071cd213340958efa801700247d3800b1f32073c7d1800d1f3e02440118eb5000201446ee803901d2457c053873505321dfc417803f00fe07ac73485691e523e840d9866f232a3e6a028c0091f4e002c7cc8fa300020274078805105260a647c8882f0136597c7d2409b80463ad47d180091f4e00040058f99013a03c40288299105e07ac79481b303de3bec0fa80371f4200bc2b48e690636026a078cfa300ce3e7403181e8813b3e8c0fa802301e2038c0778fa11cd23e4404980ad03de296a028c0091f4e002c7cc81cf001a3e7c0488001101a1de401f90e91cd100fe0e780231d6a00dc0dd802f02223d247c8400980163e640e7800d1f3e02440118eb5054200247cd809d1cd200fc071802f00a20dac053c061014d01460118eb5013a39a4071800b1f320a840e78fa3001a3e7c04880511bba01841f490e51f3a3a3c0f44051813a39a40118eb501c600247cd800b1f320a840e78fa303ea00347cf809100020144866818b099a3e7403387470e7645ca04ec0091f363e8c0fa809d022e37740508114822f0fc408a409d80163e6415081cf001a3e7c04880231d6a02746ee8061007203a4053d0bb22bd02760048f9b00163e641508fa303ea008c04e8f9d00ce029c08ad1951f41029e0068f9f012200040788569014e402a04ec4cd14b500260058f990542073c0068f9f0122008c75a8037096a02046ee809d001203ec037410383623ca207dc41d1da502760068f9f0122002c7cc81cf054202046ee80231d6a441c73480e3083a57e43a3408180c20fbc07490bb0101002e7d1800d1f3e008c75a800103e202ec22b85031f1e02747cd8047096a0de40058ddd00c20fbc07480810e5e1cc439987bb0f7e0e9c20e8e690126128c7d38641202a072c0e685248017008c75a809d1f3612d47d1800d1f3e00dc000800b1f4e39b42518e69012a1074769810f1e51002e0118eb5013a3e6c0238fa303e2000405d84570a063e3c0fa800d1f3e0a6c005849b012a024c79489211cd221e420e8930801700347cf8f8f0c0e3e6c0118eb51f2246347b98225258e455c3ca8e690fb6002c20b8e1a813b02ec1b58fa303e2000405d84570a063e3c0068f9f0122008c75a803701d202741f488451f3a3e9c266829b29663bea04ec0231d6a00e405d915f0e621cec8ca8e690376027205dc00d1f3e008c75a803700023e8401780f10ad239a405d8ddd007200f41f8915f1f361cdc053c0570fce06fc05340bb805e01ba050c02307ca026e8c98f9d009713340c5402f80463ad40dd80a0804317bc739400f928e1d8c3e891ee801b008c75a800d1cd200842178f9b085a3e840078f29021e000405280231d6a00dc025802e8043003473480010151003e08d80211f42003473483f3220e3774076800e80430034734842d1d8500360118eb5006e00fc0068f4b01c606ec08180a11f46114c0108f290a1e40dc7cd84b52a9a3bec086812d1da6157420b89090daa440a010c00d1e96040c7d180231d6a06ec050810f0396045c0f780210eaa1e4408c8f9b0ef640dc3b38e8280431df4010400d806e00346ee809b1f3a0fa479d8143001a377401b809b1f3a0fa479d87350fde1cc43df872f0f8e0fcc0d08fa300463ad428780bb206e3e6c25a837723c60f4427a83ab089e1aaa05dc3f3001a06847d1850f1bba026c7ce83e903ca))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac34290dd195e525a068c06b1d4a46c405d8901042a078408482eb05ea0934914868b0142093c0088fda81770bbc03540a59c3202ea035c90101c24e8c09e8b5f0212029410881f5001a01ac2b7836501ba03a423080d081d32fe40c985f480d74e8c03580bfa446411405f406b814a15b4035817b09b501ae09e80a511ca00340fa93a302122d7c06e80e1042601ac828924d009a4ab206ec19719b2311cb198c0680d7120c109821101ba04244ac80e500d63c2415880b90d1503967eb83e91bf1038609e81090135035e36293f481a3531c82180bf871616ba05dc665202102de31f86c50c5214844538351183d029691480a481633f247c3826d1c0902b606680cf0ce50296052868f246e1d1410a81e303c2121455293a3015a0ce416e8c9314fe097c36e832e815b02b416e92a2815b098c5f440a5a7460424050c00d1986035c10a400dac16161c006848529fa02840fa80a520ce559c49f868f11f617c48ec86310a9a02b41da83b90762186c2d39279027a2d7c41b9481016202cc178821f1256198434f8cf681670fdca5f84c701361bf2058ca150d8a21d2056c0a1001a161c2d780a7a2f23922052c0a1001a161c24294fd21190286948800c813b04f458b400d814200348c68dfa801b0b6448080a10b0e582c2f9809d0a3a530406885a7048611a491082ef06c207cc00680a387aa37e2050c0a30b0e16bc2d580a10d020d04a5e84d48147161c2d782dd23e64ac43288a7f060902862c3809d0b5e240409e85ab05b2582c18c8bed06c253f42bb927108e6064c11c821306720ff204ed4e9127d01f67ed8f391eca3ee47e3807d1cf5026e5768b6d06a22c0a04bc22b00ff0a14a0192d880f731fc6aa8201157901be2c6827e80c342c407c4051821235a2025c6c1115216ea023cdfd1c09011631893f4808318ac1f783f1107100fe2f88d9a807b18cc161843480770d549fa40379bb62544017cfd31c4609b47c6402397da3f6a007c6c10e1100265f68f5a800300ec6ee80011f360fbc0008f9b0076003c0048f4b001a3e7c0118eb5006e4a8425a89d7031a1344017841d1cd2105c3748c9f05c20c22017c037004600049508eb51f3612d44eb803b031a0534b23800d1f3e00bc7d1844906f2377401c83a70f7a1eec1fc866709f242bc794402f80023e6c01d8ddd001e008c75a8037099a13140c684bf096a0fbc4eb4001805e3e840068f9f001e3e940e48fa7089600ec6ee83f100023e8c2b0803c800300ec01f800f00123d2c011800103ca13340c68216807f0104017800d007e10da020c55d007637740178fa1001a3e7c0078fa503923e9c22580231d6a00e401b80410cea58f2020c041001e3e940e48fa7004607241bf929b232245141ed90fb077a2a2c09e8d5e808300bc7d0800f1f4a07247d3837f001a3e7c0119043248e4a6c8c8914501ee43ec1de813d05024e8c62c8d06805f3e9401d800f0002115401791d102721242017c001001e57cc7348455001a3e7c7d281c91f4e112c0118eb5082e00bc77d84cd09923e8c94d851321f60104249855d0206043c0dc85da808300ec020402f8002003caf98e6908aa00347cf8fa503923e9c225803b1bba00247a580451f4615b401740458076377407080231d6a00e401b81db028e36fc794875b037257c201dc14900123d2c00680231d6a00dc7cd84b500763bec0bc90612326130c9238e6912fa06c40dc8f2880773e6c00090dd1ee601bc0118eb5021a018c25a800d1f3e0de40238091006e011401d871e808b00347cf8379083a008c75a84b5008e011411f83ac808b008c75a810d096a011c01b87c300771d5c097400f801e3e740048f4b001a3e7c0118eb5006e00ec7d0804520c237741f3803901da0692022c0091e96003c7ce855d03a600ec7d0800d1f3e3e742238ddd07ce00f201dc00f1f3a00247a5800d1f3e008c75a80370096157402281791bba00ec1f48e692aa246543e68f9b0fde4b6a025c0091e96003c0068f9f1f3a0dec0118eb5006e00048308ddd007200ec1f48e692aa202cc8ca87cd0f7e3e6c3f79549096a105c27a93ad061100f60048f4b001a3e7c0118eb5006e00e4076803d00f63e6c39b87e708ea105c20d8e431cd1011600480f51e95003e007800d1f3e3e74022875b0faa3e5c27c804b1f4613fc79480091e96077c0d6404b9f3a00347cf8efb001e0184aa880091e9642241f28fa0808b00347cf8f9d1df6003c1bd84470096008c75a810d00ce024401b80012c06251c71d95ef05f23e8c7948f9921ba3dcc022805107f61f5c38e8225059e3e3a028c001012a128c006805080c3008c75a810d001a3e7c1bd8447006e00043e487cd0faa41d41fd9603128e38ecaf782f91f463ca47cc8095094601461678e9280973bec7ce800d1f3e008c75a80371bba00e402580612aa1012e6ee83e91f3900be0048f4b006e0004040905b086200bc73480e12a660542007c0231d6a3bec086800d1f3e3e7422380091e9600dc000841700963e840288f9b083a39a470d8e95001e02047d140618f9a1f4483a87371c9a36fa028cefb00963e8420b8f9d00123d2c00080511cd201846ee80811f46076c03f80e5249e3e42040c56d293901fe0308ddd00463ad4086800d1f3e111c0338091006e00046df87490eba3e94927802f1f2212443ec84591f4d) (ReplayFast.packedGroup 6 0x5c477c40b58b4e4bda058d187023a4d2a020c5fd0bf2193c523403f8c32301c74e8cac800b042405a8333038a0424a928004807b35cc81a4015a8722c52002c109214641746cd803f0d96086400286150bee02c4070801505d244042d1804101cd0056084803f04320014058801501da366c2fb90a30c2a0b2401e86cb029610cc23180cd09c6588a070c1092146417401f82f302ee476c0794015807e0424851861520ba038424e8015097e0bcc0bb80f38592222201ec0e9016200fc0848d9b000a17dc851861520ba086459780ed019a2c546598c3d14da2e6c094803d04a232d474f82f3029503b601f81091b3617dc8b58109214641746cd86cb22b6168433580e78e26153c69440b181d2263c01f81091b3600142fb90a30c2a0864058915b22d6169c3028d6308c502c601f8109000a428c30a905d043202c4720804107ba0ba400f907f0592118a058c98f05921c3c7aa83e11ead010608486cb1c82416200ac03f0212366c2fb916b0b4220dca024005821241748518d9b007e1b2c2f68015000a265c076821905e60ba4880929b25ee039c02084df13ed010611e84710162358c1a384df058627c40208dc6816302c46e840e789be0392002c1091b3617b400a905d0432428c17880e7000903b6178800481cf04246cd85ed2146417436582f322021c4c694802d004e006c7ba8833019902c61f78f6c807f212401f854911d2451201fc109016a03b408480b5066e0864079803f066621242f7861501ce03dc231403f821202d419b88491dba00fc00a85ef0d96441c8ed907f22b6007c14e80b107ba1652079c109016a0cdc10c8333109217bc30a803f002a039c07980f501ee118c07080cc81ef042442480b506661c0207ac109016a0cdc4b940f3821202d4076c33701d303a407640f19e8e3d441338f58807f00fc08440ed92e63aa44c640e999c63b6450c40e785de02d2072c707139103868ad91db2541034635c91a2807b189401e40cd89da139c59740bf876a56e44b484c28177302411840a38c9e028a05cc76d195d02060828080816f164449b40b38d8e31ba058d17109b902b6405830a813f48844fc40438086027a054c7a30ab1029e34993f4814b17ac09a40a38b1a17bc1a640a19e0237dc0b08ed0812f35a41a88c7a80ff039c079406b882e0c2201bc2c328010036006806b006d017e38982f1044100de2a08570804753942d540179e7216a47b2400d801a01ac2b8400d80d615dc050800d00461a0405180ad002e029401180370d021a1c058805f0b5e02b40508901027a152400b80bf004600dc34086870a9612dc17382f1014e4a6c158941504c20604059899e80bf02b400b813d017e029401180370d021a1c2a586af0d5230fc05880a70626557201bc68109160284054890100d62a9481d90dd208210ec762817d027a01340d889211459008e24580ad1202152400680170a8e029401185890b160f74641807f0d16532401b90dd249a16c201bc5890d521abc01b85a505de091402f889f04122c5a03fc0231202003405680170b16320c03f854b096e122c05282a9017247ac05d82ef0b6242c41ff4023891602b44808549001a005c2a385ab012e008c34580b923d60bbc05d40238b5653242f982ef0045005e36c93d30b0a4e8c2f580a1016e4a6c4468016816f01742c283bf253a5054a5f84bc815b003405089010a9253bc06680ad0d161a3c05b88e4819b00ac00c93d311ca0efc6518208814b029406680290c620034480854929de1a2c2f5825f01a204f417582ef2c220cb405e40d192ca25c431f896a814b02940358576814b18c405280b912021a1c24d90c50906122c29e9159017602842a48369001a104403582ef05e245c49d185b116be164c05f924f1cc606140ca91e50ded02ee050800d082245c406840b9801a082405c813d1032320205cc5eb0b0a196442a40a58a96029205bc0a302790296318868b001a029409e82090b4617ca052c6310d1e12dc34585f1021248dc05085eb001a01ac5af8197154202e405282b1014602dc82884950cf502de2f881091a8e17ac05d82f1253629fc5d582610d760c54189871313d6285450780b713a502ee084895901ca16845f682dd0aa5028e2f8838f014502e62f585f12076028c05f40a5801a18c4345868f0be204242f5923716be065c05280a78d1617c4050868f096e48dc2f580a922e2003403580a705f61b7440c8aa501720c3c64082f10e26049205cc2b70f42131c0cc40a78d1602842f88109001a0d8419c82b7272a0bbc14440a58c6200042db8fc3014a43741338cf8814b02e44ac40a1a52201ae03580a50b4e029c05080a500d64504480800d01471a1c2d385a30bd6042417782eb05ea53ec26180bb12b2488ca1a8eef04120d840008bed01450286480810900d6029448080e10bd61a3c050800d015a090c12283b329f602ec052868f00d645042d382ef05d603a44bd40bb81762c5a074cd8125f215ba070c56f014a01ac8a085a324520bbc17582f5031a131cb3740bb833e1ada052c0a50ada1fdca778690814b003493c856f014a02ec0708809069224040fa88a5118e239445d846d06dd038605d8ea523d61a2a068c2cd1fda0e9461640bb81c2034405d950c81c302ec006890101c21c5401140dd81ba2d7a011c209004503862b780bb1d4a)) (q (ReplayFast.packedGroup 6 0x16c537853f22920c34a718ddb21ce2534411802a8087007c1bf800505ba1b7400e801900520f7419783290baa0ccc4a68a82804f1b7416e8005004e00a606d85df07b658ba013c4a906fe00c4a49801b004e1b7416e800507ba439c985832f295647ac0238dda8033006426494be8033054c00f801d02ae056401490e70dce0dfc1ee858d0b0a0b74357930b099a00c436e805507860ef4021801900ae031c929964b17aa27e202ac5850d5e516c1a58a9e80871b9c10a802b8ae227e2014c6af06fe41bc85183632b4a27e200ec01f06fe0074014802d0056164431b92bb07ba488c8e580c9112900ae01886dd05ba00ac26486b480631b7416e800522b6022413294ab161100ae015815d00520dfc16e80310086245c38183dc80870dfca0a86dd05ba00140ce86b50e8a583ca4081a68063017c015c029003a0dfc36e82dd00620f7412c832b065e00ac1884031805a00a400e837f0dba0b7400285df065e392c194806d0666267c958813d078500ae0168029003a0dfc36e82dd07ba096413c82fb06560f0c199899f0c1e04f200fc04300620b74015801f0716209a029c2dd0b96173c26495da8087010c026c331066648845414047894e161412340438dba00140239223008652ac00286dd2446010cb0880ed05ba01a49e0804d099216b402a8053252d01a636e922300860014b08845505ba173c12d930b21be16644008bf70dce15c404f404d8dba488c02180052c220b749e08e6f214e462c0f684c9224e0f0434582150ae20d0a023c6dd000a011c04480c907ba52ac021c2dd2546010c193404785ba0fb4023804d0b96173c2648e16809b360420a83dc808f428c1f686dd05ba00142fd85fd0b0a4b242e78e8b201e0b24b088465116608ba01ed5d516bd00960028360802f0b0c57b40138b0e4aec5ee8a8a8017011c95d928c800f35d401e4003a20e002c06280df020203fc07e8fef1f8e004c026815d00d205d40118f651e0a073403185691cf6000c00b8025021613e47f6843f0836001c3bd87e10e8e366415f9062800f1f5439d83f9000e4342001c1cd23ce1f2c001911e80d3002c026801301fa3d9408091071dae060c0c58e7b1dae45cc39f877f1fde1ea40e884cd1fe10136009800b01fa3d9407f8fc70192031c8838e7b20fe44048ed801d003e3e1476b83dd24261cf4133875d00022a6c12e8f05063a010e264930a8027002c07e8f6501fe3f1c0808fef01be441c73d8fe900ce1104009907f23b6456c01a8ed71fc6293463c81830086263c03f82bd03f1004e00581011fde110407e8f6501fe3f1c06f910702ba15a41f2801302ea3c1406981cd03ae089a009cf650ad23f1c73d8ed7030645cc39f87430efe1f9c05782c31fb9002e0439051249a01347f18ed700263fc40058fe906ee057425a83e1036a1c2c78281791ec9002e0098ff120a2013400d924d21ba021c8838fe31dae12d40ae8e7b001605e47828efd0eb61f548608f211e72077c857810b09f23fb420e837908920fe2005cfe31dae12d473d8f6503a2158c43f800b082e01ac7f690490dda4a9c59c4013a0a2013400d910700263b5c73d8183037207940d48f388027008c828804d1dae49347f190dd1f0a00d400f8019003a021c0ae80131fd21334a6386531e0a50740348063021a12d48de8a8f000229a43a8822307261c62009d051009a3b5c9268fe3006a006c00c801d010e441c73d837700263fbc0408f6501c6023c79c81eb215e446c27c8fed088e107443283f8811f441c73d808720a2007400c924d1fc6013476b80131fde02047b290dd02ba043c25a83e10dda3b4c0358a76810302041d795a6802749347f19051009a3b5c043815d220e39ec1ef8012811b080c597408b8d8e495a044d0dd0929008e084808910a21b8436088d72222008c473865d119e13ac45f4089800a22dc3d188b9011a023c1a288e68047008c0848209011a02440449267104a20a442988130ff6444437091750722488404581151296499427482530312225a045c109020e1384002895c81130234047800512da22e404481088047042445c8023011a023c002896d0113444442887a301ed008e0028109011a02440458023104a20a442987dd0ff64444370895f0d361b0446b808912820364811896f12ae10a419d895c811304240aa893d09ca252a011c005004604444734023821222e4002811711ae02340478023011203644af911110a21e8c1a2890281b304241048585274617ac32c8091011e0a2c7de8f2d27060362044c109000a0222011c109000a008c044c96f222221443d180f8804704241048005022e235c044808d0122039c2bc86990d421a8c37088510f461fd408c8dc3001a4e8c2f5823b004632a4283864d0956233208cc8b9011e257c99c890281cf001408b88d70122023c308863111a2042410480890b0a4e8c2f593d3004636a407341178122023c99e88e6822b0224416411182120244047860d2221042645c88e3078a00144738899011a022c44081fb021222c478e87b10ee6071c0e185230a5a049c46692a91191042685188e2820f00144a541038d722e2a07dc6b9261903e6046808f120e0d1448e40f7868a241207ac32513ce099c134864304f900261b0800881e72e5452e40e190760382076c4a905ca4c2c19140e78812169441340e19b6a) (q (ReplayFast.packedGroup 6 0x2ec21e802a8063001404a80930182032cb08891129de228c10a8ea080570b74014902905ee08a436e90a3000601b464085f917fe427402085c3005647cc9c44029a146000c00c82dd000a1b7417d8323064e263cb08802905ee320482794e3295617f4020914900562c5c019860a80530b7436e832705f6476c00282f529c62fa200fcf2f1f6e0cf47df40038032000c00f82ef0051007631586b91275000e01480190006263c018801d0086182c00c86e7162d010e833922905ba00149de9217277e0bbc30994e30aa500763738019162e0064014823d000600740068b0f0da2517c388819f1d7a057a00ed101131e0864304801d1ba60bcc0b78eaa806300643738003000a00c40068043160e589c58b8e2509e1010e00c80030062003401486e7003a0bcc2ee89f880631b9c014823d0032001458782db162e2c6400c92eb0afa2c4a015c019161e0b6c11e802b0e222c5a015cbff0032299c0cf40298dce0064001898f000a00a401582c9002a00c46ed8089128a4204a5580f10156061c0b1403185e20064001898f000a0c4c1868031030e3f42018c0ab21020282015c02905e20064001898f162e02ac840802b0626296410c922920cd00ae1788ddb24523bac0b688aa8053006400182dd252e007c8ed9635005600a464192b10ea500a600c801f00064a5c8ed963505ba1b6c12c8b170156007444e8029080900ae3578235069e320c34594ef0061000e0218019066200ac19a801f1916000c7018f852c6a09b46418fc7162e23043a082551e9a431421080aa80870064198802b05ba0cd400f961d02620c846458ecf06e6216c1718b170156053c3c28826803f0b2400f402b86620bd40a98c44803f00547e3401d931e08643048f648033006400e804c8033007400c801f12b1009e2fc800d0bf5007e00f9101009e0bea00fc2dd000a4a5c00f808923b605d4a5592a2803f007400c8958803b00740a98027003e006400e802b0b0a0b74964833302b2253426390eb13f100be26391088057161436d82dd000a4b248a8811f00560bdc2d38243090e494c41e82af01260304065961129de085403e402b897228f2013c01f0db6007400c82dd000a009c015802f252e016c089872509721ad403a8300805f007c01386db05ba0ccc2fe802f0b7e010c067805529c21a3c240817e8087006400f8027066617f416e86db22a200bc2df858d22b6010c20789530d1e48a494880e90c09010e00f8027066617f416e86db22a2010c1de8d91090a27e2021c02f0d5e572a017c01f0db6006400e8313004e0ccc2fe802b22b617a4340868301e900ae02e86db05ba02d438b93dd048d009e8ad8019135a007c00c801d0626178c013915b0bce1a14b184027803e006400e915b0db626b4189940b0d5e0c4c164945b1bb5007e00f80270bee456c00e802f00860b7c177802a80870b74189835d05ed00be00f80270bee456c00c82f11359009e00f915b004e00740158313059200bc2d28dda805f007c01392af0057007c8ad8019135a009e85185fa803f007416e801f00b6044c01580270b424ac409f402b803e456c0028019003a00ac16e85e7005e121489f91cb0dba010a017c005003200748ad802b05ba1b744e184b922b6179c00291510d6a4f5c21595c3207a4dd2015c11300b6003409f85e709720ed4a1f86dd09a6115ca4e855b018214ba00fd15b003a007c373802b001a0864017805701d23d9202bc31704861694373800d05ba4d941ca8678805f086416e82f7027a0c4c0798eea8057007c373915b00324a6c1de89f9090a179a00fc01f004f428c2fc401f8be200341b3401d803a456c00f8333004e00ac01785f90bf604f4006899f04320bc43894043a2a2010a02ac591070a010e4ec8724805f007c178801d22b6006416e8005005e48a4a7194e129de4314aed8da50c0a15dc074402f804e00ac00f8333003a456c002802f061a52ac8a48043133e28b458181fb08c5010e00294ab2292584409e80ab0bfa00cc074846280674efc251910c805f009c16e86db0056007c199801d22b60014aed8259205217242e184890d6a00bc3478953006602ac242821913f2010c389888280870edc2374033933e026c5b280791c22382c3038dea805f009c0158259003e0ccc00e85fd027a23945b88a828057009c00f801d22b6006416e800500561b6c05b9151006600bc021801d22b6009c16e801f00560064002802f2bb6096c9d885e68087010c03c869d1b3d010e002898b131a26841a8867e8067456c02d8f1113b20304065821501c2220a018c5d30d161a24a7090c51b4900be186802e8057009c00f801d00560c34002915b005f52ac8f58dda8057007c1788019003a456c2f38027003e0ccc00284db0f424a6c76290890e821c4ca21825f190601dc4cf82a50c4600ba013c2ef003f007416e8005003e1b6c9e0832904b258440138029a2a20bdc02d89d9194a00cc2c28696804f096436d82dd00da009c05d8696804f2dc421e401f85ba4a8c00e915b000a007c85185f9155e04f44cf94ab2292088200fc01d22b600644d6401d8dba392c19882dd06560ac400294ab290202240c7401985ba001400f837f0dba00c400e8019004e0cc4725832b2c220ac409b9506804f006400e801f00620dfc36e82dd000a009c01483dd00865844a5586790066) (ReplayFast.packedGroup 6 0x1b0c0028c75006231b49a282750dc221443d194f717dd00c601382f90092001420f8c74805f0be4024802714be0014361802f15ea14b463a86ef19ae1512017c2f90dbe001c9ca85fd13960ce48408290804f0be40248027000a2d6a013c02706aa0be410486c30dc22184436884f10b21e5c3dc836d052a11441aa85ff1e3a07440778029221e1922014c7ad100e00c401f806505f9009e1aa86df0b66102c15c802710c218c41b8402788160be4024838c80432f444ad82ff08a219240e8880700510056ab995d480270d448aa400f827a1b7c0038c2f001e009c00c82092c16090c12282e9008d003e00c8007185e003409e80050dbe0d8410481f3001e00bc0108015002500be0078fd6804302647eb92bb070e08cc2c282450db21af200ac65f0279003e003888b1faa0f7c1f18fd9231a37e2003c00f009a001c19b86e90d9a2c42003c00f2322263c00c8005001e001c3679099055609ec01082f105ce0054200869f06c21bf401791090b1a504a017c019009a310464c8c0114e22e7c09487708043001400c869f004200d4003898f003200141788361005e1bf201ac401000d00860028019001e1b3c0039099131e157455583610d3e00848c98aa520fe25140b18e611ed600d42a18f688043003c36782ab131e00842bc8eb28043003c003909922fa0134799827b00961aec0228be51802292401085ef03f60fd48aa404b80320014026800f193232845348af519362e5c01085ef03f649546b68eba808b005400c800506c2003c003909922fa013479986bb008a1264169804b025229c453c8a73004217bc363925d205900560078007213245f40268f33194e30ec53580210bde07ec58780151629012e16986bb1e66126402786c700961a9c0fa872b10f63172027c00518921dc453c404b85a63ccc36388470e461dd43d78db129862952022c019170628d45cc81fb02521eda010c6e5001d001e00c8af1000a001c58c4015a6b61ee407d4007800e2b0c3638355009e008458a82c3221e4f1401d87b1196a18c43d195d504ea53dc57140079586001c4c7820306aa013c1b787af203a00540108b150dd64e043188b130b1a496c022804b080e589a022c35506de1ebc80e93810c621ecc3cd87b1001e3ccc8aa80d10d2a2c3c84385ed049251c2010d08f001d001e5618355002a013c00783d3066e08ec0108b1505860b2400340159586013c00786cd06aa1b1c0298073195617b400a80450085014e007890101460b6a027cb11009b003c49c8af100322b0c0028b1904a21b1400c8ac306aa286c0fd895b05a62b6a025d1650a52277201cc0190411003e00c8b170412003c01c4033804e1a22007caf1162e001400c8033162a003400185eb02b621643dc800e8007006409a8002806700cc8888511161500e600c8760801300e435d8b390bd60034004813b16a228b4716853325522d1201cc5eb001a00e49fc8ecb154500e6377800d16a2438c516400f9586286c58c90c31619000e0068005009a013c0018c6b09d63122001c04f009a003c2c3962907b218c490380610006574c0018ac1000600145eb920724de08f42c3861b00a64ee473e82511de2218442782f3009609bc7d88de71d8207741ac87970d4616042c18067089a00e40758303021a008a029c8a117e1013e026800f0b0e58a41ec8631009e51e4001800d10c20d442af8ae2809f0014007926f0006574c5b08ad705de39f2026c00f0b0e58a41ec86310006574c480800516be01345b68003120200345a88a2d15aa55d4861404da4de24040018b9104a20bbc000400f9202000c1048b031202000c002820916be003cae9836117da01340278b6c809b18c437b86890d16068c026404f8e0a21cc3cd8dcd15d90026001800504320ce40798008809b003495d87f907ae47846548ded226d010e2c285730bc1008e01190ca8083008c06a403f8046259a018c0230e9d00ae01187468053008c3a6401f96d60b0c5824019803e0064578401f803e0ccc00c80290662263c002802b19a6334460184ef06a232d438d91348057007c1998019162e006401f8031057200ac58786271e66444435f882110a240941c8922100322c3c00f8333000617f411d8403033d00fe00c8033800a2c62018c019003e0cc44c78031084e448c5244031803e0ccc00c87b310a6444458b402b806200a400f83330006006400285eb162a00ac09e8c4719b2061c66882c30c4a18d412b402b8062161400c802a806300a400c801f0662263c1998003000a17e4013860901ba04f400c8003003e0ccc2fc85a3005723042f94029803e0bbc00c801f0666000c014809d0bf900a6015858d297e1b740148019003e0cc44c78003000a0b449a284c900a60ab4a5594e329020224444402b803e0cc419980030bf2009c1dd89f88053007c199800300520acc8149547008100a600c801f0666000c814809d0081007e014801f05620c7c00c800529565204044818f0442263a00fc019118200ac36e80292146000c16e92a3062a05640ab898f23b606a48148033003e0b24a709219115a369434191f32562187414f936b147a02ac01f8913150d007e0149029003200c45f28de9003e09b47bc8f81067a3c9a019c059190240e2018c0192146001458b8b19143606dc56d402b803200140159611062a00c2015c2dd05ee)))) (q (q (ReplayFast.packedGroup 6 0x2435d80012922163404980d100d90006377823b0012003435d885f0fe602fc362806d001e00042c38655002d003e3778597000200bc647400d80d601dc004804300521bbc0068d231096205441587b1000201cc002807f001e00ec036800100fe0e8446c80bf0122001433a80530136389ca619123018e07fc15d8267015a0354b03804b0d321a8c010403b8136438a006c07300520024006806a8073006403a400d8dde003402186bb10561ec4029806d0067422c03b4029800a0192004c009000a02e40518099001a0194029806d0b0e01ac065808301660184a5f804a80132a8c01d80090002189c034814f090a01cc05d9291018e00a42a68032805300e47a1802880770024057402785a61be41288e2f05fe1e6429884fd004d002601d800d000a0064004807100ae0224047804900ba20c403a40578106011403d8057236e016a041c07300a601b4041807680130014050800d00a601ac03680650096032c36382d30012034c4ad40718b0e005a01dc03b00e1013e04b804e814b14c42998026802f018400b403b8cea001403280a500d61894034801900964fc401d82750e5a014a00fc06100fa0d6c00f40d5879e01fa018c005121a00640508361272a031c19c803100f237e2069c251017d00d601a92b4805b18e405f401781262e7400b801f005a560a068c6ef10be1fcc32a8f350d8a0fcca4880be800f0f2400340cf87ca001a066c3e9000d030e1f7800680f301e400340c1873e001a05dc4e7000d02d62388006812b0fc400340178a32005a049c407002d01f62a0801680c3129400b405fa5f2208a00ac015063101660028d24808701640219027002e148c03b405980ee14b4039404380b2010c030405980be0254049823b076a030c034849f254a016437d8dc301762f1405f83f31a1a0d4405a404380be08ec049809500b20ed406180690c6a016400c80cd016a454c021405f80020164049823b012a02ec00c80b50086246c1ab8841018201a4407813b10dd016600280590a520112021c04300bd018603e852900c1010e2948042819b01b4065c077040201aa064cfcd1e6213fc7e7400180022d6201dc001007500260008008818f00044cf40978002025a060c00101e5014600080508137000404d407b800201ea05fc00116bd02f60008f0e8177000486a40b98002356205bc001174d02d600093d4815f00045b140ab80020a5a052c001045d028e0009204814300045f6409f800252ba04ec0012845026600093f8812b00049f240938002159a048c00111c1023e0008bf4811300046344081800231ea03fc001165101f60008ab880ef0004516407580022e42039c001167101c60008b6880db00045a8406b80022c0a034c00116c901960008b6c80c300046a9405f80022f2a02ec00118fd016e0008c3480b300046aa405780022f8a02ac0011a71014e0008aec809f0004618404d8002306a025c00115a901260008a62808f0004528404580022af2021c001148500fe0008d3480734d1432794e7221900a632784851b39009e4348016803f144c00b400f8c5e1b5a005c399000d000e1619441221d000600c8027027a090c1228039017a1b7c0038003001e264c2d3801f014a003459a80290d021a1c8209547007e0ce410c800113be2d4c0fe826b001500fe4d98657050500a612282431066001c179813b23b625ea00fc00f00721b7c2fd801f15820014582859f15b1007e00380270072000c00786df0bf6007c05e813d048a090c4c98043059202f409e8005058601143c58859222242a456b401f817a04f412282431326010c2d982c9000a17fc45e86e110ae213c42c8789203a1e5c3dc803f008a007c15d82c115a60d5485293811e3a114432481d1005101162d38243048a08f4139807113be0bcc163403f800a31f45c7859f17e5003e01380390006481c05e813d048a090c69382c6800700fc0018027027a00e40078587000a3d8c3cf400f804e000c00740438b8e284201fc027000e003461740038086000c0138039017a04f41228afd008a0014121803f008e1b8442c87b9170e20d41b6404789ca001a022c00709ca2bd2001c027007204f400386df014a000c5578b35037a2562021c413004d00fe0238bd6804f01240138acc802b02e400a403d8736001a01dc6310c7200f201ac46b000d00be1ce8006802f00bc5a283c5121a001c00b8035132a2bdc003890d003200ec2738bb2807700ec0fd8a20807728840028b4706aa0dbc3dc8db70a62243400386ef09ce033428f801d0206344493c8cda806b27f42738d0e806344048ed915b0961005e018802f16862d1457b8017000a2d1c01a8019000e1b9401d910f268e1ed43948c972b7633aa01ac02f168a00d405f851e806b2bdc018802f006a2d140028b47007e2d0c5969347076a387c59f403f8032001401d8b46806b00145a38019006a00ee1aa913c806b00145a386ef005e00c400c86bb168a2d0c5648017268e54b4363803b167e4ff431885ed0d9a010a018c02f12022d12017c019009200bc0138bc2805f00c433a802e80632d0c00c8ac9002e00145a386bf0dc221643dc946d15ed00be0038b43001a13ac59e4027805e0be40248027197631445f782d30dea0be410486c3000a31d45bd88f118da4cc4638934504ea0cfc370402f805e009c17c80490412) (ReplayFast.packedGroup 6 0x10c02082c3268e1b1c39693c527ea011c13a80450c625752003c0210016000433a80790176012416182c91bdd000600680070092005c0248005001a00640008037001200444e589cd1316275401389a4802302ec0244009800a003400c8010800f001c01b800d003a02ec4ce4007800e00f40038031017600140068a0b004a003400c89b11316261404586c720f6066c00d8a00800f001400680190012001c05d8050800f001c002800d01762682003c001003200cc0118005003200bc55f857b000e1b14382887110e6204440d80d726a61672004c0050032013401d8001002600ac00a8009004f001c013403b800a006401d8033007d01465098033136900c600680bb141100560188014802700c4009401d80620072027c031047501360188b86809700c41de404980622bd201ec031007900260188008808f00c44f94045806227d2021c03113f5010601889aa807f00c45dd403b806234da019c00704a20d549c08bd110e61a8c41f402d80322afa015c0310085009e2bd85cc804b001c01b800d00622ccc05d899a804700344d7803101762eda003c019000e00344c4803101762b1a004c0091495001e31f8639000e008c000800d00622bd417c86ff004a004605d8010804b00c457a86c50176272c4e7898b0af600bc62d862f004e271a011c00d00622bd400bc0bb13a1001e01c835505f218fc31c85b30c6209440068007000200940058031002e264c9468ddf257603347d44017941a02ec69740078c6218e431f800716ae2b9412883550b660b4c71782ff0f3214c43d194f704ea2d5459a93750c39001e2bd83550d8a0944003806300ce5802003c02d04a20d5400382fd0d7215ec01982d305ae0b5412883550c8a191c36280170b7a207c3dc836d06de059c02040178282005c1e384db09b214c40308db7269242940e68041058221c443981fb02ca00ac3fa878704e21d9c12092e10cb61422003c6b90af600b401982d705aa09441aa86450c8e1b143cc879d0e561e6c408881d10ee1ecc3fe90a506da0dbc16081d1000e008c12080c10b3900ce36286ef10861e64a3f402d802e0d5436284970d4a0944a3f82ff0f3a14c440e87fd078e134a00bc033002d008600c8024803f005c00f8039243e001400c800d004a086448b856f05ce2afc02f803e803f00c400b80392606008482d80450b8e469c90f8029008e007c00c80250076030c6f7401f808e005c01c921f26060084082804508aa4dc482d85c7234e17040168019001a0094058801f09ae12a402485d924822afc06440499be23bfc7e581690021011e01c8021106a00e401080bb001a1c3a022c0170072008482d802d0032221a021c009153100fe01f8095019e382201fce0d019a3fea01ec009152100ee5c3802f16f500064808000807345f40004037a11e0002019c6e3000100b63668000805317b400040218bde000200ec009152900560048a8e8027002451c400d878a0002004c0090476148c00d4009801200340098019176d004e0098d2115ea01641aa910f0f6a1ca43d887a305864f1468f947d002a2cbc00d89191829005602c8af5058602948b48cde802700640008bb72322423c68e8251066e01645db86c715ea0d544f881fb12b60b4c60a400d803200044808af5000a005c0058025066e2e1c00982c3221e1ec43da87f50e520034372801d002a161c010916d1f2637bc014825100f227ca010c0010036005c19b80050d9e18046a883f3257620dc35a8497283615ba00ec4770cd219f404a8e10801b2cbc0068219016a3dac6b18f52802700045c3824b12022bd45dd8d37183227dc36382d31c4e07ec03c92110f6202cc6b587a3105634bc30193388013000400b833706661ae457a80090c560b0c00986ef113600744d5401380022bd40048013165e005c19b800513f6006c379801c8013004c5978001002e0ccc002801b00422cdc0008af5002e0cdc199908f00122ee44f9859b182d00263798af5001200a43d283a3181500a60008933002d00860008af5177e34dc8478d2d0746307200dc00123221b3c030807d24fd004e0098af5040215740008005002e0ccc19b821913f6002c0128079170e372a009c0190dde2bd410086b900363aec0098b748037165c57a8cbd16362b1c0528db68017005c000833720fe006c04380c5035200c48ad8945010a441c00c800506c2420455f830712e6287450f816300163d9a00bd1910001003657a808d01c900263178008800300c40004009807a323a000c0090002010c006803f01021aec05e800500a21bbc0279034801b00840218009001a2bd400280550586013400b8037224618c434a8d230f6202a4aa3400d8086002435d800d00920014016400d8086002401486bb000a017404780190142003403a4029800a00240558e990f620064050910e80430014034802900ba008435d80090c6a010c04795d7007100b60228037008d00a6004802100d21bc435d8043013654b2010c00100d2015405b801795ea010c004804d013e0b0c0538036801b1b1c006802d124d003636386f510be249c87c86310c6a0034a7b400f8126163492d86210c6209d42c7400d80de01a2000c005001a0004035806500321e94025400180d60014004823b00020274039806d0d7620ac3d8800500ca00cc0294001800a0194039823b001a)) (q (ReplayFast.packedGroup 2 0x13ec4bb4011800200340038003007200144ea8019134a083c4e68029139618ac00486bb13161bd4295803480070004001800d000e0b0c00280191336268436489888007000433a800d000e00e400f802918520034003898b00020b0c00486bb0dea40d40018d95009d002600680071316001400080190092) (q (ReplayFast.packedGroup 1 0xe4004820f139a00a44e5802f04ee273c31586bb13161bd4010800b001e271c025852b0022381c136906c801f003400289d50032269436382d3001e) (ReplayFast.packedGroup 0 0x2802d000600340038001000a275400c89a50d8e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32975 : (runProg 6 (evenMask 217) (s32975,get4 s32975 0) p32975).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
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
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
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
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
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
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2720 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3922 := (m.poolC true [31] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4233 := (m.poolC true [21, 50] [2] 0 0 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4242 := (m.poolC true [21, 55] [2] 1 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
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
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5993 := (m.poolC false [3, 30] [57] 0 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 27] [60] 0 0 (by decide))
  have Z6493 := (m.poolC false [23, 27] [57] 0 0 (by decide))
  have Z6495 := (m.poolC false [23, 27] [60] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6561 := (m.poolC false [27, 51] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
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
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h20 h22 h28 h44 h52 h64 h84 h90 h94 h100 h107 h108
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u43 := (R u107 Z2189 107)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u93 := (R u126 (R u94 (R u90 Z1533 90) 94) 126)
  have u96 := (R u126 (R u94 (R u90 Z1539 90) 94) 126)
  have u86 := (R u126 (R u94 (R u90 Z1544 90) 94) 126)
  have u78 := (R u126 (R u94 (R u90 Z1545 90) 94) 126)
  have good : Claims4 f s32975 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3752,(R Z7801 u52 52),(R u1 Z4 1)⟩,⟨Z774,Z4884,Z774,Z774⟩,⟨Z1898,(R (R Z5527 u93 93) u100 100),Z1898,Z1898⟩,⟨Z2720,(R Z6845 u28 28),Z2720,Z2720⟩⟩,⟨⟨(R Z189 u100 100),(R (R Z3983 u22 22) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1062,(R Z5006 u78 78),Z1062,Z1062⟩,⟨Z2059,(R Z5653 u100 100),Z2059,Z2059⟩,⟨Z2910,(R Z7020 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u71 Z367 71),(R Z4396 u93 93),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1364 u28 28),(R (R (R Z5244 u22 22) u86 86) u96 96),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2316,Z5746,Z2316,Z2316⟩,⟨Z3231,(R Z7246 u52 52),Z3231,Z3231⟩⟩,⟨⟨Z584,(R Z4744 u78 78),Z584,Z584⟩,⟨(R u65 Z1692 65),(R Z5430 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u57 Z2521 57),Z6723,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3501,(R Z7522 u28 28),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3801,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R (R (R Z4929 u22 22) u78 78) u86 86),Z811,Z811⟩,⟨Z1935,(R Z5565 u93 93),Z1935,Z1935⟩,⟨(R (R Z2770 u118 118) u125 125),(R Z6876 u52 52),(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨(R Z270 u22 22),(R (R Z4072 u78 78) u96 96),(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u7 Z1149 7),(R Z5034 u78 78),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u121 Z2117 121),(R Z5671 u100 100),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2945 57),(R Z7072 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4468 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1385,(R (R Z5262 u22 22) u86 86),Z1385,Z1385⟩,⟨(R u62 Z2356 62),Z5776,(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3326,Z7300,Z3326,Z3326⟩⟩,⟨⟨Z620,(R (R Z4783 u22 22) u86 86),Z620,Z620⟩,⟨Z1729,(R Z5450 u100 100),Z1729,Z1729⟩,⟨Z2589,Z6747,Z2589,Z2589⟩,⟨Z3589,(R Z7592 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3833,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u20 Z880 20),(R Z4963 u78 78),(R u20 Z880 20),(R u20 Z880 20)⟩,⟨(R u7 Z1984 7),(R (R Z5593 u96 96) u100 100),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R Z6899 u52 52),Z2838,Z2838⟩⟩,⟨⟨(R u71 Z318 71),(R (R (R Z4208 u22 22) u86 86) u100 100),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z1199 20),(R (R (R Z5209 u22 22) u86 86) u96 96),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨(R (R Z2187 u110 110) u122 122),(R Z5695 u100 100),(R (R Z2187 u110 110) u122 122),(R (R Z2187 u110 110) u122 122)⟩,⟨(R u57 Z3020 57),(R Z7105 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z493,Z4551,Z493,Z493⟩,⟨(R Z1469 u30 30),(R (R Z5288 u22 22) u86 86),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u107 Z2428 107),Z5829,(R u107 Z2428 107),(R u107 Z2428 107)⟩,⟨Z3378,(R Z7375 u52 52),Z3378,Z3378⟩⟩,⟨⟨Z670,(R Z4824 u93 93),Z670,Z670⟩,⟨(R Z1761 u100 100),Z5481,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨Z2642,Z6774,Z2642,Z2642⟩,⟨Z3635,(R Z7689 u28 28),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3874,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R Z4986 u78 78) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u71 Z2021 71),(R Z5630 u96 96),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2865,Z6937,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z4245 u22 22) u86 86),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 (R u90 Z1271 90) 121),(R (R (R Z5227 u22 22) u86 86) u93 93),(R u121 (R u90 Z1271 90) 121),(R u121 (R u90 Z1271 90) 121)⟩,⟨(R u44 Z2254 44),Z5713,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R (R (R Z3093 u28 28) u52 52) u64 64),Z7147,(R (R (R Z3093 u28 28) u52 52) u64 64),(R (R (R Z3093 u28 28) u52 52) u64 64)⟩⟩,⟨⟨Z548,Z4698,Z548,Z548⟩,⟨(R (R Z1601 u93 93) u96 96),(R (R Z5306 u22 22) u86 86),(R (R Z1601 u93 93) u96 96),(R (R Z1601 u93 93) u96 96)⟩,⟨(R u44 Z2459 44),Z5866,(R u44 Z2459 44),(R u44 Z2459 44)⟩,⟨Z3428,(R Z7447 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R u71 Z736 71),(R Z4846 u100 100),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u44 Z1820 44),Z5507,(R u44 Z1820 44),(R u44 Z1820 44)⟩,⟨Z2661,Z6810,Z2661,Z2661⟩,⟨Z3690,(R Z7743 u28 28),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3757,(R Z7817 u52 52),(R u1 Z9 1)⟩,⟨Z781,Z4895,Z781,Z781⟩,⟨Z1911,(R (R Z5531 u93 93) u100 100),Z1911,Z1911⟩,⟨Z2740,Z6849,Z2740,Z2740⟩⟩,⟨⟨Z194,Z4010,Z194,Z194⟩,⟨(R (R Z1074 u86 86) u93 93),(R Z5011 u78 78),(R (R Z1074 u86 86) u93 93),(R (R Z1074 u86 86) u93 93)⟩,⟨Z2072,(R Z5658 u100 100),Z2072,Z2072⟩,⟨(R (R Z2925 u118 118) u128 128),Z7044,(R (R Z2925 u118 118) u128 128),(R (R Z2925 u118 118) u128 128)⟩⟩,⟨⟨Z386,(R Z4414 u93 93),Z386,Z386⟩,⟨Z1369,(R (R (R Z5248 u22 22) u86 86) u100 100),Z1369,Z1369⟩,⟨Z2321,Z5751,Z2321,Z2321⟩,⟨Z3254,Z7266,Z3254,Z3254⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4769 u22 22) u86 86),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨(R u65 Z1700 65),(R Z5435 u96 96),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u121 Z2541 121),Z6733,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3512,(R Z7537 u52 52),Z3512,Z3512⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3808,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z840 65),(R (R (R Z4933 u22 22) u78 78) u86 86),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1948,(R Z5576 u93 93),Z1948,Z1948⟩,⟨(R u62 Z2780 62),Z6886,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4092 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u71 Z1165 71),(R Z5041 u78 78),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u107 Z2125 107) 121),(R Z5683 u100 100),(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,⟨(R u121 Z2955 121),Z7077,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R Z4473 u100 100),Z453,Z453⟩,⟨Z1390,(R (R Z5266 u22 22) u86 86),Z1390,Z1390⟩,⟨(R u62 Z2364 62),Z5780,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3335,(R Z7322 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R (R Z646 u78 78) u93 93),Z4802,(R (R Z646 u78 78) u93 93),(R (R Z646 u78 78) u93 93)⟩,⟨Z1735,Z5454,Z1735,Z1735⟩,⟨(R (R Z2607 u118 118) u122 122),Z6753,(R (R Z2607 u118 118) u122 122),(R (R Z2607 u118 118) u122 122)⟩,⟨Z3595,Z7598,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3840,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z917,(R (R (R Z4967 u78 78) u93 93) u100 100),Z917,Z917⟩,⟨(R u7 Z1992 7),(R (R Z5597 u96 96) u100 100),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2848,Z6912,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4215 u22 22) u86 86),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R Z5214 u22 22) u86 86),(R (R (R Z1230 u84 84) u86 86) u96 96),(R (R (R Z1230 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2230 107),(R Z5699 u100 100),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u57 Z3033 57),Z7119,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R Z518 u43 43),Z4586,(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1553,(R (R Z5292 u22 22) u86 86),Z1553,Z1553⟩,⟨(R u107 Z2433 107),Z5835,(R u107 Z2433 107),(R u107 Z2433 107)⟩,⟨Z3385,Z7412,Z3385,Z3385⟩⟩,⟨⟨Z705,(R Z4828 u96 96),Z705,Z705⟩,⟨Z1768,Z5487,Z1768,Z1768⟩,⟨Z2646,(R Z6783 u28 28),Z2646,Z2646⟩,⟨Z3644,(R Z7696 u28 28),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3878,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z973 20),(R (R Z4992 u78 78) u100 100),(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z2038,(R Z5636 u96 96),Z2038,Z2038⟩,⟨Z2872,(R Z6961 u28 28),Z2872,Z2872⟩⟩,⟨⟨(R u7 Z339 7),(R Z4316 u93 93),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u90 Z1316 90),(R (R (R Z5231 u22 22) u86 86) u93 93),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u44 Z2258 44),Z5726,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),Z7158,(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u44 Z555 44),Z4712,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1605 u93 93),(R (R Z5310 u22 22) u86 86),(R Z1605 u93 93),(R Z1605 u93 93)⟩,⟨(R u44 Z2472 44),Z5872,(R u44 Z2472 44),(R u44 Z2472 44)⟩,⟨Z3445,Z7455,Z3445,Z3445⟩⟩,⟨⟨(R u71 Z745 71),Z4853,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u44 Z1827 44),(R (R Z5511 u93 93) u96 96),(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2665,(R Z6819 u28 28),Z2665,Z2665⟩,⟨Z3713,(R (R Z7752 u28 28) u52 52),Z3713,Z3713⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3776,(R Z7848 u52 52),(R u1 Z15 1)⟩,⟨Z791,Z4900,Z791,Z791⟩,⟨Z1921,(R Z5541 u93 93),Z1921,Z1921⟩,⟨Z2745,Z6855,Z2745,Z2745⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z4042,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5016 u78 78),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2079 u100 100),(R Z5662 u100 100),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R (R Z2930 u118 118) u128 128),Z7055,(R (R Z2930 u118 118) u128 128),(R (R Z2930 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4424 u96 96) u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1374,(R (R (R Z5253 u22 22) u86 86) u100 100),Z1374,Z1374⟩,⟨Z2339,Z5765,Z2339,Z2339⟩,⟨(R (R Z3259 u125 125) u128 128),(R Z7281 u52 52),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4773 u22 22) u86 86),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1712,(R Z5441 u96 96),Z1712,Z1712⟩,⟨(R u121 Z2548 121),(R Z6738 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3522,(R Z7578 u28 28),Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3824,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z849 65),(R (R Z4952 u78 78) u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1963,(R Z5584 u93 93),Z1963,Z1963⟩,⟨Z2825,Z6890,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4195 u22 22) u86 86),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u71 Z1172 71),(R Z5048 u78 78),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2141,(R Z5687 u100 100),Z2141,Z2141⟩,⟨(R u121 Z2962 121),(R Z7093 u52 52),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u90 Z469 90),(R Z4486 u100 100),(R u90 Z469 90),(R u90 Z469 90)⟩,⟨(R u90 Z1423 90),(R (R Z5271 u22 22) u86 86),(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨Z2401,Z5784,Z2401,Z2401⟩,⟨Z3352,Z7344,Z3352,Z3352⟩⟩,⟨⟨(R Z651 u93 93),Z4808,(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1744,Z5463,Z1744,Z1744⟩,⟨(R (R Z2612 u118 118) u122 122),Z6757,(R (R Z2612 u118 118) u122 122),(R (R Z2612 u118 118) u122 122)⟩,⟨Z3615,(R Z7616 u52 52),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3859,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u20 Z926 20),(R (R Z4977 u78 78) u93 93),(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u7 Z1997 7),(R Z5602 u96 96),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2853,(R Z6922 u28 28),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4231 u22 22) u86 86),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1235,(R (R Z5218 u22 22) u86 86),Z1235,Z1235⟩,⟨(R u107 Z2235 107),(R Z5703 u100 100),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u121 Z3048 121),(R Z7126 u52 52),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u107 Z526 107),Z4636,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨Z1557,(R (R Z5296 u22 22) u86 86),Z1557,Z1557⟩,⟨(R u107 Z2438 107),Z5848,(R u107 Z2438 107),(R u107 Z2438 107)⟩,⟨Z3412,(R Z7421 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u7 Z714 7),(R Z4835 u96 96),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1789 u43 43),Z5498,(R Z1789 u43 43),(R Z1789 u43 43)⟩,⟨Z2651,Z6788,Z2651,Z2651⟩,⟨Z3651,(R Z7703 u52 52),Z3651,Z3651⟩⟩⟩,⟨⟨⟨Z141,Z3882,Z141,Z141⟩,⟨(R (R (R u20 Z994 20) u28 28) u52 52),(R (R Z4997 u78 78) u100 100),(R (R (R u20 Z994 20) u28 28) u52 52),(R (R (R u20 Z994 20) u28 28) u52 52)⟩,⟨Z2047,(R Z5640 u96 96),Z2047,Z2047⟩,⟨Z2876,(R Z6990 u52 52),Z2876,Z2876⟩⟩,⟨⟨(R u7 Z343 7),Z4344,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R (R (R (R Z5235 u22 22) u86 86) u96 96) u100 100),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨(R u44 Z2262 44),Z5732,(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z7185,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨(R u44 Z564 44),Z4732,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨(R (R Z1630 u30 30) u64 64),(R (R Z5419 u93 93) u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z6411 u28 28),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,⟨Z3451,(R Z7488 u52 52),Z3451,Z3451⟩⟩,⟨⟨(R u71 Z751 71),Z4862,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u44 Z1836 44),(R (R Z5516 u93 93) u96 96),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2703,Z6831,Z2703,Z2703⟩,⟨Z3732,(R (R Z7766 u28 28) u52 52),Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3784,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R (R (R Z4924 u22 22) u78 78) u86 86) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨Z1925,(R Z5548 u93 93),Z1925,Z1925⟩,⟨Z2764,(R Z6861 u52 52),Z2764,Z2764⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z4055 u22 22) u78 78) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5020 u78 78),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u57 Z2089 57),(R Z5667 u100 100),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2939 57),Z7061,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4440 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1378,(R (R (R Z5257 u22 22) u86 86) u100 100),Z1378,Z1378⟩,⟨(R (R Z2346 u110 110) u125 125),Z5772,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3317,Z7294,Z3317,Z3317⟩⟩,⟨⟨Z605,(R (R Z4778 u22 22) u86 86),Z605,Z605⟩,⟨Z1723,(R Z5446 u100 100),Z1723,Z1723⟩,⟨(R Z2581 u52 52),Z6742,(R Z2581 u52 52),(R Z2581 u52 52)⟩,⟨Z3574,(R Z7588 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z856 65),(R Z4956 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1975 u110 110) u118 118),(R (R Z5588 u96 96) u100 100),(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,⟨Z2830,Z6894,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z314 7),(R (R (R Z4203 u22 22) u86 86) u96 96),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1182,(R Z5054 u78 78),Z1182,Z1182⟩,⟨Z2171,(R Z5691 u100 100),Z2171,Z2171⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7099,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z481,(R Z4500 u100 100),Z481,Z481⟩,⟨(R (R Z1445 u84 84) u96 96),(R (R Z5275 u22 22) u86 86),(R (R Z1445 u84 84) u96 96),(R (R Z1445 u84 84) u96 96)⟩,⟨(R Z2423 u43 43),Z5788,(R Z2423 u43 43),(R Z2423 u43 43)⟩,⟨Z3372,(R (R Z7360 u28 28) u52 52),Z3372,Z3372⟩⟩,⟨⟨Z657,Z4812,Z657,Z657⟩,⟨Z1757,Z5468,Z1757,Z1757⟩,⟨(R Z2634 u52 52),(R Z6769 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3619,(R (R Z7650 u28 28) u52 52),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z958,(R (R Z4981 u78 78) u96 96),Z958,Z958⟩,⟨(R u71 Z2013 71),(R Z5613 u96 96),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2858,Z6927,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z331 71),(R (R Z4238 u22 22) u86 86),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1253 57),(R (R (R (R Z5222 u22 22) u86 86) u93 93) u96 96),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R (R u107 Z2239 107) u108 108),(R Z5707 u100 100),(R (R u107 Z2239 107) u108 108),(R (R u107 Z2239 107) u108 108)⟩,⟨(R u121 (R u107 Z3058 107) 121),Z7139,(R u121 (R u107 Z3058 107) 121),(R u121 (R u107 Z3058 107) 121)⟩⟩,⟨⟨(R u107 Z538 107),Z4654,(R u107 Z538 107),(R u107 Z538 107)⟩,⟨Z1571,(R (R Z5301 u22 22) u86 86),Z1571,Z1571⟩,⟨(R u107 Z2446 107),Z5858,(R u107 Z2446 107),(R u107 Z2446 107)⟩,⟨Z3422,(R Z7442 u52 52),Z3422,Z3422⟩⟩,⟨⟨(R u7 Z722 7),(R Z4841 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u107 Z1805 107),Z5503,(R u107 Z1805 107),(R u107 Z1805 107)⟩,⟨Z2657,Z6801,Z2657,Z2657⟩,⟨Z3668,(R Z7736 u28 28),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u20 Z161 20),(R Z3898 u78 78),(R u20 Z161 20),(R u20 Z161 20)⟩,⟨Z1041,(R (R Z5001 u78 78) u100 100),Z1041,Z1041⟩,⟨Z2054,(R Z5649 u96 96),Z2054,Z2054⟩,⟨(R (R Z2899 u52 52) u64 64),(R Z6996 u28 28),(R (R Z2899 u52 52) u64 64),(R (R Z2899 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z363 71),Z4368,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R (R (R Z5240 u22 22) u86 86) u96 96),Z1341,Z1341⟩,⟨Z2295,Z5740,Z2295,Z2295⟩,⟨(R u62 Z3188 62),(R Z7200 u52 52),(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z577,(R (R Z4739 u78 78) u100 100),Z577,Z577⟩,⟨(R u1 Z1666 1),(R Z5424 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2507,(R (R Z6561 u28 28) u52 52),Z2507,Z2507⟩,⟨Z3469,(R Z7502 u28 28),Z3469,Z3469⟩⟩,⟨⟨Z765,Z4866,Z765,Z765⟩,⟨Z1893,(R (R Z5522 u93 93) u100 100),Z1893,Z1893⟩,⟨(R (R Z2716 u84 84) u100 100),(R Z6839 u28 28),(R (R Z2716 u84 84) u100 100),(R (R Z2716 u84 84) u100 100)⟩,⟨Z3738,(R Z7774 u52 52),Z3738,Z3738⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3753,(R Z7806 u52 52),(R u1 Z5 1)⟩,⟨Z777,Z4885,Z777,Z777⟩,⟨Z1902,(R (R Z5528 u93 93) u100 100),Z1902,Z1902⟩,⟨Z2723,(R (R Z6846 u28 28) u52 52),Z2723,Z2723⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),(R (R Z3984 u22 22) u86 86),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z1070 u86 86) u93 93),(R Z5008 u78 78),(R (R Z1070 u86 86) u93 93),(R (R Z1070 u86 86) u93 93)⟩,⟨Z2064,(R Z5655 u100 100),Z2064,Z2064⟩,⟨Z2911,(R Z7036 u52 52),Z2911,Z2911⟩⟩,⟨⟨(R u71 Z368 71),(R Z4399 u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1365 u28 28),(R (R (R Z5245 u22 22) u86 86) u96 96),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2318,Z5747,Z2318,Z2318⟩,⟨(R Z3232 u64 64),(R Z7248 u28 28),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z586,(R Z4745 u78 78),Z586,Z586⟩,⟨(R u65 Z1694 65),(R (R Z5431 u96 96) u100 100),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u57 Z2522 57),Z6724,(R u57 Z2522 57),(R u57 Z2522 57)⟩,⟨Z3503,(R Z7524 u28 28),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3803,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z814 1),(R (R (R Z4930 u22 22) u78 78) u86 86),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1937,(R Z5570 u93 93),Z1937,Z1937⟩,⟨(R Z2771 u125 125),(R Z6883 u52 52),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R Z271 u22 22),(R (R Z4076 u78 78) u100 100),(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u71 Z1158 71),(R Z5036 u78 78),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u121 Z2119 121),(R Z5680 u100 100),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u57 Z2946 57),Z7073,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4469 u100 100),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1386,(R (R Z5263 u22 22) u86 86),Z1386,Z1386⟩,⟨(R u62 Z2358 62),Z5777,(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3327,Z7302,Z3327,Z3327⟩⟩,⟨⟨Z621,(R Z4799 u93 93),Z621,Z621⟩,⟨Z1731,(R Z5451 u100 100),Z1731,Z1731⟩,⟨Z2590,Z6749,Z2590,Z2590⟩,⟨Z3591,(R Z7594 u28 28),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3835,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z899 90),(R Z4964 u78 78),(R u90 Z899 90),(R u90 Z899 90)⟩,⟨(R u7 Z1986 7),(R (R Z5594 u96 96) u100 100),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2839,Z6900,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4209 u22 22) u86 86),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z1200 20),(R (R (R Z5210 u22 22) u86 86) u100 100),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z5696 u100 100),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,⟨(R u57 Z3022 57),Z7106,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z514,Z4552,Z514,Z514⟩,⟨(R Z1470 u30 30),(R (R Z5289 u22 22) u86 86),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2429,Z5830,Z2429,Z2429⟩,⟨Z3380,Z7398,Z3380,Z3380⟩⟩,⟨⟨(R Z673 u30 30),(R Z4825 u93 93),(R Z673 u30 30),(R Z673 u30 30)⟩,⟨(R Z1762 u100 100),Z5482,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2643,Z6779,Z2643,Z2643⟩,⟨Z3637,(R Z7690 u28 28),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3875,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4989 u78 78) u96 96),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u71 Z2022 71),(R Z5631 u96 96),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2866,Z6938,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z336 7),(R (R Z4247 u22 22) u86 86),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u121 Z1276 121),(R (R (R Z5228 u22 22) u86 86) u93 93),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u44 Z2255 44),Z5714,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3106,Z7153,Z3106,Z3106⟩⟩,⟨⟨(R u44 Z550 44),Z4700,(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R (R Z1602 u93 93) u96 96),(R (R Z5307 u22 22) u86 86),(R (R Z1602 u93 93) u96 96),(R (R Z1602 u93 93) u96 96)⟩,⟨(R u44 Z2461 44),Z5868,(R u44 Z2461 44),(R u44 Z2461 44)⟩,⟨Z3430,(R Z7450 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R u71 Z739 71),(R Z4847 u100 100),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1822,Z5508,Z1822,Z1822⟩,⟨Z2662,Z6811,Z2662,Z2662⟩,⟨Z3691,(R (R Z7746 u28 28) u52 52),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3759,(R Z7821 u52 52),(R u1 Z12 1)⟩,⟨Z782,Z4897,Z782,Z782⟩,⟨Z1914,(R Z5532 u93 93),Z1914,Z1914⟩,⟨Z2741,Z6850,Z2741,Z2741⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z4022,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z1075 u93 93),(R Z5013 u78 78),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2076,(R Z5659 u100 100),Z2076,Z2076⟩,⟨(R (R Z2926 u118 118) u128 128),Z7046,(R (R Z2926 u118 118) u128 128),(R (R Z2926 u118 118) u128 128)⟩⟩,⟨⟨Z387,(R Z4416 u93 93),Z387,Z387⟩,⟨Z1370,(R (R (R Z5250 u22 22) u86 86) u100 100),Z1370,Z1370⟩,⟨Z2332,Z5752,Z2332,Z2332⟩,⟨Z3255,Z7267,Z3255,Z3255⟩⟩,⟨⟨(R Z595 u108 108),(R (R (R Z4770 u22 22) u86 86) u93 93),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨(R u65 Z1701 65),(R Z5436 u96 96),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u121 Z2542 121),Z6734,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3515,Z7547,Z3515,Z3515⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3818,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z843 65),(R (R (R Z4934 u22 22) u78 78) u86 86),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1951,(R Z5579 u93 93),Z1951,Z1951⟩,⟨(R u62 Z2783 62),Z6887,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z4108 u78 78),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u71 Z1167 71),(R Z5044 u78 78),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2126 121),(R Z5684 u100 100),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u121 Z2956 121),(R Z7080 u52 52),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R Z461 u26 26),(R Z4474 u100 100),(R Z461 u26 26),(R Z461 u26 26)⟩,⟨Z1391,(R (R Z5267 u22 22) u86 86),Z1391,Z1391⟩,⟨(R u62 Z2365 62),Z5781,(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3339,Z7334,Z3339,Z3339⟩⟩,⟨⟨(R Z647 u78 78),Z4803,(R Z647 u78 78),(R Z647 u78 78)⟩,⟨Z1736,Z5456,Z1736,Z1736⟩,⟨(R (R Z2608 u118 118) u122 122),(R Z6754 u28 28),(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,⟨Z3596,(R Z7603 u52 52),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3841,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u20 Z919 20),(R (R Z4969 u78 78) u93 93),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u7 Z1993 7),(R Z5598 u96 96),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2850,(R Z6915 u52 52),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4216 u22 22) u86 86),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R (R Z1231 u84 84) u86 86),(R (R Z5215 u22 22) u86 86),(R (R Z1231 u84 84) u86 86),(R (R Z1231 u84 84) u86 86)⟩,⟨(R u107 Z2232 107),(R Z5700 u100 100),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u121 Z3045 121),Z7120,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R Z519 u43 43),Z4587,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1554,(R (R Z5293 u22 22) u86 86),Z1554,Z1554⟩,⟨(R u107 Z2434 107),Z5836,(R u107 Z2434 107),(R u107 Z2434 107)⟩,⟨Z3386,(R Z7413 u28 28),Z3386,Z3386⟩⟩,⟨⟨(R u7 Z707 7),(R Z4832 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1771,Z5492,Z1771,Z1771⟩,⟨Z2647,Z6784,Z2647,Z2647⟩,⟨Z3645,Z7697,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3879,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z976 20),(R (R Z4994 u78 78) u100 100),(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z2042,(R Z5637 u96 96),Z2042,Z2042⟩,⟨Z2873,Z6964,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z340 7),(R Z4320 u96 96),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R (R (R Z5232 u22 22) u86 86) u93 93),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R u44 Z2259 44),Z5727,(R u44 Z2259 44),(R u44 Z2259 44)⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7172 u52 52),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩,⟨⟨Z557,Z4716,Z557,Z557⟩,⟨Z1614,(R (R Z5311 u22 22) u86 86),Z1614,Z1614⟩,⟨(R Z2478 u64 64),Z5993,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3446,Z7456,Z3446,Z3446⟩⟩,⟨⟨(R u71 Z746 71),Z4857,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u44 Z1829 44),(R (R Z5513 u93 93) u96 96),(R u44 Z1829 44),(R u44 Z1829 44)⟩,⟨Z2693,Z6820,Z2693,Z2693⟩,⟨Z3725,(R Z7754 u28 28),Z3725,Z3725⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3778,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z802,Z4902,Z802,Z802⟩,⟨Z1922,(R Z5544 u93 93),Z1922,Z1922⟩,⟨Z2757,Z6856,Z2757,Z2757⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4044,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5017 u78 78),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z2081 u100 100),(R Z5664 u100 100),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u57 Z2933 57),(R Z7058 u28 28),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4430 u96 96),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1375,(R (R (R Z5254 u22 22) u86 86) u100 100),Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),Z5766,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨(R (R Z3260 u125 125) u128 128),(R Z7285 u52 52),(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z599,(R (R Z4774 u22 22) u86 86),Z599,Z599⟩,⟨Z1715,(R Z5442 u96 96),Z1715,Z1715⟩,⟨(R u121 Z2550 121),Z6739,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3524,Z7579,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3825,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u65 Z851 65),(R (R Z4953 u78 78) u96 96),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z5585 u93 93),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,⟨Z2826,(R Z6891 u28 28),Z2826,Z2826⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4196 u22 22) u86 86),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u71 Z1174 71),(R Z5049 u78 78),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u44 Z2149 44),(R Z5688 u100 100),(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u121 Z2963 121),Z7095,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z470,(R Z4487 u100 100),Z470,Z470⟩,⟨(R u90 Z1424 90),(R (R Z5272 u22 22) u86 86),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2404,Z5785,Z2404,Z2404⟩,⟨Z3353,(R Z7351 u52 52),Z3353,Z3353⟩⟩,⟨⟨Z653,Z4809,Z653,Z653⟩,⟨Z1746,Z5465,Z1746,Z1746⟩,⟨Z2613,Z6759,Z2613,Z2613⟩,⟨Z3616,(R Z7621 u52 52),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3860,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z943,(R (R Z4978 u78 78) u93 93),Z943,Z943⟩,⟨(R u71 Z2007 71),(R Z5606 u96 96),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2854,Z6923,Z2854,Z2854⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4232 u22 22) u86 86),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1248 57),(R (R Z5219 u22 22) u86 86),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u107 Z2236 107) u108 108),(R Z5704 u100 100),(R (R u107 Z2236 107) u108 108),(R (R u107 Z2236 107) u108 108)⟩,⟨(R u121 Z3055 121),Z7127,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u107 Z529 107),Z4642,(R u107 Z529 107),(R u107 Z529 107)⟩,⟨Z1558,(R (R Z5297 u22 22) u86 86),Z1558,Z1558⟩,⟨(R u107 Z2439 107),Z5850,(R u107 Z2439 107),(R u107 Z2439 107)⟩,⟨Z3413,Z7435,Z3413,Z3413⟩⟩,⟨⟨(R u7 Z716 7),(R Z4836 u96 96),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1790 u43 43),Z5500,(R Z1790 u43 43),(R Z1790 u43 43)⟩,⟨Z2652,(R Z6791 u52 52),Z2652,Z2652⟩,⟨Z3661,(R Z7732 u52 52),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u20 Z153 20),Z3883,(R u20 Z153 20),(R u20 Z153 20)⟩,⟨(R (R (R u20 Z996 20) u28 28) u52 52),(R (R Z4998 u78 78) u100 100),(R (R (R u20 Z996 20) u28 28) u52 52),(R (R (R u20 Z996 20) u28 28) u52 52)⟩,⟨Z2050,(R Z5641 u96 96),Z2050,Z2050⟩,⟨Z2877,(R Z6992 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u7 Z344 7),Z4361,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u90 Z1328 90),(R (R (R Z5236 u22 22) u86 86) u96 96),(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u44 (R Z2264 u43 43) 44),Z5736,(R u44 (R Z2264 u43 43) 44),(R u44 (R Z2264 u43 43) 44)⟩,⟨(R u62 (R u57 Z3130 57) 62),(R Z7186 u52 52),(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z573,(R (R (R Z4734 u22 22) u78 78) u86 86),Z573,Z573⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5420 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z6493 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,⟨Z3452,(R Z7491 u28 28),Z3452,Z3452⟩⟩,⟨⟨Z754,Z4863,Z754,Z754⟩,⟨Z1871,(R (R Z5518 u93 93) u96 96),Z1871,Z1871⟩,⟨(R Z2713 u100 100),Z6832,(R Z2713 u100 100),(R Z2713 u100 100)⟩,⟨Z3733,(R (R Z7768 u28 28) u52 52),Z3733,Z3733⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z808 u78 78) u96 96),(R (R (R (R Z4925 u22 22) u78 78) u86 86) u100 100),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1928,(R Z5549 u93 93),Z1928,Z1928⟩,⟨(R (R Z2766 u118 118) u125 125),Z6862,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z247,(R (R (R Z4056 u22 22) u78 78) u86 86),Z247,Z247⟩,⟨(R u7 Z1145 7),(R Z5029 u78 78),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2100 57),(R Z5668 u100 100),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u57 Z2940 57),Z7063,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4444 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1379,(R (R Z5258 u22 22) u86 86),Z1379,Z1379⟩,⟨(R Z2347 u125 125),Z5773,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3319,(R Z7297 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z609,(R (R Z4779 u22 22) u86 86),Z609,Z609⟩,⟨Z1724,(R Z5447 u100 100),Z1724,Z1724⟩,⟨(R Z2582 u52 52),Z6743,(R Z2582 u52 52),(R Z2582 u52 52)⟩,⟨Z3575,(R Z7589 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3829,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z859,(R Z4958 u78 78),Z859,Z859⟩,⟨(R (R Z1976 u110 110) u118 118),(R (R Z5590 u96 96) u100 100),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,⟨Z2832,Z6895,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z315 7),(R (R (R Z4204 u22 22) u86 86) u96 96),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u20 Z1187 20),(R Z5055 u78 78),(R u20 Z1187 20),(R u20 Z1187 20)⟩,⟨(R (R (R Z2183 u108 108) u110 110) u122 122),(R Z5692 u100 100),(R (R (R Z2183 u108 108) u110 110) u122 122),(R (R (R Z2183 u108 108) u110 110) u122 122)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7100,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u90 Z482 90),(R Z4504 u100 100),(R u90 Z482 90),(R u90 Z482 90)⟩,⟨Z1459,(R (R Z5276 u22 22) u86 86),Z1459,Z1459⟩,⟨Z2425,Z5820,Z2425,Z2425⟩,⟨Z3373,Z7364,Z3373,Z3373⟩⟩,⟨⟨Z663,(R (R Z4813 u93 93) u96 96),Z663,Z663⟩,⟨Z1758,Z5470,Z1758,Z1758⟩,⟨(R Z2635 u52 52),Z6770,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3620,(R Z7665 u52 52),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z961,(R (R Z4983 u78 78) u96 96),Z961,Z961⟩,⟨(R u71 Z2016 71),(R Z5615 u96 96),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2859,Z6932,Z2859,Z2859⟩⟩,⟨⟨(R u71 Z332 71),(R (R Z4240 u22 22) u86 86),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1254 57),(R (R (R (R Z5223 u22 22) u86 86) u93 93) u100 100),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R (R u107 Z2240 107) u108 108),Z5709,(R (R u107 Z2240 107) u108 108),(R (R u107 Z2240 107) u108 108)⟩,⟨(R u121 Z3059 121),(R Z7143 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z540,Z4666,Z540,Z540⟩,⟨Z1597,(R (R Z5302 u22 22) u86 86),Z1597,Z1597⟩,⟨Z2451,Z5860,Z2451,Z2451⟩,⟨Z3424,(R Z7444 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R u7 Z723 7),(R Z4842 u100 100),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u107 Z1808 107),Z5504,(R u107 Z1808 107),(R u107 Z1808 107)⟩,⟨Z2658,(R Z6804 u52 52),Z2658,Z2658⟩,⟨Z3670,(R (R Z7739 u28 28) u52 52),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z163,(R Z3918 u93 93),Z163,Z163⟩,⟨(R Z1044 u22 22),(R Z5002 u78 78),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2055,(R Z5650 u96 96),Z2055,Z2055⟩,⟨(R (R Z2900 u52 52) u64 64),(R (R Z6999 u28 28) u52 52),(R (R Z2900 u52 52) u64 64),(R (R Z2900 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4372 u93 93) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R (R (R Z5241 u22 22) u86 86) u96 96),Z1358,Z1358⟩,⟨Z2299,Z5741,Z2299,Z2299⟩,⟨(R u62 Z3191 62),(R Z7217 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z578,(R Z4740 u78 78),Z578,Z578⟩,⟨(R u1 Z1672 1),(R Z5425 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u57 Z2509 57),Z6713,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3470,(R Z7512 u28 28),Z3470,Z3470⟩⟩,⟨⟨Z770,Z4867,Z770,Z770⟩,⟨Z1894,(R (R Z5524 u93 93) u100 100),Z1894,Z1894⟩,⟨(R (R Z2717 u84 84) u100 100),(R Z6840 u28 28),(R (R Z2717 u84 84) u100 100),(R (R Z2717 u84 84) u100 100)⟩,⟨Z3739,Z7777,Z3739,Z3739⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3754,(R Z7810 u52 52),(R u1 Z6 1)⟩,⟨Z779,Z4887,Z779,Z779⟩,⟨Z1903,(R (R Z5529 u93 93) u100 100),Z1903,Z1903⟩,⟨Z2726,(R Z6847 u28 28),Z2726,Z2726⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),(R Z4002 u100 100),(R (R Z191 u84 84) u100 100),(R (R Z191 u84 84) u100 100)⟩,⟨(R Z1072 u86 86),(R Z5009 u78 78),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2070,(R Z5656 u100 100),Z2070,Z2070⟩,⟨Z2914,Z7038,Z2914,Z2914⟩⟩,⟨⟨(R u71 Z369 71),(R Z4407 u93 93),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1366 u28 28),(R (R (R Z5246 u22 22) u86 86) u96 96),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2319,Z5748,Z2319,Z2319⟩,⟨(R Z3233 u64 64),(R (R Z7255 u28 28) u52 52),(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z589,(R Z4746 u78 78),Z589,Z589⟩,⟨(R u65 Z1695 65),(R Z5432 u96 96),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3505,(R (R Z7529 u28 28) u52 52),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3805,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z817 1),(R (R (R Z4931 u22 22) u78 78) u86 86),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1943,(R Z5571 u93 93),Z1943,Z1943⟩,⟨(R u62 Z2774 62),Z6884,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4080 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u71 Z1161 71),(R Z5037 u78 78),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u121 (R u107 Z2121 107) 121),(R Z5681 u100 100),(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,⟨(R u57 Z2947 57),Z7074,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z436,(R Z4471 u100 100),Z436,Z436⟩,⟨Z1388,(R (R Z5264 u22 22) u86 86),Z1388,Z1388⟩,⟨(R u62 Z2360 62),Z5778,(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3328,(R Z7305 u52 52),Z3328,Z3328⟩⟩,⟨⟨Z625,(R Z4800 u96 96),Z625,Z625⟩,⟨Z1732,(R Z5452 u100 100),Z1732,Z1732⟩,⟨Z2596,Z6750,Z2596,Z2596⟩,⟨Z3593,(R (R Z7595 u28 28) u52 52),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3837,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z910 90),(R Z4965 u78 78),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u7 Z1987 7),(R (R Z5595 u96 96) u100 100),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2842,Z6909,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4211 u22 22) u86 86),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1202,(R (R Z5211 u22 22) u86 86),Z1202,Z1202⟩,⟨(R u107 Z2226 107),(R Z5697 u100 100),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u57 Z3029 57),Z7107,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z515 u43 43),Z4562,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨(R Z1471 u30 30),(R (R Z5290 u22 22) u86 86),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨Z2430,Z5832,Z2430,Z2430⟩,⟨Z3382,Z7400,Z3382,Z3382⟩⟩,⟨⟨(R Z675 u30 30),(R (R Z4826 u96 96) u100 100),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1764 u100 100),Z5484,(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨Z2644,Z6780,Z2644,Z2644⟩,⟨Z3641,(R Z7692 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3876,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z4990 u78 78) u96 96),Z969,Z969⟩,⟨(R u71 Z2023 71),(R Z5632 u96 96),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2868,Z6939,Z2868,Z2868⟩⟩,⟨⟨(R u7 Z337 7),(R (R Z4248 u22 22) u86 86),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1277 121),(R (R (R Z5229 u22 22) u86 86) u93 93),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u44 Z2256 44),Z5715,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨(R (R (R Z3118 u108 108) u122 122) u128 128),Z7155,(R (R (R Z3118 u108 108) u122 122) u128 128),(R (R (R Z3118 u108 108) u122 122) u128 128)⟩⟩,⟨⟨Z551,Z4704,Z551,Z551⟩,⟨(R (R Z1603 u93 93) u96 96),(R (R Z5308 u22 22) u86 86),(R (R Z1603 u93 93) u96 96),(R (R Z1603 u93 93) u96 96)⟩,⟨Z2463,Z5869,Z2463,Z2463⟩,⟨Z3441,(R (R Z7451 u28 28) u52 52),Z3441,Z3441⟩⟩,⟨⟨(R u71 Z740 71),Z4851,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u44 Z1823 44),(R (R (R Z5509 u93 93) u96 96) u100 100),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2663,Z6813,Z2663,Z2663⟩,⟨Z3694,(R Z7749 u28 28),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3763,(R Z7825 u52 52),(R u1 Z13 1)⟩,⟨Z783,Z4898,Z783,Z783⟩,⟨Z1919,(R Z5536 u93 93),Z1919,Z1919⟩,⟨Z2743,Z6851,Z2743,Z2743⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z4024,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1129,(R Z5014 u78 78),Z1129,Z1129⟩,⟨(R Z2077 u100 100),(R Z5660 u100 100),(R Z2077 u100 100),(R Z2077 u100 100)⟩,⟨(R Z2927 u118 118),(R Z7051 u52 52),(R Z2927 u118 118),(R Z2927 u118 118)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4420 u93 93),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1372,(R (R (R Z5251 u22 22) u86 86) u100 100),Z1372,Z1372⟩,⟨Z2334,Z5761,Z2334,Z2334⟩,⟨Z3257,(R Z7270 u52 52),Z3257,Z3257⟩⟩,⟨⟨(R Z596 u108 108),(R (R (R Z4771 u22 22) u86 86) u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨(R u65 Z1703 65),(R Z5437 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u121 Z2544 121),Z6735,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3519,(R Z7566 u52 52),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3821,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z845 65),(R (R (R Z4935 u22 22) u78 78) u86 86),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1954,(R Z5582 u93 93),Z1954,Z1954⟩,⟨(R u62 Z2786 62),Z6888,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4114 u78 78),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u71 Z1169 71),(R Z5045 u78 78),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2128 121),(R Z5685 u100 100),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u121 Z2957 121),Z7086,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z462,(R Z4475 u100 100),Z462,Z462⟩,⟨Z1392,(R (R Z5269 u22 22) u86 86),Z1392,Z1392⟩,⟨(R u62 Z2367 62),Z5782,(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3341,(R Z7341 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R (R Z649 u78 78) u93 93),Z4805,(R (R Z649 u78 78) u93 93),(R (R Z649 u78 78) u93 93)⟩,⟨Z1737,Z5457,Z1737,Z1737⟩,⟨(R Z2610 u122 122),Z6755,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3613,(R Z7610 u52 52),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3854,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u20 Z922 20),(R (R Z4972 u78 78) u93 93),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u7 Z1995 7),(R Z5600 u96 96),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2851,Z6918,Z2851,Z2851⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4223 u22 22) u86 86),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1233 u84 84) u96 96),(R (R Z5216 u22 22) u86 86),(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨(R u107 Z2233 107),(R Z5701 u100 100),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u121 Z3046 121),Z7121,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u107 Z523 107),Z4624,(R u107 Z523 107),(R u107 Z523 107)⟩,⟨Z1555,(R (R Z5294 u22 22) u86 86),Z1555,Z1555⟩,⟨Z2435,Z5841,Z2435,Z2435⟩,⟨Z3388,Z7416,Z3388,Z3388⟩⟩,⟨⟨(R u7 Z710 7),(R Z4833 u96 96),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R Z1787 u43 43),Z5493,(R Z1787 u43 43),(R Z1787 u43 43)⟩,⟨Z2648,Z6785,Z2648,Z2648⟩,⟨Z3647,Z7699,Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3880,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z982 20),(R (R Z4995 u78 78) u100 100),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨Z2044,(R Z5638 u96 96),Z2044,Z2044⟩,⟨Z2874,Z6965,Z2874,Z2874⟩⟩,⟨⟨(R u7 Z341 7),Z4332,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u90 Z1322 90),(R (R (R Z5233 u22 22) u86 86) u93 93),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u44 Z2260 44),Z5730,(R u44 Z2260 44),(R u44 Z2260 44)⟩,⟨(R (R (R Z3123 u108 108) u122 122) u128 128),Z7179,(R (R (R Z3123 u108 108) u122 122) u128 128),(R (R (R Z3123 u108 108) u122 122) u128 128)⟩⟩,⟨⟨(R u44 Z559 44),Z4719,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5312 u22 22) u86 86),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2489,Z6031,Z2489,Z2489⟩,⟨Z3447,Z7463,Z3447,Z3447⟩⟩,⟨⟨(R u71 Z748 71),Z4858,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1831,(R (R Z5514 u93 93) u96 96),Z1831,Z1831⟩,⟨Z2694,(R Z6829 u28 28),Z2694,Z2694⟩,⟨Z3727,(R (R Z7757 u28 28) u52 52),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3780,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z805 u78 78) u96 96),Z4903,(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨Z1923,(R Z5545 u93 93),Z1923,Z1923⟩,⟨Z2758,Z6857,Z2758,Z2758⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4046,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5018 u78 78),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z2082 u100 100),(R Z5665 u100 100),(R Z2082 u100 100),(R Z2082 u100 100)⟩,⟨(R u57 Z2937 57),Z7059,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4432 u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1376,(R (R (R Z5255 u22 22) u86 86) u100 100),Z1376,Z1376⟩,⟨(R (R Z2344 u110 110) u125 125),Z5768,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨(R (R Z3261 u125 125) u128 128),(R Z7290 u52 52),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z602,(R (R Z4776 u22 22) u86 86),Z602,Z602⟩,⟨Z1718,(R Z5443 u100 100),Z1718,Z1718⟩,⟨(R u121 Z2551 121),Z6740,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3525,Z7581,Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z35,Z3826,Z35,Z35⟩,⟨(R u65 Z853 65),(R (R Z4954 u78 78) u100 100),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R Z1973 u118 118),(R Z5586 u93 93),(R Z1973 u118 118),(R Z1973 u118 118)⟩,⟨Z2827,Z6892,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z309 7),(R (R (R Z4197 u22 22) u86 86) u93 93),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u71 Z1175 71),(R Z5051 u78 78),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2151 44),(R Z5689 u100 100),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7097 u28 28),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u90 Z476 90),(R Z4488 u100 100),(R u90 Z476 90),(R u90 Z476 90)⟩,⟨Z1430,(R (R Z5273 u22 22) u86 86),Z1430,Z1430⟩,⟨Z2417,Z5786,Z2417,Z2417⟩,⟨Z3355,(R Z7353 u28 28),Z3355,Z3355⟩⟩,⟨⟨Z654,Z4810,Z654,Z654⟩,⟨Z1755,Z5466,Z1755,Z1755⟩,⟨Z2630,(R Z6762 u52 52),Z2630,Z2630⟩,⟨Z3617,(R Z7632 u52 52),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z954,(R (R (R Z4979 u78 78) u96 96) u100 100),Z954,Z954⟩,⟨(R u71 Z2010 71),(R Z5607 u96 96),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2855,Z6924,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4233 u22 22) u86 86),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1250 57),(R (R Z5220 u22 22) u86 86),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R (R u107 Z2237 107) u108 108),(R Z5705 u100 100),(R (R u107 Z2237 107) u108 108),(R (R u107 Z2237 107) u108 108)⟩,⟨(R u121 (R u107 Z3056 107) 121),(R Z7128 u28 28),(R u121 (R u107 Z3056 107) 121),(R u121 (R u107 Z3056 107) 121)⟩⟩,⟨⟨Z531,Z4644,Z531,Z531⟩,⟨Z1560,(R (R Z5299 u22 22) u86 86),Z1560,Z1560⟩,⟨(R u107 Z2440 107),Z5852,(R u107 Z2440 107),(R u107 Z2440 107)⟩,⟨Z3415,Z7436,Z3415,Z3415⟩⟩,⟨⟨(R u7 Z719 7),(R Z4837 u96 96),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1791 u43 43),Z5501,(R Z1791 u43 43),(R Z1791 u43 43)⟩,⟨Z2655,(R Z6796 u28 28),Z2655,Z2655⟩,⟨Z3663,(R Z7733 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3885,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨Z1023,(R (R Z4999 u78 78) u100 100),Z1023,Z1023⟩,⟨Z2052,(R Z5642 u96 96),Z2052,Z2052⟩,⟨Z2878,(R Z6993 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z361 71),Z4364,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 (R u90 Z1331 90) 94),(R (R (R Z5237 u22 22) u86 86) u96 96),(R u94 (R u90 Z1331 90) 94),(R u94 (R u90 Z1331 90) 94)⟩,⟨(R u44 (R Z2266 u43 43) 44),Z5737,(R u44 (R Z2266 u43 43) 44),(R u44 (R Z2266 u43 43) 44)⟩,⟨(R u62 (R u57 Z3131 57) 62),(R Z7192 u28 28),(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z574,(R Z4736 u78 78),Z574,Z574⟩,⟨Z1659,(R Z5421 u93 93),Z1659,Z1659⟩,⟨(R (R Z2505 u108 108) u128 128),(R Z6495 u28 28),(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,⟨Z3456,Z7494,Z3456,Z3456⟩⟩,⟨⟨Z758,Z4864,Z758,Z758⟩,⟨Z1873,(R (R Z5519 u93 93) u96 96),Z1873,Z1873⟩,⟨(R Z2714 u84 84),Z6834,(R Z2714 u84 84),(R Z2714 u84 84)⟩,⟨Z3735,Z7769,Z3735,Z3735⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z809 u96 96),(R (R (R Z4926 u22 22) u78 78) u86 86),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1931,(R Z5550 u93 93),Z1931,Z1931⟩,⟨(R (R Z2767 u118 118) u125 125),Z6864,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R Z268 u22 22),(R Z4064 u78 78),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u7 Z1146 7),(R Z5030 u78 78),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z5669 u100 100),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,⟨(R u57 Z2941 57),Z7068,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4459 u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1381,(R (R Z5260 u22 22) u86 86),Z1381,Z1381⟩,⟨(R u62 Z2351 62),Z5774,(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3321,Z7298,Z3321,Z3321⟩⟩,⟨⟨Z615,(R (R Z4781 u22 22) u86 86),Z615,Z615⟩,⟨Z1726,(R Z5448 u100 100),Z1726,Z1726⟩,⟨(R Z2584 u52 52),Z6745,(R Z2584 u52 52),(R Z2584 u52 52)⟩,⟨Z3577,(R Z7590 u28 28),Z3577,Z3577⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z864,(R Z4959 u78 78),Z864,Z864⟩,⟨Z1977,(R (R Z5591 u96 96) u100 100),Z1977,Z1977⟩,⟨Z2834,Z6896,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z316 7),(R (R (R Z4206 u22 22) u86 86) u100 100),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z1189 20),(R Z5056 u78 78),(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),(R Z5693 u100 100),(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3018,Z7101,Z3018,Z3018⟩⟩,⟨⟨(R u90 Z486 90),(R Z4511 u100 100),(R u90 Z486 90),(R u90 Z486 90)⟩,⟨Z1461,(R (R Z5285 u22 22) u86 86),Z1461,Z1461⟩,⟨(R Z2426 u43 43),Z5821,(R Z2426 u43 43),(R Z2426 u43 43)⟩,⟨Z3375,Z7367,Z3375,Z3375⟩⟩,⟨⟨Z665,(R (R Z4814 u93 93) u100 100),Z665,Z665⟩,⟨(R Z1759 u100 100),Z5471,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R Z2637 u52 52),Z6771,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3632,(R Z7676 u52 52),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R Z4984 u78 78) u96 96),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R u71 Z2018 71),(R Z5616 u96 96),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2862,Z6933,Z2862,Z2862⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4242 u22 22) u86 86),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 (R u90 Z1265 90) 121),(R (R (R Z5224 u22 22) u86 86) u93 93),(R u121 (R u90 Z1265 90) 121),(R u121 (R u90 Z1265 90) 121)⟩,⟨(R u107 Z2241 107),Z5710,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u121 (R u107 Z3060 107) 121),Z7145,(R u121 (R u107 Z3060 107) 121),(R u121 (R u107 Z3060 107) 121)⟩⟩,⟨⟨Z546,Z4671,Z546,Z546⟩,⟨Z1598,(R (R Z5304 u22 22) u86 86),Z1598,Z1598⟩,⟨Z2454,Z5863,Z2454,Z2454⟩,⟨Z3425,(R Z7445 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R u7 Z725 7),(R Z4843 u100 100),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R Z1814 u100 100),Z5505,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2659,(R Z6808 u28 28),Z2659,Z2659⟩,⟨Z3677,(R Z7741 u28 28),Z3677,Z3677⟩⟩⟩,⟨⟨⟨Z178,(R Z3922 u96 96),Z178,Z178⟩,⟨(R Z1046 u22 22),(R Z5004 u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2056,(R Z5651 u96 96),Z2056,Z2056⟩,⟨(R (R Z2903 u52 52) u64 64),Z7003,(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z365 71),(R (R Z4376 u93 93) u100 100),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1362 u28 28),(R (R (R Z5242 u22 22) u86 86) u96 96),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2308,Z5742,Z2308,Z2308⟩,⟨(R (R u62 (R Z3194 u30 30) 62) u64 64),Z7220,(R (R u62 (R Z3194 u30 30) 62) u64 64),(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩⟩,⟨⟨Z580,(R Z4741 u78 78),Z580,Z580⟩,⟨(R u1 Z1674 1),(R Z5428 u93 93),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u57 Z2512 57),Z6715,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3471,Z7515,Z3471,Z3471⟩⟩,⟨⟨Z771,Z4877,Z771,Z771⟩,⟨Z1895,(R (R Z5525 u93 93) u100 100),Z1895,Z1895⟩,⟨(R (R Z2718 u84 84) u100 100),(R Z6841 u28 28),(R (R Z2718 u84 84) u100 100),(R (R Z2718 u84 84) u100 100)⟩,⟨Z3741,(R Z7780 u52 52),Z3741,Z3741⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3756,(R Z7815 u52 52),(R u1 Z7 1)⟩,⟨Z780,Z4892,Z780,Z780⟩,⟨Z1905,(R (R Z5530 u93 93) u100 100),Z1905,Z1905⟩,⟨Z2735,Z6848,Z2735,Z2735⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),(R Z4004 u100 100),(R (R Z192 u84 84) u100 100),(R (R Z192 u84 84) u100 100)⟩,⟨(R (R Z1073 u86 86) u93 93),(R Z5010 u78 78),(R (R Z1073 u86 86) u93 93),(R (R Z1073 u86 86) u93 93)⟩,⟨Z2071,(R Z5657 u100 100),Z2071,Z2071⟩,⟨Z2923,(R Z7043 u28 28),Z2923,Z2923⟩⟩,⟨⟨(R u71 Z370 71),(R Z4411 u93 93),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1367,(R (R (R Z5247 u22 22) u86 86) u100 100),Z1367,Z1367⟩,⟨Z2320,Z5750,Z2320,Z2320⟩,⟨(R Z3234 u64 64),Z7262,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z593,(R Z4749 u78 78),Z593,Z593⟩,⟨(R u65 Z1698 65),(R Z5433 u96 96),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u121 Z2538 121),Z6732,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3510,(R Z7530 u28 28),Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3806,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u1 Z823 1),(R (R (R Z4932 u22 22) u78 78) u86 86),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1945,(R Z5575 u93 93),Z1945,Z1945⟩,⟨(R u62 Z2777 62),Z6885,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R Z295 u78 78),(R Z4084 u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u71 Z1163 71),(R Z5040 u78 78),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 (R u107 Z2123 107) 121),(R Z5682 u100 100),(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,⟨(R u57 Z2948 57),Z7075,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z440,(R Z4472 u100 100),Z440,Z440⟩,⟨Z1389,(R (R Z5265 u22 22) u86 86),Z1389,Z1389⟩,⟨(R u62 Z2362 62),Z5779,(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3333,(R Z7310 u28 28),Z3333,Z3333⟩⟩,⟨⟨Z638,(R Z4801 u100 100),Z638,Z638⟩,⟨Z1734,(R Z5453 u100 100),Z1734,Z1734⟩,⟨Z2602,Z6751,Z2602,Z2602⟩,⟨Z3594,(R Z7596 u28 28),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3839,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z913 u84 84) u86 86),(R (R (R Z4966 u78 78) u93 93) u96 96),(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R u7 Z1990 7),(R (R Z5596 u96 96) u100 100),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z2843,Z6911,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4212 u22 22) u86 86),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R Z5212 u22 22) u86 86),(R (R (R Z1229 u84 84) u86 86) u96 96),(R (R (R Z1229 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2228 107),(R Z5698 u100 100),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u57 Z3031 57),(R Z7118 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z517 u43 43),Z4582,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨(R Z1472 u30 30),(R (R Z5291 u22 22) u86 86),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u107 Z2432 107),Z5834,(R u107 Z2432 107),(R u107 Z2432 107)⟩,⟨Z3384,(R Z7409 u52 52),Z3384,Z3384⟩⟩,⟨⟨(R Z676 u30 30),(R Z4827 u96 96),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1765,Z5485,Z1765,Z1765⟩,⟨Z2645,Z6782,Z2645,Z2645⟩,⟨Z3642,(R (R Z7695 u28 28) u52 52),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3877,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z971 20),(R (R Z4991 u78 78) u100 100),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z2030,(R Z5633 u96 96),Z2030,Z2030⟩,⟨Z2869,Z6941,Z2869,Z2869⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z4251 u22 22) u86 86),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R (R Z5230 u22 22) u86 86) u93 93),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨(R u44 Z2257 44),Z5716,(R u44 Z2257 44),(R u44 Z2257 44)⟩,⟨(R (R Z3119 u122 122) u128 128),(R Z7156 u52 52),(R (R Z3119 u122 122) u128 128),(R (R Z3119 u122 122) u128 128)⟩⟩,⟨⟨(R u44 Z553 44),Z4710,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1604 u96 96),(R (R Z5309 u22 22) u86 86),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R u44 Z2467 44),Z5871,(R u44 Z2467 44),(R u44 Z2467 44)⟩,⟨Z3443,Z7453,Z3443,Z3443⟩⟩,⟨⟨(R u71 Z742 71),Z4852,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1825,(R (R Z5510 u93 93) u96 96),Z1825,Z1825⟩,⟨Z2664,(R Z6816 u52 52),Z2664,Z2664⟩,⟨Z3696,(R Z7751 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3775,(R Z7842 u52 52),(R u1 Z14 1)⟩,⟨Z784,Z4899,Z784,Z784⟩,⟨Z1920,(R Z5540 u93 93),Z1920,Z1920⟩,⟨Z2744,(R Z6854 u52 52),Z2744,Z2744⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z4030,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5015 u78 78),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2078 u100 100),(R Z5661 u100 100),(R Z2078 u100 100),(R Z2078 u100 100)⟩,⟨(R (R Z2928 u118 118) u128 128),Z7054,(R (R Z2928 u118 118) u128 128),(R (R Z2928 u118 118) u128 128)⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z4421 u96 96) u100 100),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1373,(R (R (R Z5252 u22 22) u86 86) u100 100),Z1373,Z1373⟩,⟨Z2336,Z5762,Z2336,Z2336⟩,⟨(R (R Z3258 u125 125) u128 128),Z7278,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z597 u108 108),(R (R (R Z4772 u22 22) u86 86) u100 100),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨(R u65 Z1704 65),(R Z5440 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u121 Z2547 121),Z6737,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3521,(R Z7568 u28 28),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z847 65),(R (R (R Z4936 u22 22) u78 78) u86 86),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1957,(R Z5583 u93 93),Z1957,Z1957⟩,⟨(R u62 Z2789 62),Z6889,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4116 u78 78),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u71 Z1171 71),(R Z5046 u78 78),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2136,(R Z5686 u100 100),Z2136,Z2136⟩,⟨(R u121 Z2961 121),Z7090,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z464 u26 26),(R Z4485 u100 100),(R Z464 u26 26),(R Z464 u26 26)⟩,⟨Z1393,(R (R Z5270 u22 22) u86 86),Z1393,Z1393⟩,⟨(R u62 Z2368 62),Z5783,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3351,(R Z7343 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R (R Z650 u78 78) u93 93),Z4807,(R (R Z650 u78 78) u93 93),(R (R Z650 u78 78) u93 93)⟩,⟨Z1743,Z5458,Z1743,Z1743⟩,⟨(R (R Z2611 u118 118) u122 122),Z6756,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩,⟨Z3614,Z7613,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3858,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u20 Z924 20),(R (R Z4973 u78 78) u93 93),(R u20 Z924 20),(R u20 Z924 20)⟩,⟨(R u7 Z1996 7),(R Z5601 u96 96),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2852,Z6919,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4227 u22 22) u86 86),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R Z5217 u22 22) u86 86),(R (R (R Z1234 u84 84) u86 86) u96 96),(R (R (R Z1234 u84 84) u86 86) u96 96)⟩,⟨(R u107 Z2234 107),(R Z5702 u100 100),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u121 (R u107 Z3047 107) 121),Z7122,(R u121 (R u107 Z3047 107) 121),(R u121 (R u107 Z3047 107) 121)⟩⟩,⟨⟨Z525,Z4634,Z525,Z525⟩,⟨Z1556,(R (R Z5295 u22 22) u86 86),Z1556,Z1556⟩,⟨Z2437,Z5845,Z2437,Z2437⟩,⟨Z3390,Z7418,Z3390,Z3390⟩⟩,⟨⟨(R u7 Z713 7),(R Z4834 u96 96),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1788,Z5497,Z1788,Z1788⟩,⟨Z2649,Z6786,Z2649,Z2649⟩,⟨Z3649,Z7702,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3881,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R (R u20 Z992 20) u28 28) u52 52),(R (R Z4996 u78 78) u100 100),(R (R (R u20 Z992 20) u28 28) u52 52),(R (R (R u20 Z992 20) u28 28) u52 52)⟩,⟨Z2046,(R Z5639 u96 96),Z2046,Z2046⟩,⟨Z2875,Z6985,Z2875,Z2875⟩⟩,⟨⟨(R u7 Z342 7),Z4340,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 (R u90 Z1325 90) 94),(R (R (R Z5234 u22 22) u86 86) u93 93),(R u94 (R u90 Z1325 90) 94),(R u94 (R u90 Z1325 90) 94)⟩,⟨(R u44 Z2261 44),Z5731,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z7181,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨(R u44 Z561 44),Z4727,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5418 u93 93) u96 96),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),(R Z6409 u28 28),(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,⟨Z3449,Z7469,Z3449,Z3449⟩⟩,⟨⟨(R u71 Z749 71),Z4861,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u44 Z1833 44),(R (R Z5515 u93 93) u96 96),(R u44 Z1833 44),(R u44 Z1833 44)⟩,⟨Z2697,Z6830,Z2697,Z2697⟩,⟨Z3729,(R (R Z7761 u28 28) u52 52),Z3729,Z3729⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3782,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z806 u78 78),(R (R (R (R Z4923 u22 22) u78 78) u86 86) u93 93),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨Z1924,(R Z5546 u93 93),Z1924,Z1924⟩,⟨Z2761,Z6858,Z2761,Z2761⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4047,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5019 u78 78),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2083,(R Z5666 u100 100),Z2083,Z2083⟩,⟨(R u57 Z2938 57),Z7060,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4438 u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1377,(R (R (R Z5256 u22 22) u86 86) u100 100),Z1377,Z1377⟩,⟨(R (R Z2345 u110 110) u125 125),Z5770,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨(R Z3263 u125 125),Z7293,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z603,(R (R Z4777 u22 22) u86 86),Z603,Z603⟩,⟨Z1720,(R Z5444 u100 100),Z1720,Z1720⟩,⟨Z2560,Z6741,Z2560,Z2560⟩,⟨Z3572,(R Z7586 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3827,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u65 Z854 65),(R Z4955 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5587 u96 96) u100 100),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨Z2828,Z6893,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z312 7),(R (R (R Z4199 u22 22) u86 86) u93 93),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1177,(R Z5053 u78 78),Z1177,Z1177⟩,⟨Z2161,(R Z5690 u100 100),Z2161,Z2161⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7098,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨(R u90 Z480 90),(R Z4492 u100 100),(R u90 Z480 90),(R u90 Z480 90)⟩,⟨(R u90 Z1436 90),(R (R Z5274 u22 22) u86 86),(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R Z2422 u43 43),Z5787,(R Z2422 u43 43),(R Z2422 u43 43)⟩,⟨Z3359,(R Z7356 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z656,Z4811,Z656,Z656⟩,⟨Z1756,Z5467,Z1756,Z1756⟩,⟨Z2632,Z6764,Z2632,Z2632⟩,⟨Z3618,(R Z7633 u28 28),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z956,(R (R Z4980 u78 78) u96 96),Z956,Z956⟩,⟨(R u71 Z2012 71),(R Z5610 u96 96),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2856,Z6925,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4235 u22 22) u86 86),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1251 57),(R (R Z5221 u22 22) u86 86),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R (R u107 Z2238 107) u108 108),(R Z5706 u100 100),(R (R u107 Z2238 107) u108 108),(R (R u107 Z2238 107) u108 108)⟩,⟨(R u121 Z3057 121),(R (R Z7135 u28 28) u52 52),(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R u107 Z535 107),Z4647,(R u107 Z535 107),(R u107 Z535 107)⟩,⟨Z1566,(R (R Z5300 u22 22) u86 86),Z1566,Z1566⟩,⟨(R u107 Z2444 107),Z5857,(R u107 Z2444 107),(R u107 Z2444 107)⟩,⟨Z3417,Z7437,Z3417,Z3417⟩⟩,⟨⟨(R u7 Z720 7),(R Z4839 u100 100),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u107 Z1802 107),Z5502,(R u107 Z1802 107),(R u107 Z1802 107)⟩,⟨Z2656,Z6799,Z2656,Z2656⟩,⟨Z3665,(R Z7734 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u20 Z160 20),Z3886,(R u20 Z160 20),(R u20 Z160 20)⟩,⟨Z1038,(R (R Z5000 u78 78) u100 100),Z1038,Z1038⟩,⟨Z2053,(R Z5648 u96 96),Z2053,Z2053⟩,⟨Z2888,(R Z6995 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),Z4365,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R (R u90 Z1338 90) u122 122),(R (R (R Z5239 u22 22) u86 86) u96 96),(R (R u90 Z1338 90) u122 122),(R (R u90 Z1338 90) u122 122)⟩,⟨(R u44 (R Z2267 u43 43) 44),Z5739,(R u44 (R Z2267 u43 43) 44),(R u44 (R Z2267 u43 43) 44)⟩,⟨(R u62 Z3181 62),Z7193,(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z575,(R (R Z4738 u78 78) u96 96),Z575,Z575⟩,⟨(R u1 Z1663 1),(R Z5423 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z6513,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,⟨Z3458,(R Z7499 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z761,Z4865,Z761,Z761⟩,⟨Z1879,(R (R Z5521 u93 93) u100 100),Z1879,Z1879⟩,⟨(R (R Z2715 u84 84) u100 100),(R Z6837 u52 52),(R (R Z2715 u84 84) u100 100),(R (R Z2715 u84 84) u100 100)⟩,⟨Z3737,Z7771,Z3737,Z3737⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3792,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z810 u78 78) u96 96),(R (R (R Z4927 u22 22) u78 78) u86 86),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1934,(R Z5564 u93 93),Z1934,Z1934⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z6867 u52 52),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z269,(R (R Z4068 u78 78) u93 93),Z269,Z269⟩,⟨(R u7 Z1148 7),(R Z5033 u78 78),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u121 Z2115 121),(R Z5670 u100 100),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u57 Z2942 57),Z7069,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u65 Z428 65),(R Z4464 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1384,(R (R Z5261 u22 22) u86 86),Z1384,Z1384⟩,⟨(R u62 Z2354 62),Z5775,(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3323,Z7299,Z3323,Z3323⟩⟩,⟨⟨Z618,(R (R Z4782 u22 22) u86 86),Z618,Z618⟩,⟨Z1728,(R Z5449 u100 100),Z1728,Z1728⟩,⟨(R Z2586 u52 52),(R Z6746 u52 52),(R Z2586 u52 52),(R Z2586 u52 52)⟩,⟨Z3579,(R Z7591 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u20 Z868 20),(R Z4960 u78 78),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1981 7),(R (R Z5592 u96 96) u100 100),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2836,Z6898,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z317 7),(R (R (R Z4207 u22 22) u86 86) u100 100),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1191,(R (R (R Z5208 u22 22) u86 86) u93 93),Z1191,Z1191⟩,⟨(R (R Z2186 u108 108) u122 122),(R Z5694 u100 100),(R (R Z2186 u108 108) u122 122),(R (R Z2186 u108 108) u122 122)⟩,⟨(R u57 Z3019 57),Z7102,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z488 u78 78),Z4524,(R Z488 u78 78),(R Z488 u78 78)⟩,⟨Z1464,(R (R Z5287 u22 22) u86 86),Z1464,Z1464⟩,⟨(R Z2427 u43 43),Z5826,(R Z2427 u43 43),(R Z2427 u43 43)⟩,⟨Z3376,(R Z7368 u52 52),Z3376,Z3376⟩⟩,⟨⟨Z667,(R Z4821 u93 93),Z667,Z667⟩,⟨(R Z1760 u100 100),Z5472,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨Z2640,Z6772,Z2640,Z2640⟩,⟨Z3633,(R Z7688 u28 28),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z88,Z3873,Z88,Z88⟩,⟨(R Z966 u84 84),(R (R Z4985 u78 78) u96 96),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u71 Z2019 71),(R Z5625 u96 96),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2864,(R Z6936 u28 28),Z2864,Z2864⟩⟩,⟨⟨Z334,(R (R Z4244 u22 22) u86 86),Z334,Z334⟩,⟨(R u121 (R u90 Z1270 90) 121),(R (R (R Z5225 u22 22) u86 86) u93 93),(R u121 (R u90 Z1270 90) 121),(R u121 (R u90 Z1270 90) 121)⟩,⟨(R u44 Z2253 44),Z5711,(R u44 Z2253 44),(R u44 Z2253 44)⟩,⟨Z3071,Z7146,Z3071,Z3071⟩⟩,⟨⟨Z547,Z4691,Z547,Z547⟩,⟨(R (R Z1600 u93 93) u96 96),(R (R Z5305 u22 22) u86 86),(R (R Z1600 u93 93) u96 96),(R (R Z1600 u93 93) u96 96)⟩,⟨(R u44 Z2455 44),Z5864,(R u44 Z2455 44),(R u44 Z2455 44)⟩,⟨Z3427,(R Z7446 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R u71 Z733 71),(R Z4845 u100 100),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1819,Z5506,Z1819,Z1819⟩,⟨Z2660,Z6809,Z2660,Z2660⟩,⟨Z3689,(R Z7742 u28 28),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z3974 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1049,(R Z5005 u78 78),Z1049,Z1049⟩,⟨Z2058,(R Z5652 u96 96),Z2058,Z2058⟩,⟨(R (R Z2904 u52 52) u64 64),(R Z7007 u52 52),(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4392 u93 93),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1363 u28 28),(R (R (R Z5243 u22 22) u86 86) u96 96),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2310,Z5744,Z2310,Z2310⟩,⟨Z3211,Z7240,Z3211,Z3211⟩⟩,⟨⟨Z583,(R Z4743 u78 78),Z583,Z583⟩,⟨(R u65 Z1689 65),(R Z5429 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u57 Z2518 57),Z6716,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3472,(R Z7520 u52 52),Z3472,Z3472⟩⟩,⟨⟨Z772,Z4883,Z772,Z772⟩,⟨Z1897,(R (R Z5526 u93 93) u100 100),Z1897,Z1897⟩,⟨Z2719,(R Z6843 u28 28),Z2719,Z2719⟩,⟨Z3750,Z7798,Z3750,Z3750⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32975 ok32975)
