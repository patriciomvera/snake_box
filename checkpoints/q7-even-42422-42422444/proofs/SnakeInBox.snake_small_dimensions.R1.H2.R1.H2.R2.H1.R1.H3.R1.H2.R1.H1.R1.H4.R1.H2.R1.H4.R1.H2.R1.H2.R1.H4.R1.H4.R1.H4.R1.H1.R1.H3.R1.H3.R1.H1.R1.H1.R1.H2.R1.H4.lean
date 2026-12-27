import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
private def s16730 : Store4 := (node (node (node (node (node (lf 90117) (lf 4228243499) (lf 3178765) (lf 1130493675550572552)) (node (lf 6346382602072256233604) (lf 614467) (lf 3539301) (lf 1130514567882424352)) (node (lf 10134659209) (lf 14295916739) (lf 6711410728) (lf 5903651732698609958920)) (node (lf 53330676293661) (lf 1859747) (lf 981886979388473402) (lf 720660608143589402))) (node (node (lf 1138823) (lf 91880723694654925561987088) (lf 3293463) (lf 1130500272888872972)) (node (lf 1695879) (lf 179226167328840) (lf 102263642112058) (lf 1130514568285077542)) (node (lf 50031738707987) (lf 14899929298) (lf 8043618180232095678508) (lf 999873890375893000)) (node (lf 15235080355) (lf 69826572574827) (lf 981886980865081402) (lf 855780692129726512))) (node (node (lf 1409392645) (lf 1531963) (lf 3309867) (lf 1130534358286712852)) (node (lf 9731940489) (lf 8043708269824413548682) (lf 85769423585308) (lf 138000521166896)) (node (lf 86322065875085) (lf 14832804045) (lf 8456536116) (lf 693631313797922828)) (node (lf 95668720124038) (lf 2056427) (lf 119854284357696) (lf 95668720124038))) (node (node (lf 1188989885118226436) (lf 69823216705591) (lf 3260743) (lf 1130494776270176282)) (node (lf 12013756563) (lf 7449747535) (lf 94562295316520) (lf 138003608223824)) (node (lf 6375596059) (lf 1008928926708908190) (lf 123151745286198) (lf 720657309608706068)) (node (lf 24741897609229) (lf 925793) (lf 1008923972731666518) (lf 24741897609229)))) (node (node (node (lf 155659) (lf 7449600047) (lf 3162383) (lf 1130507969201946632)) (node (lf 647199) (lf 1613893) (lf 3309935) (lf 1130534359092019232)) (node (lf 1237129) (lf 117112149942421) (lf 1008923970718318632) (lf 738665111585325064)) (node (lf 15100813471) (lf 195719848296484) (lf 102262098100282) (lf 882793493800976416))) (node (node (lf 1204363) (lf 97318457409680) (lf 3178785) (lf 137998105182220)) (node (lf 7600842271574581133446) (lf 4899512329) (lf 123154362794048) (lf 1130534359494672422)) (node (lf 85232590957989897410068490) (lf 122060220809366) (lf 963864886713696300) (lf 6051198665889813790732)) (node (lf 55528357437477) (lf 69826438324303) (lf 1053944574903140410) (lf 882809986475393086))) (node (node (lf 10000375941) (lf 1126004373065261234) (lf 3375413) (lf 1130494776001740822)) (node (lf 11879456905) (lf 8634058124478159274122) (lf 85770363125788) (lf 1130514569895690302)) (node (lf 8117288054694580748428) (lf 53332690034775) (lf 918836583665713206) (lf 7010501415318493364236)) (node (lf 26940786647049) (lf 2056413) (lf 128649974808640) (lf 26940786647049))) (node (node (lf 106507) (lf 105015844126878) (lf 3244363) (lf 1130511268944838682)) (node (lf 10182981046450943836164) (lf 778319) (lf 94566456066088) (lf 5682227753418909384712)) (node (lf 10805829787) (lf 53332690018337) (lf 8456241206) (lf 747678907372978196)) (node (lf 130303739076749) (lf 3187075) (lf 1053962167089184858) (lf 130303739076749)))) (node (node (node (lf 548883) (lf 12819226791) (lf 3293455) (lf 1130525561388253192)) (node (lf 1302673) (lf 116561924366530) (lf 3219847) (lf 1130514568150859812)) (node (lf 1319049) (lf 117112082825364) (lf 128651317035048) (lf 792708306576998408)) (node (lf 1335331) (lf 15973761190) (lf 8043699252721969889338) (lf 7010555471708161441828))) (node (node (lf 1597587) (lf 3691421747) (lf 3162407) (lf 1130491477332590612)) (node (lf 3288473613) (lf 48933703852101) (lf 9060728904) (lf 138002265882666)) (node (lf 8043618172539877081226) (lf 52232909840411) (lf 4295409716) (lf 7010429357724455305228)) (node (lf 94569074278532) (lf 7584211025) (lf 8456306752) (lf 94569074278532))) (node (node (lf 13221666949) (lf 12685107357) (lf 3359035) (lf 1130511268676403222)) (node (lf 1543675923) (lf 112713566560397) (lf 837755301054070812) (lf 1130534361105285182)) (node (lf 8117414157133615890572) (lf 69825364451415) (lf 1008908577555300406) (lf 882782498147827724)) (node (lf 58827831894059) (lf 137454792966332) (lf 128651317035072) (lf 58827831894059))) (node (node (lf 1155211) (lf 12819218590) (lf 3293521) (lf 1130525562596212762)) (node (lf 954848892909928580) (lf 16040845519) (lf 4295409704) (lf 6493884492663606050824)) (node (lf 10671579287) (lf 6510288929) (lf 117656200593462) (lf 882786896194338836)) (node (lf 1062952877965025420) (lf 3318163) (lf 128651317035108) (lf 1062952877965025420)))) (node (node (node (lf 1138821) (lf 35737416605737) (lf 3162391) (lf 1130491476795719692)) (node (lf 1433739) (lf 954875284410613892) (lf 102258876825611) (lf 137999849701414)) (node (lf 32437539397651) (lf 52232775720983) (lf 94566456131628) (lf 882780299124572168)) (node (lf 11208532131) (lf 1126030764498763978) (lf 8265105217603160948794) (lf 792724799788285990))) (node (node (lf 872488965) (lf 12550824083) (lf 3408169) (lf 1130507970007253012)) (node (lf 5435957257) (lf 58829979623499) (lf 119856096591962) (lf 138004682096682)) (node (lf 15944730714125) (lf 14832853205) (lf 6711410740) (lf 666609716570521612)) (node (lf 30239321546787) (lf 2056403) (lf 116556688949312) (lf 30239321546787))) (node (node (lf 1368199) (lf 35738356244535) (lf 3547567) (lf 1130525562327777302)) (node (lf 10403094675) (lf 1695823) (lf 85770363207708) (lf 138002265997386)) (node (lf 4228128799) (lf 123710025162911) (lf 112155286831158) (lf 675621313334919188)) (node (lf 90068884532267569981440010) (lf 69826438225983) (lf 1008922873220038740) (lf 90068884532267569981440010))) (node (node (lf 42334217805837) (lf 4362592289) (lf 3318163) (lf 137999447048224)) (node (lf 1252047979033116695) (lf 101553901283135817486237712) (lf 981886979388424232) (lf 666607517010395144)) (node (lf 14966579351) (lf 15101313184) (lf 128651317035062) (lf 7010555464011580047382)) (node (lf 3288719399) (lf 3227913) (lf 1130484879457419272) (lf 3288719399))))) (node (node (node (node (lf 155653) (lf 7449468971) (lf 3195149) (lf 1130494775062216712)) (node (lf 7526974222789667537028) (lf 13624713411) (lf 3162479) (lf 137999447359520)) (node (lf 1237141) (lf 14295916691) (lf 128649974513704) (lf 738665108498317320)) (node (lf 10625612834976808796176) (lf 195719848542244) (lf 1008908577555349562) (lf 720660608680460314))) (node (node (lf 1204359) (lf 91882494582086001678942224) (lf 3326231) (lf 1130507969470382092)) (node (lf 1433759) (lf 179226167328834) (lf 102263910547514) (lf 137999850012710)) (node (lf 85231410240267290920763402) (lf 122060220809366) (lf 94564711399468) (lf 5534689831825006821388)) (node (lf 1017911383462019235) (lf 62129856929871) (lf 981886981804605498) (lf 882802289893998640))) (node (node (lf 9463472261) (lf 34638576050203) (lf 3178801) (lf 1130488178931875862)) (node (lf 10805715085) (lf 8634004080183119200394) (lf 837755296490635292) (lf 1130525564072607792)) (node (lf 88521223348365) (lf 14832803997) (lf 128651317035060) (lf 693631314334793740)) (node (lf 26940786663461) (lf 2056411) (lf 119855223881792) (lf 26940786663461))) (node (node (lf 9740205152083120300036) (lf 69823216705583) (lf 3293511) (lf 137999044395034)) (node (lf 14161240211) (lf 647243) (lf 1008900880973791272) (lf 138004682096720)) (node (lf 4228112407) (lf 1004422578034032798) (lf 6711410742) (lf 720657310145576980)) (node (lf 26941055082509) (lf 925761) (lf 117656200708182) (lf 26941055082509)))) (node (node (node (lf 286731) (lf 11879702695) (lf 3211535) (lf 1130514566271811592)) (node (lf 9961593105864873607178) (lf 55531042054213) (lf 3482023) (lf 137999715483684)) (node (lf 10805747849) (lf 121510330671253) (lf 7517012008) (lf 747672310303211528)) (node (lf 15100813469) (lf 1958115) (lf 102263037624378) (lf 87966836457504))) (node (node (lf 1335435) (lf 11879694508) (lf 3211553) (lf 1130525561656688652)) (node (lf 1187857) (lf 5973352521) (lf 7516717067) (lf 138000520839210)) (node (lf 8043492070650799079562) (lf 48934106603593) (lf 94565517000748) (lf 6124985642184786214924)) (node (lf 55528894308389) (lf 13503521126143666798638) (lf 1053944575842664506) (lf 104459510874174))) (node (node (lf 11074117765) (lf 1126003273486450842) (lf 3473717) (lf 137998775959574)) (node (lf 11879587985) (lf 1679437) (lf 837755296893321244) (lf 138001460625470)) (node (lf 8117414157133615939732) (lf 69825498701915) (lf 954865381221548086) (lf 747674509863337996)) (node (lf 1333088032240467976) (lf 2056381) (lf 7517012032) (lf 1333088032240467976))) (node (node (lf 221195) (lf 12819316910) (lf 3178833) (lf 1130514567479771162)) (node (lf 14295408787) (lf 909391) (lf 4295393320) (lf 5903588682303826657288)) (node (lf 10805829783) (lf 6510338129) (lf 112158642372662) (lf 747678907909849108)) (node (lf 846773498580074636) (lf 3195139) (lf 1053962168028708954) (lf 846773498580074636)))) (node (node (node (lf 548899) (lf 16040452263) (lf 3326223) (lf 1130534357481406472)) (node (lf 1433745) (lf 954875284410613892) (lf 3416479) (lf 137999715794980)) (node (lf 87970997764232) (lf 120960574849172) (lf 8456634408) (lf 792708307113869320)) (node (lf 2617548835) (lf 1925227) (lf 918836587021303866) (lf 792723699739787300))) (node (node (lf 1597603) (lf 3959857203) (lf 3227943) (lf 1130493676355878932)) (node (lf 5435957261) (lf 48933166948361) (lf 1008923970718318603) (lf 16844980266)) (node (lf 1286173) (lf 122610245066955) (lf 8456159284) (lf 7231790286609372577804)) (node (lf 11074289796) (lf 62129856716849) (lf 1008918473160097856) (lf 11074289796))) (node (node (lf 13221798021) (lf 12684992669) (lf 3162431) (lf 1130514567211335702)) (node (lf 1812111379) (lf 1062970472097464516) (lf 981870486714056732) (lf 138001863278660)) (node (lf 1302559) (lf 105784551419033653416149022) (lf 102261292744758) (lf 882782498684698636)) (node (lf 90067113590792198824411146) (lf 8523735135) (lf 8456634432) (lf 90067113590792198824411146))) (node (node (lf 1269899) (lf 105015844126878) (lf 3342673) (lf 1130534358689366042)) (node (lf 1237015) (lf 130856783569098) (lf 8456159272) (lf 630578720528236552)) (node (lf 12819095707) (lf 15101313244) (lf 119855223881782) (lf 882786896731209748)) (node (lf 1062952877763625100) (lf 3350935) (lf 8456634468) (lf 1062952877763625100)))) (node (node (node (lf 1204357) (lf 62125695672361) (lf 3211543) (lf 1130493675819008012)) (node (lf 1695883) (lf 116561924366468) (lf 981886982408585274) (lf 1130500274633703462)) (node (lf 50029725442067) (lf 5973401623) (lf 837764092583657516) (lf 882780299661443080)) (node (lf 12013838499) (lf 15906726093) (lf 963872583295090746) (lf 91265371340838))) (node (node (lf 1409359877) (lf 169328347856932) (lf 3457321) (lf 1130514567077117972)) (node (lf 3288604689) (lf 58829979639883) (lf 123154363039840) (lf 1130507971886301232)) (node (lf 18143888187405) (lf 15101305045) (lf 128649974513716) (lf 8191020978444014092300)) (node (lf 10846928735012546469922) (lf 1859795) (lf 1008923970718318656) (lf 10846928735012546469922))) (node (node (lf 1122313) (lf 35738356244511) (lf 3162439) (lf 1130534358420930582)) (node (lf 10403111059) (lf 5436465227) (lf 1008892086894460956) (lf 1130525565817438282)) (node (lf 6375612447) (lf 1008928926708973774) (lf 116553870213174) (lf 675621313871790100)) (node (lf 1417261) (lf 1040497) (lf 116556689178708) (lf 1417261))) (node (node (lf 80999653353768227677749252) (lf 4362477601) (lf 3514795) (lf 1130500274231050272)) (node (lf 10256777044239291965458) (lf 101553901350691461298454544) (lf 1008908577555300392) (lf 666607517547266056)) (node (lf 14966841503) (lf 15101296800) (lf 8456634422) (lf 792716003695263766)) (node (lf 4228259887) (lf 3260681) (lf 1130485978969063432) (lf 4228259887))))) (node (node (node (node (lf 286725) (lf 4228243495) (lf 3244301) (lf 137997836435464)) (node (lf 7527046286980976582794) (lf 14161584323) (lf 3244399) (lf 137999447425056)) (node (lf 10805764233) (lf 1744981) (lf 7516717096) (lf 6493992579054663139336)) (node (lf 10625756950164884652048) (lf 1603336999258325028) (lf 102261292793914) (lf 84668301574170))) (node (node (lf 1335431) (lf 91882494649641645491191824) (lf 3195163) (lf 1130511268005314572)) (node (lf 1695903) (lf 5436416069) (lf 9060286528) (lf 137999850078246)) (node (lf 85232590831888008332066826) (lf 14430126230) (lf 94565516705836) (lf 5682263784414951669772)) (node (lf 1351717) (lf 69826572574799) (lf 1008908579568877626) (lf 96762929479728))) (node (node (lf 10000343173) (lf 1414164371814629402) (lf 3244337) (lf 1130491477466808342)) (node (lf 11879456909) (lf 8634058124478226456714) (lf 85766202376220) (lf 1130534360165761072)) (node (lf 103914654638229) (lf 14832738461) (lf 8456634420) (lf 720652911562194956)) (node (lf 22542605918217) (lf 2056379) (lf 123152819290176) (lf 22542605918217))) (node (node (lf 1188989886728896521) (lf 96114251527134608856825886) (lf 3342663) (lf 1130500273828397082)) (node (lf 1220629) (lf 6375989323) (lf 94564711235624) (lf 1130534363252768862)) (node (lf 6375596055) (lf 1843297) (lf 128649974513718) (lf 738671708118220820)) (node (lf 97318390243469) (lf 794689) (lf 8634085152666482901082) (lf 97318390243469)))) (node (node (node (lf 548875) (lf 12819243183) (lf 3244303) (lf 137997836746760)) (node (lf 1187979) (lf 117111747289283) (lf 3252619) (lf 1130507971080994852)) (node (lf 1319061) (lf 120960574963908) (lf 8456536104) (lf 747672310840082440)) (node (lf 15100813457) (lf 1859751) (lf 1053944574500208698) (lf 747687704002871332))) (node (node (lf 1597579) (lf 11879694480) (lf 3244321) (lf 1130534357749841932)) (node (lf 1140957193) (lf 5436416009) (lf 9060728896) (lf 138001460477994)) (node (lf 8043618172539944263818) (lf 53332287332425) (lf 94566456524844) (lf 666609713483513868)) (node (lf 55528894341157) (lf 13503584177088541343790) (lf 102263038017594) (lf 107758045757508))) (node (node (lf 13221601413) (lf 1126004372998078618) (lf 3506485) (lf 1130500273559961622)) (node (lf 792721505079361672) (lf 44535388921925) (lf 7527109337371195686940) (lf 138001460691006)) (node (lf 8117414157133615939724) (lf 69825498701911) (lf 963872580610506806) (lf 855760899175432204)) (node (lf 1333091880732491784) (lf 1941693) (lf 8456536128) (lf 1333091880732491784))) (node (node (lf 352267) (lf 12819316894) (lf 3211601) (lf 137999044706330)) (node (lf 14295474325) (lf 14966972619) (lf 8456142888) (lf 6051162634893771505672)) (node (lf 12819112095) (lf 53332689952801) (lf 116556688949302) (lf 792714903646765076)) (node (lf 1062952877965025444) (lf 3252619) (lf 119855224062042) (lf 1062952877965025444)))) (node (node (node (lf 9518817198302440800260) (lf 16040583343) (lf 3178773) (lf 1130484879725854732)) (node (lf 1695889) (lf 112163408068740) (lf 3383707) (lf 1130525563267301412)) (node (lf 1269787) (lf 1761367) (lf 94562295382060) (lf 855758701360300040)) (node (lf 2885984291) (lf 61030076604459) (lf 954865384040333370) (lf 792723700276658212))) (node (node (lf 7158066364012550996100) (lf 3959873587) (lf 3260711) (lf 137998641741844)) (node (lf 2214731785) (lf 48933703852041) (lf 117656804786262) (lf 16845045802)) (node (lf 18143888236565) (lf 122610245001371) (lf 102258876825652) (lf 7453151215494289850380)) (node (lf 11544076420) (lf 811091) (lf 1008922871206674496) (lf 11544076420))) (node (node (lf 1122439) (lf 103916332482716) (lf 3277119) (lf 137998776270870)) (node (lf 1812127763) (lf 1062970472097464460) (lf 1008892084880932892) (lf 1130525565414785092)) (node (lf 2214846491) (lf 105785658228184424664121374) (lf 1053944574500094006) (lf 76971720179724)) (node (lf 90068884478223274941366282) (lf 8523735103) (lf 1008923970718318664) (lf 90068884478223274941366282))) (node (node (lf 1663115) (lf 35738356162593) (lf 3490133) (lf 1130493677161185312)) (node (lf 1252030385236402194) (lf 62128917192777) (lf 102258876825640) (lf 5682263782215928414216)) (node (lf 14966579355) (lf 123709958095008) (lf 123153758814262) (lf 81369766690836)) (node (lf 1433647) (lf 3178761) (lf 128651317084266) (lf 1433647)))) (node (node (node (lf 1335429) (lf 62126769446957) (lf 3227927) (lf 1130494775330652172)) (node (lf 1302663) (lf 1468220762757857346) (lf 981886982677020730) (lf 1130507971215212582)) (node (lf 50031738724379) (lf 6376054807) (lf 94566456148012) (lf 909801897425715208)) (node (lf 15235063971) (lf 15906726061) (lf 8265123232001670463546) (lf 855780690384781354))) (node (node (lf 2483101701) (lf 169328347742228) (lf 3162411) (lf 137998642053140)) (node (lf 5436088337) (lf 58829979607107) (lf 128652189614186) (lf 1130514568956166192)) (node (lf 88521223397525) (lf 15101305037) (lf 7516717108) (lf 8781316788803793485836)) (node (lf 1324083581899038754) (lf 1728691) (lf 117656200593472) (lf 1324083581899038754))) (node (node (lf 40134926016521) (lf 69823350956091) (lf 3211591) (lf 1130491477735243802)) (node (lf 12013723795) (lf 663631) (lf 1053928082228723740) (lf 1130534361910591562)) (node (lf 2080595991) (lf 8265145767599913156766) (lf 117653516058678) (lf 693635711844433940)) (node (lf 26941055131685) (lf 1040481) (lf 8634058128869695373398) (lf 26941055131685))) (node (node (lf 81000833945388945089052676) (lf 1597507) (lf 3391845) (lf 1130507970812559392)) (node (lf 14429708439) (lf 14430150867) (lf 102262098051112) (lf 675614716265152520)) (node (lf 8191210140627843104918) (lf 7181475939) (lf 954865381221597242) (lf 882787995705966614)) (node (lf 7449485359) (lf 3293449) (lf 1130488177992351752) (lf 7449485359))))) (node (node (node (node (lf 548869) (lf 7449468967) (lf 3293453) (lf 1130500272620437512)) (node (lf 253969) (lf 15235326147) (lf 3285391) (lf 1130525562998865952)) (node (lf 1319063) (lf 1531270608053633044) (lf 8456241192) (lf 738665111048454152)) (node (lf 10625756967207516225552) (lf 1603336999258325028) (lf 1053944574500143162) (lf 882793493264105504))) (node (node (lf 1597575) (lf 91882494649641645491159056) (lf 3244315) (lf 1130514566540247052)) (node (lf 1695919) (lf 5973286981) (lf 117656804573248) (lf 1130525563401519142)) (node (lf 85232590957989897477251082) (lf 14899929238) (lf 94566456229932) (lf 5903624713299868942348)) (node (lf 29140078370853) (lf 69826572574767) (lf 102263037919290) (lf 882809985938522174))) (node (node (lf 13221568645) (lf 105015911276699) (lf 3309873) (lf 1130493676490096662)) (node (lf 10805715081) (lf 8634058123378647646346) (lf 85769423601692) (lf 1130511271360757822)) (node (lf 6936696433977169445004) (lf 1826911) (lf 102259413696566) (lf 720652912099065868)) (node (lf 26940786663433) (lf 2056429) (lf 123153758814272) (lf 26940786663433))) (node (node (lf 79174032212100) (lf 96114251522628260181950494) (lf 3195211) (lf 1130507970409906202)) (node (lf 46732801187861) (lf 7449731147) (lf 1053936877918584872) (lf 5460866824533992112136)) (node (lf 6375858207) (lf 53332690018385) (lf 7516717110) (lf 738671708655091732)) (node (lf 103915460010125) (lf 3162371) (lf 1008926171754922074) (lf 103915460010125)))) (node (node (node (lf 286739) (lf 16040468655) (lf 3260687) (lf 137997836812296)) (node (lf 1187975) (lf 117111747289221) (lf 3187075) (lf 1130511269615927332)) (node (lf 1220745) (lf 120960574963860) (lf 128650377510952) (lf 792708304429465608)) (node (lf 1008894837821505680) (lf 1958055) (lf 102263037689914) (lf 855774093314965540))) (node (node (lf 1335443) (lf 11879678096) (lf 3277089) (lf 1130485979774369812)) (node (lf 2214731789) (lf 5973286921) (lf 8456241163) (lf 138001863180330)) (node (lf 8043618171440365453450) (lf 1794139) (lf 94566456623148) (lf 6493920523659648335884)) (node (lf 11544076450) (lf 131407344681134) (lf 7516782656) (lf 11544076450))) (node (node (lf 11074183301) (lf 12685107373) (lf 3522869) (lf 1130507970141470742)) (node (lf 1204243) (lf 44535388921869) (lf 8043618171436002656284) (lf 1130525565012131902)) (node (lf 8117414155484147122316) (lf 53332690001951) (lf 981886979388424246) (lf 7010555458514021908492)) (node (lf 58827831877675) (lf 1810621) (lf 128650377510976) (lf 58827831877675))) (node (node (lf 614411) (lf 105015844126878) (lf 3244369) (lf 137999044771866)) (node (lf 14295408773) (lf 16040714443) (lf 102258474139688) (lf 630578717441228808)) (node (lf 14966595743) (lf 53332287299617) (lf 1008923970718318646) (lf 792714904183635988)) (node (lf 1062946280693858444) (lf 3285391) (lf 123153758945376) (lf 1062946280693858444)))) (node (node (node (lf 1106053) (lf 1450033) (lf 3195157) (lf 1130485979237498892)) (node (lf 1302667) (lf 116561454579844) (lf 117656804573224) (lf 1130534359360454692)) (node (lf 32437673631771) (lf 6376071255) (lf 94565516607532) (lf 855758701897170952)) (node (lf 2886000675) (lf 1126030764565946594) (lf 8043744288718243676218) (lf 90165859713060))) (node (node (lf 1089541) (lf 12550824099) (lf 3309863) (lf 1130500273425743892)) (node (lf 3288473609) (lf 58829040083011) (lf 119856096477274) (lf 138003608223786)) (node (lf 18143888236557) (lf 15101305051) (lf 102263037575220) (lf 666609716033650700)) (node (lf 1368103) (lf 2056419) (lf 116555749425216) (lf 1368103))) (node (node (lf 1237127) (lf 1564735) (lf 3350935) (lf 137998776336406)) (node (lf 10134659219) (lf 1062970472097415308) (lf 85769423683612) (lf 138002265931850)) (node (lf 2214846487) (lf 105785658223678075989245982) (lf 102263037575222) (lf 6051207677487115059220)) (node (lf 90068884532267570048622602) (lf 8523604031) (lf 8456634440) (lf 90068884532267570048622602))) (node (node (lf 1155085) (lf 4362592305) (lf 3277151) (lf 1130494776672829472)) (node (lf 1252047977422446610) (lf 101553310987325458780586000) (lf 963872580610506792) (lf 5903624711100845686792)) (node (lf 12819095703) (lf 123709958095008) (lf 8456536118) (lf 999880487445594132)) (node (lf 3288719403) (lf 3211529) (lf 1130480481410842632) (lf 3288719403)))) (node (node (node (lf 1597573) (lf 62126769446953) (lf 3277079) (lf 137998104870924)) (node (lf 1433735) (lf 179225630408770) (lf 1053944576715079738) (lf 1130511269750145062)) (node (lf 50031738740763) (lf 122609976631447) (lf 837764092986343468) (lf 74772696924168)) (node (lf 12013854883) (lf 15906480301) (lf 8634058113476532584506) (lf 5906235434))) (node (node (lf 4630585349) (lf 34638307581975) (lf 3195179) (lf 1130525562193559572)) (node (lf 5436219409) (lf 99740291233317385788735498) (lf 8456634379) (lf 138000521101360)) (node (lf 88521223397517) (lf 15101304989) (lf 8456241204) (lf 675616915825278988)) (node (lf 1324087980348203042) (lf 137454121795762) (lf 1008926169741606976) (lf 1324087980348203042))) (node (node (lf 1188972292932182020) (lf 69823350956087) (lf 3227975) (lf 1130493676758532122)) (node (lf 14161207443) (lf 6376005711) (lf 85770363600924) (lf 16845045840)) (node (lf 4228112411) (lf 1008928926708973726) (lf 119852807749686) (lf 693635712381304852)) (node (lf 26941055131661) (lf 1040449) (lf 981902374967394390) (lf 26941055131661))) (node (node (lf 112711552966797) (lf 565315) (lf 3457381) (lf 1130511269347491872)) (node (lf 963857191810515078) (lf 14698586323) (lf 102263037575208) (lf 675614716802023432)) (node (lf 1318945) (lf 1859779) (lf 963872580610555962) (lf 82469278318614)) (node (lf 3154468903) (lf 3326217) (lf 1130491476527284232) (lf 3154468903))))))
set_option maxRecDepth 524288 in
private def p16730 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x6e40b9816902ea054c04b83c3078a218c33e86cf016a017c1fa83f907f6123c2468487083210b443e80f501f215cc067834d0b91220e1e183c50ae609742a7487d885e107c0a9809707860f1407a80f9019e0d242e4c12f0266061224cc0b501721a0a15bc153012e0f0c1e280f50306033c44141b982e606e411f8887038e1aec11ac091014608b20dcc115034a05a40b981b5078a191432780b5040a06e443e81c704ea08d424c8261095d08d60da81690c8a05cc327827502ea1964174815301460f143f1864b039e17242c541b9836a08d430b803902ea196417481730c9e08140b48645016a054c05188890116102c24883eb0812123c1fa8401022a0694048809707860f1402f81b9056e04bc099807b1117076c11442b7836a05a432280a5012e0f0c1e08031019e036416480150c5e194c15b813b00f908d60da81750cb20ba40b9864f040a05a432280b502a622240458409091e0fd40a0862f0076017c0e28647046a0792444c06d0c95221e0b48173047e218c33e80b500be0fd42478409083221ec442c1ff0d59220e099812e90f705cc0ba86cf02a621ec31c80d111030c7407b487f85ca022a43dc17302d219f405a81750d9e054c0a0862300d221ea43ec6bb047e193211ac1b5046a191a21ac1ff032e10d2220c479088121ee174808a90ef21dc339487985921a4243bc2430d71119622b846490cb083c1d7461d816a02b433b88650c3921d635582430d7521ae056886a8c6700e401d86330c2a079431b486b80f60184427840490d3035407a47df80b211423e5c06d03a504b603983cb07920f0c1e2820b04520244062812d0fa603640a847bf8432086c2e7465f816a055c0c180f5104e10b22f8c3c9078617c2203c44108f2101a2f8c37b06b510c61ed85d083cb01c406281e5086117260da83c1014a05d41d785658cb20f6432d45438416070221dc44b091610ea29dc3b906411446156850381161f7c03044958036010c0a8812e834b0694434886e88a3082c3eb44498392197a122c18b06f508d61e583c9014602440b48451045106961e083c5034a1efc1ef8586834b0f041228565048a0f0411a8449034a1f2c29d445183ca0542224c2450a060f041e2826b0a761a340d585c8848b140c1e08511046a0914228849508920f7c2a1823b035617c2288c3c110d5140e1e085030a2121ce208808a90e3199c0da864e8a070f7c281486d85921b22434c3c1078a21b443487be90df0f041e2858710db0f04436825904c21742436c3c10af209742b2486b87be15e22fac3e30be921a612f855490cf1b2417386d090cb05a409f41b582e206d20a0c07307860f140a0486380e60f0c1e280390076188c31c814181b2050409741438186050a430c663072a19aa1afc35f0bf91f7604880970fb9217e0408085003e013416482d290bb08543f7485b8d02055c3294435886a06fa42cc0bb0d0510f6247843c90af065c0df4855891a10ca429c0f50c95214605b80b10bed213e24683f8901b071c406484b8176212c33b484d8266060a07dc08b104603ea425c0b70222180a424c3c3062a0c741b186a6908f02fc04547cb84761f2c122481f817602dc2ff47e18fc2088a1e9c3d30bd510c602580808203040408243f3892210fa082c07100860202080c3cb0792041408043f188ca022c1f9841287d310c421b83e907e20fd4231881e908b1034045481f903e018a421c27f1083022c14f840d107f123422f483d886e11e4231483b832e06f241cc281054520de1408835863a0a8a419c13f0cf520c61ca828106620afa0dac073036920be18e80f889fb143c0e784fc905b017c00180f4844b0894045482b883a03d2414c82301150fbe1f7808a904f123420e48258782140c28383a10a09208e20e848d08190fbe1f7840e904302e435f422588220894223c3f1088d207e003829e903b07f43f1481b80d601b4331414380e2050c3ee4819891e106240bc03d016a205602f808b0fbf1f7c1fa43ed811610341f6841d063a03ea409c211102301640e0468f8d1e0aa430043ef87de107c07a480f82ba03d209fc13f0fe1203601d805e9017123c2184809892210923eac3c50fa9201e36e880585b61b8a401c48f08b5200616e81610116102420683e907da11ac22f82f706920a723ffc40b01151ff60b683c50ff7083413747f987d21fde21481848feb060c04587df08510406080814a8fe7084413747f1878a0f0c039812c8fdf0f1413747ed883e121c21a47eb81ea017c20c848f07e9105e24884168f8b01d43e247e587e210da0dac3c507861f920d7c1af003a06d23f4c0730fc91f9e0cb81ba8fcb036c09847e384421f8604584430fbf123c20447dd809202023edc7d70d2d1f6602c82110faf06640e047d58122024c13747d3878a0f0c3e8c073026109b61e2826b84da028c13547cb8f9611420d0c19f03420efa3e7c19b006914ae10f852a8f9b0bf41a180ed061d1f2e24a84488f93006c018829284970f14127824a8f8f0f141254453891e114a0cec487083d066e0cd819d077d1f1617682c88f870bc405447c1867a0b5a3dfc3c1078a16aa3dec0550192019a3ddc05500cd1ee6065822c8f6f116c3dac48f08d5124e1e4837a86bf182c198861086b70d7c052835a88fb124c23e47b3867a0f423d8c0e302551ebe18083030069) (q (ReplayFast.packedGroup 6 0x206c1e183c104da223421a86510cfa199c36886ad0d9e05ac32783d3075110d6273826d111a089402d881b02a60f041e2843505d6022c221840d0cba19e424682430b16161c22f839509f9110e0b78225105a09b444684e7086a016c40d815301161024247844308920f6435b85c90ba21a52224c05b105a206c136888d02a6022c207848708aa139c1328409091e0fd4112843508921f6c01e81c900bd112602d882d1036054c12181a5039e1724224881c886b016c416881b02a61a2435c816f0dca0ba40458409091e110c21a85d18392077411044e780b60894136888d04ee139a27ec2eb014a025c1e183c107b213f40b78681059209f4141829f055219fa27ec0a5012e0f0c1e0888289cf206c1e183c10ca219f433386d10d5a1b3c0b5864f07520e5419883df0bd50ea60a982e901161034246845f0fad0e96356805b1036029404b83c3078200f40ca801503aa09f41ca886c844b20b405280a3012e0f2c1e183c707820ebc136822507520e9413a821f0da21ab42e8803303320b240f686c9072a139a1d2c82d014a0f0405183af04da0f2c11283a9111a016c1e383c509fa0e9433986b90a3e07b40cc85d1905a028c04e81c0874b016c416881b02a60294051809d012e0f0c1e083a50fc607240e087db10de00cc0cc839510f113f602d882d1036054c36883a5111e1f8a1d2c3c107460e942e843a9814a0f0405183af043a086c1d488250da10ea610d821d078a13d410d821d014a0f0405183af00b6209443b4225814a0f0405183af04da016c1e183c5044a0ea42e985c10b12173c0e786b90cc61ab41ec8121023a098435b81790cbe192a1d4c3c1078a09d410c84fd0d59089605283c101460ebc136888d00b6054c3f0881b07820f1411285d30b12173c1d488770da11f8613a86d105d609d402d882d1036054c3f0888f8392223a403c2eb100d224e36781790c9d2246204808a8a3f09d4121851e911f1724346488d905e07ec356488984861672443c887040e082434e48878d52081436848838db60b2413e828307f21b5243ec2c9081a09f4141848d0cd2117c1fc487b87b2090c13c8264906b0f0c1e083c50cfa1a0412183950662167a1e9c331072a0f4a416c42710570edc1c8469f85b61952348c0a3075d19460b7817b0cf91876045840d091a10cc0de44ef84ba13ba2b9c1db03a5157e1e183c51106096412f85a289670f0c1e2855f0b8609842c0442b83b61f72213c0a5014610861e083ae8803035403581230786109c212848d0922107421582b781ee061411ac31506ca0d6a0dcc26d0d91016e0ba81b900b61874353405b846a05a40ba81b50ca204b4174805a825b0f241dc806d0cf20c7419483770d660db4259405b8ca215cc11a816902ea05cc0da815300b61ab433c80b5056e022c206812d091a000c41542b78cf20f241e283b906ee1acc194836d063a17841318598825b08d40b48679016a05cc356857302a60244051809707860f14204840d091e12342008429083a03d415b80cf04ea04bc3558133045220b40ed807a80b71a7c2b9823502e6054c02d800310c603d4100882880b71a7c3288573046a05cc0a980a5012e0f0c1e083c500b604bc01880cf059203d420f8487081e11840458201106e1b2202dc16900b604b42108173025a20bc09986510ae608d408a81a502d2054c0458409081a103c416848f091a121c3488429083a11540ef81cf01f219ec35d8185069a099a417c20103ee1aea096c1330ca208d408a81a502d205d40b981b502a60f241e283b9025a1a7c416808b0402074433e83770d960ca41b6831d0b3120b62b9823502d2054c204840d091e1234214841d01ea034441682b707ca0612416c619028218c234fc169093104b609981690d22076c0964691815a19442b9823502a601ec202848d083a20ba2b9c5730ca305d40dc86a70d6e04540d280a50146027404b83c307820704019838f05921b941ca86da8ae706e42b9861d8d3206e4174823502e61a7430e815300da0804045840d091a117c32888370d4119460dc82e9046a029404b83c307820b2413e8283063a0a74154869e8ae70ba411a81730ae6117c230848d090e103420f86510d5a21ec101838f0da119462b9845f091a10340b481530d2219e405a865100de0e3c04587eb84121ae2348c57308be1234206816902a601b4100849901151a3e052809700b60f0c1e08691059209f4141831d0d1e0a723edc5c90d1515ce2b986508faf029404b83c307821b24164827d1069194611a816902ea05cc0da8153014a028c04e809707860f041e283b9038200bc019812f059204cc34086c90d6202d4036820101161024247842903060ca412f8259063a166a2e4c0a3013a1f5a2b9c837046910d6051809d0fb508d60dc8115034a05a40ba8173036a054c32486450c9e196405a82e90c9601b4100808b081a123422f84350ca60e5411a4435814a025c1e183c1059209f4141865107f30aa414f4235871e196a0dcc16902ea05cc0da8153037208d4322864f0cb202d410282e91112022c206848d0866215c325423582d2016c11a83f9084302d440f867a87f308d40dc817302d205d41fc81c70d761b0c33d86ab086a121c20f842f10fa220c15b43f98372054c1fc82050377108423c84370376003c00287ea88430ff4210882c87f3) (ReplayFast.packedGroup 6 0xab4400417d83ea07ec05480c50d55016e206884f00c5012602d8049017205f433641ed862a03da0f2c6e5063a196a0bec427077205f40b7816b065205b402480b90d66195436582430dc61b840ebc3c507a505f624c8048824b090c0944121800e018208dc413011503ce12183c1078a110a06bc6590662194a03bc5d106ad012602d881b02a6109c27e80490ce6198c13c820301150126024842707860f041e2812101ae01dc2cf811b02f61ab436881d7072a1b2203bc12101ae03cc024815300ee046c0bd86510802193a08dc12103d901de09080f3023601dc0bd81e4824303cc024842707860f041dc817f02da05bc11286ad0da2075c3278329063a1b241ca83310bb9035e06b80f3009213f4213805b1036054c090812501160e940be412581e6012402d881b02a61024205848f092210a4212812501aa193c322817b0cb206141b686548243035c079804909fa109c02d881b02a6048415b808b03ca0e960bd83578d5a080c36842b78092054c1e18409081a123c2468429083a07b41a3817b0ca20adc44941ed81e6079602d817d878a09ac0be40f3809213f4213805b1036054c079817711261ab436882030116102c248846703ae20c436441d780b6206c27e81530092109c36886ad0406022c052809707860f0408cc2c907f20a0c36340d78092109c02d881b07860f041dc811d0232035c0bf816b02da05bc112864f06521ab4368831d040617741ca83a881af09b403bc133009213f421381ed00b6206c0a986ad0da219f41018135026e022c31c8623081607943ee84910d1a076c1f5843f0749012627e842703da016c416881b02a602742e8808b081610342078491091a121c212843f08be11dc13c80d702d605bc03b804903ae048c215800f01a603540e9862f03b611440a1864703c2185a0ebc16f02d6016c052809707860f0443b82430bd61acc32586b70d620ab418e82c904fa0a7203bc81b07860f1403b85a3025203542b2407790ee090c32586b707b20c741ab40498266016c416881b09fa054c21385d1011609e406b816f02d61034246845f0816124421f842503da027408e842b009201dc22885730b92076c0e981d7032a191a2e4c0a50122025c1e483c3078e0f0442f457387720ca41e287e30c5a0f4c30b407787720ca41e2807702721f8c32083d30c5d012604e8153105a016c40d81ed09fa109c2e8808b04f2035c0b5816f08561fac206848d08be102c248843f014a025c1e483c3078e0f0422885c9009215cc41a81d703b61f74312882505a9075e02d881b03a6075c0ca86970d2a0e5434745c98072172415782ad0dbd172602d881b09fa054c21385d10a0510ae1dc8329078a1ae432583d30d6d09e627e842700b6029404b83c3078221f43f040d780b6206c27e8153084e1744045840f090e11dc206848d083a1024247842901ae09e435c86b30cf210ac32f86b707b20db41aa427981ae016c40d84fd02a6109c2e8808b0816124421f8425048609e4091442b81ae016c40d84fd02a6109c2e8808b081a123420e8409091e11ac21480a5012e0f0c1e086b30cf20ab432f86b706620db435882f7042f0b2c16240d781ae016c40d84fd02a6109c2e8808b0816124421f8425042e090c0948279801e074c0ed881c842f04cc02d881b09fa054c21385d10116102424783f503da1acc33c82ad026e187c0f2868b007a018206bc13300b6206c27e8153084e1744045840b092210fc0f68217023a172431f80d7000a00f4319868b0c3610ac0e940d780b6206c27e8153084e17440458409091e0fd406b836504f21a0c33fc2ad00c119d616582f684f3016c40d84fd02a6109c2e8808b0812123c2148279030d035e02d881b084e174427e81530116102c248843f023a103424685c90c7e046c099841d0786035c0bc835b062a19d433f80f70c8919fe09a80f70c5d19d602d881b02a603dc2b9c64b0c2e191c3ee81950ae518fe09b86790cea06540f081d281af109c27e805b1036054c2e8808b023a046c099840b092210fc1f58257014a027404b83c907860f1c1e083b902fa19fc09a81370c7e035c024883510d20c3414682c9006a0b540c887dd002a076c14081d30d6121a606b80f08c7f0f1431e86410c7e0db41ec85a4906b0294048809707860f0416280830c4e0cc43154049884e174427e805b1036054c02880490fd6189233fc4270ba2095c27e805b1036054c052809707860f0434486790d0e1fac41a867f104b0a0c16445c98b9220b240ec1ed0122028c11447eb81161034246845f055209fc14f47e38cb218fc31580d50272048a3f0c05b0fb7069443086728faf0e5415f465f80b6198c0a981790c9621a42008259030517ae0a9816b02de192c35b831d07b20cc41ab45d184021faa1fcc40d091a117c13e83f88b5719a401f82a900c113f621382eb05ba1b8a273c0d501ed112616486b0844b1944367816d0d0d07b611281ed04da1aea221c39507aa16aa21ac201048600440098129057a07620f6c05b044a199441686ab0486054c05280a3013a025c1e583c7071e1b1421a867b08861b0c0bc864d080204cc09a81370c6e18842e481ed0fb9110e355824307860f041e283d90b460cc435e82c90066070221ac3c5077205ac0b7864d06521b0c1e9c31d07b2166a112c0a501460f041d7822500b6))) (q (q (ReplayFast.packedGroup 6 0x57c035808b08121034247848d08d6117c1e9445580ea0f0c1e082c90506009c16283c7041602a406287c087a708d41e9829c85a71154169443584ea161a02dc15f00d6016a169c267040201ac0af808b081a123422f802100920f0c21a80f305a60d8c18a858f85420f5615686d685a7099c100806b02be022c2058491087e10d4079840d091a117c12183c50dae0ab416981d303b6163c35e83b307aa16b22c7c095014e08a221ac0210782163c21a86dd05e20ec22c7c59304ce0804035815f0116103424684330b1e1a8435e81c71075177615786de8b2700841e08593041610d436e85c985e20eba21ac267040201ac0af808b081a123422f840b092210fc2128021086a110c2b9459380420f042c786dd05e221922c7c267040201ac0af808b081a123422f840b092210fc2128409091e11ac1218021086a15cc02483c3055a08d414e82b9062a07641b1819705e21aa22b9c04907860adc28fc363062a0a8a15bc2f10dc508d61e182ad053a08d417b42678042099c15b82dd0d650ade1e1804905da0d841b2807507820b24141827d058a0b2c35782b70552116c247846b05ee1aca133c26705d6147a2b2c6b107860a0415b85650d661aac1d982ad05f608d414e42b780920f0c1b18315056d159610584988a3f128c13344fd81960dea251c20900d6057c045840d091a117c35884430d65099e01086b907820bc413383b184260eba133c26708a211541d844a1838e06ee11f81ba88ab0b8c16e86d688a307ec102869a8763057c035808b081a123422f83c300920bc41b183150d620a0415bc29d055a1aca133c2f100bb0f04432405b81aa08fc07d40218042016c15b805d044b0894035815f04ce1b9417582030116102424783f5081a123422f86e505d60486090829e856f016c35b4267855a1b82112c0b90dc1017613686ce80b7008402d82250762017422482250042016c1d8805d05e6080c174816100d6022c204840d091e1234235845f04da1b2c0f9c2ad00ea0f0c1e084a080bb0584035824300ba082c133805d04160804174808b056e1024206840f07b2123c246848708d6117c22a845080bb07cc05c86e307b20f1427f805d0b1d07ce10082e901161024206840f091e1234243846b08be11540f982b707b2114613284a3078a114435f44a387820f0c03a82e9055a128621382a104fa0d2433a82c6856f0ba4100808b081e121c22a840d091a117c204848f08d60f1436286e3056e0994228c5ad043e13fa0f9c05907960f1c11680c508a207cc1154499812a08b2224c0b5016e02e436586bf08231ff434143b1804220aa1a8c283018a0b5a15bc2ad00ea0f0c1e0835106960a7417b827d05960b1a112c049078a089415b87f30d590bce13686d0856f0894356827700421ae434c820700b601d41e183c1014e0b1416482cb04fa0ada13bc0490fdd099e05b8820844b00840dc86b305d201ac0b085d10116104423c84890d720f641d883ac837302e4359405b80420cc4174816100d61b5c05c822503ea022c207848708aa1ac40dc83310dae1b741e2824307b2016c105827680b70cc402d86dc844b0cc436b80b900421b74174816100d6089435882030116103c243845504cd09de35e83b30b59099e02483c5010a080c0b083c504860f6443d84a30942099434080a9019609dc35e422580420bca02dc24302c2080c1ec826706621a8443d823f0d02041c06b402187860f04010822500ea0bbc16482830daa00fc15486e100d602e416e842103ea083c10982150d861a9c36781c702be016a112c0210db601ac37080b905b608940fa820f0426085436186a70d9e1adc0e3819702be1872221c2db0502109e156829e844b008436d86e100920f141128021055a0a0416d80b900d6057c35b8201108109e6246845f053d05f605b80ad0c410086010821503ea029c04c833107860f040be86c90d960b1416482cb04fa09e20bec0210426083c0fa80a701320cc40b0806b07860f040be8427058a0b24165827d050609e435186bf0da6071c05b82e9007e0aa402dc05b011510ae23582f8884f1b5c35e86a101720b7c0cb81c70c3905f6010809f02f900861e08021075d104e15683d385521b4a010c021066201241e282ef01090e9602483c504de1ab2042c26f0d9100861e083a5082608041e9833102c2008403583c101ae1b5c06a80b905be022c204840b081a123c248848d08d6109421f845f02460ebc36b82df0172026c04a82ad05a602140e9441386620f0c1e086b102fa01d41778027059110060ef851e87a7015c01083c102fa08041d283c1075e01ac19886d70172058416f808b081a123422f840b092210fc2128409091e11ac1fa809b012a0ab416981d3010a048c1abc00300c10b4e009829e810b04cc1e483c703b60d5c0408085009a0b4a1abc6d705be0f241e383c505aa189c03c859306960bda010c02107a5089613786ce8043008403583c307820d5c03a82ef058a0b24165827d080207d410a82250d9510061e083a506ad0fe613686ca86af00841988049078a1b2410a826e80430cc41e183c104860d5c0108027014211221e9c3d30d9e012442e43d384861ada1d4c04904dd0e9617783ae86af090c0bec33100920f241e183c707821ac403a82ef058a0b24165827d05060b5c0be82b78d6609e603582258172) (ReplayFast.packedGroup 6 0x71c25e4235822e1aaa08fc11700420f0c1e0811f04da09dc11a815f0c2e0bcc35682ed07661b241ca85e8846b008408b811f04da09dc03b82ad00d60f0c0458409081610342478491091a0fd42358425087e117c11a834704860bcc1d983a50bd90d1e010806b07860f1409485a10006003c031821b03a509de1e183c1078a21d4362859f0b4609be1d085a0846b0f0c35686ab0d720ecc2f683d90d6e110c11a411f814e01241e282f104ee029c02483c504de047a112c6c3063a193208fc2ef022e01ac11282ef05e20ab408b806b0d5a1adc08f86aa84ef09bc30b4267848613e2112c82f04ce022a08fc1fb01160fe418b86b4822f01241d8811705ba0b6417182e902330f0c37086d708aa0d8208bc3b10416012408b811902be163c08f412587860f1412183d90b4504661d8820b04ee045c1d8820b004201ac02483c3068e108403b808b08161034248848d08ce117c3658119024a08941b084550aca0f5414086330ae504661d8820b022e0d1c210802107860f1408c82430b460f643714347822e01ac1a3844900ee022c365840b0922119c08b844907620084035861b044a0bb415b86330dad112617886e0868f045c365802107860f1425181198d66045e1d8820b00b20084035804907860f142ee811902be047c3fe80cb0c2e02a40388075093a188c36481170071046631285dd07620084035804907860ab408c863f00ee022c205849108ce049435682f30d9e18cc1b084550d910496206848d08be102c2488425076200840358049078608941b18361062a115414e856500220492112c2250d6d04662ee802100d60f0c1e0864700ee022c205849108ce0d1c35682f30c661b2403a8118868f17741d8820b00b2008408a804907860f141a380cb0152127425c83d910ed0d1e207848708ee0d1c01083c3078a11241ec85a306aa090c1b686788c8f177431fc3b104161082319c2810fad18961d8804904161fba1a6c3c3078a168c2ce834d0b2d186e35b82ed0acb1034246845f0812123c23585650d71185e0af81610d9d17ae18b86cc83a30f240bf836d06ee07422f2c48f07ea01922eec0950762147e105822c83a30f0c1e083c50b3a179c2f281d104c61ab2133c40d091a117c2058491084a110c21382670d910ec602483c50ff60ec221bc36d030d0ec621b86cb086e0ec416c805d080b0bac37143b1876210dc202815f00d60174443808b081a123422f851f0dc5127e178839087630ec421b802107860f1424f86e10dc60f642d182430d65128e12183d70b45127e0af843700d60bbc36b86a305020814045840d091a117c2ee829e886f0b7425184370762008403582f105da0bcc36482810886127c22e849108cd128e16e84370946017444383c300920d8c18a806b02be022c206848d08be13f22d6c075058913f615682a0894710dc1788887055a0bc4176806b02be022c2058491084a102424783f5004213f425186b889fb090c1abc357025112f60458409091e0fd403180050c39127e3eb86ac89270dac1aa4437876e10dc02e839088930f241bb802107860f1437286890d720db44444437876e10dc367869d02c20e4416e806b05de1b24221845f091a1034442808a886f0ab416e806b02be10dc443808b08121034247848d07ea117c0308007084d10de0af82dd00d610dc224808b040a1a9c18b86a488930bbc16e840b081a1244246842508be099c213443785de057c15682dd00d60fe40458201040a1a621fcc40b081a1244246842508be0a74133c15f004201ac00882810252090c358402184ce112401043a78116208c07b402184ce00841fc42d381161024206848f091a0fd422f808580c2001c14e4021810a0f0c010804905a60d841b28363062a099c16e82ad074e0ea4179826d0d760ecc23643a9842610821d3c0850786008402482d306c60c54133882b04e70ab416e842103ea0854356869d0d76065c0e38273053a09f414085930d9109ce2318479086e06f2042c3c300420124169836104ce02142c78492823f0f140aa82730cf902161d4820b00920f0c01082d306c2115413383c5010a099c1698021078601241b1831506c20d941d4820b055a108417982dd00d60f241e083c505020a7422d845f091e1234235840d05f60bdc16782b9074e022c08f849f09fa0f4a1d3c3c104060e9c30f84bd018a0f4a2c7c7fd0d95147e17583c300920d8c18a851f04fa0a042c7859387860f042c6c0750591147e17583c30092147a236c2a10f6e0bea1d4c3b105a70b4c13386cb078a029c1d443a587ba0bea169c26700420bb40538049078a02141d2826700420bc417982d3055a0f041e283950b191016178882a874b099c01082f105e60b4c10182ed05b2029c0358049078a047c045840d091a117c221808485a7099c05383a4846b0bb4358403980720a04167807d080a100c246849108be11b411a426784ce02b405c862900e202dc35f80ab00920b4c1d883d380b2082c05442d380420bb416943b180ba20aa169c2670172008415b86d701e61aca133c3d300420b4c176826707820bac16e86e307620f9e03a83c307820bb4164828304fa017403586a30d7e1b4c0cb81c7007e0aa403183f5091e0f9c00a80d301aa18f4081865487a70f0c010804905a60bb41b1831500ea0f04164828304fa0b1416582670402)) (q (ReplayFast.packedGroup 6 0x12409880d90fe204cc15b80ad00720e54104834d84ea060a0f2c34707860f1403980490262033c0da8807004206941a6806f01161034246841d04c60d5c1ca81e501ed0d5e44086b684c7098c32d434d8d62194c36d806d063a0e9a0b3c6bd0d560e54362401582ce0ea40b3834d036a0d44062817d08a2005435e86a10942194a1a8c02100920f0c1dc8351023105f602480b5016e20cc0be401585020b8c037845107860f1403980490262033c0da808b0812102c206848f092212341fa83eb083a10cc1ab80150c92212407b401587860f1403980490262036406781b5032e005401d86370c5e071c11f87e686af0f0c1e28073009204c406c86ab0c6a203434c4351864a0d8a1a6c167004219ac1d4828105c603140108665016e19840e3834d0cde0f0c0248363062a0abc14e85e508b50d360108661038e198c0cb82e300de07ec05b81190c39059e1c78166837320bc44686aa815b02b431a86b3007619fa0b3c3c501360f0c02480c502ce04c406c80cf036a00841788119015a0b64228835700da022c204848f07ea06e405686a30c7a203435f41b9818a114401082f1023202b41e2809b078601240b38131036a033c1ab806d0371059e01082f1023202b416c86650cd619b40fd8116818b00840d2804907860f041e280c502ce199c43882f300e604c44318031069a01b410183950d920b2416c82ed015a1b2c36782ad02ca140a1a6c6ad02cf031402483c907860f1c1e08167074a082c1a6834700ea0b14164835107a50d361e583c907860f141a6434780421f6a0b3c167074a02841a383b0876f01b407d43b1804219b215bc021034a0adc17686d7072a1aca1d2c0c510550d5e16c86b10d32192c037823f0116208c4294167818a059c41580a1068f0f0c1e2809b009204c40178542857b058c32d865304c70e5432542098d1204fc316416781720b6401081a50ce6082440d886105da0464338808b07b21024206840f091e1234243846b08be11dc0f98492818b008402483cb07920f0c1e2820f015a059c33386cb00e61fc4098802301b2031401088710cce218c16c82ef05e21b243678281068d059e02e8167015a008402483c3078a0ee404d82d905de0bc408c82bd0cda112436b81b5026201bc32a8329019e0c742ef859704c60d5a15ec02105e2046417782d90136059c056804907860f141dc82bd0d6219ac36d806d040206d409886530652033c18e85df0b2e0d5e13080fa857b0084178811905b2026c056804907860f1415e81b50262033c221811708c2080424386b70c96107c44042bd80420bc408c82d9015a198c100811682cf02b4107802100920f2c1e483c3078a059c33386cb00e61fc4098802301b2031401088710cce218c0d282d905de0bc436482bd0d9d0d3603987f10262008c06c80c5818a02a20b3c3c1041e02b40b383ae815b008402480b5015a02e43418629027e19b20b3c02105e2046417782d90136059c100806d00920f0c1e2808b081a123420e83570cda11240da8131069a19521abc02100920f0c1e281170cd61b6c0da81310ca60d36067888083730084178811905de0b6404d804907860f1408b866b0db61a840da81310ca6033c11f83ec82cf008402483cb07920f0c1e281b902ce1acc33182dd00e61fc409880d9069a0f4c062c0c5019605421a6c0210cc606d432583c3078a01cc024813101b218d401d81a505de0bc435886b7057b0af41a3c2ad063a09de0308273853a08d640183f482cf01740dc802105de0bc434c86b10232081403782d90042022c206848d08be045c3368449036a20dc32a411982c6059c32c81b50ce1045e03783f10885008608b80b701721afc0108117017202d420840218092008408b80b7017208d41e183b707820f1435f86cb0dc61acc12181250b3e1b841ca86d705da04641c84235822e02e405680b70156008402483c3078a1afc36586290d66083c1218071093602a4178844900420f2429d83730699045e08b8234823f09d42c0411784e6045c16c83a9023e0b8c17486d707ce1b82137c55f096508d608b811f0809045e136811f0d9609cc08b811f0042090c11a4267862a0d8a11ac3c50786168c1e0859f04de1b8a08bc11f04ee01ac1338117046a2234045840b092210fc21286b30d96047c010806b07860f14121849d0252049c00780d30266074c0ed81df03ba18f431486930752013c04a808084ef057c365423584e6099c08f802107860f1435182350d9509ce08f86b284cf047c08b86be823f0b7408f4235838e099a10bc3c307660f642f6411f84da045c11a811f055a008402483c304ee085c0af861705e60d8c1b083b3062a0d942364217846a01dc010811704ee047c156806b07860f0404584090816123c248846b08ce09cc17986ad076618cc25b82f9042e1b22139c23500ee01ac045840b092210fc2128409091e11ac1fa8021022e09dc08f82ad009209cc121834684e70f0c35c83b30bda0bec1ec836506c21ada11ac11f078208d410a83ae846b045c08f83a900920f0c11a815f0c2e0d8c18a8272846b0ab408b806b046a20bc04584090816123c24883f5084a0e941ab82430d3a071c0324357804201ac1ab43a580d6045c417808b081612442128409091e0fd4010887506ad08d608b8235074a11440fc869c874b08d4156806b0d32) (ReplayFast.packedGroup 6 0xf241e186cb07520bc41bb86cf06620db42f383df0b7d0176024802107820f1402e86bd0d021ac413a82430b16161c08f807d024e1b7202ec021009201e4059805d07920f0c1dc837b06b60424192405d8102017412186c30d0e09d40a540b38042012403c83a9012a0bc40808043011301640334079802a181c03c807d024501260248021002a02cc30440498092005430580b3004101260108049011202ce064851e8113005430980f30c090126024802104160f042e4407f80fe1a0c059861880ff02f405786288093206c30b80490d921b3c19886cf05ca19f4365807f03a20db4045840f090e11dc2f58352809300841058049009703241164049802a1814121812c8043012c0108015022217f2010c04b0cd6012433384510cca1974044882b0cce008405d815900de022c206848d08be05f2044c0490096199c22886650cba02ec335806f02b219c4174808b0812123c21482750ce2197405d84370cd9012e0258089030300540a6c1110c11022602580490d9201ac33e81550112219c35d867d0d3a0bcc36583b3017607e4045840b092210fc1e086ad032e0e540ea87bf0a1d02260a682f107821a441e483c3011105f617883c307820ebc0518363062a20e20a6c67d0d761b3c19883c907861b2c1bb836d04f616fa08cc11904ba15aa0a5c3c307820f142c0858706620e54372412787421622025c04b105504961ee84d8824700541e083c50c2618142ff8395048610d2025c3c100960294348404b80920054025860b02221ac412186bd07920f0c3408275024a047e1e183c50b02162c1e486db06960dd42c14105881e022a080c3cb07920f1c1e281f1029a04041218105023e0cc434384010c55047e1e183c50b02148413a81df0c3104161e183c50cf6188436181370662133a080c3c30d56187c33c86b7026e09d419884d280f300541e183c50c0a181c2ff835f0486047a025c0490096044403c86990486012434d83c907860f1433b82750b020cc409286a680f30124025811100f1035e16d884680f30124025845107920f0c03c81250182057c03580810486065c0a5840b0922109421f81d303b604140808133024e048c06a80d68297050c35f86830dc202ec43f414385b6022c05f80bd0cf50406060810081030f241bb83c30d5619e435b86b304ea0cc41b685be80f30f2c02483c907860f1c16a814d024a0f2c1e381f107920f0c1e283770102090c0a58331099e16442ce85810a4201e40c0861881030f241bb86ab0c3e19e435b86b3059e09d41b685b2809711440af806b002a180c30686050c0e02fc16d8243032e022c2058491084a10fc0e981db03be07742fb860100e2012c0be8143018617e404080d30266048a0bec24307920f0c096812585e2022202ec331024a01720a5c3c50c561a1c3708137059e1332096c3c906ee00541e183c506be184430685ff06da167208cc3c307820f142aa854f05721522062c10f029502b6261825f0995017637283c900b902261bd836080bb0ddc02e86e280930124415405d87860f1412181250b3a0db434440498092017203fc6cb017a19f203bc0150bfe02f43064049812a00ee107822c802b09b400a402185b619b200ac02100920f0c1e083c5018a005433386bb10e201cc0da813102fa00c4067803b0d920b2416382d905de0bb416586ad00ee0bcc367806d02ca0824045403b8042005433383c3078a01cc0248131004600bc0d2803b0d3a1ab41ca82f30426070203ec2f1075100ee0378021002a21c433383c3078a01cc024813101b218e43f88133018a05f443186bb101a0fdc24884030076055c33e86cb027e188c167807c8077031400a86bb004221c433383c3078a01cc024813101b218e40be880d07ea123c20c840903f201bc067808b01ee0b64172831506c61b3a00ac0c5004201241e183c1002a01d405681b903ca00ec043808902320bb41b18593058a0d4418a827d05060b2c0da86650ce6104c14e866d08b61ed40eb403b87820f0c03a8049078a0ee40f981ed0fe204c40be8031019e036416482c705b20bb4165832900fe00ec104808b00da01a432586b70c3e04fc096420988121034247848d08d610740eb865511021b820ebc2ad039f0ecc17c403b8d721904371806d0076144203fc13300420694361864d044a18dc35586c50d7e0f640eb803b00da0ab40e7886b0a5201fc31041ed804201241e186650c86206c33980b705d6022c204840d091e1234235845f03da164c13e82830cd20aa414e8315063a0d8c33841f3804206d4332881b0ce602dc175808b08121034247848d07ea11ac22f81ed0b260a0c2d541ed804219cc1758665016e0bb4336867103e6085a0f2c2ef075102b61e18015018a008402480ad010e022408c82ed06c6164c1a8831504fa0a0c0da86690cca1984209803f038e09cc03140ad818a0054228882b00420124177859300620a0c3e986690cca198440d803f055202dc0e3806307ea123c204808b05ba19b201cc2e71009005600a80c5004206941a381b502fa059c15e834707860f140398049026203642e8880703ca00e4358863b00da00ec0458409091e0fd41ea806080730f0c1e28073009204c406781b50ba200840d2806f04c6022c206848d083a00e40f6836280731744037808b0812123c21483f5004206941e183c500e6)))) (q (q (q (ReplayFast.packedGroup 6 0xb36198812880f707dc03d42c981821eea163c76706361d5a11ac37d070608d424042c583520e22161c11f08950b0619d8208857f07840ee874e857b1d240ef8790857701d403882d485730e2c1df42b7827604d43a0429b82721d1a06ac0d5074d0a6603782e502590a46065816d015105be065816f01510a1e1be838684f70b3c166873284e7022c1cd80f284df030c39b407b83be01ec20387ca848f091c135426d81a20354392426580a600d2131c09501260eba127c1f7032a077409e424d82e2036c059422f82ae20a407c422b845e024c115424986760dea00fc291003e0a6a11ac1270475089619c82ff061d085e17e831084130bf418741f3849e0f420f8c04d010507be14f823500c507b619f8150807f00fc154829f03d708d403041e98192079e02387ba83cb0a6419c830e83b320643fb41d782ee1fea0e9c17b03a507561b782f683a708543e141d1882e03a20e0c033036506e607b87ed037d06d6049809104e106960198294830f0ad40324183903210520c0c12d085505f60f783cd03d5059e10a8270829b0904134414b84460f8c1104149850e0a141df406783d2019a0a3c83d053d045e17181168287055c40b405b840a016a0a0c15701ed04fe16e8426827b01b40ea412980d604a203dc06900f504c603681d8825f01bc15f412d891e2242095c48f0905049e22c844e824711ec23a411f891611fa08ec45708e5046623c8488822b121c23b4101890e10ba07fc0d5101d03ce03a82c081af01d416140c587820e5a059c05701fd020e038808281170f041cc4089878a0932040c3c5049101fe03987b080fb01cc0954015802a183a03bc0150c19019e0f383d080bb0f6c1324049816e2032022c149079e051a01cc16f06c500860248021002a00e4088860b0c1201bc0b487f1027a04cc09f81b5002a181c2fd88510bee17e40fd81630082011403d84030922102c06b860c808b00540ef8604807301240108115002a06e401c88710c121b2433e86bb02ae043c03780bb0c720344366804502ea1b3c171807e808b008408a88710cfa012435d86c902ae06e402e87f08073012401081b5002a0f241dc80390c161af43408653021e02ec13a86d9008a05d436d837506460c641b485ba808b1b640da86530c760344340885b0fe204cc0c1842d091a107407b8315063217c436d4039809201140dc802100ee043c03e81630072028c0ba82e300ce18c4342868701a20c640404067836a0ee419183c906ea058c03380bb04ea01bc03983c3078a01e409781330fe9019e1e286c100ce1b0a03cc059005e070201cc02100920f2c0dc807700fa058c03983c907860f143f8813102a2033c060803900f20224040c08101ed02263428315063217c4343403980b20b640548213007101e601087f1026601240dc807d02c601bc03c80bb04ea1fd203cc02107860f140398131005e012408a807902ce0692040c41f090e103c040407d80de01240dc8021036a1a7c03e407780de06d400a8607103e17ec2ff816304ea01dc2fc80d1011205d430882e501161024206848f091a10a420e818701ee0d241374089802a06d42fd806f07861fc40998183085a10bc2468487083a103c07b808b062a0b6417283630c2101de00a86050c0e0f2c1e3814101b217dc0f887d303be05d429383d70c2101160248021022a005402288710c121b2434e867d0d76055c087806f017607e431c80d10d9a01dc3f881750d9e0ba403fc319074d01de366867d0d3a07e40ab805d82661b2c05d806f01ae0dbc3fc8408808b00840da8049002a011430586a10d7a216c3408653021e08fc05d82750c76017420c86d9091e10a40c3836f0dad0116010804904de114408a81a500de0aec03e8163008a0244055807f01150116010804900ee01143dd407f80e60f0c1e287f1026204cc067807e810301bc0a1808b10b21afa03fc16308121034247848d0852107407a823f0d3619dc425834c80fb06d4322864d02b202ec13a808b0812123c21481870306195c1b481330cb205d43f8407784de04540d282bb00de11440da8073002a0f0c1e286030c0e207c2fd85ff047e058c13a808b08121034247848d0852107402e85f901b22134097405d81a203d2024c021009201642a1802f0fa604540d2805d003a0244044406786d20c642b7859904c2178202ec049002a182c302838f072a184a024c021009200540a68169027e04540d281b5022209bc00a83c9078e180c30585fb047e0ae416a805c8093008402480150c1201143de404b87c6061a024c0210096221c0244045808a01cc1e583c907860f1424a40498092043c064805500ee010c033407787960f240a887f102ea054c08a81a5036a01cc1e583c907860f1403f8151025e033c03b86a10d021b74329863b0db6189c11f83d90276132203bc06f04c600e4045840d091a107407a823f0d320e54354404b8096008202ec1190ab1012e107804b009306d400a86030c1617fc2fd820502b208fc03780150c1a01dc16d808b081a123421981bf032e1812010c04900420e3c3ed404980ba060402440798426204202ec04900f2017408880150c1603cc3094079871e008202ec049002a0444302404980ba1b2401086ad009201e417983950d76005430483cb07920f0c1e083c50d960ecc2d485e9023a031426e40798cfa) (ReplayFast.packedGroup 6 0x20fc235829f033a09fc16580f30e65023e0fe83b3017e0b741d5839303ca0a7c41f846f05f60d9404e872502be057439887230422023a0f2c15304fa1f1419a872502be1cc4108827081e703cc19a872502ba1c8c05f803e83030a0439a827f0e66003413e81fd076602fc16e811b10e6060408e844105960bec11c82470e7603cc19981e50e52093c3964247817e0ecc17d83670e7108e616582810e6a09f41c9835706d61cea0f5c06d0e59071608486e702830abc39c403f87ae05540ad81590e4a1cec398824d063e185401f82390e5500fe126872d02121b9c39c82af062a00fc02bc1670e7900fe01f8293000e07aa01fc2eb032e01b410380570c2a050414f81c5107e119439483ff07ba2114083803f00c21c9c399803702aa056c0ac87250e761cc403980db049a0c7c0cd8247029200d21eec0b507af041c39342a985521c6c15687ac85530a94154871e87ab15dc2e682590b4d0f461e8856304c216121e8c25f04ba154a1e7c56104c2160a07cc157063603e21e5c2dd06de0aac17d43c581a20fba1dfc05101e100461d3832900220a721d8c25d04be15421d4c56d0b2a09642dc43a58b3615c412c85bc859f13ac18c850083c700740198296804f009c16741e1803200ac0d941df83c6077c37681dd0de1077e0ef81e10e09061609b818483c71bbc38181e30e1d070602981c1052d0e8605a80608717064c19fc1f9037908d60d58231046908e610881a0834b00740d2416f85e205ba012c0330056009400e825104710a0e19b833f00f9052e1c58283004102c60f180b110aa11140a5439d85d6004a167c7390ebe04dc3b1402d805a0a52079c2ed01e509de197807c83ab0e341df401b803600c414a41cf8556075205bc1f9016d067605f81ce8093036c0244147867a0dea0a0c147059d03de0ab80f6810b0214156819d028200440018276873311f41c4416f841e05ba0a7c2ff06061f42076c34301da053a15ec2bd0f3a1d340f1878e872f096429940f781a203da09ec39502790e2e2c9802081ab0c7406a438789e613fc12c850687070e0c27784f08707097c13084f48703097412f854c86ff15f4130855a86fb14c4130853484a70e7412983c1067e0f421a9c35307be0f6c29243538a5e0f8c293423b86a608ea1bbc5d707be16ba1bac2c9048b0cfc122436386c60f7c1f185ec86c7170c1ed85c086bf0d0c1874287850e08ea04fc37f013d0c460d68310850f0b0c1434311862214621aec1ad06150d6e118835086af0bb406b4239810208de11b82390069053e0398071029d0d2e1a1834a86a3069c11d40a1878a00d411b80a086430bf4190434b81da0c4a1a4c33b06e50d161e7833f00fa1f1a18cc1ad03561382188c1ab09d10496188812509a90c461ef83e509b50c2e118823a85ef055c1d341f3878a07ca052c0a504e10b8e0b880db00f90b5616a85b907b616da16ac3df07c6176a169c2d307be0f942ec42d38b6a0f742dc42c985a60f8c1f282c885a70b4c1ee83db0b890b4e2e983e10b8d0b4616883df0be90b4621885ce859b0b341ed83e30a7d0b362a283df0a790b262f783df0b890afe1f083dd07ca174a0f2c05303c9021605c808480f702c403d42bd857e0af208bc0b9022d034e069834a85370584166429385d60a82148c20d052109ce1018856813b05d404e404982ea01220b3c17b02cd010e02182c8844b089425f83df095508961ed83e3095d04ce0cc881080030b4c000800d04ed031613980c4816f02dc009c01305a903d6178817b06c1009e013829b0f0503a619d830e81430efc0a4809f870200d204ec2ed066a0d82047c17704e1005e02b8017011e0abc156877e811f015c02a86ff05561bf2041c34502a101a6197835c80930cd403e40178616039402c805700aa005c15782ad0f36044c03487a50092071c0fc83f510160d443cb8193037901a604f87b8804f04ec09a8742802f0b8c03482a70556015438c830b0636039404f834906f6005c25384b5092e087c3dc8710802f009c00b82c1052d01a618580e500ae0154089830b00aa1c7c15282dd0e3603a4099808f013a034402a80f507de106c034806f0002105c379871d05a2020a047c055013e02fc047409d80aa1c7c152871b05c60d2418580e5014202740b282f70632089410483628267015402c870d013e027411f831081d3016402a870d013e07e4047c7b90e25020e0478027002e020c149813301d10d4600b8025036503a618280e88697010409c80e88693009c00b833b06910d1e128807c86170d1c1718351055a0aa4157834b06161eb21a5c34706960b8a1a9c2c307110d46171834700aa0d4c38f82a506a21c6a1a9c05505560a9c38c835186160d2e086837a8617009c00b830b06930cf41494347868e0abc1568774868f015437d82ab0df10ca6230883f033a211400480f6837708140dd43238682082218cc027002e0a5a117c23f040a08ba06ac15d01a90c46138871685f30be437b86e7026e1bd217cc2f90dd604e438042f9827604d437441ef835a0e22009c013000a07ba17bc055055a1c8201fc27f007d0bce0e1871085d3070c0e2871285cf0bf419242e589620f7c25242e385c612ec1f284ac85c70f741ef84a8810b0fec23082ad01090b561f481bc83470eec1de81a2859f081c0de40f3850603ca0d0c1a11021)) (q (ReplayFast.packedGroup 6 0x1cf407c80b9041a222a004c73705ba003437382ad00b600c4004804b00ea0f4c395872d045a00ec106873d0e6203e4097883f10aa0a841398315047e081a018c0a70459008e15680be80230774111400d82221c9c08487230e6e016c018872f04721ce416e815705560c6c011800d0021008e15580228063044439381490062017439e40318e6e0444393804b0062015202ec1e90e660444393814900ca1cdc39c82b1062a0b8402d81110e4e0424391815700e609fc05a805d064d01960f4873302121c8c39c831b0e6e1ce415881110e4e0dbc170805b02121c8c0ab85d506f201cc13f80b500bb1cd417680a280ab01cc39a403185de083c02a40298012012c059402382ae0c6c05a400f807a02ac1d080630e4e0724065872e801303cc39b8009001e1c9a004c0310e560794014802300121cf4032873b02de1cbc02e8111016e1b9a02ec0090e7a00c439580650e76008c014800f0e4e04440b786e7038e1cba007c1eb0286003c02e87230256033c17b400980ca1cec0048143001e0174391812b019e00a4025806b0e5e1cdc03c872702ae0214373805505da1cd403783a680f3002403587b90e5d01ae018815a8013003c018872b00ba1c8c095814300d61cf40048731041a05fc397406b801e00c4395805d0e4604ac06782150e621cb40b1823f076d00c6018872501c6038408a400f80ba003a032c05d0e46059418e812b019e050c0f583a68063019439e80310e560174391815d00d604ac06781430e6e0b7406a83ef00f21cea032c0310e56021c04180310e560174391820d0e6208fc0a180648107050c041408781ae1cba041c05d0e4600c43958065047e1cc40258270806300bc4098731071a0e3c018406585d60174391806b02ba033c09583ee80631cf4175805d0e460574035812b019e00c4017804b00ca1cbc04e88110ffe046c053872d101211941218129065e03142c6873505020a6c15182670e7501e611f81670e610196105807880bb02a4041873d041e1cbc109872b01ba036c39282150e621cb4121809d010e04ac08486e7038a041c032872707ea0ff413a8453088e017411340dd838e04243734083810e036c392806b0256037404181430ffd037606d872501520374397820d0e621cb4121820b0e56065c04380a70256033c01883f3101204c40948393072a0cbc2c6873481bb035c39580dd01be045630a81d4810f02a4053809301b61c9409580230052021c0b0815502be1cec393873103a6044414882110e7a1b9c397872b038e05041ce40a98052008c0258115015204840da8730822b048439880790e56036c392806b01ba04ac04a82d90286054c39e82f105de1cdc39d873502c20cc40f28299020a11ac08a836b05f60f6c1aa415381ae1cbc0eb824b0451048609080df01ba185415c41218242050e02d873682431cf404180db0e4a01ac095815f108a213c41f8109038a0484373412b828604ac39e4143871e1cac0ff872c80c3016c02fc05f00c104f60c3873881f31cc40b1872302b20f5a05ec2a5108502e6101813c816b0ca414e40a3809607d40fe80550e5d017e15a873880b702e405e80b480971cdc025872302d61c9c0bc873b06da1ce41bc82ab062e03f42ea404b8e721cdc16e805f0e560c6c0258727022205a40b686e70e4a1cc405c805a80971cdc0a980bd06de028c2118827023a10b402583ca8147017c39580f9014608fc39840b58e4e044437340a382a605dc0b9817b0e4609b4440873a80bf017c0b886e680bf028c0a1816b0e4e02d40bc873b02ee1cc40dc815300be213c396812f05be1cda051c0a3007a04620a1c17502861c8a0bac0a310221c9c0b6873102d21c940dc819f0e5a0224121818909f60f9427a4143830206e40a1417182221c9c0dc80a31022067c39681710e461ce418d81bf02f605d439887250112090c27b835906e213ea0dfc1b9014620440cf81710e461ce418d81110e4e1cec193836906f214220b8c72d02ee05c40bc80fd0e621c94044873b0e72090c18b84f68373028c408801d01221eec3738091014620440cc8729039208b439741438e5a080c03680a310220664394801d01221eec3738083028504ae101872c81f71c8c18e873b042205ec138400f82561c8a005c0c703cd00260b1823f0012211407d8855001e06fa004c009001606e20bfc21102b7035c395414d83ee05320a4c0750e6a01cc39b405580aa0324054412f80da080442240f582920992039c1e5017a05fc14082db00de01540e7872f0472091c234846f108a054c0ac815b02ae0554398873b0e461c9403983cb0e7101ce03982db07661cf40e98263072604bc19782e30fd203d412881ec839f02f414082db03d209ec39c81cf04f211ba123c2db050209e211cc1f70e59081e059872283030e3c39e414d83ba05343e5412b86361ce205fc0b900c50126024872b017e04ac2358485107e0bac156813385f60ab4175813f08860a840c08735069e023c39d411982661ca206bc7370093081c17580bf0766067437381110e721c9c1e582ab08de11c441f8119053e0a841d5827d0502060418b83930e6a1cec176804901ad07961558738833b02fc10381c7055a0e72079c2dd0e6d027605f873681070b8439b404982a605fc0ab81550e461c9406d833500921f441288082811f0b7404784850256) (ReplayFast.packedGroup 6 0xdea032c28b000900e60ac81fb007204040324099844a0f1201ec2250079025e112822e80cb0894082406380ca018c293821f09d101e61478078804302543ea802081170f7c2bd4085817e085a038c09906b9003e0738007835608f4003800f089901be0d583988073056401c406580ca144a031c21b043a141a030c1a700c20d4202cc33d006d014e04483df008b018c286852d034e150201fc33b003d00e605d834c803300fc02240118276076407b400f8246025a006c79b0f4a071c38f4005813a0ddc1ed85b080070b2417e82ff001e0cec189834900160a240c58189001a0c0c08383bd07760ee4182803905da021424f80a7014a000c0be808b000a0064029805907be022429880110ac501660be851b0a8e026c0ef40538af214742bb8533018a155a00cc17d00a60064044806300b10066050801909020e2402cc06f009e01642f14019824e02741858071016a0062050c53f0b9a00442c5405387be0f6c02985ca81370ab4058809b055e0282058c2af0f09026e157877f0eea034c0c180fe80331c141578794801f026c17e82ff00720d2400c802b001e03b41a583cd016200b2066c14504a9015e02b853e8053064c01481c3067d022604482cf0a72069c29140c5835a08cc14340bf8f9a0c8c0f8405980b21de205ec383070d029e053849880df01bc10c852a80df139410e850a80d701ac3c0806b056e1d72006c06f001a03a2025c04b06f502de05b80b98a260f7c28240b787b60f8c28340b5843e086428b40b3808e0a5a036c10b00d9026616181ee80e313a4286835d09d90126038808d01320122058c341057601e2056c3e30be502a605483b1079d028605086f2814b029c05240a98b4a171c12c857480130e940048261070215fa051c3a906fe097412f854a813b0f8c1ef85d680430f241e183c7078200840a5809c81430ab43aa409f86f60de41ac828280e701cc1748709038e1e52039c79900e61e32028c051052d027616b85ac812f0ed4183408f83560c2a044c319059e06a428a402983f200a2043c3df0b95021619d82f106e500d61a08085061e0c341468034810b0d041808079006a0a3c189408380f20c3a024c22d02f9005e00b8048806b005c01a4081802e027a03fc017046d01f600b80a080f3005c3d740758e160bcc3834017802e0b92039c1c90e1901be17f807e80db031c0f3831280d701ac09c81370ec101ae00081350e89019629782190ba5016618d87a0800b0014044405580b20154268403180621eea031c31109da06a40d5851880c310ec0e6405f82261eec06487a4805b0064016405d8b9a0f6c2e5403f807e10b202cc055015900fe413803e80ab015402c84d880b71f241df405984c2131202bc3970a6d015612e82590991014e29e8505046a173a027c3d107a900d607580ef006901160aa804480970cdc1a24049809e1f3a022c0af030900fe0ae84e6807b058c439403b85520abc15582a70e3100de1cf81f28053070c058402382060c92009c34302a20114128814e802308cc11d400f811a025c0c7400d81b201f2004c3810ab9001e0d5823d05860e12002c3470101000e02c800e8003000400681130006002406582390e5d000e0798003000a1cac00380010e460024055800d0dce1f6439481c90e5e032c39b872701f60212003c0090026001c1fa843d0006001439581eb00221cbc049804b0e5a008c3ec8728804706540a64013800a1cac0f5800901560034373803710290016009872f000600043918009001a1b9c0f5800502ca055c39d872704de067402b40078012000439181570e4e008c1374005800e0024055800d0dce211440a8855000a06f2009c00703d6004600087230012032c39381570e6e02ac00686e7025a0042003c0010e460024055800d0dce071c39780cb0e6e1c9c0ab81eb025a21141fa883f0026001c09f4013801202ac006805f0dcd000e0008723001202ac00686e70e62058c39b80130e5608fc001401380261cbc398800d0dce1f7c394803d00120004391873702c602ac396812f109e0182009c00d0dce00a40e481c700261ca40cc872a80530024055800d0dce0004391873102c600a40dd872a805300343738029006f00f43948199001200c6049881080530004391873102c600343738009015607ac40a40138012024c00686e7038e2044395400f833203d2001c1eb025a0fbc1fa800300bd000600088030e6e00a418a800d0dce03cc27e40018e72002400686e70026000439583f50e6e0ad400787df0e510006004873700520c54055800d0dce1ce415a872d03fe0b7401f8000804702ac006813d0dcd004e004800d020e0332008c3f50279002639b80110e5600343738009038e07e416e809d055a004a008c009013a0034373802303ea084c108873d0e5a1cc4036873705c20ecc15680110e52066402483ad07560f641ca873b0e6a00c404780bd0e650046036803d039207740ca806307ea0ff421e8447049e1f2c008822104b60e8c096403180a606ca011c73700120034373838f0e7a07f41d980310046072408c4023813a00343738023006e001c01e813f0e52118c0cc84470362076c111403187660b7400686e7055a02741fa83ff10060474099401183ee0042004c72f0e5a002439a87370062147c3954031801a1b9c221845d07e6065c0ff81170076))) (q (q (ReplayFast.packedGroup 5 0x17cc062807080270f7c05640118432087405c400d800a079c0104005801a0354002400d8e2a033c3d540098046015a002c0d30e2d000600d8017001a00cc00280010f1602ec05987868003005c00d8009004a001400080270082007400681090482064409d801100be01ec3cf4011804e005c00d8009004a0014000813b00820074048800d021200bc019802b00fe012c00c80290026055c06880f70022106c05881d0805300cc0594027802e0014060801b00661d5405d80b30ea1001600b810900090096017801d01e206d40124005800a009c0da8020804f005c019801b0165001601380d50036005c0068033000a02cc3c44027802e0324060802f001a002400e8257004a006c07880d5000a02ac014803100721d6c39f80270ef500e601c87990ed6009c3a54039847e08140ac800505ba00a401e8097013207043f282c7014a1dba00cc06d05a5004e3bf80bb0ef90026048809304d2006c00b80c101920034019802f021e02cc01080a3002600a4058806d01520024122809f00320152014c7ad0ee61e8c3c48753004f0b7409d8038804300843d580050f51008606a80bb0f4d006e06b800d06f60b2200cc02701aa01aa00bc00d013600fc164400d818e026c0618021019602540498033005e00ac00e808103c60a5406b801b061e066c0d0807d01ca005c06681b5001a0e4400c80b9017a0ebc05f82bd07361ecc271401b80a2000a006c00d01aa01ca006c00d019e01d200cc001021e04341648147048a092402d809a8027028c032804e801708ac0d7879280031dd405380cf0df2002c02181e702121d840008091012a1d6418d80290036035c04e830f0492004c181806904ee1ddc3ae8369003100a63ba80cf0df2029c021800103d21db40188769038200a43b24031808e078c01840a78eea02ec3b840a1819e1e5a00bc01702f901160d7804500c608ac05a8085835e0114031822b0f2901de1f180b880470f7c1be400780ca001a00ac3c907720c3c087801501aa01da00dc0230412029c16082e701fa006c05783208037008c17380fd0412029c17e835f0646085c00d8277021202841608095010a036409240b58f2602d4382402385fa008a06cc02705f202d403540d786760b2204ec09d014e0c3a002c2a500090356155800481a70ab400240cf855e0012062c2b3000902fe17a800481770a9c00240b5856a0012058c32d000902be1978360814f0ce41b14011815e0042028c28500a102960e1838a81130f7c04440a1820e0b9a04ec2ff06c500e605d803880930784024406d86560012028c30900a100ee002833b049201b401d409b8076001201fc147007e) (ReplayFast.packedGroup 3 0x40c6826b00120032000c2c906ea0004001826b017a0634006400180020dd400182c905aa0cf4088826b003200141448055001e013a001c2c90002044402c804501120f6c05c82d5010e01941c48481024e000c260808f098d000e00782cc8003005406b810d001600041878313006e012400180790512019c0d181b704d6003405e8009009e06ac03784390396034c050401b809a000a00cc37b002f044404d400b80a606bc00b800b07b6018a005c22b0f2a03540054001811a000401a4017857e02e41668353002e159c1ad844b023e171401d8289058a172a00bc08b06a60b34008c0b900220f7c1188061010a)) (q (ReplayFast.packedGroup 2 0x1da004c3e3001100061668005001602dc00082d500ca003c1ba84d6801702dc000800505aa0194166800503560e24240812707b6023c2b4400987be137a001c2d500030004001400580260172001c249059100060868001002e0694016800301ae0c3c00d808280070004088801f013500061ba80030592) (ReplayFast.packedGroup 1 0x1405b8003059a000400383df07c60b241298353002215ea003c3df07c60b4411a857a8007000c002800100120b3400080e7000e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16730 : (runProg 6 (evenMask 217) (s16730,get4 s16730 0) p16730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H4 := by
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
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2473 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [60, 48] (by decide))
  have Z2959 := (m.upC 56 1 [60, 40] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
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
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h35 h64 h76 h84 h85 h96 h99 h104 h108 h115 h124 h127
  have u35 := posOk (f:=f) (i:=35) ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mpr h35)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u124 (R u121 (R u115 Z3046 115) 121) 124)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u3 := (R u35 (R u7 (R u1 Z101 1) 7) 35)
  have u122 := (R u126 (R u124 (R u121 Z2992 121) 124) 126)
  have u116 := (R (R u124 (R (R (R Z3118 u108 108) u122 122) u123 123) 124) u128 128)
  have u92 := (R (R u124 (R (R (R Z3120 u108 108) u122 122) u123 123) 124) u128 128)
  have u28 := (R u92 Z1394 92)
  have u91 := (R u124 (R u92 (R u76 Z1430 76) 92) 124)
  have u90 := (R u124 (R u92 (R u76 Z1436 76) 92) 124)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u124 (R u116 (R u115 Z2694 115) 116) 124)
  have u120 := (R u124 (R u116 (R u115 Z2697 115) 116) 124)
  have u100 := (R u124 (R u116 (R u115 Z2700 115) 116) 124)
  have good : Claims4 f s16730 := ⟨⟨⟨⟨⟨(R u1 Z4 1),(R u7 Z1143 7),Z3372,Z5976⟩,⟨Z294,(R u35 (R u1 Z1672 1) 35),Z3783,Z6328⟩,⟨(R u76 Z574 76),(R u121 Z2117 121),(R (R (R Z5121 u84 84) u96 96) u114 114),Z6764⟩,⟨Z774,(R u121 (R u115 Z2548 115) 121),(R Z5513 u96 96),(R Z7302 u104 104)⟩⟩,⟨⟨(R u65 Z24 65),Z1203,Z3428,Z6060⟩,⟨(R u71 Z329 71),(R (R u35 (R Z1790 u3 3) 35) u51 51),(R Z4418 u127 127),Z6428⟩,⟨Z618,(R (R (R Z2236 u99 99) u108 108) u123 123),Z5227,(R Z6878 u108 108)⟩,⟨(R u65 Z853 65),Z2827,(R Z5563 u120 120),(R Z7701 u108 108)⟩⟩,⟨⟨(R u1 Z40 1),Z1447,Z3524,Z6168⟩,⟨(R u71 Z361 71),Z1919,(R (R Z4949 u90 90) u120 120),(R Z6520 u108 108)⟩,⟨Z683,(R u126 Z2391 126),(R (R (R Z5407 u90 90) u114 114) u127 127),(R Z6927 u104 104)⟩,⟨(R (R Z964 u84 84) u91 91),(R u126 (R u121 Z3155 121) 126),(R (R Z5629 u96 96) u120 120),(R (R Z964 u84 84) u91 91)⟩⟩,⟨⟨(R (R Z163 u3 3) u12 12),Z1566,Z3647,Z6244⟩,⟨(R u65 Z430 65),(R u7 Z1987 7),(R (R Z5060 u84 84) u96 96),(R Z6680 u104 104)⟩,⟨(R u7 Z720 7),(R Z2451 u127 127),(R (R Z5436 u91 91) u96 96),(R Z7077 u104 104)⟩,⟨Z1082,(R u64 (R u62 Z3278 62) 64),(R Z5801 u127 127),Z1082⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u7 Z1149 7),Z3382,Z5996⟩,⟨(R u7 Z315 7),Z1712,Z3824,Z6348⟩,⟨(R u92 (R u76 Z580 76) 92),Z2171,(R Z5158 u84 84),(R Z6802 u108 108)⟩,⟨(R u76 Z791 76),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z5518 u96 96) u120 120),(R Z7464 u108 108)⟩⟩,⟨⟨(R u65 Z28 65),(R (R Z1229 u84 84) u96 96),Z3469,(R Z6084 u104 104)⟩,⟨(R u71 Z333 71),(R u35 Z1822 35),(R Z4442 u96 96),Z6448⟩,⟨Z625,(R (R Z2241 u99 99) u123 123),(R Z5284 u127 127),Z6887⟩,⟨Z877,Z2839,(R Z5581 u120 120),(R Z7772 u108 108)⟩⟩,⟨⟨(R u65 Z66 65),(R Z1495 u85 85),Z3563,Z6184⟩,⟨(R u71 Z366 71),Z1923,(R (R Z4965 u91 91) u127 127),Z6580⟩,⟨Z700,Z2402,(R Z5420 u91 91),Z6950⟩,⟨Z982,(R u126 Z3198 126),(R (R Z5639 u96 96) u114 114),Z982⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z1600 u91 91) u96 96),Z3665,Z6264⟩,⟨(R Z462 u12 12),(R u35 (R u7 Z1995 7) 35),(R (R Z5072 u84 84) u127 127),Z6715⟩,⟨(R u71 Z733 71),Z2461,(R (R (R Z5442 u91 91) u96 96) u127 127),(R Z7102 u104 104)⟩,⟨Z1121,Z3318,(R Z5832 u120 120),Z1121⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),(R u71 Z1172 71),Z3388,Z6020⟩,⟨(R u71 Z320 71),(R (R Z1759 u100 100) u114 114),Z3868,Z6380⟩,⟨(R u92 (R u76 Z589 76) 92),(R (R Z2186 u108 108) u122 122),(R (R Z5189 u84 84) u127 127),(R Z6834 u104 104)⟩,⟨Z811,(R (R u115 (R Z2665 u99 99) 115) u123 123),Z5534,Z7513⟩⟩,⟨⟨(R u65 Z32 65),(R u57 Z1239 57),Z3498,Z6112⟩,⟨(R u7 Z337 7),Z1829,(R (R Z4510 u100 100) u127 127),(R Z6472 u85 85)⟩,⟨Z651,Z2310,(R (R (R Z5314 u90 90) u91 91) u96 96),Z6892⟩,⟨(R (R Z913 u84 84) u114 114),(R u64 Z2886 64),(R (R (R Z5597 u96 96) u100 100) u127 127),(R (R Z913 u84 84) u114 114)⟩⟩,⟨⟨(R u65 Z70 65),(R u126 Z1536 126),Z3589,Z6204⟩,⟨(R u1 Z389 1),Z1957,(R Z4978 u127 127),Z6600⟩,⟨Z704,Z2413,(R Z5424 u91 91),(R Z7011 u104 104)⟩,⟨Z1038,(R (R u126 (R Z3210 u122 122) 126) u128 128),(R (R Z5649 u96 96) u127 127),Z1038⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z1604 u91 91) u96 96) u127 127),Z3694,Z6284⟩,⟨(R Z491 u90 90),(R u71 Z2023 71),(R (R (R Z5089 u84 84) u91 91) u96 96),Z6720⟩,⟨(R u71 Z742 71),(R u64 Z2473 64),(R (R Z5480 u91 91) u127 127),(R Z7147 u104 104)⟩,⟨(R Z1126 u85 85),Z3326,(R (R Z5859 u114 114) u127 127),(R Z1126 u85 85)⟩⟩⟩,⟨⟨⟨(R u65 Z20 65),Z1193,Z3422,Z6044⟩,⟨(R u71 Z325 71),(R Z1763 u114 114),(R Z4371 u96 96),(R Z6404 u85 85)⟩,⟨Z605,Z2196,(R (R Z5207 u90 90) u127 127),(R Z6858 u104 104)⟩,⟨(R u65 Z840 65),(R Z2771 u85 85),Z5552,(R Z7584 u108 108)⟩⟩,⟨⟨(R u1 Z36 1),(R u121 Z1280 121),Z3509,Z6136⟩,⟨(R u7 Z341 7),Z1879,(R Z4648 u127 127),(R Z6492 u85 85)⟩,⟨Z657,(R u126 Z2380 126),(R (R (R Z5346 u90 90) u96 96) u114 114),(R Z6897 u108 108)⟩,⟨Z919,(R u121 Z2959 121),(R (R Z5616 u96 96) u127 127),Z919⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1554,Z3620,Z6224⟩,⟨(R u65 Z418 65),Z1977,(R (R Z4990 u96 96) u127 127),(R Z6660 u108 108)⟩,⟨(R u7 Z713 7),Z2434,(R (R Z5432 u91 91) u96 96),(R Z7048 u104 104)⟩,⟨Z1049,Z3231,(R Z5773 u127 127),Z1049⟩⟩,⟨⟨Z267,(R u64 Z1616 64),Z3756,(R Z6304 u85 85)⟩,⟨(R (R Z518 u3 3) u12 12),Z2053,(R Z5107 u84 84),(R Z6743 u104 104)⟩,⟨(R u71 Z749 71),(R (R (R Z2505 u104 104) u108 108) u128 128),(R (R Z5505 u91 91) u127 127),Z7239⟩,⟨(R u7 Z1135 7),Z3353,Z5960,(R u7 Z1135 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u7 Z1145 7),Z3373,Z5980⟩,⟨Z295,(R u65 Z1692 65),Z3818,(R Z6332 u104 104)⟩,⟨(R u92 (R u76 Z575 76) 92),(R u121 Z2119 121),(R (R Z5123 u84 84) u96 96),(R Z6794 u85 85)⟩,⟨(R Z779 u12 12),(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5514 u96 96),(R Z7303 u108 108)⟩⟩,⟨⟨(R u65 Z25 65),Z1205,Z3430,Z6068⟩,⟨(R u71 Z330 71),(R (R u35 (R Z1791 u3 3) 35) u51 51),(R Z4420 u127 127),(R Z6432 u104 104)⟩,⟨Z620,(R (R Z2238 u108 108) u123 123),(R (R Z5241 u96 96) u114 114),Z6884⟩,⟨(R Z859 u85 85),Z2828,(R Z5565 u127 127),(R Z7708 u108 108)⟩⟩,⟨⟨(R u65 Z62 65),Z1461,Z3545,Z6172⟩,⟨(R u71 Z362 71),Z1920,(R Z4952 u91 91),Z6524⟩,⟨Z689,(R u126 Z2393 126),(R (R Z5414 u90 90) u127 127),(R Z6928 u108 108)⟩,⟨Z971,(R u126 (R u121 Z3156 121) 126),(R (R Z5631 u96 96) u127 127),Z971⟩⟩,⟨⟨(R Z164 u3 3),Z1568,Z3649,(R Z6248 u85 85)⟩,⟨(R u65 Z431 65),(R u35 (R u7 Z1990 7) 35),(R Z5066 u84 84),(R Z6688 u104 104)⟩,⟨(R u7 Z722 7),(R Z2453 u127 127),(R (R (R Z5437 u91 91) u96 96) u114 114),(R Z7078 u108 108)⟩,⟨Z1088,(R u64 (R u62 Z3279 62) 64),(R (R Z5806 u114 114) u127 127),Z1088⟩⟩⟩,⟨⟨⟨(R u1 Z13 1),(R u71 Z1161 71),Z3384,Z6008⟩,⟨(R u7 (R Z317 u3 3) 7),Z1726,Z3830,(R Z6356 u85 85)⟩,⟨(R u76 Z583 76),Z2180,(R (R (R Z5180 u84 84) u114 114) u120 120),(R Z6813 u104 104)⟩,⟨(R u76 Z797 76),(R u116 (R u115 Z2640 115) 116),(R (R Z5520 u96 96) u127 127),(R (R Z7479 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z29 65),(R (R (R Z1230 u84 84) u96 96) u120 120),Z3470,Z6092⟩,⟨Z334,(R u35 Z1823 35),(R (R Z4459 u96 96) u120 120),(R Z6452 u85 85)⟩,⟨Z647,Z2244,(R (R Z5300 u114 114) u120 120),Z6888⟩,⟨Z879,(R Z2848 u51 51),(R Z5583 u127 127),(R (R Z7787 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z67 65),(R Z1498 u85 85),Z3568,(R Z6188 u85 85)⟩,⟨(R u71 Z368 71),Z1924,(R Z4966 u96 96),(R Z6584 u104 104)⟩,⟨Z701,Z2404,(R Z5421 u91 91),(R Z6967 u108 108)⟩,⟨(R (R Z994 u28 28) u52 52),(R u126 Z3199 126),(R (R (R Z5640 u96 96) u114 114) u120 120),(R (R Z994 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z1601 u91 91) u96 96) u127 127),Z3689,Z6272⟩,⟨(R u76 Z470 76),(R u35 (R u7 Z1996 7) 35),(R (R (R Z5075 u84 84) u90 90) u96 96),Z6716⟩,⟨(R u71 Z736 71),(R u64 Z2462 64),(R (R Z5463 u91 91) u127 127),(R Z7103 u108 108)⟩,⟨(R Z1123 u85 85),Z3319,(R Z5834 u127 127),(R Z1123 u85 85)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),(R u71 Z1174 71),Z3390,Z6028⟩,⟨(R u71 Z321 71),(R Z1760 u100 100),Z3875,(R Z6384 u104 104)⟩,⟨(R (R u76 Z594 76) u108 108),(R (R Z2188 u108 108) u122 122),(R (R (R Z5191 u84 84) u120 120) u127 127),(R Z6835 u108 108)⟩,⟨(R u1 Z814 1),Z2719,(R Z5541 u127 127),(R Z7517 u104 104)⟩⟩,⟨⟨(R u65 Z33 65),(R u57 Z1242 57),Z3501,Z6116⟩,⟨(R u7 Z338 7),Z1833,Z4595,(R (R Z6476 u85 85) u104 104)⟩,⟨Z652,Z2332,(R (R (R Z5326 u90 90) u91 91) u127 127),Z6893⟩,⟨(R (R (R Z914 u84 84) u90 90) u114 114),Z2888,(R Z5601 u96 96),(R (R (R Z914 u84 84) u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z71 65),(R u126 Z1546 126),Z3606,Z6212⟩,⟨(R u1 Z392 1),(R Z1971 u104 104),(R Z4983 u96 96),(R Z6612 u104 104)⟩,⟨Z705,Z2423,(R (R Z5425 u91 91) u114 114),(R Z7012 u108 108)⟩,⟨Z1044,(R u64 Z3219 64),(R (R (R Z5651 u96 96) u120 120) u127 127),Z1044⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z1605 u91 91) u127 127),Z3696,Z6292⟩,⟨Z493,(R (R Z2024 u99 99) u104 104),(R (R (R Z5101 u84 84) u91 91) u127 127),(R Z6727 u108 108)⟩,⟨(R u71 Z745 71),(R (R (R Z2501 u104 104) u108 108) u128 128),(R (R Z5487 u91 91) u127 127),(R Z7148 u108 108)⟩,⟨(R Z1127 u85 85),Z3328,(R (R (R Z5861 u114 114) u120 120) u127 127),(R Z1127 u85 85)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),Z1195,Z3424,Z6048⟩,⟨(R u71 Z326 71),(R (R Z1764 u100 100) u114 114),Z4390,Z6408⟩,⟨Z606,(R u35 Z2198 35),(R Z5208 u91 91),(R Z6859 u108 108)⟩,⟨(R u65 Z845 65),(R u126 Z2806 126),(R Z5558 u127 127),(R (R Z7623 u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z37 1),(R (R (R Z1310 u28 28) u30 30) u58 58),Z3512,Z6148⟩,⟨(R u7 Z342 7),Z1885,(R Z4670 u127 127),Z6500⟩,⟨Z663,(R u126 Z2386 126),(R (R Z5348 u90 90) u96 96),Z6898⟩,⟨(R Z938 u3 3),(R u121 Z2961 121),(R Z5618 u96 96),(R Z938 u3 3)⟩⟩,⟨⟨Z141,Z1556,Z3642,Z6232⟩,⟨(R u65 Z424 65),(R u7 Z1981 7),(R Z5041 u127 127),Z6664⟩,⟨(R u7 Z714 7),(R Z2448 u127 127),(R (R Z5433 u91 91) u96 96),(R Z7049 u108 108)⟩,⟨Z1076,(R u64 (R u62 Z3266 62) 64),(R (R Z5787 u120 120) u127 127),Z1076⟩⟩,⟨⟨Z268,(R u64 Z1626 64),Z3763,Z6308⟩,⟨(R Z519 u3 3),Z2055,(R Z5108 u84 84),(R Z6744 u108 108)⟩,⟨(R u71 Z751 71),(R (R (R Z2506 u104 104) u108 108) u128 128),(R (R (R Z5507 u91 91) u120 120) u127 127),(R Z7244 u108 108)⟩,⟨(R u7 Z1137 7),Z3355,Z5964,(R u7 Z1137 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z6 1),(R u7 Z1146 7),Z3375,(R Z5984 u85 85)⟩,⟨Z297,(R u65 Z1694 65),Z3821,(R Z6336 u108 108)⟩,⟨(R u76 Z577 76),Z2136,(R (R (R Z5124 u84 84) u96 96) u120 120),Z6795⟩,⟨(R Z780 u12 12),(R (R Z2584 u52 52) u58 58),(R (R Z5515 u96 96) u114 114),(R (R Z7388 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z26 65),Z1206,Z3443,Z6072⟩,⟨(R u71 Z331 71),(R u35 Z1819 35),(R (R Z4422 u96 96) u100 100),(R Z6436 u108 108)⟩,⟨Z621,(R (R (R Z2239 u99 99) u108 108) u123 123),(R (R Z5244 u96 96) u120 120),Z6885⟩,⟨Z864,Z2833,(R Z5571 u127 127),(R (R Z7723 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z63 65),(R (R Z1470 u30 30) u61 61),Z3547,Z6176⟩,⟨(R u71 Z363 71),Z1921,(R (R Z4953 u91 91) u96 96),Z6532⟩,⟨Z690,(R u126 Z2394 126),(R (R (R Z5416 u90 90) u120 120) u127 127),(R Z6941 u104 104)⟩,⟨Z973,(R u126 (R u121 Z3157 121) 126),(R (R Z5635 u96 96) u120 120),Z973⟩⟩,⟨⟨(R (R Z166 u3 3) u12 12),Z1577,Z3651,Z6252⟩,⟨Z440,(R u7 Z1992 7),(R (R Z5067 u84 84) u114 114),Z6708⟩,⟨(R u7 Z723 7),Z2454,(R (R Z5439 u91 91) u96 96),(R Z7090 u104 104)⟩,⟨Z1114,(R u64 (R u62 Z3280 62) 64),Z5819,Z1114⟩⟩⟩,⟨⟨⟨(R u1 Z14 1),(R u71 Z1163 71),Z3385,(R Z6012 u104 104)⟩,⟨(R u71 Z318 71),Z1743,Z3854,Z6368⟩,⟨(R u92 (R u76 Z584 76) 92),(R (R Z2183 u108 108) u122 122),(R (R (R Z5182 u84 84) u114 114) u127 127),(R Z6814 u108 108)⟩,⟨(R u76 Z802 76),(R u116 (R u115 Z2643 115) 116),(R Z5528 u100 100),(R Z7497 u108 108)⟩⟩,⟨⟨(R u65 Z30 65),(R (R (R Z1233 u84 84) u96 96) u120 120),Z3471,Z6100⟩,⟨(R u7 Z335 7),(R u35 Z1825 35),(R (R Z4466 u96 96) u127 127),(R Z6460 u85 85)⟩,⟨Z649,Z2253,(R (R Z5302 u114 114) u127 127),(R Z6889 u85 85)⟩,⟨Z882,(R Z2850 u51 51),(R (R Z5585 u120 120) u127 127),(R (R Z7808 u104 104) u108 108)⟩⟩,⟨⟨(R u65 Z68 65),(R Z1499 u85 85),Z3569,Z6192⟩,⟨(R Z386 u104 104),Z1925,Z4968,(R Z6588 u108 108)⟩,⟨Z702,Z2407,(R Z5422 u91 91),(R Z6973 u85 85)⟩,⟨(R (R Z996 u28 28) u52 52),(R u126 Z3208 126),(R (R (R Z5642 u96 96) u114 114) u127 127),(R (R Z996 u28 28) u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R (R Z1602 u91 91) u96 96) u127 127),Z3690,(R Z6276 u104 104)⟩,⟨(R u76 Z479 76),(R u71 Z2018 71),(R (R (R Z5087 u84 84) u90 90) u127 127),Z6717⟩,⟨(R u71 Z739 71),Z2463,(R (R Z5472 u91 91) u127 127),(R Z7123 u104 104)⟩,⟨(R Z1124 u85 85),Z3322,(R (R Z5836 u120 120) u127 127),(R Z1124 u85 85)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u3 3),(R u71 Z1175 71),Z3412,Z6032⟩,⟨(R u71 Z322 71),(R (R Z1761 u100 100) u114 114),Z3881,Z6392⟩,⟨Z599,Z2189,(R (R Z5195 u90 90) u96 96),(R Z6851 u104 104)⟩,⟨(R u1 Z817 1),Z2735,(R Z5550 u127 127),(R Z7518 u108 108)⟩⟩,⟨⟨(R u65 Z34 65),(R u57 Z1248 57),Z3503,(R Z6124 u85 85)⟩,⟨(R u7 Z339 7),Z1836,(R Z4610 u120 120),(R (R Z6480 u85 85) u108 108)⟩,⟨Z653,Z2336,(R (R Z5327 u90 90) u96 96),Z6895⟩,⟨(R (R (R Z916 u84 84) u90 90) u114 114),(R u57 Z2945 57),(R Z5610 u96 96),(R (R (R Z916 u84 84) u90 90) u114 114)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z1547 u90 90) u96 96),Z3610,(R Z6216 u104 104)⟩,⟨(R u1 Z398 1),(R Z1974 u104 104),(R Z4984 u96 96),Z6620⟩,⟨(R u7 Z707 7),Z2425,(R Z5427 u91 91),(R (R Z7027 u104 104) u108 108)⟩,⟨Z1046,(R u64 Z3220 64),(R Z5673 u100 100),Z1046⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z1614,Z3713,Z6296⟩,⟨(R (R Z514 u3 3) u12 12),Z2047,(R (R Z5102 u84 84) u96 96),Z6732⟩,⟨(R u71 Z746 71),(R (R Z2503 u108 108) u128 128),(R (R Z5493 u91 91) u127 127),(R (R Z7163 u104 104) u108 108)⟩,⟨Z1129,Z3351,(R (R Z5870 u120 120) u127 127),Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1197,Z3425,Z6052⟩,⟨(R u71 Z327 71),(R u35 (R Z1787 u3 3) 35),Z4392,Z6416⟩,⟨Z609,(R u35 Z2207 35),(R (R Z5221 u91 91) u127 127),(R Z6870 u108 108)⟩,⟨(R u65 Z847 65),(R u126 Z2807 126),Z5559,(R Z7634 u85 85)⟩⟩,⟨⟨(R u1 Z38 1),(R (R (R Z1314 u28 28) u30 30) u58 58),Z3517,(R Z6152 u104 104)⟩,⟨(R u7 Z343 7),Z1888,(R Z4720 u127 127),Z6512⟩,⟨Z679,(R u126 Z2388 126),(R (R (R Z5349 u90 90) u96 96) u120 120),Z6900⟩,⟨(R (R Z940 u3 3) u51 51),(R u121 Z2963 121),(R (R Z5624 u96 96) u127 127),(R (R Z940 u3 3) u51 51)⟩⟩,⟨⟨Z160,Z1557,Z3644,Z6236⟩,⟨(R u65 Z427 65),(R u35 (R u7 Z1984 7) 35),(R Z5051 u120 120),Z6672⟩,⟨(R u7 Z716 7),Z2449,(R (R Z5434 u91 91) u96 96),(R Z7063 u104 104)⟩,⟨Z1077,(R u64 (R u62 Z3267 62) 64),Z5792,Z1077⟩⟩,⟨⟨Z269,Z1659,Z3776,Z6316⟩,⟨(R u76 Z526 76),(R u121 Z2112 121),(R (R Z5112 u84 84) u120 120),(R Z6759 u104 104)⟩,⟨Z754,(R u57 Z2512 57),(R Z5511 u96 96),(R Z7267 u104 104)⟩,⟨(R u7 Z1139 7),Z3357,Z5968,(R u7 Z1139 7)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u7 Z1148 7),Z3378,Z5988⟩,⟨(R u7 Z304 7),(R u65 Z1695 65),Z3823,Z6340⟩,⟨(R u92 (R u76 Z578 76) 92),(R (R Z2161 u46 46) u58 58),(R (R (R Z5126 u84 84) u96 96) u127 127),(R Z6801 u104 104)⟩,⟨(R Z783 u12 12),(R (R Z2585 u54 54) u58 58),(R Z5517 u96 96),(R Z7463 u104 104)⟩⟩,⟨⟨(R u65 Z27 65),Z1207,Z3445,Z6080⟩,⟨(R u71 Z332 71),(R u35 Z1820 35),(R Z4434 u96 96),Z6440⟩,⟨Z623,(R (R (R Z2240 u99 99) u108 108) u123 123),(R (R Z5246 u96 96) u127 127),Z6886⟩,⟨Z875,Z2834,(R (R Z5576 u114 114) u127 127),(R Z7771 u104 104)⟩⟩,⟨⟨(R u65 Z65 65),Z1485,Z3550,Z6180⟩,⟨(R u71 Z365 71),Z1922,(R (R Z4963 u91 91) u120 120),Z6572⟩,⟨Z699,Z2401,(R (R Z5419 u91 91) u100 100),(R Z6942 u108 108)⟩,⟨Z976,(R u126 Z3197 126),(R (R Z5637 u96 96) u127 127),Z976⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z1579,Z3663,Z6260⟩,⟨Z459,(R u7 Z1993 7),(R Z5069 u84 84),Z6713⟩,⟨(R u7 Z725 7),Z2459,(R (R (R Z5440 u91 91) u96 96) u120 120),(R Z7091 u108 108)⟩,⟨Z1119,Z3317,(R Z5822 u127 127),Z1119⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),(R u71 Z1165 71),Z3386,(R Z6016 u108 108)⟩,⟨(R u71 Z319 71),Z1756,Z3866,Z6372⟩,⟨(R u92 (R u76 Z586 76) 92),(R (R Z2185 u108 108) u122 122),(R (R Z5187 u84 84) u120 120),(R Z6818 u85 85)⟩,⟨(R Z808 u96 96),(R u116 (R u115 Z2646 115) 116),(R (R Z5531 u100 100) u127 127),(R Z7503 u85 85)⟩⟩,⟨⟨(R u65 Z31 65),(R (R (R Z1234 u84 84) u96 96) u120 120),Z3472,Z6104⟩,⟨(R u7 Z336 7),(R u35 Z1827 35),(R (R Z4467 u96 96) u127 127),(R Z6464 u85 85)⟩,⟨Z650,Z2295,(R (R Z5311 u120 120) u127 127),Z6890⟩,⟨(R (R (R Z912 u84 84) u90 90) u114 114),(R (R Z2875 u120 120) u127 127),(R (R (R Z5595 u96 96) u100 100) u120 120),(R (R (R Z912 u84 84) u90 90) u114 114)⟩⟩,⟨⟨(R u65 Z69 65),(R u126 Z1535 126),Z3570,Z6200⟩,⟨Z387,Z1928,Z4971,Z6592⟩,⟨Z703,Z2408,(R Z5423 u91 91),Z6983⟩,⟨Z1032,(R u126 Z3209 126),(R (R Z5647 u96 96) u120 120),Z1032⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z1603 u96 96) u127 127),Z3691,(R Z6280 u108 108)⟩,⟨(R u76 Z481 76),(R u71 Z2019 71),(R (R Z5088 u84 84) u91 91),(R Z6719 u85 85)⟩,⟨(R u71 Z740 71),Z2472,(R Z5474 u91 91),(R Z7124 u108 108)⟩,⟨(R Z1125 u85 85),Z3324,(R (R Z5851 u120 120) u127 127),(R Z1125 u85 85)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1182,Z3413,Z6036⟩,⟨(R u71 Z324 71),(R (R Z1762 u100 100) u114 114),(R Z4154 u84 84),Z6400⟩,⟨Z602,(R u35 Z2194 35),(R (R Z5205 u90 90) u120 120),(R Z6852 u108 108)⟩,⟨(R u1 Z823 1),(R Z2767 u85 85),Z5551,(R (R Z7557 u104 104) u108 108)⟩⟩,⟨⟨Z35,(R u121 Z1279 121),Z3505,Z6128⟩,⟨(R u7 Z340 7),Z1877,(R Z4640 u120 120),(R Z6484 u85 85)⟩,⟨Z654,(R u126 Z2377 126),(R (R Z5339 u90 90) u127 127),(R Z6896 u104 104)⟩,⟨Z917,(R u121 Z2958 121),(R (R Z5614 u96 96) u120 120),Z917⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1553,Z3613,(R Z6220 u108 108)⟩,⟨(R u65 Z415 65),(R Z1976 u104 104),(R (R Z4988 u96 96) u120 120),(R Z6656 u104 104)⟩,⟨(R u7 Z710 7),Z2427,(R (R Z5430 u91 91) u127 127),Z7039⟩,⟨Z1047,(R u64 Z3221 64),(R (R (R Z5706 u100 100) u120 120) u127 127),Z1047⟩⟩,⟨⟨Z247,(R u64 Z1615 64),Z3754,Z6300⟩,⟨(R (R Z515 u3 3) u12 12),Z2052,(R Z5106 u84 84),Z6733⟩,⟨(R u71 Z748 71),(R (R Z2504 u104 104) u128 128),(R (R (R Z5498 u91 91) u114 114) u127 127),(R Z7164 u104 104)⟩,⟨(R u7 Z1132 7),Z3352,Z5956,(R u7 Z1132 7)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z1200,Z3427,(R Z6056 u85 85)⟩,⟨(R u71 Z328 71),(R (R u35 (R Z1788 u3 3) 35) u51 51),Z4408,Z6420⟩,⟨Z615,Z2228,(R Z5222 u96 96),(R (R Z6874 u104 104) u108 108)⟩,⟨(R u65 Z851 65),(R u126 Z2818 126),Z5562,(R (R (R Z7678 u85 85) u104 104) u108 108)⟩⟩,⟨⟨(R u1 Z39 1),Z1358,Z3519,Z6160⟩,⟨(R u7 Z344 7),Z1897,(R (R Z4727 u120 120) u127 127),(R Z6516 u104 104)⟩,⟨Z680,(R u126 Z2390 126),(R (R (R Z5351 u90 90) u96 96) u127 127),(R Z6913 u108 108)⟩,⟨(R (R Z943 u3 3) u51 51),(R (R (R u121 Z2964 121) u122 122) u123 123),(R Z5625 u96 96),(R (R Z943 u3 3) u51 51)⟩⟩,⟨⟨(R (R Z162 u3 3) u12 12),Z1560,Z3645,Z6240⟩,⟨(R u65 Z428 65),(R u7 Z1986 7),(R (R Z5055 u120 120) u127 127),(R (R Z6676 u104 104) u108 108)⟩,⟨(R u7 Z719 7),(R Z2450 u127 127),(R (R Z5435 u91 91) u96 96),(R Z7064 u108 108)⟩,⟨Z1079,(R u64 (R u62 Z3268 62) 64),(R Z5795 u127 127),Z1079⟩⟩,⟨⟨Z293,(R u35 (R u1 Z1663 1) 35),Z3780,Z6320⟩,⟨(R Z545 u91 91),(R u121 Z2115 121),(R (R Z5114 u84 84) u127 127),(R Z6760 u108 108)⟩,⟨Z758,(R u121 (R u115 Z2547 115) 121),(R Z5512 u96 96),(R (R Z7283 u104 104) u108 108)⟩,⟨(R u7 Z1141 7),Z3359,Z5972,(R u7 Z1141 7)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16730 ok16730)
