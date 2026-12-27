import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit033355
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
def fstPort (b : Bool) : Nat := if b then 0 else 62
def sndPort (b : Bool) : Nat := if b then 48 else 14
def common (b : Bool) : List Nat := if b then [16,32] else [30,46]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [54,58,60,63]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [6,10,12,15]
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
    (degree : ∀ p ∈ [0,62,14,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit033355
namespace Q7.Orbit033355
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

end Q7.Orbit033355
namespace Cert033355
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
end Cert033355
namespace Cert033355
open Q7.Orbit033355
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,62,14,48]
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
  if b then [7,11,13,19,21,22,25,26,28,31,35,37,38,41,42,44,47,55,59,61]
  else [3,5,9,17,18,20,23,24,27,29,33,34,36,39,40,43,45,51,53,57]
def which (s t x : Nat) := if x = 16 ∨ x = 30 then s else t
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
end Cert033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 62 14 48 = [0,3,3,3,5,5] := by decide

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
end Q7.Orbit033355
namespace Q7.Orbit033355
open Cert033355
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,62,14,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit033355
open Q7.Orbit033355 Cert033355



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
private def s19709 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136349911810076) (lf 57349) (lf 57349)) (node (lf 1368103) (lf 1004423676336767044) (lf 1368103) (lf 1368103)) (node (lf 68725987057755) (lf 118753162035256) (lf 68725987057755) (lf 68725987057755)) (lf 17248952545)) (node (node (lf 9597722763) (lf 136354072559706) (lf 9597722763) (lf 9597722763)) (node (lf 1107989974220161190) (lf 1099005867393450088) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 827461) (lf 9003002010946742485066) (lf 827461) (lf 827461)) (lf 3522875)) (node (node (lf 14161436819) (lf 860268901815189512) (lf 14161436819) (lf 14161436819)) (node (lf 126458200121478) (lf 990868890010124300) (lf 126458200121478) (lf 126458200121478)) (lf 16175186152) (lf 3342691)) (node (node (lf 14698111115) (lf 1098983322371915796) (lf 14698111115) (lf 14698111115)) (node (lf 14832787653) (lf 972858890620960788) (lf 14832787653) (lf 14832787653)) (lf 8389615675) (lf 8265105194513416765456))) (node (node (node (lf 73733) (lf 1425454) (lf 73733) (lf 73733)) (node (lf 1342130966160039946) (lf 1099000917913403462) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 15101304989) (lf 8117450201319434911804) (lf 15101304989) (lf 15101304989)) (lf 3293449)) (node (node (lf 9731940491) (lf 8043744288718243676218) (lf 9731940491) (lf 9731940491)) (node (lf 1548349) (lf 74772159856648) (lf 1548349) (lf 1548349)) (node (lf 66528037642341) (lf 1098993765584830546) (lf 66528037642341) (lf 66528037642341)) (lf 3227975)) (node (node (lf 1253525) (lf 1004421473286946824) (lf 1253525) (lf 1253525)) (node (lf 13624713357) (lf 7969741118750436147220) (lf 13624713357) (lf 13624713357)) (lf 13724936103172250681444) (lf 3342709)) (node (node (lf 103914386137229) (lf 93464864358442) (lf 103914386137229) (lf 103914386137229)) (node (lf 1098999269854691524) (lf 972868784883367974) (lf 1098999269854691524) (lf 1098999269854691524)) (lf 68727329235005) (lf 113259898847256))) (node (node (node (lf 4764803079) (lf 105565599039546) (lf 4764803079) (lf 4764803079)) (node (lf 4362461201) (lf 120952655151184) (lf 4362461201) (lf 4362461201)) (node (lf 70925010313249) (lf 9003002007648207601732) (lf 70925010313249) (lf 70925010313249)) (lf 3490077)) (node (node (lf 13892706443) (lf 119861129461846) (lf 13892706443) (lf 13892706443)) (node (lf 516143) (lf 8117540244724680163336) (lf 516143) (lf 516143)) (lf 16040943819) (lf 3342673)) (node (node (lf 14429642899) (lf 76972189941772) (lf 14429642899) (lf 14429642899)) (node (lf 1071978770998051014) (lf 990873288056438804) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 8121147447) (lf 83572547584016)) (node (node (lf 1237135) (lf 1099000916571226162) (lf 1237135) (lf 1237135)) (node (lf 9076798002144061472918) (lf 8117450191423830261802) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 2105595) (lf 8043645190834743672856))) (node (node (node (lf 1188959098322862084) (lf 1785946) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133603213598867) (lf 1098993765584724050) (lf 133603213598867) (lf 133603213598867)) (node (lf 1925349) (lf 9002983994349209714758) (lf 1925349) (lf 1925349)) (lf 3326247)) (node (node (lf 87970662170764) (lf 9150548944137946316878) (lf 87970662170764) (lf 87970662170764)) (node (lf 178127595151364) (lf 882782497342423052) (lf 178127595151364) (lf 178127595151364)) (lf 16175194343) (lf 3178845)) (node (node (lf 7969714099905612644488) (lf 1004406080929234964) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1522279352254513235) (lf 909808493958610964) (lf 1522279352254513235) (lf 1522279352254513235)) (lf 66528306077753) (lf 123154966773776)) (node (node (lf 10805813401) (lf 1004410481660166204) (lf 10805813401) (lf 10805813401)) (node (lf 1794139) (lf 972885277557686328) (lf 1794139) (lf 1794139)) (lf 8658067577) (lf 9298140881439586730008)))) (node (node (node (node (lf 155655) (lf 123155772080156) (lf 155655) (lf 155655)) (node (lf 12282355879) (lf 122608700719172) (lf 12282355879) (lf 12282355879)) (node (lf 1567320846489067610) (lf 134148203872312) (lf 1567320846489067610) (lf 1567320846489067610)) (lf 3162371)) (node (node (lf 11476787339) (lf 136355548954736) (lf 11476787339) (lf 11476787339)) (node (lf 66524816023607) (lf 7231754255613330292744) (lf 66524816023607) (lf 66524816023607)) (node (lf 7047274567) (lf 115455969345616) (lf 7047274567) (lf 7047274567)) (lf 3440961)) (node (node (lf 1243008891927830546) (lf 860285394489851912) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 1486246157188972619) (lf 945832894810177548) (lf 1486246157188972619) (lf 1486246157188972619)) (lf 7852679251) (lf 3178861)) (node (node (lf 51129237069845) (lf 1004410480183771174) (lf 51129237069845) (lf 51129237069845)) (node (lf 14161584277) (lf 9003056024455457079316) (lf 14161584277) (lf 14161584277)) (lf 16980599003) (lf 9150593946049359642640))) (node (node (node (lf 4630618117) (lf 136351119769646) (lf 4630618117) (lf 4630618117)) (node (lf 128654538793098) (lf 1004423676739420234) (lf 128654538793098) (lf 128654538793098)) (node (lf 1810589) (lf 891820483728162884) (lf 1810589) (lf 1810589)) (lf 3260685)) (node (node (lf 10537246853) (lf 131954281152576) (lf 10537246853) (lf 10537246853)) (node (lf 68723839311901) (lf 7748542312855034740744) (lf 68723839311901) (lf 68723839311901)) (node (lf 16175145191) (lf 1098999263142969436) (lf 16175145191) (lf 16175145191)) (lf 3162443)) (node (node (lf 1220741) (lf 1044957718224109576) (lf 1220741) (lf 1220741)) (node (lf 13557596300) (lf 765693305882492948) (lf 13557596300) (lf 13557596300)) (lf 16712114419) (lf 3449251)) (node (node (lf 8117414157133615890572) (lf 1004423674591936554) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1098999269854576788) (lf 1098969576328790054) (lf 1098999269854576788) (lf 1098999269854576788)) (lf 114852675792889672121417788) (lf 131951596797976))) (node (node (node (lf 9597689991) (lf 136351925076026) (lf 9597689991) (lf 9597689991)) (node (lf 167130062766096) (lf 12818677840) (lf 167130062766096) (lf 167130062766096)) (node (lf 1153045214564942040) (lf 9002920943954426413126) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3490079)) (node (node (lf 7600842263877932630150) (lf 138552827412566) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1564847) (lf 666609714423037964) (lf 1564847) (lf 1564847)) (lf 15772246187) (lf 3293523)) (node (node (lf 1253401) (lf 1044957718492545036) (lf 1253401) (lf 1253401)) (node (lf 62128917192783) (lf 7969840197942238478356) (lf 62128917192783) (lf 62128917192783)) (lf 16712130791) (lf 85771570872336)) (node (node (lf 1826959) (lf 122609103093816) (lf 1826959) (lf 1826959)) (node (lf 53332287348761) (lf 945849385739747370) (lf 53332287348761) (lf 53332287348761)) (lf 2105535) (lf 113259898847256))) (node (node (node (lf 10268778631) (lf 2064508) (lf 10268778631) (lf 10268778631)) (node (lf 16443138197) (lf 1044957723592818776) (lf 16443138197) (lf 16443138197)) (node (lf 1990891) (lf 945866977925791818) (lf 1990891) (lf 1990891)) (lf 3211569)) (node (node (lf 3422724115) (lf 8855419057754612645974) (lf 3422724115) (lf 3422724115)) (node (lf 1613957) (lf 972854491232010252) (lf 1613957) (lf 1613957)) (lf 16040943791) (lf 3318163)) (node (node (lf 972865490711117960) (lf 1004411578487455764) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 14698602707) (lf 909808495837659156) (lf 14698602707) (lf 14698602707)) (lf 113643749955258445145505848) (lf 7084369458605781860368)) (node (node (lf 10805780625) (lf 1098981670956818492) (lf 10805780625) (lf 10805780625)) (node (lf 67626072694859) (lf 945864778902454328) (lf 67626072694859) (lf 67626072694859)) (lf 8658034785) (lf 9150666008041444212760)))) (node (node (node (node (lf 1138821) (lf 7896134290838605381660) (lf 1138821) (lf 1138821)) (node (lf 1035927981531652230) (lf 909835989198389318) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 15101305051) (lf 1098993765584617528) (lf 15101305051) (lf 15101305051)) (lf 3285391)) (node (node (lf 13624500363) (lf 8265105211006091182126) (lf 13624500363) (lf 13624500363)) (node (lf 94905178124558541550665754) (lf 9002641686692668473352) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16577798375) (lf 1098997064119550032) (lf 16577798375) (lf 16577798375)) (lf 3178821)) (node (node (lf 86321931657363) (lf 1004410478170505224) (lf 86321931657363) (lf 86321931657363)) (node (lf 14698537163) (lf 9002983962463372509196) (lf 14698537163) (lf 14698537163)) (lf 16577896691) (lf 3309933)) (node (node (lf 51131384569877) (lf 1004421475300212774) (lf 51131384569877) (lf 51131384569877)) (node (lf 14832836757) (lf 972868784883171366) (lf 14832836757) (lf 14832836757)) (lf 16846250203) (lf 8264843990133075312664))) (node (node (node (lf 9463472261) (lf 1490998) (lf 9463472261) (lf 9463472261)) (node (lf 3154468903) (lf 111057922941002) (lf 3154468903) (lf 3154468903)) (node (lf 778327) (lf 972885277557784644) (lf 778327) (lf 778327)) (lf 3227925)) (node (node (lf 5301723147) (lf 8265105220901695832128) (lf 5301723147) (lf 5301723147)) (node (lf 16980091067) (lf 9002920909869565952008) (lf 16980091067) (lf 16980091067)) (lf 16712081641) (lf 3293515)) (node (node (lf 3691175955) (lf 1098983321566609416) (lf 3691175955) (lf 3691175955)) (node (lf 1695823) (lf 9002776801278559600660) (lf 1695823) (lf 1695823)) (lf 16712114405) (lf 3375485)) (node (node (lf 1319063) (lf 122607492333618) (lf 1319063) (lf 1319063)) (node (lf 103367511432038939215151126) (lf 9002983976757023670310) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1153060609606975676) (lf 8264925054926368129048))) (node (node (node (lf 11208351879) (lf 117660629778496) (lf 11208351879) (lf 11208351879)) (node (lf 1378164161762451474) (lf 134155384815696) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 1153045214564909216) (lf 1044943972181082182) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 3227941)) (node (node (lf 44531361882121) (lf 138553095848026) (lf 44531361882121) (lf 44531361882121)) (node (lf 141300197728417) (lf 7969660049559096819724) (lf 141300197728417) (lf 141300197728417)) (lf 1639378441600868458) (lf 3490135)) (node (node (lf 48932092846101) (lf 1098955282677751820) (lf 48932092846101) (lf 48932092846101)) (node (lf 1513271053890756686) (lf 9002893894868871446548) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 16577880247) (lf 9297861653864642740240)) (node (node (lf 2214830097) (lf 122609640030264) (lf 2214830097) (lf 2214830097)) (node (lf 1549291054346977304) (lf 93465736773674) (lf 1549291054346977304) (lf 1549291054346977304)) (lf 2056383) (lf 136349643374616))) (node (node (node (lf 684626317392527492) (lf 136353267253326) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 134153036513428) (lf 1098997064119607384) (lf 134153036513428) (lf 134153036513428)) (node (lf 7852597349) (lf 111057922818122) (lf 7852597349) (lf 7852597349)) (lf 3326259)) (node (node (lf 10134659219) (lf 9298167937122211463254) (lf 10134659219) (lf 10134659219)) (node (lf 1468229558850871302) (lf 7969840193544191967244) (lf 1468229558850871302) (lf 1468229558850871302)) (lf 8855513644349823500462) (lf 3473761)) (node (node (lf 6107389979) (lf 122605479264276) (lf 6107389979) (lf 6107389979)) (node (lf 14698569875) (lf 990873288056635412) (lf 14698569875) (lf 14698569875)) (lf 136905641238745) (lf 9150449830861283524624)) (node (node (lf 15100813457) (lf 1004413780731969604) (lf 15100813457) (lf 15100813457)) (node (lf 104576584825608357357895706) (lf 1098987168514752568) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 8657838145) (lf 102265050841116)))) (node (node (node (node (lf 1204363) (lf 9298122869240100470812) (lf 1204363) (lf 1204363)) (node (lf 15570616456) (lf 1004423676470984774) (lf 15570616456) (lf 15570616456)) (node (lf 1810651) (lf 120953527566392) (lf 1810651) (lf 1810651)) (lf 3350935)) (node (node (lf 1206973497100812292) (lf 113261912113206) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 138001394393259) (lf 7969660047360073564168) (lf 138001394393259) (lf 138001394393259)) (node (lf 16577781959) (lf 972892975481421906) (lf 16577781959) (lf 16577781959)) (lf 3293509)) (node (node (lf 1220755) (lf 945860934235734024) (lf 1220755) (lf 1220755)) (node (lf 14698504331) (lf 1098955282677858316) (lf 14698504331) (lf 14698504331)) (lf 16846315731) (lf 3178869)) (node (node (lf 86322065875085) (lf 122606955462698) (lf 86322065875085) (lf 86322065875085)) (node (lf 16443482309) (lf 7969903258232626429990) (lf 16443482309) (lf 16443482309)) (lf 2072701) (lf 100065759117336))) (node (node (node (lf 13221601413) (lf 123157516910646) (lf 13221601413) (lf 13221601413)) (node (lf 855780147877691534) (lf 115455096930384) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1827031) (lf 1098986069003206724) (lf 1827031) (lf 1827031)) (lf 3424537)) (node (node (lf 9731956871) (lf 119860592590926) (lf 9731956871) (lf 9731956871)) (node (lf 1135012671898730652) (lf 74774039101448) (lf 1135012671898730652) (lf 1135012671898730652)) (lf 7315742763) (lf 3178833)) (node (node (lf 10268893319) (lf 122604942196748) (lf 10268893319) (lf 10268893319)) (node (lf 100949364644900102929465358) (lf 909808493555810324) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2072821) (lf 3383707)) (node (node (lf 1269911) (lf 1004418177570586674) (lf 1269911) (lf 1269911)) (node (lf 119311441649815) (lf 93463857528874) (lf 119311441649815) (lf 119311441649815)) (lf 1056863) (lf 9297978751853001097240))) (node (node (node (lf 13356032135) (lf 136352327729216) (lf 13356032135) (lf 13356032135)) (node (lf 16308953267) (lf 1044957723190165586) (lf 16308953267) (lf 16308953267)) (node (lf 876647) (lf 945864780647383110) (lf 876647) (lf 876647)) (lf 3162407)) (node (node (lf 88520417976457) (lf 136355548954736) (lf 88520417976457) (lf 88520417976457)) (node (lf 140750441922720) (lf 747674507715854348) (lf 140750441922720) (lf 140750441922720)) (lf 7584211023) (lf 3293529)) (node (node (lf 119307280507017) (lf 1004396185324437524) (lf 119307280507017) (lf 119307280507017)) (node (lf 1728595) (lf 7969885233938512265236) (lf 1728595) (lf 1728595)) (lf 2039929) (lf 105562780467216)) (node (node (lf 6509830169) (lf 14966161464) (lf 6509830169) (lf 6509830169)) (node (lf 16711950553) (lf 9002983978956046925866) (lf 16711950553) (lf 16711950553)) (lf 1958111) (lf 8855401009271242670104))) (node (node (node (lf 2885787659) (lf 136353804124246) (lf 2885787659) (lf 2885787659)) (node (lf 31339772796967) (lf 1098999263142862940) (lf 31339772796967) (lf 31339772796967)) (node (lf 7315693637) (lf 9002956974950468698186) (lf 7315693637) (lf 7315693637)) (lf 3522871)) (node (node (lf 12013723795) (lf 9298276025712291807322) (lf 12013723795) (lf 12013723795)) (node (lf 118211393151111) (lf 9002902897670079692812) (lf 118211393151111) (lf 118211393151111)) (lf 7584194641) (lf 3162467)) (node (node (lf 14698127515) (lf 1004423673115541524) (lf 14698127515) (lf 14698127515)) (node (lf 14832836819) (lf 8117513229723985657876) (lf 14832836819) (lf 14832836819)) (lf 1153058410315284696) (lf 123154966773776)) (node (node (lf 2392164) (lf 1004418178778546244) (lf 2392164) (lf 2392164)) (node (lf 9224371956933029675162) (lf 990902974870536248) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 17249050817) (lf 117658213859356))))) (node (node (node (node (node (lf 90117) (lf 113260167282716) (lf 90117) (lf 90117)) (node (lf 1324087980348203014) (lf 1044957722250641476) (lf 1324087980348203014) (lf 1324087980348203014)) (node (lf 53332555816989) (lf 120952453726264) (lf 53332555816989) (lf 53332555816989)) (lf 17248952513)) (node (node (lf 10403029131) (lf 131956428636256) (lf 10403029131) (lf 10403029131)) (node (lf 1107989974220161174) (lf 134148204101727) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16443580645) (lf 1098989367538319434) (lf 16443580645) (lf 16443580645)) (lf 3350935)) (node (node (lf 7748434236364146507923) (lf 666607518017028104) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1035945575865442438) (lf 1044912086343876620) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 17181843694) (lf 3178857)) (node (node (lf 14698373275) (lf 1098959680724262932) (lf 14698373275) (lf 14698373275)) (node (lf 16443482323) (lf 9002983966861419020308) (lf 16443482323) (lf 16443482323)) (lf 8255135803) (lf 9150548910053085855760))) (node (node (node (lf 4630585349) (lf 113261375242286) (lf 4630585349) (lf 4630585349)) (node (lf 129205167022219) (lf 111057050402890) (lf 129205167022219) (lf 129205167022219)) (node (lf 16980386013) (lf 9002893916859104002108) (lf 16980386013) (lf 16980386013)) (lf 3326217)) (node (node (lf 10537246859) (lf 113262583201856) (lf 10537246859) (lf 10537246859)) (node (lf 35738222026781) (lf 972852292208754696) (lf 35738222026781) (lf 35738222026781)) (node (lf 13282196226605860044900) (lf 990910672525819992) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 3260743)) (node (node (lf 10537312389) (lf 990896930509520904) (lf 10537312389) (lf 10537312389)) (node (lf 14832722061) (lf 8117315071340380995604) (lf 14832722061) (lf 14832722061)) (lf 1675405039932162148) (lf 3252619)) (node (node (lf 8117288054694580748428) (lf 1004418177033715754) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 1098999269854691476) (lf 990883183661285414) (lf 1098999269854691476) (lf 1098999269854691476)) (lf 68726792364093) (lf 117657945423896))) (node (node (node (lf 2617368583) (lf 1523770) (lf 2617368583) (lf 2617368583)) (node (lf 7583834159) (lf 122610311200848) (lf 7583834159) (lf 7583834159)) (node (lf 106390194929471084095537184) (lf 1044942872938086468) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (lf 3359007)) (node (node (lf 11745222791) (lf 123159664394326) (lf 11745222791) (lf 11745222791)) (node (lf 1581247) (lf 972852293551194120) (lf 1581247) (lf 1581247)) (lf 16040943787) (lf 3162451)) (node (node (lf 12282159239) (lf 122604942393356) (lf 12282159239) (lf 12282159239)) (node (lf 999912930287337614) (lf 81371108671508) (lf 999912930287337614) (lf 999912930287337614)) (lf 7986798647) (lf 6715299469142098378768)) (node (node (lf 1564823) (lf 107764957872184) (lf 1564823) (lf 1564823)) (node (lf 9076798001593970114710) (lf 9002893906963499352106) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2105591) (lf 8265006119719660945432))) (node (node (node (lf 1188963496369373188) (lf 1835104) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1089973376620322962) (lf 1099000918718709842) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1990885) (lf 990900776921169990) (lf 1990885) (lf 1990885)) (lf 3162411)) (node (node (lf 87970662170760) (lf 9298122896727891165262) (lf 87970662170760) (lf 87970662170760)) (node (lf 178127595151364) (lf 891789696731381772) (lf 178127595151364) (lf 178127595151364)) (lf 16175194319) (lf 3244381)) (node (node (lf 972865490711134356) (lf 882810540257738772) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 1522266157846519826) (lf 7748542319452104507412) (lf 1522266157846519826) (lf 1522266157846519826)) (lf 66528305946681) (lf 131951059927056)) (node (node (lf 10805813393) (lf 1004418178241675324) (lf 10805813393) (lf 10805813393)) (node (lf 51133398278219) (lf 107759387836472) (lf 51133398278219) (lf 51133398278219)) (lf 8658067553) (lf 8855446045267516456984)))) (node (node (node (node (lf 155659) (lf 131951865233436) (lf 155659) (lf 155659)) (node (lf 11745419399) (lf 1098986074036666436) (lf 11745419399) (lf 11745419399)) (node (lf 1567305453124927516) (lf 972892974139195448) (lf 1567305453124927516) (lf 1567305453124927516)) (lf 3187075)) (node (node (lf 13624270987) (lf 138554572243056) (lf 13624270987) (lf 13624270987)) (node (lf 66524279136281) (lf 7969624018563054534664) (lf 66524279136281) (lf 66524279136281)) (node (lf 7047274535) (lf 1098993765584617552) (lf 7047274535) (lf 7047274535)) (lf 3506497)) (node (node (lf 1243006692703223812) (lf 1004400582565707784) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 1486237360290619402) (lf 9002956940865608237068) (lf 1486237360290619402) (lf 1486237360290619402)) (lf 7852679219) (lf 3195245)) (node (node (lf 51129505521677) (lf 909832139229970470) (lf 51129505521677) (lf 51129505521677)) (node (lf 16443400341) (lf 1098959680724369428) (lf 16443400341) (lf 16443400341)) (lf 16980598971) (lf 9298167898639304491024))) (node (node (node (lf 172037) (lf 138550143057966) (lf 172037) (lf 172037)) (node (lf 128655344099466) (lf 1044946177043005514) (lf 128655344099466) (lf 128655344099466)) (node (lf 1826911) (lf 909834882237677636) (lf 1826911) (lf 1826911)) (lf 3293453)) (node (node (lf 702640716170477700) (lf 136352327729216) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 12953559227) (lf 7969903241739952013320) (lf 12953559227) (lf 12953559227)) (lf 16712016103) (lf 3195211)) (node (node (lf 1237015) (lf 105012488142856) (lf 1237015) (lf 1237015)) (node (lf 14765605004) (lf 7969759133148945661972) (lf 14765605004) (lf 14765605004)) (lf 16712114419) (lf 3539321)) (node (node (lf 778273) (lf 1044940128319766570) (lf 778273) (lf 778273)) (node (lf 1761367) (lf 945847188461338662) (lf 1761367) (lf 1761367)) (lf 139105067049149) (lf 136349643374616))) (node (node (node (lf 10134560903) (lf 138550948364346) (lf 10134560903) (lf 10134560903)) (node (lf 167133283991568) (lf 7248535632) (lf 167133283991568) (lf 167133283991568)) (node (lf 1013431976714764448) (lf 945864778902536262) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3522847)) (node (node (lf 1187857) (lf 123159932829786) (lf 1187857) (lf 1187857)) (node (lf 1581121) (lf 7231790286609372577804) (lf 1581121) (lf 1581121)) (lf 1126030764498567338) (lf 3342675)) (node (node (lf 48930482233365) (lf 105012756578316) (lf 48930482233365) (lf 48930482233365)) (node (lf 53331750412305) (lf 882786896194338836) (lf 53331750412305) (lf 53331750412305)) (lf 16712130775) (lf 85771570872336)) (node (node (lf 8191210140627507527822) (lf 12818448440) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 66526426882073) (lf 972870983906623530) (lf 66526426882073) (lf 66526426882073)) (lf 2056439) (lf 117657945423896))) (node (node (node (lf 9731907717) (lf 119860592590926) (lf 9731907717) (lf 9731907717)) (node (lf 16443220117) (lf 118760074477656) (lf 16443220117) (lf 16443220117)) (node (lf 133056612319460) (lf 972888576092667978) (lf 133056612319460) (lf 133056612319460)) (lf 3244337)) (node (node (lf 5570207763) (lf 9150566962934502342742) (lf 5570207763) (lf 5570207763)) (node (lf 56630687948871) (lf 990868890009927692) (lf 56630687948871) (lf 56630687948871)) (lf 16040911055) (lf 3375457)) (node (node (lf 1269787) (lf 1004413777510744084) (lf 1269787) (lf 1269787)) (node (lf 16309215443) (lf 9002920916466635718676) (lf 16309215443) (lf 16309215443)) (lf 136905775554793) (lf 100065222246416)) (node (node (lf 12953329817) (lf 1004411581708681284) (lf 12953329817) (lf 12953329817)) (node (lf 50033349713947) (lf 972886377069330488) (lf 50033349713947) (lf 50033349713947)) (lf 8658034753) (lf 9298275989428408090648)))) (node (node (node (node (lf 1204357) (lf 8043708243428550230044) (lf 1204357) (lf 1204357)) (node (lf 15637733513) (lf 122608834707526) (lf 15637733513) (lf 15637733513)) (node (lf 15101305051) (lf 990910671452045368) (lf 15101305051) (lf 15101305051)) (lf 3293443)) (node (node (lf 7453250302387237781643) (lf 9150548926545760272430) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 94905178124558541550600218) (lf 7231790284410349322248) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15638257863) (lf 1098999263142838352) (lf 15638257863) (lf 15638257863)) (lf 3195205)) (node (node (lf 10268876947) (lf 891817738707189768) (lf 10268876947) (lf 10268876947)) (node (lf 15772278987) (lf 990868891083964428) (lf 15772278987) (lf 15772278987)) (lf 16846332147) (lf 3342701)) (node (node (lf 51131384569869) (lf 1004423674323501094) (lf 51131384569869) (lf 51131384569869)) (node (lf 16443449541) (lf 990883183661088806) (lf 16443449541) (lf 16443449541)) (lf 16846250171) (lf 9150287705672744402968))) (node (node (node (lf 10000343173) (lf 113261912113206) (lf 10000343173) (lf 10000343173)) (node (lf 3154468879) (lf 122609103372362) (lf 3154468879) (lf 3154468879)) (node (lf 778319) (lf 990899676335702084) (lf 778319) (lf 778319)) (lf 3277077)) (node (node (lf 5301723143) (lf 9150548936441364922432) (lf 5301723143) (lf 5301723143)) (node (lf 12953559197) (lf 972852292208951304) (lf 12953559197) (lf 12953559197)) (lf 1117024664621465828) (lf 3342667)) (node (node (lf 5838659603) (lf 1099000913752653832) (lf 5838659603) (lf 5838659603)) (node (lf 44535523139655) (lf 801722102901522452) (lf 44535523139655) (lf 44535523139655)) (lf 16712114405) (lf 3391869)) (node (node (lf 1319055) (lf 882810542271004722) (lf 1319055) (lf 1319055)) (node (lf 103367511432038939215052822) (lf 990883184735125542) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 1153060609606779068) (lf 9150368770466037219352))) (node (node (node (lf 13355835527) (lf 119859653066816) (lf 13355835527) (lf 13355835527)) (node (lf 1378164162030886930) (lf 972892981051457618) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 843877) (lf 1098987168514834502) (lf 843877) (lf 843877)) (lf 3260709)) (node (node (lf 5435957261) (lf 131956428636256) (lf 5435957261) (lf 5435957261)) (node (lf 106115624304800) (lf 8117234002149041668108) (lf 106115624304800) (lf 106115624304800)) (lf 1639378441399517284) (lf 3539287)) (node (node (lf 48932092846089) (lf 1099000914021089292) (lf 48932092846089) (lf 48932092846089)) (node (lf 1513262256791076880) (lf 7453376399873705295892) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 16577781975) (lf 95667175669776)) (node (node (lf 6509830173) (lf 118760074313784) (lf 6509830173) (lf 6509830173)) (node (lf 15101272279) (lf 1098971775352045610) (lf 15101272279) (lf 15101272279)) (lf 2023663) (lf 138548666662936))) (node (node (node (lf 1138699) (lf 138552290541646) (lf 1138699) (lf 1138699)) (node (lf 16376021140) (lf 1099000919121363032) (lf 16376021140) (lf 16376021140)) (node (lf 7047258181) (lf 1098989367538090058) (lf 7047258181) (lf 7047258181)) (lf 3359031)) (node (node (lf 10403094675) (lf 9150666042126304673878) (lf 10403094675) (lf 10403094675)) (node (lf 1468229559387742214) (lf 882782498147827724) (lf 1468229559387742214) (lf 1468229559387742214)) (lf 1974385) (lf 3490145)) (node (node (lf 10537361555) (lf 1004418175557320724) (lf 10537361555) (lf 10537361555)) (node (lf 16309182611) (lf 81371108868116) (lf 16309182611) (lf 16309182611)) (lf 141303956185305) (lf 113259361976336)) (node (node (lf 15101075617) (lf 107764957970500) (lf 15101075617) (lf 15101075617)) (node (lf 104576584825607806998102042) (lf 111056043720760) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 17249050873) (lf 105563585773596)))) (node (node (node (node (lf 80273610948740) (lf 100067235512366) (lf 80273610948740) (lf 80273610948740)) (node (lf 15570616456) (lf 1044957722384859206) (lf 15570616456) (lf 15570616456)) (node (lf 14832853149) (lf 1098999263142838328) (lf 14832853149) (lf 14832853149)) (lf 3178761)) (node (node (lf 1206980094371930122) (lf 123157516910646) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 9224227824150620029082) (lf 666607518889443336) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15503777959) (lf 9002984000946279481426) (lf 15503777959) (lf 15503777959)) (lf 3342661)) (node (node (lf 86321931657349) (lf 945830694914506760) (lf 86321931657349) (lf 86321931657349)) (node (lf 15772246155) (lf 747678905762365460) (lf 15772246155) (lf 15772246155)) (lf 16309182643) (lf 3228021)) (node (node (lf 103914386186381) (lf 882810541734133802) (lf 103914386186381) (lf 103914386186381)) (node (lf 14832672917) (lf 909818391442309158) (lf 14832672917) (lf 14832672917)) (lf 68727732084797) (lf 102264782405656))) (node (node (node (lf 882786900221427845) (lf 131953610063926) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 1071961176664260774) (lf 122609640030288) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1827023) (lf 945863681135755332) (lf 1827023) (lf 1827023)) (lf 3490073)) (node (node (lf 11745239183) (lf 123159127523406) (lf 11745239183) (lf 11745239183)) (node (lf 532543) (lf 1098953083654373384) (lf 532543) (lf 532543)) (lf 7449960523) (lf 3211601)) (node (node (lf 12282175639) (lf 882810539720867852) (lf 12282175639) (lf 12282175639)) (node (lf 100949364644900102929432590) (lf 81369229623316) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 2007269) (lf 3441023)) (node (node (lf 1269903) (lf 972882534818578482) (lf 1269903) (lf 1269903)) (node (lf 9076798002144061571270) (lf 972870983906426922) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1007711) (lf 8043618169236979400728))) (node (node (node (lf 1122313) (lf 138551351017536) (lf 1122313) (lf 1122313)) (node (lf 12550824083) (lf 115455969452114) (lf 12550824083) (lf 12550824083)) (node (lf 942187) (lf 9002956972751445442630) (lf 942187) (lf 942187)) (lf 3211559)) (node (node (lf 720655664502898824) (lf 8043744299713359953998) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1613893) (lf 9002758782482003574796) (lf 1613893) (lf 1613893)) (lf 7584210991) (lf 3440987)) (node (node (lf 119307280490633) (lf 1004400583371014164) (lf 119307280490633) (lf 119307280490633)) (node (lf 63228026216531) (lf 8117459186528457113620) (lf 63228026216531) (lf 63228026216531)) (lf 66528440393833) (lf 1179664)) (node (node (lf 4362346513) (lf 134148203995192) (lf 4362346513) (lf 4362346513)) (node (lf 15101272217) (lf 7969876243231931924530) (lf 15101272217) (lf 15101272217)) (lf 1958079) (lf 9298122867041077215256))) (node (node (node (lf 5033271307) (lf 138552827412566) (lf 5033271307) (lf 5033271307)) (node (lf 93696104730989123407855638) (lf 1099000919389798492) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 893029) (lf 8117540281008563880010) (lf 893029) (lf 893029)) (lf 3359035)) (node (node (lf 14161207443) (lf 9150666047623862812768) (lf 14161207443) (lf 14161207443)) (node (lf 126458200178887) (lf 7969903243938975268876) (lf 126458200178887) (lf 126458200178887)) (lf 7584161873) (lf 3228003)) (node (node (lf 12550627475) (lf 1044957719029415956) (lf 12550627475) (lf 12550627475)) (node (lf 14564352197) (lf 945837292856688660) (lf 14564352197) (lf 14564352197)) (lf 1153058410315186392) (lf 131951059927056)) (node (node (lf 19596607492) (lf 972885277557686335) (lf 19596607492) (lf 19596607492)) (node (lf 9224371956933029609626) (lf 111057922768952) (lf 9224371956933029609626) (lf 9224371956933029609626)) (lf 17249018097) (lf 119857237147676))))) (node (node (node (node (node (lf 155653) (lf 117658213859356) (lf 155653) (lf 155653)) (node (lf 1324114368627269638) (lf 107764958199876) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 68725718605853) (lf 127550328799288) (lf 68725718605853) (lf 68725718605853)) (lf 17248821441)) (node (node (lf 11476770955) (lf 136354475212896) (lf 11476770955) (lf 11476770955)) (node (lf 1107989974220062870) (lf 134155384815724) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 15638241477) (lf 972892974139195472) (lf 15638241477) (lf 15638241477)) (lf 3375425)) (node (node (lf 1220629) (lf 1004384089891045384) (lf 1220629) (lf 1220629)) (node (lf 1663051) (lf 76973062357004) (lf 1663051) (lf 1663051)) (lf 17181843688) (lf 3211625)) (node (node (lf 1286173) (lf 1099000914557960212) (lf 1286173) (lf 1286173)) (node (lf 14832787605) (lf 990873289130475540) (lf 14832787605) (lf 14832787605)) (lf 16980599027) (lf 8265123208911926280208))) (node (node (node (lf 1409392645) (lf 123156980039726) (lf 1409392645) (lf 1409392645)) (node (lf 102266259726474) (lf 972888583004946506) (lf 102266259726474) (lf 102266259726474)) (node (lf 15101304989) (lf 945859283089244220) (lf 15101304989) (lf 15101304989)) (lf 3178765)) (node (node (lf 9731940485) (lf 117660629778496) (lf 9731940485) (lf 9731940485)) (node (lf 68723839311931) (lf 882780299124572168) (lf 68723839311931) (lf 68723839311931)) (node (lf 1621357445551800420) (lf 9003002018643323879512) (lf 1621357445551800420) (lf 1621357445551800420)) (lf 3293511)) (node (node (lf 10537312389) (lf 990866691188293640) (lf 10537312389) (lf 10537312389)) (node (lf 14832672909) (lf 747678909252026388) (lf 14832672909) (lf 14832672909)) (lf 1675407238955417700) (lf 3375481)) (node (node (lf 8117414157133615939732) (lf 972882534281707562) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1098997070428668052) (lf 1044926379995037734) (lf 1098997070428668052) (lf 1098997070428668052)) (lf 114852675792889672658419772) (lf 119856968712216))) (node (node (node (lf 4764917767) (lf 123157785346106) (lf 4764917767) (lf 4764917767)) (node (lf 7583686673) (lf 127556167467088) (lf 7583686673) (lf 7583686673)) (node (lf 106390194929471084095471648) (lf 1098986069003436100) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (lf 3408159)) (node (node (lf 13892706439) (lf 131955757547606) (lf 13892706439) (lf 13892706439)) (node (lf 1564859) (lf 990866692060708872) (lf 1564859) (lf 1564859)) (lf 16846250187) (lf 3227987)) (node (node (lf 14429642887) (lf 972882532268441612) (lf 14429642887) (lf 14429642887)) (node (lf 1071978770998050958) (lf 1098959680723943444) (lf 1071978770998050958) (lf 1071978770998050958)) (lf 7986667575) (lf 7084234350616960499728)) (node (node (lf 1826967) (lf 122608700391480) (lf 1826967) (lf 1826967)) (node (lf 1777753) (lf 9002902914162754109482) (lf 1777753) (lf 1777753)) (lf 2105583) (lf 9150449835259330035736))) (node (node (node (lf 1188963496839159812) (lf 1966192) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 12685041813) (lf 990910678095855704) (lf 12685041813) (lf 12685041813)) (node (lf 1925351) (lf 9003002008747719229510) (lf 1925351) (lf 1925351)) (lf 3195179)) (node (node (lf 87970662154376) (lf 8265123242996786741326) (lf 87970662154376) (lf 87970662154376)) (node (lf 178127595151364) (lf 76971183112204) (lf 178127595151364) (lf 178127595151364)) (lf 16175194287) (lf 3277149)) (node (node (lf 972861642219094152) (lf 1004410478975811604) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 1522279351986053138) (lf 7969903248337021779988) (lf 1522279351986053138) (lf 1522279351986053138)) (lf 66527500640313) (lf 136349106503696)) (node (node (lf 12953329821) (lf 972882535489667132) (lf 12953329821) (lf 12953329821)) (node (lf 51133398278171) (lf 909835981346619448) (lf 51133398278171) (lf 51133398278171)) (lf 8658067521) (lf 9150593950447406153752)))) (node (node (node (node (lf 1161938600137375748) (lf 136349911810076) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 15503581351) (lf 1098986069003329604) (lf 15503581351) (lf 15503581351)) (node (lf 1567320846287716380) (lf 990907372917112888) (lf 1567320846287716380) (lf 1567320846287716380)) (lf 3219847)) (node (node (lf 11476885643) (lf 138555109113976) (lf 11476885643) (lf 11476885643)) (node (lf 66524816023577) (lf 8117197971152999383048) (lf 66524816023577) (lf 66524816023577)) (node (lf 6912794663) (lf 990910671452045392) (lf 6912794663) (lf 6912794663)) (lf 3522881)) (node (node (lf 1243008891726479364) (lf 105012487716872) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 1486246156383641610) (lf 8117540246923703418892) (lf 1486246156383641610) (lf 1486246156383641610)) (lf 8255332403) (lf 3244397)) (node (node (lf 33537050976269) (lf 105014501179430) (lf 33537050976269) (lf 33537050976269)) (node (lf 14832836805) (lf 909818389160460326) (lf 14832836805) (lf 14832836805)) (lf 16846315739) (lf 85772107743256))) (node (node (node (lf 4630683653) (lf 102266795671606) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422538) (lf 1044957722653294666) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 794719) (lf 7969903274725300846660) (lf 794719) (lf 794719)) (lf 3326221)) (node (node (lf 3154255887) (lf 7896134310629814681664) (lf 3154255887) (lf 3154255887)) (node (lf 106115557187741) (lf 8117477194329896861704) (lf 106115557187741) (lf 106115557187741)) (lf 16175145189) (lf 3244363)) (node (node (lf 3691192343) (lf 74774039224328) (lf 3691192343) (lf 3691192343)) (node (lf 120959836651660) (lf 8117333085738890510356) (lf 120959836651660) (lf 120959836651660)) (lf 16980549875) (lf 3187075)) (node (node (lf 86441664369572614215221262) (lf 1044957720505810986) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 48934106587207) (lf 8117540261217354580006) (lf 48934106587207) (lf 48934106587207)) (lf 141304224522429) (lf 138548666662936))) (node (node (node (lf 11208302727) (lf 1572928) (lf 11208302727) (lf 11208302727)) (node (lf 167133284139024) (lf 14966161488) (lf 167133284139024) (lf 167133284139024)) (node (lf 9445746397716005191840) (lf 972886377069412422) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3178789)) (node (node (lf 18143082815497) (lf 131956025983066) (lf 18143082815497) (lf 18143082815497)) (node (lf 4362575929) (lf 666609716033650700) (lf 4362575929) (lf 4362575929)) (lf 13429788193594314408036) (lf 3359063)) (node (node (lf 31337759285257) (lf 76973062479884) (lf 31337759285257) (lf 31337759285257)) (node (lf 62127843434513) (lf 7969876226739257507860) (lf 62127843434513) (lf 62127843434513)) (lf 16712130743) (lf 8043483056850111528976)) (node (node (lf 1318945) (lf 6375997496) (lf 1318945) (lf 1318945)) (node (lf 66526963769369) (lf 990885382684540970) (lf 66526963769369) (lf 66526963769369)) (lf 2056431) (lf 123155503644696))) (node (node (node (lf 10268778629) (lf 123159127523406) (lf 10268778629) (lf 10268778629)) (node (lf 12617924756) (lf 122610042896472) (lf 12617924756) (lf 12617924756)) (node (lf 1876069) (lf 990902974870585418) (lf 1876069) (lf 1876069)) (lf 3162419)) (node (node (lf 3422773267) (lf 9298140915524447191126) (lf 3422773267) (lf 3422773267)) (node (lf 47834057990151) (lf 76973062160396) (lf 47834057990151) (lf 47834057990151)) (lf 16040911023) (lf 3408225)) (node (node (lf 3959660571) (lf 105013293219860) (lf 3959660571) (lf 3959660571)) (node (lf 14430134419) (lf 945837291111841812) (lf 14430134419) (lf 14430134419)) (lf 136905775456473) (lf 9150404794865009737744)) (node (node (lf 15100813465) (lf 909834889686761540) (lf 15100813465) (lf 15100813465)) (node (lf 67626072629275) (lf 990900775847247928) (lf 67626072629275) (lf 67626072629275)) (lf 8657969249) (lf 95667980976156)))) (node (node (node (node (lf 1138823) (lf 8043744272225569259548) (lf 1138823) (lf 1138823)) (node (lf 1360008) (lf 1004418178912763974) (lf 1360008) (lf 1360008)) (node (lf 139103322218715) (lf 118754504278072) (lf 139103322218715) (lf 139103322218715)) (lf 3318163)) (node (node (lf 1155085) (lf 9150593962542034059310) (lf 1155085) (lf 1155085)) (node (lf 103916399648939) (lf 666607517010395144) (lf 103916399648939) (lf 103916399648939)) (node (lf 15638257831) (lf 127550597431376) (lf 15638257831) (lf 15638257831)) (lf 3227973)) (node (node (lf 10537312403) (lf 1004413776705437704) (lf 10537312403) (lf 10537312403)) (node (lf 13893197963) (lf 9003001976861882023948) (lf 13893197963) (lf 13893197963)) (lf 16443662547) (lf 3285391)) (node (node (lf 85837127663781805736280084) (lf 105014501408806) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 14564237461) (lf 91266713321510) (lf 14564237461) (lf 14564237461)) (lf 16846119099) (lf 9297861658262689251352))) (node (node (node (lf 13221568645) (lf 117659958689846) (lf 13221568645) (lf 13221568645)) (node (lf 91277957943849737030778894) (lf 1098989367538212938) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1843423) (lf 1044942872669454404) (lf 1843423) (lf 1843423)) (lf 3293461)) (node (node (lf 5301985295) (lf 9150593972437638709312) (lf 5301985295) (lf 5301985295)) (node (lf 16980123837) (lf 990866690986868744) (lf 16980123837) (lf 16980123837)) (lf 1925227) (lf 3359055)) (node (node (lf 5838921751) (lf 1004384090159480844) (lf 5838921751) (lf 5838921751)) (node (lf 44535523106831) (lf 7969795161945964691476) (lf 44535523106831) (lf 44535523106831)) (lf 2040053) (lf 3416479)) (node (node (lf 1564833) (lf 1004410480989077554) (lf 1564833) (lf 1564833)) (node (lf 119311441748167) (lf 9003001991155533185062) (lf 119311441748167) (lf 119311441748167)) (lf 1139548161054572732) (lf 8043600154838469885976))) (node (node (node (lf 11208417415) (lf 123158187999296) (lf 11208417415) (lf 11208417415)) (node (lf 12550856883) (lf 1004421478253002834) (lf 12550856883) (lf 12550856883)) (node (lf 876645) (lf 7969939304621831503942) (lf 876645) (lf 876645)) (lf 3309861)) (node (node (lf 5435957257) (lf 136354475212896) (lf 5435957257) (lf 5435957257)) (node (lf 140750441922748) (lf 666609717912698892) (lf 140750441922748) (lf 140750441922748)) (lf 1639378441600868452) (lf 3227993)) (node (node (lf 84628054252200188107210772) (lf 1004393986301149204) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12396716473473078771728) (lf 891794095449096212) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 16577781943) (lf 100065222246416)) (node (node (lf 2214797329) (lf 122610042732600) (lf 2214797329) (lf 2214797329)) (node (lf 16711885015) (lf 8117540263416377835562) (lf 16711885015) (lf 16711885015)) (lf 2023647) (lf 7896134288639582126104))) (node (node (node (lf 1006739467) (lf 119861129461846) (lf 1006739467) (lf 1006739467)) (node (lf 16376103060) (lf 1044957723861254236) (lf 16376103060) (lf 16376103060)) (node (lf 860261) (lf 7969939306820854759498) (lf 860261) (lf 860261)) (lf 3424567)) (node (node (lf 12013707411) (lf 9150593986731289870426) (lf 12013707411) (lf 12013707411)) (node (lf 12027736550504854511622) (lf 7969876222341210996748) (lf 12027736550504854511622) (lf 12027736550504854511622)) (lf 62129722695761) (lf 3514795)) (node (node (lf 10537361547) (lf 972882532805312532) (lf 10537361547) (lf 10537361547)) (node (lf 133605361377491) (lf 1098959680724140052) (lf 133605361377491) (lf 133605361377491)) (lf 9445854497302812360920) (lf 117657408552976)) (node (node (lf 8265006124671490523280) (lf 107758515519556) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 9224371956933029675210) (lf 945866977925742648) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 17249050865) (lf 1277980)))) (node (node (node (node (lf 872488965) (lf 102266258800686) (lf 872488965) (lf 872488965)) (node (lf 1900680) (lf 108864469827654) (lf 1900680) (lf 1900680)) (node (lf 14832853149) (lf 127550597431352) (lf 14832853149) (lf 14832853149)) (lf 3211529)) (node (node (lf 1206980094170578948) (lf 131953610063926) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 9224227824150619963546) (lf 9002677715489687502856) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 9076870068535266164902) (lf 990907373990936658) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3162439)) (node (node (lf 10537345173) (lf 1004418174752014344) (lf 10537345173) (lf 10537345173)) (node (lf 1053962173398212746) (lf 747678907372978196) (lf 1053962173398212746) (lf 1053962173398212746)) (lf 9224480056519836713138) (lf 3277173)) (node (node (lf 88521223348365) (lf 1004410480452206634) (lf 88521223348365) (lf 88521223348365)) (node (lf 16443482261) (lf 9002920926362240368678) (lf 16443482261) (lf 16443482261)) (lf 68727329366109) (lf 105563317338136))) (node (node (node (lf 1105927) (lf 136351656640566) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 118760074313808) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1843297) (lf 972885278900027460) (lf 1843297) (lf 1843297)) (lf 3522841)) (node (node (lf 13892722831) (lf 131955220676686) (lf 13892722831) (lf 13892722831)) (node (lf 516155) (lf 945830695786921992) (lf 516155) (lf 516155)) (lf 8255266891) (lf 3244369)) (node (node (lf 14429659287) (lf 882782499154460684) (lf 14429659287) (lf 14429659287)) (node (lf 131405532717255) (lf 945837291111645204) (lf 131405532717255) (lf 131405532717255)) (lf 2023543) (lf 3506559)) (node (node (lf 1564827) (lf 1044957721042681906) (lf 1564827) (lf 1564827)) (node (lf 8191327264458147414166) (lf 882798990822244394) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 974943) (lf 105563317338136))) (node (node (node (lf 9739988966106397196292) (lf 1687630) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16308986035) (lf 122609640243282) (lf 16308986035) (lf 16308986035)) (node (lf 1594336947366314084) (lf 8117540278809540624454) (lf 1594336947366314084) (lf 1594336947366314084)) (lf 3227943)) (node (node (lf 720655664502898824) (lf 8265105228598277226574) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 21744091205) (lf 7969759128750899150860) (lf 21744091205) (lf 21744091205)) (lf 7449927727) (lf 3490139)) (node (node (lf 119307817394313) (lf 105013293023252) (lf 119307817394313) (lf 119307817394313)) (node (lf 50033618214931) (lf 891794097328144404) (lf 50033618214931) (lf 50033618214931)) (lf 70926621122665) (lf 113259361976336)) (node (node (lf 6509830161) (lf 134155384815672) (lf 6509830161) (lf 6509830161)) (node (lf 16711884953) (lf 945853785531105330) (lf 16711884953) (lf 16711884953)) (lf 9445859000902036996286) (lf 8265123213309972791320))) (node (node (node (lf 2885804043) (lf 123159932829786) (lf 2885804043) (lf 2885804043)) (node (lf 93696104730989123407757334) (lf 127556167499880) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7852564549) (lf 972888577434910794) (lf 7852564549) (lf 7852564549)) (lf 3391803)) (node (node (lf 12013756563) (lf 122605479125012) (lf 12013756563) (lf 12013756563)) (node (lf 117661570228358) (lf 945832893065330700) (lf 117661570228358) (lf 117661570228358)) (lf 140753663541480) (lf 3260771)) (node (node (lf 14698111123) (lf 81371108990996) (lf 14698111123) (lf 14698111123)) (node (lf 16443449555) (lf 9002956945263654748180) (lf 16443449555) (lf 16443449555)) (lf 8389615723) (lf 136349106503696)) (node (node (lf 19596607492) (lf 1004421477313478724) (lf 19596607492) (lf 19596607492)) (node (lf 9224371956382669815962) (lf 1098989367538040888) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 17249018081) (lf 123155772080156))))) (node (node (node (node (node (lf 90119) (lf 119857237147676) (lf 90119) (lf 90119)) (node (lf 1324114369164140550) (lf 107759388057668) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 68725987057693) (lf 7248412728) (lf 68725987057693) (lf 68725987057693)) (lf 9482761497348356702400)) (node (node (lf 13624254603) (lf 138553498501216) (lf 13624254603) (lf 13624254603)) (node (lf 35737953558553) (lf 5460866824533992112136) (lf 35737953558553) (lf 35737953558553)) (node (lf 1892455) (lf 990907372917112912) (lf 1892455) (lf 1892455)) (lf 3408193)) (node (node (lf 10182728842672787832836) (lf 1004396184519131144) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 58829979639883) (lf 1098955282677628940) (lf 58829979639883) (lf 58829979639883)) (lf 1990771) (lf 3309929)) (node (node (lf 15944730714125) (lf 860280998456541222) (lf 15944730714125) (lf 15944730714125)) (node (lf 16443400389) (lf 9003001981259928535060) (lf 16443400389) (lf 16443400389)) (lf 16980599019) (lf 9298140877041540218896))) (node (node (node (lf 106501) (lf 131953073193006) (lf 106501) (lf 106501)) (node (lf 128655344124075) (lf 1004421477716131914) (lf 128655344124075) (lf 128655344124075)) (node (lf 2072797) (lf 8117540273311982485564) (lf 2072797) (lf 2072797)) (lf 3244301)) (node (node (lf 10537279629) (lf 123158187999296) (lf 10537279629) (lf 10537279629)) (node (lf 68723570860061) (lf 882780301003620360) (lf 68723570860061) (lf 68723570860061)) (node (lf 1621361843598311524) (lf 1098997064119713880) (lf 1621361843598311524) (lf 1621361843598311524)) (lf 3342663)) (node (node (lf 1286293) (lf 1004423672310235144) (lf 1286293) (lf 1286293)) (node (lf 14765605060) (lf 9002758786880050085908) (lf 14765605060) (lf 14765605060)) (lf 1675407239156768868) (lf 3424633)) (node (node (lf 8117414155484147122316) (lf 1004421475568648234) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1098999269451923604) (lf 91266713518118) (lf 1098999269451923604) (lf 1098999269451923604)) (lf 114852675792889672658288700) (lf 123155503644696))) (node (node (node (lf 4765048839) (lf 131953878499386) (lf 4765048839) (lf 4765048839)) (node (lf 7583834129) (lf 127558314950736) (lf 7583834129) (lf 7583834129)) (node (lf 106390194929471083827036192) (lf 7969903275824812474438) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (lf 3440927)) (node (node (lf 13892968591) (lf 136353804124246) (lf 13892968591) (lf 13892968591)) (node (lf 1564855) (lf 1098953083654602760) (lf 1564855) (lf 1564855)) (lf 16846250155) (lf 3277139)) (node (node (lf 14429905047) (lf 1004423672578670604) (lf 14429905047) (lf 14429905047)) (node (lf 1071978770998018190) (lf 846758099175309332) (lf 1071978770998018190) (lf 1071978770998018190)) (lf 16712130803) (lf 9150269686876188377104)) (node (node (lf 1564815) (lf 111055640977464) (lf 1564815) (lf 1564815)) (node (lf 66526963769431) (lf 909820588586516522) (lf 66526963769431) (lf 66526963769431)) (lf 2105567) (lf 9298023787849274884120))) (node (node (node (lf 9731907719) (lf 2031736) (lf 9731907719) (lf 9731907719)) (node (lf 16443220147) (lf 1004423677678944344) (lf 16443220147) (lf 16443220147)) (node (lf 1990887) (lf 1098987168515063878) (lf 1990887) (lf 1990887)) (lf 3359023)) (node (node (lf 1204243) (lf 8265123247394833252438) (lf 1204243) (lf 1204243)) (node (lf 1876165) (lf 945832893065134092) (lf 1876165) (lf 1876165)) (lf 16040943823) (lf 3293533)) (node (node (lf 972865490711134344) (lf 891817739512496148) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 1522279352254488594) (lf 8117477200926966628372) (lf 1522279352254488594) (lf 1522279352254488594)) (lf 113643749955258445950812216) (lf 138548129792016)) (node (node (lf 15100813469) (lf 1044957721713770556) (lf 15100813469) (lf 15100813469)) (node (lf 67626206978123) (lf 108857020432440) (lf 67626206978123) (lf 67626206978123)) (lf 8658034801) (lf 9298167903037351002136)))) (node (node (node (node (lf 1106053) (lf 138548935098396) (lf 1106053) (lf 1106053)) (node (lf 12282290311) (lf 1099000917779185732) (lf 12282290311) (lf 12282290311)) (node (lf 1567320846489067548) (lf 115455969345592) (lf 1567320846489067548) (lf 1567320846489067548)) (lf 3252619)) (node (node (lf 13624369291) (lf 136351119769646) (lf 13624369291) (lf 13624369291)) (node (lf 33539064487979) (lf 630578721870413832) (lf 33539064487979) (lf 33539064487979)) (node (lf 16040927463) (lf 118754504278096) (lf 16040927463) (lf 16040927463)) (lf 3547567)) (node (node (lf 1243008891927830532) (lf 882810539452432392) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 1486246157188947978) (lf 972854492574449676) (lf 1486246157188947978) (lf 1486246157188947978)) (lf 7718199347) (lf 3260781)) (node (node (lf 51129237020685) (lf 1004418176765280294) (lf 51129237020685) (lf 51129237020685)) (node (lf 16443482329) (lf 91264834273318) (lf 16443482329) (lf 16443482329)) (lf 16846315707) (lf 8043483061248158040088))) (node (node (node (lf 565253) (lf 105565330604086) (lf 565253) (lf 565253)) (node (lf 1433647) (lf 111063493083210) (lf 1433647) (lf 1433647)) (node (lf 778331) (lf 945863679390908484) (lf 778331) (lf 778331)) (lf 3178773)) (node (node (lf 5301739535) (lf 8043744292016778559552) (lf 5301739535) (lf 5301739535)) (node (lf 12685107357) (lf 909801898767892488) (lf 12685107357) (lf 12685107357)) (lf 16712016101) (lf 3260747)) (node (node (lf 5838675991) (lf 122604674187272) (lf 5838675991) (lf 5838675991)) (node (lf 14765555852) (lf 765693307761541140) (lf 14765555852) (lf 14765555852)) (lf 2007283) (lf 3219847)) (node (node (lf 1319067) (lf 1099000916034355242) (lf 1319067) (lf 1319067)) (node (lf 103367511432038939215151174) (lf 972868786225610790) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1153060609606975708) (lf 7895990173451506008088))) (node (node (node (lf 13355786375) (lf 113262583201856) (lf 13355786375) (lf 13355786375)) (node (lf 1466419) (lf 134148203995216) (lf 1466419) (lf 1466419)) (node (lf 1153045214564941984) (lf 990900775847329862) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3195173)) (node (node (lf 1140957193) (lf 136354072559706) (lf 1140957193) (lf 1140957193)) (node (lf 96718788228421268288241696) (lf 7748299120674179547148) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 1639371844329750628) (lf 3424599)) (node (node (lf 48929945329673) (lf 122604942622732) (lf 48929945329673) (lf 48929945329673)) (node (lf 62128917192721) (lf 882786898073387028) (lf 62128917192721) (lf 62128917192721)) (lf 16577880279) (lf 8264843985735028801552)) (node (node (lf 2214830105) (lf 14965932088) (lf 2214830105) (lf 2214830105)) (node (lf 1549304248956297302) (lf 1044928579018293290) (lf 1549304248956297302) (lf 1549304248956297302)) (lf 2056415) (lf 131951596797976))) (node (node (node (lf 10268844169) (lf 131955220676686) (lf 10268844169) (lf 10268844169)) (node (lf 16376103090) (lf 1098997069152944216) (lf 16376103090) (lf 16376103090)) (node (lf 7315726437) (lf 1044946171204337738) (lf 7315726437) (lf 7315726437)) (lf 3195187)) (node (node (lf 5570453523) (lf 8855446079352376918102) (lf 5570453523) (lf 5570453523)) (node (lf 1468220762757849094) (lf 1098955282677432332) (lf 1468220762757849094) (lf 1468220762757849094)) (lf 16040714415) (lf 3440993)) (node (node (lf 6107144219) (lf 81370236452884) (lf 6107144219) (lf 6107144219)) (node (lf 16309248211) (lf 972858889278717972) (lf 16309248211) (lf 16309248211)) (lf 141303956283625) (lf 105562780467216)) (node (node (lf 12953329809) (lf 909834883244310596) (lf 12953329809) (lf 12953329809)) (node (lf 104576584825608357357961242) (lf 108858899480632) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 8657969217) (lf 100066027552796)))) (node (node (node (node (lf 1204359) (lf 8265105201110486532124) (lf 1204359) (lf 1204359)) (node (lf 1900710) (lf 1004421477447696454) (lf 1900710) (lf 1900710)) (node (lf 123709890977949) (lf 1098997064119550008) (lf 123709890977949) (lf 123709890977949)) (lf 3326211)) (node (node (lf 9887580933094851559428) (lf 8043618185729653817398) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 103916399648923) (lf 7748299118475156291592) (lf 103916399648923) (lf 103916399648923)) (node (lf 16040911047) (lf 134148204101712) (lf 16040911047) (lf 16040911047)) (lf 3260741)) (node (node (lf 10537312403) (lf 105012487913480) (lf 10537312403) (lf 10537312403)) (node (lf 15772377291) (lf 1044912086612508684) (lf 15772377291) (lf 15772377291)) (lf 16443662515) (lf 3482023)) (node (node (lf 85837127663781805736280076) (lf 1099000915765919782) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16443449493) (lf 9002902911963730853926) (lf 16443449493) (lf 16443449493)) (lf 9298289549712696230074) (lf 95667712540696))) (node (node (node (lf 10000375941) (lf 119858981978166) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971431) (lf 1099000918181838922) (lf 131403384971431) (lf 131403384971431)) (node (lf 1827035) (lf 107759387934788) (lf 1827035) (lf 1827035)) (lf 3326229)) (node (node (lf 9731956875) (lf 117661569302606) (lf 9731956875) (lf 9731956875)) (node (lf 16980091037) (lf 1044909887320621064) (lf 16980091037) (lf 16980091037)) (lf 7315742795) (lf 3457359)) (node (node (lf 10268893331) (lf 860280996711710732) (lf 10268893331) (lf 10268893331)) (node (lf 43435743043599) (lf 891794094777892884) (lf 43435743043599) (lf 43435743043599)) (lf 16980549861) (lf 3359103)) (node (node (lf 1826977) (lf 945860937054306354) (lf 1826977) (lf 1826977)) (node (lf 135804250415303) (lf 1098969576329019430) (lf 135804250415303) (lf 135804250415303)) (lf 1153060609204125884) (lf 8264961083723387158552))) (node (node (node (lf 13355901063) (lf 131954281152576) (lf 13355901063) (lf 13355901063)) (node (lf 12282388627) (lf 1004423677276291154) (lf 12282388627) (lf 12282388627)) (node (lf 942181) (lf 8117513257211776352326) (lf 942181) (lf 942181)) (lf 3326245)) (node (node (lf 79724190736521) (lf 138553498501216) (lf 79724190736521) (lf 79724190736521)) (node (lf 1153027620231151776) (lf 9002677717688710758412) (lf 1153027620231151776) (lf 1153027620231151776)) (lf 1957999) (lf 3277145)) (node (node (lf 84628054252200188107210760) (lf 860280997248581652) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1513271053890756624) (lf 7748524305053594992660) (lf 1513271053890756624) (lf 1513271053890756624)) (lf 16577650871) (lf 102264245534736)) (node (node (lf 4362346521) (lf 127558314950712) (lf 4362346521) (lf 4362346521)) (node (lf 14564384921) (lf 972870985248866346) (lf 14564384921) (lf 14564384921)) (lf 2023615) (lf 8043744270026546003992))) (node (node (node (lf 1812045835) (lf 123159664394326) (lf 1812045835) (lf 1812045835)) (node (lf 1499191) (lf 122610311331932) (lf 1499191) (lf 1499191)) (node (lf 7852630117) (lf 945866979670638666) (lf 7852630117) (lf 7852630117)) (lf 3506487)) (node (node (lf 14161191059) (lf 9298167939321234718810) (lf 14161191059) (lf 14161191059)) (node (lf 127008023109831) (lf 882782500026875916) (lf 127008023109831) (lf 127008023109831)) (lf 7584194665) (lf 3539297)) (node (node (lf 12550643867) (lf 1004421474092253204) (lf 12550643867) (lf 12550643867)) (node (lf 1089990970954113170) (lf 7969939277134040809492) (lf 1089990970954113170) (lf 1089990970954113170)) (lf 1153058410315284712) (lf 119856431841296)) (node (node (lf 2392068) (lf 122608700489796) (lf 2392068) (lf 2392068)) (node (lf 8191345281055680184474) (lf 972888576092618808) (lf 8191345281055680184474) (lf 8191345281055680184474)) (lf 17249050849) (lf 113260167282716)))) (node (node (node (node (lf 1409359877) (lf 105564793733166) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 108858899685446) (lf 1400875) (lf 1400875)) (node (lf 1843421) (lf 134148204101688) (lf 1843421) (lf 1843421)) (lf 3260681)) (node (node (lf 1206980094371930116) (lf 8043744286519220420662) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 9224227823600260169882) (lf 765686708812726280) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1908841) (lf 9003002015344788996178) (lf 1908841) (lf 1908841)) (lf 3211591)) (node (node (lf 10268876933) (lf 972882532000006152) (lf 10268876933) (lf 10268876933)) (node (lf 14832722117) (lf 7748380189865518874644) (lf 14832722117) (lf 14832722117)) (lf 2007157) (lf 3309941)) (node (node (lf 103914654638221) (lf 891817740988891178) (lf 103914654638221) (lf 103914654638221)) (node (lf 16443285653) (lf 945847186716491814) (lf 16443285653) (lf 16443285653)) (lf 68727329366077) (lf 1245208))) (node (node (node (lf 2617319431) (lf 138550679928886) (lf 2617319431) (lf 2617319431)) (node (lf 1071961176664227982) (lf 122610042732624) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 53332555800657) (lf 990899677409542212) (lf 53332555800657) (lf 53332555800657)) (lf 3391773)) (node (node (lf 11745222795) (lf 136353267253326) (lf 11745222795) (lf 11745222795)) (node (lf 516151) (lf 9002956938666584981512) (lf 516151) (lf 516151)) (lf 7181262891) (lf 3293521)) (node (node (lf 12282159251) (lf 909832137485139980) (lf 12282159251) (lf 12282159251)) (node (lf 113813078204559) (lf 972858889278521364) (lf 113813078204559) (lf 113813078204559)) (lf 8121147479) (lf 3539327)) (node (node (lf 1826971) (lf 1098976173398679602) (lf 1826971) (lf 1826971)) (node (lf 9076798002144061571222) (lf 7969876238833885413418) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 115457138689183988937637950) (lf 7896071238244798824472))) (node (node (node (lf 9739988966106397196292) (lf 1753174) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 16308920467) (lf 1098993770618060882) (lf 16308920467) (lf 16308920467)) (node (lf 1892581) (lf 972886378411655238) (lf 1892581) (lf 1892581)) (lf 3309863)) (node (node (lf 79724123619464) (lf 8855401038958056620110) (lf 79724123619464) (lf 79724123619464)) (node (lf 21743837188) (lf 9002776796880513089548) (lf 21743837188) (lf 21743837188)) (lf 16175194347) (lf 3539291)) (node (node (lf 720660063086346376) (lf 122605479067668) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 63228026183699) (lf 9002902902068126203924) (lf 63228026183699) (lf 63228026183699)) (lf 66528306077785) (lf 119856431841296)) (node (node (lf 6510092321) (lf 882810542942093372) (lf 6510092321) (lf 6510092321)) (node (lf 1117015867454570648) (lf 107757508788280) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 2105473) (lf 9150566928849641881624))) (node (node (node (lf 5033517067) (lf 131956025983066) (lf 5033517067) (lf 5033517067)) (node (lf 855784546461073558) (lf 127558314983528) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 958565) (lf 9002983996548232970314) (lf 958565) (lf 958565)) (lf 3506491)) (node (node (lf 14161240211) (lf 127558314950719) (lf 14161240211) (lf 14161240211)) (node (lf 126457663250566) (lf 972854491232206860) (lf 126457663250566) (lf 126457663250566)) (lf 140753663541480) (lf 3309923)) (node (node (lf 12550627467) (lf 122605479493652) (lf 12550627467) (lf 12550627467)) (node (lf 14564352149) (lf 8117540251321749930004) (lf 14564352149) (lf 14564352149)) (lf 8389615707) (lf 138548129792016)) (node (node (lf 19596607492) (lf 990899676537126980) (lf 19596607492) (lf 19596607492)) (node (lf 1810525) (lf 115454224498744) (lf 1810525) (lf 1810525)) (lf 17249018049) (lf 131951865233436))))))
set_option maxRecDepth 524288 in
private def p19709 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x18ee31d868a9acb139411e4d6389de08f2226c3db0899358666186969aab0b0c0f94d4d814e068a689c425089d3416089816299fb185c3754ce183ca346266bc0490096072a669c6130c9132ae0f58d188e7f11f46aa473d8146006a39dc5e30e73101c221473789ca08ea39ac6810ded1cce2d384770b511cbe2168ce08e5b009466b472988ee33f2339c4771a0919b61458672897f12fc33647238c06140a38bc1b519a506a630081a88deb00ac671419f8062067a374c02d1a251116216844484fb0afc13e4235858208d236ec2bb19550b3e15d82ce8d1f00b416f43f1885e0fc219cc4330671191e34786468d1b1a3c34646818d1e1a0233cc68f0cf118f6347863c835b1bd40d646418dea1902341c6f50db918ee37a863a801b1a0c00646578d06195a316c6830c59188e34186228ce31a0c33846138dd2184a373c6e90dcd1b6637486d88d7f1ba435f462b8dd218aa364c6e90d911ade38b86b68d9f1ca4367471d8e6a1cca33ec7350cf91bf639c86fc8c2f1ce430b46cd8e721b3235ac7390d6919ee39c867a8e2b1c5438e46e58e2a1b9236bc7150dad1b8e39186e28d7b1c8c35e46ad8e461ab2335c7230cd5189e39186268d771cbc35d46698e5e19a237cc72d0df1182639686088d871cb436145bf8e7e16fa380c73d0b7d1bfe39d85be8dfb1cdc2df445d8dfa117237dc6fb08b91be637c845c8c971c0422e46498dfe11720d6c6490359191e32581ac8c87191c0d646178c8606b2006c6170019184e309800c8c1318240064291857a0a42149c2bd05250fce21783f287df10bc1f743af88620eba1d8c43107610ece21883b2867710cc19d4443885a110a668c1df1a990b6621b8cd083e707cc16c4d35887234d2696c1ef1a59348e28d8d229abf11ec6774171857a05c268bc4371a2d1c96164872484770b2411d43f5886e0fd21a1c43b06850d0621d8340868f10ec1a34281858e0a02142c2c705090a7e162829e878710e41e143c188720f021dfc439077d09fe163827e85070b1c14143bb88720eea1dec43907790b5616182d485a70b0c169444d886a11321fec43707f90fe621b83f887ef10dc1fb43fb886e0fea225c4350895112621a8448889f10d42274cf1858e33c26aec1551ab71bbc31cc7290c71191632281ac9ab303ac6a346d18dea1b4233ac7290ce9355e0f480e29aab148c17286990e3d354e0f282d69aa318d438f430380b2126c1814d4f818602fc00d4d4d885a17c42214447885a111a6a5c4e109be11aa6a4c6ef0e4f1ca43934d47805a042c171cd2f05c53516264846a85370b1414d46218dd218826a1c1e902cd350624982fe853b0b1414e4d3f858a162c14e4d3d89920244115423f859208fa69dc2c303ca0b4a69cc473094d34de27684e908d522ae1e583c911a90b6630282d8911f223c45582410ef934d609e83be9a6700a417046998dd21a62698c0eb0056338c363ccdb021518d6374863483fb11fc36387150ca607f2697c69b0c6f1a0c31b459788c2118c2cb4d2d81760382695c5f905ad0b8623c82e09a0701e46814cc588ee3312694c6630c99349e27c8aa49a4b161c2f985dc9a3b10ec21c8302988b07c468e44518c0a1142336c07f04410396396866c81bf03940d980de88a310d40f9845082d311fc23d8c4482cb05940d881689a4704041bb427b857e09ea02fc02305c2017c30e86929a43008c17046678e72199a68fc6ed0c7f1cd431f4673879a19ca2c3c5870b0a11aa68ec0bb01c5346e16185ff05b1346616182d8868b10ec06383449a2f16341b783f89a2b1a2c379c6f50de505c62c18171052106a60f982d8834f069c0d781a899ff117467f84d29a2703a40864d1188ea07f2687c48d008e0bca686c1fb00c2342e327861d8e5e1872684c5f50b5d341e38686509a0b16742694d03803a034404c4d0188ba33fe384872d0df133f62ce852499f713d467cc4b7099d185617286990c2a19540fd4cf78972133a2cfc59f09a133d60f081628e1b1c8c386419f833e03640554cf389ee1292308c6110e3a1492678c557028e0a0a354c6a90e5a1a42307c6950c1e1c346764aa3819e2a8a677c02703fd33b627b84ce99d700a4674c48103f5339e23e802d05c93396075810c99c711fc0ff4ce183a606b422186430e721baa66fc50901d60d9a66ec10d19b7194c319c7150c6533662b5856f0bb9335e0c7809e99ab138c2814cd3836606c411f85d305091c96272823e8ce70afc096854104fa15a433987390e4933462c483f88b6f02140554505886a114226ac56d0ae61772268c4d508aa1342280c5010b8a1412079c4b709a503c607980f103950d162778344847b0b2411e45b58b6a17042db4ccf80063302666c50b04a1198621d83448c33186433046a58dd21a9234ec72d0d51182e305869c8cc71cb43314ccb8d3e1aaa664c003198f12e41104cc58b3e134a661c6110d8d1c16000848905e1183630687048d3f183434f4cc1896e0c3265fc6ad0e461b1265ec6a90e5a1c2232dc72f0cb508e616482388d63185435846658cb61cbc3324cbb8bce159a32cc72d0cb132e60a08145003532de0a1813f003532d609c813700350b5e16182d68e6319ec39c87309967019c035801a983b13ec27c8c1c996317242e08177053532be0288055039532b6010802b004e2a1a655c1df059d) (ReplayFast.packedGroup 6 0xf7a48bc2cd130e084c480802b03f6193432a86530d8618d434c871519ce243c48b837b071a2464491850901d63394292840506cd0b364c38213059a11fc4ef89f30c2a243a4f9c02113be0b3423f8987058e0b2424a8211007a07ec32a86210d32018469089f293bf0b3423f8987058e0b2424a8211007a0e5448b802103f61954310806100c6272c0a980d51479272e06a89ca922f261c109891f121a158c2e485d70a3e15e470385db038e17240da834701c614146d58916932b167470142cd930e12541668395090a176c2e485d70a060e7c2bc84b2859b18fc4c389c3141609a44d9826b13be0b3416282c3132a2104147899a93e703544f94e1f8ae212ca52fc2c5058e2634131851714bd27b64cd8e0b13d9387635286489c370a2c146882e80cb01840328041029a259a4cac2c5058e0b2411389950449386633a86429c2f00cc0ad80709c2b1c542914d69805605346b44e13872e15ea708c14d00c5383e03c80989c1b183425249139c0e0b1c16484870912084402689129c170b141648d87899202441164d11804234424dbc50b0a1226ec1bd89b68cef361c33b4e09879a239a179c2f306ca330c3514789879223d23c0c3cb079a1e023c1c7830e8e0f243c44745886602d40d647438e860a243a24ded81d237b2364c6c90ca9381e16382c91c0b126c02c8210932b119400a8210930f265423d89869c0711ec0ff8e019a0e03ca6ffc64d0caa194434e862b0e1a0c3404c834d099d37f60a980629bf7013c180498d858a0b1c4c5c1010a36098a4c3c1f90ca21c344c684b91316261a4c6c4cf09f226326fcc1f71bef189c04c4def858a0b246f74df590b20a1c41e4df388de33b26f8c0790139262e16282c9096a12dc11680911315189e31386509bdf021411244a38c9e1834328870d08ea13dc2514ded8216336c68844a3899e11642514deb8056042c66d81fa9bd3143c07783649bcf07fc6f2c5230e2a194a6f1c50b0a45378609081628cf30f2c33c4ddf857a160437e4ddb9bb637766ee88bb069a1de26eec34f06921dca6edc77b117a0d2c4694dd98c0632aa2fdc5fb096213fa2d4c5810b51375e12f81030a2a09ca6eac02b03ed359e3008d669ba7170c1e04dd183e218042824db9836619826d7c08b01020ca20b9c1dd015e05cc22342d383d60b4a6b4c0631a5b342c0fd4595830616541fc4d058bfa15e237bc0b70172006a33dc1ef1a3502360f780bb011a36e20cbc407032d19e6097853f07610a4e0f782d2841b19e437b41f3996e006c12b8282823f0aac376408d83de34642ff82d31a5a021430180bb0b8a08fc10682ab0456118404684b304390236696808503de0b4c15580bb1a32171411f820b041a0acc15085ff0b8e17042e185df058607cc10f80951a5600c40378cb31a0a03ec17f808d10c6047c33d82930fe9047e4248801023e2202405c8d51b5e23623e5c349101519ee1e283cd078e0eec3e5429383a635a4468840708861bac33d82929ad3074c0b784031ad2110a08fc1d3023d36fe1458dbe84fb0a2c096854104f9373e3e68dcd9156230a6e5c19103262b42046cd3d07fa02346e4c17d00350a4e43087f5108615fc0b782929b8f219c1e3885e824b0764092479588021e520abc1d902ad37166e188c7079a1f2a6e1c3c707921f426e0c53f0acd36fe0968dba81ff0acc69d40fb81fe03ec0e54dbd83de34626ddc5e903b20f340924db9847a171468c4db783de36d63018d189a570ad46954db3895a14026d8c77d11b20d3445f47eb8fd610043ef4d918452139c6c84daf869222fa6d6c4ef018e0d1a6b6c0c11ad9368609a8da08d0f19f43434dab91aa19063be834b117d047e0b6858308060a4c32081968227044c08f801a9b5300c405546f186d20efa09cc4ef02711ade263822a8673335c038417386721adc378411782e6045c0d14da7828e0f026d2c13d0781368e33c85be8e7b353c11f4139818e08fa054c429037204e409b8d6f01521cf26d0c54504f534161a28d3d1ac5059e682816702ca047c65a4d0580d201b465a8d050035367e18885c10b8a36761fd8d9b837619826cbcd190b8617146cb46418c8219fa6ccc03701550a4615e867b0c2e0a44095824f0505365e104823f03820a126cac49b00b20c026b1c0c71ac5086e02d8201093e086a6bfc1e71afd364e0198cd70035364626486608c7718ec17246cd8d9a1bac2234d8182da36026c7c17302ea006a6c0c2a71b0134ae0f78d2a9b1b153c2ee4d8b8c1a193a6c4c68b1b0f1bcc2234d85809e01c20e8c1d1088a0a9c0ca4445880e178c2224d8382da36062c082929aff18042274d138c02344a38ec71d0d0d35f608d8111003535ee3028caa824b111c6ad8156815302a409281a28e67016c1008218884717dc2118d668ddb08e411f84e9045518fe2408615805e185231dc6570d35169e0e0815e8a870b3c31d815689bb32dc14241958b0205b415e84070bc6074c21686eb0dda19ec31f871d05260a440ca81970b52169c39980790972142c07484cf0e12198c07286f9044209442a184dd0df9036e03781e901b535e609d82829aef107c6b34d75863a0ca26b9c13b0509344e0f38d1287e305bc202857f07e135c623d8d5f1a0e134a6b7c1e1023a068a6b6c315012535ae05d823c8a6f14dc2d74d699a3e065a6b3c1f1089d)) (q (ReplayFast.packedGroup 6 0x23a40e281b7078a0eb450d8629073e0582314c43908761e42207c0e9021502ce21d843911d20eb40598a1a820f0de44918a5880bf10e421b843b0c6226b402f8a59020e25ec1c480f7070a0e2c501837714ea2a04234847d063a021c4a4802905ca1a54386893114fd041e53f840f1292009431889ad00f210e421b805f14b2348c4de80e90e3a280c18f8a75031e02743148633020d1c762078949004a10e421b805f14b2348c4de80e913da34ca207c439086e017c52c8d23137a03a453f8321140611e46a3405f881e252453f8321140611e402f8d5912f5017e474843b086e103c4a48321010e0c7423287b9140629fc23c85d90b8e13f4523838302b624a421a843b022600f46ed80cb00bd103e1c1840f024225ea318c437087616ce04884c90639103e53f802501d604142d9871d0f8e280c1c981070c621b8c18f8a81012a17642e381b7037e10ec53a81a30b3a103c52384fd0f1d1f1e01280eb14fa34ca38ec71d11d116ce474818f14ea16cc540838f0e3916ce0c78a75004a03ac2d9471d8e3a29a22d9c31f0f8e280a1c1c5b3070629a41c8838d06f20e3c4bd8a0314b22a0407587dd805a1f1e4f68ce68f6f00540554383878a16cc474843908760e0c1cd839907020c9418f897b15021edc52c894914fe28b43ee835d075a009403d84b708ee286c17d82fd090e00f46694383878a23a4501838315021edc23e87c7078e0b7434b87150a461f7621c843706b6142c52c8d2313791f1e1c18a810baa0f142e38575086a1f943ddc56313ad0e0e50183830b6502ce304803d05f902c605880b30c111ede21a84370fba23a42e385d514d215d43db471d875a1eea2d2c71d0b491f0621c84371a451eee50d8439086e10ec17d82fd08ca005418e47b9887210ec53483ad05f6286a3dbc3c70fbd1ed66a885248b67173c2e385b30b5e29d421a85c70baa16cc2bb8a8113ae10e43db87b90f6a1f923dcc4010f591ede21a84370b8e17542d985771502275c21c87df0f6b158c66045b394ea10d421b85b30a721e0e3c187b50fba101c3f047b5880610143f345b393ae29d42e781c50b8e06dc0df85d50f6a279c16b81a504d20a0c14d85b3086e1edc3e087bb054a1f823dac1c50baa10dc15b826705660a0c3db87b50f820a2429a87de8f6f10d421b87b90f861edc14485350fc91ee620087c70f720a2429a87ea99830f7c5344a898aee0f7a1c1c39d070625ec52fca59005a03ac347c68f13db27b434d48e98bb2171c52384fd11d2297a53ecd2f020d297e21a8439118523a621c843b11d210e446248e9869222da46dc435087210dc21d88e711d20d2446d4a498ab210d421c83cd1b991f2e11882048f2b03dc1bb4791809e0bf2286c50d0b02094a3c7c7cb10051e0e3c787950f211e063c08782948b011c1024a2f9abe01ec25b8dfe945704343198628943b33746af4a118ce61c3c38a85090e51282e32b8d5e922711bc4898d8b03f5281603d809893e701ec66049ab935607ea343c687059d27b631b810a8d8f1b1c6af49df804e008454449cb840a092c335865c9357196c327499f859e19c42b3499b88fe142c0fd825101ca1932021c0431335261e077850f06cd258e3a287008e57120416e468d8972134a338c68d0e55192e38a870e80fb094c338864a808708c4032400d80fa010c006495d87c60d9a4a5c659040924ee49d848108f6281249fc02f03f524ee30a893b00ca0b246f7899b0462208249bc90f0e4118ee017863b19c524c625c8672925701ec1f1830e923f0064131491983f2243668384ce9203195c0fc40659202019423a89871c0e24340fd89190ca21c346f984b9096e267c7058a1092330194244890d120211d40fd864f122f183467949138912129627a84a4921b261c7038a1d1202019423a81fb0c9e1834524848909f61292480c06508ea07e4013802f00ca19443868913121a24044a5491380ca11d45028ced097212dc4f6490d8c9e1834326860b00ca261c010891308ea0c84679898700ca008448980011c0e28745248a2f06660bc2032c06514fa11ec48681f90ca21c3426784f91489243e32b81fa921b12e425b89ab1c1628aa480cdf3097212dc48047058666333c665870492131a6416e4901926e382c49f46258c4a1a7418642cd8c5637c2032c2cd130e0b1c1648495042200f4109890900ca120423f81f70caa24343108963120225744c083931bfa25d2486c987059a0b1c1648065121a11ec1098909092a084401e865512561884708490d8426243448c8d0b1ba901964c38213059a242403281fa921300ac010890080cb245c1668987058e0b2424a8211002e084c32a86350d3201944868901126200ac172890f12120e4c48f89b782a2042a484c0e901d6297c4844065930e0b3432a862112320b1c1648021092a084401e8e071ad2019406a896c924703ac0854919858e0b240108495042200f44914917922e00840fd89170caa1a646908621058e261c1648021092a084401e89191247272c03049198ca61c5448c8917059a261c16382c9092a084401e8d6912c5246628f8987092a176c2e485d7090a24641c685790a0612ca48cc51f059a2464139898d0745246616389870592084c0e181b5059a057c24a8211002e381c16285d7078a0dec1e189190ab2148c2838263136d24662e481b5089e) (q (ReplayFast.packedGroup 6 0x10dc4b880cd12d218a406e8904819b10dc21d833311710006175800105b6129c1ae83950712171c2ea8575019a10dc52a83e3119d0d7600082eb05b6129c1c4800d072a0e0c238855f14aa1424006856506ba122c28640dd81ba03443bb4565891214361f784b714d90e0e21a843714e6298c1f188cb087210dc1e388c085e70e0c1798a72894f003451b850d094e15844e4450d8b8e17542bb44a7819a0e5451340cd886a10e421b88cf11aa231c6e18403023a203204bc0290316033404b440f8c7a16fa1f7c92b0d6219221d0c4390876122c2448989060627aa1c1c5610abe27521aec439087626441818a1685e715944ee400194520bac03d800d14f6000416d800d14f611c42e385d507120e5452b857514ce157c1c18435087210dc21d82f3075a286418186291326249c01f84a70e061c1c304862106ba1e2403142f38872231a000c38300020014014801d1402249c1c483950c52295c5338a190a120eb41794383887210ec245848913260c0c50c42eb801a0bac4bc896b00f60e0c3618475004e0d6c32a862b0d320274172819312ca25841c3826712e60cb44ad43838c9a0d6e23a8cee865b0f8c4c342eb873e0b6e04a832c80bf10d421c81490a6a0f7a006c00d1406017c34d8657005e00346748a0280bf00343958a02801b003402f85d90b8e0e641c38393073e29d452c8a6912f6053c494862914360eb416d8321145a13f452383e311b50b6e006838714b20e4c534805f073e25ec0a789290c52286c1d6839914ea10e40db81bf1292068c0c78804820f011c24682f0816314243da8ce4801b2a042e785c7086e003450180b1020e29a41928a7506f629641908a2d0fc229fa083c0b1001a280c54085cf0b8e10d421c8107064a0d6a083c5d50b8e0f142ba805f086a22aa058c00d14062a0402f85c7086a17540838a690aea22ac540800d140602c40838a690baa171c2ba82db05d628b42e7843508720c7c1adca75148e29fc2d7843f0b3a23c2175c6291436017c1758a75070229641d6835b0666291a1adc4390876292447042eb80be0f8c52c838912f605444eb4107929206dc0df8437071a0dec1ca8a7514b225ec0d1818f020e28b41f18806820f0dec52c838d020e29d2129c43708760ccc1f18812820f18c44d68a7f09722842058c00d140602c42e385d514d215d4494894900be05240e48435087206dc52380dd01a21e02058c929016229d44a481c9036e06fc1ca897b0346063c52380dd01a21d2a058c05f071a0e6c534814f12f500360178a8108fa0b9434b8715001a14242918a81001a041c058418983b217a42218d490ad1041e21a843900be05242ac850908fa0b9434886c301d60d941e58cc081632a04006850908fa0b9434b871512f6041c29280b114ea0e443dd8a68820f2a0400685090e7d02c62ce8a7e801b02c4540847d05ca1a5c38a869101ca1a6c02f88ff087210ac21b8a591a4626f4285800d12f60dfc1c28a690a4629d4540850b00be0f2c1e68435087214942028127102d0036285863708fa1ba407485250a46073c0b7850d04a6094420283ef054e04b436d86df0cea1a04323827d001a360a058ca8108fa0b9434b87150d3618dc34880e500be23fc21c8437020e296469189bd0a160bac53a82db06fe25ec37480e90a46073c0c482510162101c29240b1886a10e421584370876239c47281350cf202c4367864285b7017c2e384350872175421b8a690aea0b6c3c488ea85b710d421c843705b50bae5408439086e348c4de850b0d2e1c5423e805f086a0de4534852305b70f2c70441618a161492083ca8108fa0b9434886c30a120d841b380eb12f6041c53a89d71502017c2e385d50aee05841e4839114d1058621a843711ea0e442b18a68820f2a041ac83ff05b60e8423e82e50a121a5c38a805f029210d421c8523016715641ef405f80be28b453f84b705d6280c0598a75020e29641f1835b02c22a0428483670016001418786a905c105860838a59016629d402f8a2d07c60bac5018a7f06b6261c4de816104d225ea1adc4b70d8a330c3568697061e000c170416185d6280c52f810794fe0bac5018439086e348c4de810712f600b407489ed05c1041e0908382816702cc52c8385081e25ea059c05f145a1f1c3488a7f05d6280c23c84b711d202cc4bd8391073a2a0428486f9090e1ee2059c0b30016000c4f687c681670e0c0e281b7016625ec2078a59020e0e3c534835b02c1041e3e3869b0c6e0bac50180b312f600b420781070749103e1758a03005a1f1c34d8637087210dc691840f13790d6e3c888e88167017c5168a7f096e0bac50187c70d221a74187847911d20e141c88a5914d20d741ad83ad0166286c01186f91252121c0278d1c8f8f29fc1758a030e3b11e416e42eb8fce0bac52c871d150229fc02f8a2d11d2173c2e384350baa10dc53485750f8e0e6c53a85af07c6167447c83c711ed1f9e1758a590e3a2a0402f8a2d14fe173c2e38437071a29d43f0c5af07c6167446847c785d629641c188e9038a06dc53481610f230eb43148a1a8f1f12dc1f1830885d729fc38e8a8108ee017c51684b7070623a40e28439036e10dc6918389137a25ec28580e907020dec53a81610e5218a438c871f14361a7437c863505d6333c085471d8e3a0e1c52c471d8e3a0e4c534471d8706) (ReplayFast.packedGroup 6 0xce40088d531b5108663f0892b09ee13e423682190c2a1214241822f08da349c61c802103f6193432886630e1a12fc5de8949846e085225fc46d097212fc2698c2b0b3a0c8c6194219845e086455b823700422f3c0fd864d0cc612fc63783210c2a30d2495c7e108da087424284ef1aaa376c30a8c36925330dc27d8c42924712e426787090e26198c32b8cc903f524665ef8919005e26aa48ccb8f17ce245e2468a4492131b6c43248c7918e22aa47fc4291add23f60f880e091f3009c3138e0e8dff009c04d86278c4e07ea2bfc57f0dfd23ce1e488f2840b1234023865f040923de1ef8379078523d60bd8cb291d30a5413948e7983a301c27b8c048a87075c2a1419b8106066a156c441055a16da46dc03500e10ce60088031033600442ed85d90062067c19c481380960f0a338c5990a4902fe05f881287730b3c338856880af015c1dc83008c37186c03048cf85560ad4423888b080e065422147b7879a220a007c00f0f6d231e1e683cb10ed22ae3d58885079221e20cdc19b0155199633282048fd7077c3f546db897a1d6a008c0110db521fe27787e0902f219c42682430512205c410482790ce0a344264817841220c2402c2890f3114ce2e285d30a6612bc2bb46a583e2118422f8c451009197e32f86a51a1d20360eb880c8fc31f843ad4813810a08e2408cd5d088d20361e687ea900b038c05e84f08c8f334468a86468fd717c46c486468fcf213412188208fc3091441047c7960a033c55c47bb803202aa3dcc4270b5d1ed63da824504861d623dac81f048e1d4a3c8c14704120a123c4c2091ae51e063158a048eef15042b4409f8b6221a204dc09f0006026a3a5c04f1a811d160bb829a8e0f01cc04c4703817608e236fc7630dbb090441346db802a01c2369c04f05fd1b462c08da2813b0434005809c8d9b03a466646c788f62462362c02714391ac601386c6807f11dc01f46a9805637b20b9c34b02e5065e0e98196815306c405443a1878e0e82349c02b03f51a0601482e488df11bc67d466d85821d1229bc4270a6d083e2f4866c8287050c1074649805e277a222c1d3088906a616181a88c8f17c436e4643835e06ec070463d80f2331a316c6ed0449188e18a80c10685183e2ab8da68c1b123c24885dc8c13182432681f684f7150413d45bf810a020411e457591961ddc1a588b88acb05e41fc455f83ce112a2aec5d30b9a14746a5455b80ae0bf2290c1b90362068a286c49705fd083e1078284899b133427ec0d501a62a2a266cab3019e2bfa25ec247109912ee21d80bd03950fbe1e383ee894f1b8c36244a589ce11aa251c413062212266cf844f035e06cc1fd85cd0cc111ce057834d09b20cea220c085045510ae2ff8caa881f17642e3850287df17a46e040b1805602c21f3ca370c6226ba1d7c435086e232c403840711a10e862f481d90d9a19e21c1c0eb12b90d7e1d68de886bb03ac07489b8866f10e421b851506ed0c1e0a4807086071bd469484be85d71a9432a418b99b603b2099c0eb136d03b6015810a81bb0214114400192fe04cc0068475000224d44b8818b06ba261406e86fb0e1a13d426680ed0b3a25941928978826704cc0c5c4b7097225ac3188958826700340998973070e259423a860f05b904ce0008935001a17642e38437026225941928979064225ac1f184fd12e213d4466413188ea1852076c9090c91037621c84370a12142c4b98d2312b5033619988bc80c728cc1f18a5c807f16742904001801a0d6c328870d08ea0004318803f12b2018c4bf403f8bb2171c27f800d007e02541ad86510e1a11d431881c9086a06dc21d80e1019a376c52640cd886a10dc27b8ced09a2220c43f84b9080226a2031c4b919d900fe006835b0caa1a64013847507360e741c882e5141e28244fe855f09450006000803f001a11d4013835b0caa1a641cd82e513e2282425b838507360e7403140978666041a031c64d0caa1a6417289f9141e0e8428486f8808b09e44c4403f92d600fc00685d90b8e10ec4b8833312fe13f427a88bc807f25ac000800d12d20334022896512fe10ec21c830312aa18a4482803f003a0e044b9807b06ba11bc25b80630e0612944b840638c120d7c37c404592fe00341ae802908e60b9448b8692800302540068439036e06fc215843b05d600044bc896b11fa068c4c2807b08e203744b2802905ca1a4434d86930cb21a74311862d0c1a0ea41e2835d008a0c3c25d84bd01da25a4181862912aa241401f80970c1234e403182070262156c2b0855d081e0552076c98512f22594238802905ca1a4434e807b012a06dc0df81a3078a011418784bd0976116c1858439086e0cdc09988c108e200a4172869105da03b4304413386b20e9a076c13308e200a417286970dca1c5447e8439085610dc4b98d2312b603b40c5853f0a45062e1d886d30d9e191c37f818b0882102a022c35d08e200a417286970e2a1a4430588fd087210ac21b83e307ce25cc691895b0a16378c2ad855d0df212ec18387010da20e0c1d783b1008a0bc21c1c435087210ec46e840310210d7621c843b091612244aa830312d103764c2800d0b8e10d42ea80dd12ee15d42af82db85b6203420188d485b710dc46740dd88e20dec4b9850905b625a424480dc85b710e421d82fb090e03761f784b712fd033604a81c9036e)))) (q (q (ReplayFast.packedGroup 6 0xdac1df42d78b8a0aac14d81af05ad0a6e2e6829b04ba352a2b2c53f1bbd13b627685648b37206c121882e89db17146de84ec84ab05dc1578255053515a626180dc8acf123c2594565813e1f9a2a2c5350af113b604f87e0894b13ac25244e987ae275a176c7ff0552222a04fc09f09ca219204fc09f05da17146bb43e986de1592176c09f1aaa1b6a0efc72708e2147c6e041358b9a174c1b5852f0a39027e04f8862823f147c28e409f823e04d404f86db01761e7c06d806f0142029465a83dd1a85027e09a811f013e0bb46e381de85db047c49541df843213b4274846b0bda21340ef86770dde1bac17688670e4e0aec21685cd0b8a135c2a082890dfa1fac2b382a10a3e166c23885b110f50bb62e9879f0f1220c215fc3fd10a5027e27484ed09de08642e982ed023e24ac08f81350bda10b42e685c509ae174c426879f10ce0aec0ef87890cee20c437786eb0a820a2439386fd0ace1fac28f859b0542027a09ac3e9057e04d225ec5c50ba615a21f4c4e909da13bc10c85d3026a0bb61e2846b06d605161df83bb028a0bfa09ac11f05da04d41f6821912560fa21f6c84d050e20c21f4c1d90bda13a427685cd0b8a20c40968811020a21343f5846b054214ac138825d10860a9404f41358432174c104813505010bb6176811f0bda13942768219106224a425988670e6609f21d8ce1b1be90bb60ec85ed023e13a427684ef0432135c2e98209109a21744138929097a219c15d880d08d6141c31e82ed10bd04d612c8d36825f146c235411f89de187c08f812f10c6171465585ed0f3e04d415fc3c910bd04d6239842d1a36073422386eb1062171416a84d7056a0aac42f8869108615146ef412f90c6047c277861f08e6171465584d7085a17b409a88790f5621c4455883d025e076415f8545088e1bbc37586cf0dfa0ec41ac83e91b7a1d921f4c42d0b9a135c05781730c2e0c141f6816b07fa220209ac08d0bda047c277861f08e6171465583e9085a173426b87a10f321d043d182bf026a15040ee80af078e111c0b986ef0dd60c1436786fd0c2e0ec41f6816b06b20ff43d243e98bda047c277861f08e6171465588c703b2111c377872705aa34640d7877703b2111c379842d0b9a135c41988350eaa0e8429f817306b20c141fe883707d21c0415e82ab105911ce6cb82090e2d047e277861f0b8a32ac27484ed0432174c3c884730cf6346c0e681b10366079416a811f10c617b4501411f85fe0054105811e940710b41e083c3078a111c42e879f10621d6c3fa86eb08d60afc09680af06ea185c0b7886088e7219c27784730c3f218c1a4885c88e7218c30f85d30f22171465584ef0f3e36f41e685e703b2111c37786eb0e4e1ad423987778516086e13e8dbf04361dda239c75508e620ca30fc61f10c5277e15a82d48c3f0eac11782050bce174c3c885c519561e7c13e88308c23096414145698a5615da238c545026a17342e986cf0cea277a176c9930dde1c9c37583cd085a14fc1768dc10ad21bf430f84710b3618424f6c5c50ba614ac2bc43b388f607ea176c1d913261bbc3678639079a14fc09783b31b760554176801f00c1279e65c83c093bf0ec46d08359049e14724ebc36b1a6926f63b28241105126b64d68760909f213c41049b787fe101c20087f310a6029c0bc81a2909f09043ad40c98192072a33ec2311795191633e8644901b0a3440642199b660862334c6690c9d1fb640f828d101a0a8415282a9103a1fb40bb829b049e095448c881a9047213c1208822935f1e5c120879c935b215412088249357264c44684451001264e1e685e9088d261e2e28caa8e671ccc6df497b9a3e110a4bcc4130891258644587ff12bb101c15486469297107c2244949834e1fd2495c86312530d243f384ef10b904960968124923304b413d487f8bd209f60ec827c8cef17b4223427d84fa0f3433b48178f6a1d8c36ec6dd10ad1f1e3f388648d4b1e743cb82430f5114ce696805c897709cc12d82b888bf1504145856884330864432435b81fa072a11bc0bd06b5086629985c5043236f411b8217102e239a1adc083010e12ec02b8342846f171410c8dbd046e01bc236845f090a084c3cf884d104e090c41084ef0da6246427c835a846f08dc432469986d20f7a324c243104908de10c85c50d4a08dc6de821d042a1214257846d102e18545ef423790c60d2442e84ef017a2084071824303de213210cc219046e219231ec147050913c625b86c686b718545f142378b8a1b6c65582370f8e11b411b84850c9207ec328866b0caa1a64326835b0db621fc33184f90596118422f84f1045e0924494863d019e252454f4929890a11b41728af286b708dc2e286db19560d6c3e3c213002221fc2e28d1903660b54230845f023e13c21adc46d046e121432481fb0caa1a641ad87c701a61d6a3e3c7c70eb50d6e1728af6846f171436d8cab08da08741ad8929004e33bc32686550cc6196431584f709f20044230823709de08a45e780790c7a091404c423788c2117c27886d3045e314431e8bcf046e245c5d2492989ee13e4581435b86b62c5c3ad80d319290d6e495835b0caa1a6401385c50db632ac10e894b08da0b94494494b806a01c40268216925713ec58244bf92961932226c01700e10ce620f844c843324242e28cab0672086443243398b8a) (ReplayFast.packedGroup 6 0x1f3a151c2a310ad19e60238cd28cef342c0fb46758c16025a336c7150ccf1424292463980f237e230bc3b10f3917be46c828911390ac61d888050f550a76158829c85470a8c3ff45eb904e1e7a1a4c8a7069222a22f0c16f02da225a1a4c34911450a8e15188468b53218c1e6879e8aff0db41ef4445888a1cd46c044fb878a13ea274c4e908d515961a588a28abb009c0fb453f808e081a296c5e1079a1ce20cac1951b0113ee4f3828086b70d6c00d44ed83d20f0a1dcc54105120ee2270c03100e1135e26b8743051a0a2c3b444d78ee21d1c143876c860708c418143a595660e9460044bd84b21472107c4fb041d125e315865503ed11c61408c008797009c568416b82d61f321adc5db0bb203e41ad433982fe23d216bc1f1017a0382167c5ef059d09f607e8cb284ab17ac167423584fa095411a82d7078e1f6212ac27d04aa23cc19c427d84fa08d416b83c70f7e090c3d74235879a0f2c11a427d84aa0ce41e4827c877317ac1dc441b8462245a1f7c0211a190a6e60a829b17c10fae1b683be83e7050c0f943e9975e08c45eb43a5829a2dba1d0c1f10a090dce24285668677125c17d43398fd21f1412187b285af1f8c3e182430f610afe6478c31053711ec30a42819b8a373a097c517025d09f64498243116508d611a889084f70f1c45242718b9a174c28e83730035095647d88b50486225211ac8ef048622c210cc0830102072a0f4c05305fd07962618228825f04bc1d241df83c6190c0d141d588320fd208fc1b1023d065639885a88307060c0ca4197880e25ec0cb41cd802a030c37641958832345a0b5c3490f9104d6157825d0e89044e20d83e8815f0a2c057409f8432027c0b584b109c2137c25e846a815b07b419c409f815a027c05cc1e900de355c0e080b9016e044c0af409f826a027a0bbc12102c905ce427884c82d713b44324157903609043aa4135930e02b605681350b8a35dc04fc84d013e213a09acd55015b1e7c43380ad025714e40e640ad82e613b404f821909ae174c056888310aa221c26f84e30bd60a340eb8d4b10da10cc0958177108a0a9416786851bbe150429f883910ee051c308412b886621540eb828d0bd6221c41285cd09ae1ff415482cf0d121a2c34286750cce04ac41c812d0a8209ec3368ddf049e05ac0b7884510fa0a7c114809106de0ff2095c0b50b9a135c2e982590c220a0409581b9040219b411a816d043e0a7c42240ad82e602b427682190b9a07641e68135051a386c42b885b03ca078c093825503a904d6056811704e20f340b984ed0432077c43483cd0bd210b426b8157057625743f7812d0a82352c09a824f04ba09ec36887f0826b352c29784d7026a15743fc836f08e215fc3fd4157879a17a40ec87f302ae101c0ca4271815a045c13841d58bd210b426b89b71082352c22182590dd604d40ea411783c6045a138c3cd02e602b427682190ba6077c26f84e108d618440d881c1027e038c070821b814232ca0f2c3cd0bd207642e685d30fe6352c20382590a5e110c09a851d0dde21441ac86cf0cf1077e4b0885682ef05dc157829a83ab159442841cd8b9a17143dc41958dde110a0b9c5c51b7a02b208bc0a70852037c0708643022e068c01986f6823f070407040ad815a1d6a057c1d91326352410d40ad813e02b444781cd135a0764276821909ae1b742718823015e0d2c4c986ef0dd61c9c35a833b023e0ec40ca821b048220ba08fc09f039a26b40ec84ed0dba138c411834b13261bac2f484d7079a05cc18280af085a08642e685d3023e0a3440f82c11a96184409581b9028e185c42883a106b20fac15f411f8ba6027c0e689ad03b213b436e84e310460d2c4c986ef0cea0f342f482190b9a047c12087eb0fda20ac1508d4b0c220964296812b04e20414408411f8ba607644c986ef0e4e17346a5861104b2051c42883a107de0d6408f41cd935e1d020cac1d913261bbc1e685e91036352c13e81df0409055e33a882f1a9604b40ef827b10a2093c09a40ad89da08642e280ad11121d943d5888509c60774438834b1a320b540f282a110020b5c15a8849111a06544d540ad89da027c10c85c509ae174c05688830ec220943d384e303aa0b046a5886d0866346416a81b103ca1ff416b82b5108a221c0b685e10b02184441c812d0a82258a056c4ed043217142e985e91a320b540e681b103ca0a8405687a90e821e342718d4b05ae0ad43d086770f361eb41a58195088d02b62e282d5054234640f281cd0bd210b4276809f0432174c1e680ad0ec61d4c3a484e305820b5c15a875d0eae1d9c05a816d0b02101c221872f0dd604b41488754815b0f342e282d5054234640f281b1039a17a427682190db6138c056828b0c721fbc41982d7056a0d2c4168157107d18e62f483cd0e2e1b6a0abc195132502b627685e90b8a0b5468c81cd03ca0f3436d84e3036208642e980ad0fee352c1a589930dde1c9c10d86110fdd02b627685e90b8a0b5468c81cd03ca0f3436d84e3036210b404f821902ae1c5c15582b5109620ac439883f057a05b4056834b025a33f44c9415789da17a42e282d51a3207340f283cd0db60a840d88219080e110c37786390e4e1c5c16b8733025a086c06a815684370f342f4821a8e67065441647178ba60a0c12c8d4a8db70a8446787fe8cef0f141e387a30b63)) (q (ReplayFast.packedGroup 6 0xa240ab42b185960ac220bc1c9086a06dc21d80e11bb5104607085031bb501e65218411001a18fc5008417143218a44938d110ca21c3403c8321145211bc53b44178822003403c863f14020c845148a771486105638289128823103c03c863f14020c84514843b14860ed450c833314ee13e443743b5887210ec15240798656251c0138631135229dc521847b1abe01e421a843b0caa1944315870d013233dc0658ddc867f0ccc1d688b6844308c411042f788fe24dc33342ef8a120d9a110c07905de1154229866504410bbe0fd82a90c9a11643318220855312fc0fd41d58a6214a423541ab83aa06aa152c49305f5095622581af070e0cfa0d5c2a5086610bc45c82f704aa0aa40d781ed05de0cfc1b481aa85df104c17b42a985ee104c2254255854a10cc17b8415100506ae17b83b508a20a94177851f0b7610cc0d585b9086222b447187d50552104422484250c020a3412a88de882b105c2af43b58bee1054224433f87f2170422441818302372217bc757054b0ed415284191b3d095627c85a504a90a96217842d119610bc21888c107a60bbc29d83b5054a171420f873908960c4c0d982f708d50c460f8844a854b0ed419f85f70bfa0bbc244851f0a2e0c4430283c507a6170c2de842f035616e421888ed115e23ac152899f086210bc45785150a9d122618884890a2514561448d79113d0a96217843105420aa4152881519622282244c3b5067e0bbc28a85c30b210cfe342831185de14541da85c50b820c441a0833f0cc111b62448346876b11b420c83b488db1b0434243b5885a0ed436086b8876b11b4188836907691d1e1888d9c88db11b4360c41f0d820f4c22446c18946144a2a7c42f086222bc14687d68783124c6fd42f789d60bdc1a342ef83aa0bbc1e0897903aa0bbc1e0854f0b86104437881b10895153e2198431116e0f0425182ee878310cc21683c111750dd61ba854f02890f0617783c106d211b21e0c2ef06220bbc20c83b4867f06ec19f83fc85df1a14218842f11820f040ea82ef0b230efc0d886c0878307542e1894a85df1a140ea82ef0e8e107c224844b0b8617140d88433085e10c446088b906d60f0433082f70b211d1e0ea81b30d83107c2254591862611aa244c1c1078511b6218842d11850ed61fa83f70b9a366a0eac46d085e10b4465846d086610b445d86c109120754330834103760ed420c83f683ab1b0424485cd06d20752244c431085a230c236c41f07a6144c360848907a611b22c6c58d0b2211aa38ec4e30cc11b5623f85a10ccd1b0621884330d820c4445b86c106220f4c3ab46c18a260f4c34246bd817a0d1a35cc42f11951abe2b384b309260d1a342c42f085a232a19ec5d3067a0f0a2a4c4910a9e11aa212c433086210b447088dd0bfa11221a9c3090d5e102a1a8c90f0d4d0bbe17382ee865b10bc216841d084a232a177c32d05de10cc2168a0706a20d4c35c876286a71a74184832313dd0d461778a07127a034c219842d0d820d4a196c2ef065a281c4ff859d086610b427c868506a1144e2178431118111b62198431116d0bbe19682ef08da1a6c28986570a9224b401782e112360e1437a890288db11b4690871d1259144e34b86e50a2624b420589248a2711b4289454981aa1d1a289c0d50a250bbe19682ef09f21522177c46d005e1af439586910d361a7432b860b14b60bbc36a86f512f91b56219842f006603dc00d8073061628c40438ceb12990bbe2198431007a013c1778a1e8d7b0b946b0842f086214241b04513886610b41a9851305b9129e21784310a12102c2538360881710bc21686bc85c310bc218850908160b8235ec59d0811102e6b08360865b18fc50689db065a260c2198431085a102c5388a8302a20f4436a86bd0ec713e41a8475d8102021c3304309886610bc25b8308881710bc216875d06f60e3420589508ebb2a0c219842f06420dec51a8a61096e0c24370ccbf0dc11d2623d8692881729e4530818f0dc2129c20546e1885e10c407583628d5f1a74370432d950618fc5068749146a10cc21784b706121abc661875d0dc210b41cd838914f22984204832d0b4626fc13289e88ebb10cc217869d061212dc5414757885a10cc45d47538c0211223a4c63f141a2a0c219842d0642254436084f901a60d52360ca0b0d811d1e219842d0e56144c1a947458d7a19422a4c433085a1522287c50f04a11d0e2fc82d4861f12dc1874061803a0182399c0590e651ce66dc844a8b6b07b422542b7856e16d239accaf04211cce24d82fe8e63154c1e046b785321ada34ac47f1bcd1526395851306a107a66a0849303d2016439245138d7a1a52288c5130a2217722a3c9d513a6072a277c5490a8e11aa223c5ff19c107762f681dd069e111a19dc54b078105d630684b28237365411f84ef0675044608d81110592353c0e581751af91c5e00d8d4f009a08fa385cdd70035014e18080530cc11bb62e685c10a051b8e25484ad0b0d1b762fe85048cef03ac6f5410f819e19dc02e4109821e0014084458b891e387a058c47f01610a762c5829c8b63153c2d846db8bf2277a308c5510c2118f614589188227163408941358b1e04d22abc5570c791b4602788128d9f0f0c1ef44438bd2110a35dc04f0a191ad60dc83f88d13102437186948d0b1aec38584d08c3f187c432416b82d6) (q (ReplayFast.packedGroup 6 0x7ec2cc85a10ca61e0c4f0871504ca148c4da828b084900b601082f68047048400fc40f07fe18cc1d387c10046007c074820701d200b43e08213058a27044cb827901660b7a162c47d0c2903a63e0821312be26144ad895508fa09e416e80b38bc61a4200fc023038a0ffc31983a70f8208d421a8439036e057c00f80e9130a256c28580b30e7d03a63e080e9040f27744d8847d0d3503a63e08435087210dc10380e701d20ddc48589c10a0e053423e8ce7058a1a5c0c287150ce21e0a103c65b040e18bc348810b19ce19be0a689328cb7242c4e0814d0fb9081e072865b0a16081c366465b92660534347420788fa339c3ee869705163852011c3ff0c660e9c3e089c512ca283c4da80e90a16008c1038911029a042c31a871f0e522822103c0e9138a103c1098989091a011c13c8ccd0cde196c10346338c6600bc011c02b12c9007e00f802d0046241200fc965003e2442319c63f12ca08d41be89f901d615c421a843907be052407686330ca60ecc504435d81da099c1ae454581da04240758796881f0ed431f89ea8563178c3264235881e1ecc3d881c90bb208fc2e381b71a3217540e28285086a10e42a287b90f7e08d421a843b147e0ac41a447bf838a06dc6f047b98392071421a8439036e06fc21d8547050201bc6ed89ce8a8b171c2ea85448f6b0e7c3da47b7814e205a3dac63f13f91ece10a87b18426038a3cdc1c9038a06dc0df879a81c706dc2ec81c90b8e3464071850312111ebe1ff85cf0b8e16ba3d5c9330b3a24ba3d2c1a3075d1ba60c283ae8d370b7434b87150d3618dc28586e90a4a06142cc83ae8f33285c5368913147d03ce2d180f30d1a1e6230bc3ad1a1d0ebe21a84370c2e0ebc2018401101d1a5601386948f470c3c3d0c00b05dd058623f81608f3327c4318899c823b171c2e783ff0b5e10d421c879912fe0e241ca8a5d14da0eb43d1811c8f33171c2e783ff0b5e10dc23d8799072a0dec4c2895512e61674246850911a225cc1f1896b0c621e844ac47998b8e173c1ff85af086a10e43cc898514e60e2408e8a63075a1e8e3d1840111851e8e21c843711811e6621b859d023a26444bb848d0712295428488d10f3218c44d387a1897233fa08ec435087210dc3d188ed11e2100c21f87a1103204743ed47a3886a10dc46b88d1087e0f2420187d3101e047608e89708ea32924291474f83f2194c32887150e1a149422d8cc48e9b1d443a684010e9d1e861e488c88f3724844bb814d0a8d1e6651383e314a91e5e0c889e28f231f044da47899a96140a273c5d30b8a13ac27381d50af11dc604f846e883b10740bc87708f03078c05384290eef363c0d144c981221324114477183c63532062c0c500351db670e82f08cbf197c153476999b2131c0ea47638b3a13423abc9310c9600fa39cc50b0d29118e20f82c680fb03a4285807c825f118c097419783a6065a1bac46706e9162e241858a884317f421043eb87aa0faa0e1c0c503850a5e07e82968d0311f4340422588ea1a4a09fc13f04491c3e0d5896e8e0b06ac4fa46df8356290236ec1ab13991b560d589a08d8306ac4a046bb8356292a35cc1ab14451a160d58a388cf306ac527412f88ce04ba31cc0270c7119b605e86608843107c1ec844883cf079c21081a28ccb0e7c1c48ca08cc7131c06e463d87aa0cea30bc8d7101210144654605891a03ac33c454d8a9a0a12221c12b0a0509ae6ad8442817702ec13545fb88520e9a2fbc481127d178e32c82a68b7b19b438745bb804216922dcc4b70b4b11ec48681fa832f178c0cb453f8b9617042bc42a7891a14fa0cac2a70329164609e83bc8abf087c222452d89c60d02106c1d90a5a083431e454f91d209d22a5c4f90889143609c850d047d14ee24c854b1bf50a662638299045914c627186ba8a5307c436e40c98432032228bc09f05c514565b780d315a1144e2e0851c832b178c203819487d7152c1f5450f8c9e116470644bf8f6e1ea2088c1e10222058a17cc0d3004e01ec6fc42e3817608fa163c3db0b690b161718108851f119c23184b284d7082411f4269825a386431e41c389c60be41a341bd88f608c427c892281df03bc4dd898d14a606f453281c313ca09ac4ba826914de1b5423f89010e4109ae07789bb131a294c0de8a65038627940c880eb0056043431986531ba9070e07789bb131a06f41338265074506f631f8043064a251418f8a6b037a2892077c2c5059203bc4d28d871bde29ac5128945037b095c51e40ef81de279403282c505920a3c118881c81df01940da81bd0386071c163854704f209ac537847f0c7e010c0fc864d01ca3334077838914a50b1e12781c3038e06d40de82c70586151c0b182730a6a09fa244c4391b190b5615582d488df1804281417d82fa0dc41fb4297852e098a230c5ff05a9114630182d484af11ec12b443181de143a212c0ef13350b2e2588500850f12ac257846a84ff0ac430b4257804e28ba113c46508c212ca112c25704fd055e23d890d1abd036e6af80270f021952021c5db0b92036c281804281b7270c1128157038e0b1c164881b050e1e5c49d809501b5010e4e1822502ae071c1638043048637bc41d80db050e1ea20abc5db05920b0c3da81570bf61b7a112c065058a0b1c16482c3103e20bc0218279044e08944d98469123d055e16382c9137a) (ReplayFast.packedGroup 6 0x2e2c27c81bd1662272c117845d012216cc6c38cb308fb0dc42ca445d971613e42788b6a88b301bc109874b07020c9420f838d063e047c1de8417050215641ce8b5f16fa0cfc5b5439d88fe0e740fc85091bc9105e5c084f9082d10ee23f8509086b1a9c3518657198610d221cc5d70b9215e221bc0710502012c1de443586ca10c600281fa80f3075403c40ad842600d421883db015a07b42e2816700321cf2218c213006a01c4008801700921c5c11c85d3091e0dcc26183d903aa3412212c5490da10d366b985c30aa21044235424789ae0d3412385ee869b228c1a688a8882f2d645908b8116ca2e0c16d8b768823137c281440f88fe0bdc3338005004e1c6457f86c306420bbc1f18c6a87cf174c28143c799160e245ba43b59b0e16542d943af804a28ac04d439d96f62db4567825716c50e0e1d6885e86eb2dbc112cc8515fe0894647435d96ea2c1c64b822519150b6e24682da866f131418e430d8656162418e42f38ed60d2c44c42eb8aca1dba16fc58d07f50b7623b859d0b7a1d8a16dc4b708ee14246808cf8858b16743b1864b0a4d098e070832b016e1bdc1b8831c84a711dc25b83e30a121bec22e86ad19861e8a11ac50908ee01ec01284b70c09089607586b08433219c42f83c710c5081e070832501420e8c07d801a82ff05fc0bd801a83fb112c22481b11ba5072e0d985a6839315244f341c585f60dd42d9405580aa014405840c988f607e2000c001019104460008110837f000426a4175800205d20dbc0010431068e000851082c3000439a415f8002183207dc00101f504c60008d92823b000466b40f380023492078c00119b1038e00080f0819b00042ee40b18002072a03cc4ef0af1018e00084c30ed1017e0058005013100b622c830c801b0a2c15340018c7e17642e38503000201e4031800d064a105a006c063016200345288a4d147e11dc02f802d147502c6058806280bf00340318a510a12000403c83251286038c3148a13075a0e6c4b880eb004a017c1b240638bb2171c28189f7141213e44fb843b01c618a44f58063019a27c2031c06313ee17640e485c7086a06dc21d841081d3357c0138df6816714d4140400d8a6a10e421a800d0502000403c839d071e07140db8162816300041c6807880c70004191807880bf03ac28486cb0d8618dc38c8751021500fe45283c90f7900b6000838100f1008e1758616803f182c30b400d800201e41c7839913f900060068001072e00b40318149086a10e401f400d800200b40318149086a10e41ef8001003e00341798127000200b421a82da8003018c0a4800100461f0413940018002017c031400180c6007c00080b102a21e6c006802b0c521e62058c01f001a02c409889c48163018c0a4801f0b8e10d421c85d50162018c0a4801f039207142e38435087206dc0df85d50af60a042a34063803e02cc0008063086a10dc29c8121024e1e0a059c01f00c6003423a86931bd619540738635066e0d742a24063803e003423a83ff00c602cc08286a9074e18543c840b3803e000400f800d0166018c2ea85c70aee11d421a84370c2a283c2b08121024e1e4c3ef84030fc902ce031801f001a11d44e2863b13b9018e00f80b30002003411286550c6a04240c280628167007c2ea85c70aee00341ca82f302421f42058c3931511018e3d783ae807f0a043da402d803e171c2ea8e130aed008e00f83ff0b8e10d421c85d50aee0f7c1d1401f804608d400f8395005a00fc031892e807f02c411a801f07260e54011802d01e614240598435087206dc0e2815f07be1564074803f0e3e18ac0b0811d12d618c41908959126a340c4b841618162142411a8435003e10e40db81c5072a008c0af83df0ab224543188757120d04760a689c90c620c844cc89391a06273a079c9dd0cde2612059c02d004608d400f839507261eac031859d13ba05344c2406392fe05344ec402d846a007c1c985c70b9e0ffc2d780b1036e07141ca802302be0dec21a81bf086e10ec3c181a3014e0c84059802d0b3a018c2ba8a4c8167007c11a8395036e0714011815f0fa502c60db81c5046a007c1ca802302be0dec1c983ff0b9e171c4b989d1123a053405885af0fa502c611a801f06f60e4c531859d14b9008e11a801f06f60e541c983b5016228844b48a150056008c17b40b1842603cc08e8023016202ca08ec02b0baa07141428235003e0dec1c989d114c6263c52e847f0b3a07ec3a7864d0caa194c32889e30cb218d438a870d054e149429381610d1a141c14589b9134603b414a80e704c503ce11a801f04260e4c08e40b181d208d400f83930b8e173c1ff85af016228dc1f38321097235c44a940b18dd202c2074c235003e0e4c2e385cf07fe16bc21b83e311a102ce0118235003e0e541c98a8512fe142423f80b10cce063c38c894f0d860c841c18a328047008c11a801f072a0c8401685090b3a25fc5198045805607f41c1402d803e0c8411a8393076a10d421b843b1442294451b83e3066615d447280a7080e094a011c599003e0ffc0df8235072a06dc3d2401f846a10d400f802302b610e41ef8559072e18fc507837f13f2142423f85230e321c6c072870d005a09944f080f3141100b64e289b5042601142184023846a007c1cb863f141e0dfc4fc8509138a10d421b89110046049c010847f005a))))) (q (q (q (ReplayFast.packedGroup 6 0x361c1178917175e2eac28483ad06c10d5e32a86530db21c541e785271bc60eb42d08bdd04ca309213ccc9d19462c4c28485630d2908b623f84f901921b1c32686530ca2116c25a84b90cb21c5438685230ec6158c5d68c7b17aa245c04885b3045e16541164205800a0e241cf839b072a084c3a58279040a32046528bb5193e0c8458a8ca90046357a13ccc5b172e31241908af918a6319c0698d5f037a13e4326865504f22f12102c00507120e7c1ca820518f2326c1908b0b078e199416dc43f03f90816002839f072a084c1028c7f17620c845888c91194e034c6af81bd09f2193432a8bd904f30e740ab4205800a0e241cf839b0426081464b847b18e60c845838ba9004e011c24682a9045e08c41da8bd2840b00141c4839f0736084c21f8205176e320c30b83210d4e2c6432b855c840b0eb40fe8205173a185c3538657019108161908adb040a06f411783b515bd07f627c80d31abe1d141ab40ad891a094a032c33303f90016109874b00ca00141c9838d06f602b40dc827905b62d8c13b8b7a85b71d2c109800507260e341bd80ad00ca06e413c82da86170cfc22a83ca85b7105c1858b87170a2c8c5b384f905b50b1e163807086170bac21b8b8b16d20ccc1f181f90c9a1a7436187a1061510de27c82dd16d60ccc67c8cbd0f1d105e5ae827716a509e6242832104f22d5c5af8b5b05622d721cec6c30c56024402f80b284f309e4243848d09662c8c5938b1f164a09ee27982dc84f30bac13d8b7915a6009c13c427b84f62df45bd8acf05e713e4177cd5f058b341c3b1427b85d60b14013827a85d711ec23f8b8a858b2b5c56a82b189f20b7213dc27915ae2b542ce82f684f307ec32a862b0c9a1b0c069809900be01cc05986f90a122e2c27c81568167116c25a836707c20c72056c00506f60e34109874b16aa2c74023848d015a2d8419082b0815b0dec5b6839316ea0e345b8825316e5001610980ad04f202cc58e8b6f16da011c24683ad04f62dc45b68b7308f60ac41908b6107c6002c32681fb000600141878cbf06c5002e34e86c3061e002c1b142b196e611ec1958acd004e0aa41178231076a2ca213dc399064a0bba059c0ad00ca084c3a58485006a06e41588399083e0c7c6ed84170952027c28184370c0602cc2c8834d058a0bcc144827a856301940dc8279015a084c3a5803505d6376c158809f0a062dfc5bc8b230b86180c1d683bb040a1dd412088a485d73554163844900e2170c3008143048d0ac6109806504f206e40568035090a0e745c08b2101660e0c6ed809f0a06112c30182eb05120ac4064444b8ef222ec28a833306422d921cec213087e0e7219fc0d3004e189c26a41fd867e10fc0fe88ba8797034c03d862509a909e605680650e96121401a827916be0e643a58b5516b22d6c21f81b904260e7616283839aaa112c22481b30b8a18041acc23f102d0b1605982130e96376c21b84a9013e1c8c1a688a70512226a13cc0650e962d540dc8b590ac602ca056c0650e960e1c1c080ad16b22d545ad8b5f037211fc2b18db109e60b145ae40ad87020e1c10980ad16de2e0c5bf8b2108fe011c24683590a2a2b441e5845903f60aa437f864d0caa08bc0c986590c562d2415384d504f22d9459a82951b0d0d661908b8116ca09de27c84f0815b0e041c3835900ca02b41908277078e2dc45b98b6108fe167470081f884ef06e40598563170e2dac5c58207887e0ccc27c88bd0ee222ea059cdb10c82081a056c381070e0d6403280b3037202b40698ad715a6158c21f8db1040f1dc446a40ad87020e1c3be8563170e10fc3bc87711aaa02b440b41b9896210846ed40b3878e2dc4566847f0ac6009c0fd86950ca2116c386867316e50196109874b0196019c0328b55163a12340dc8acd004e081c5b780b306b20e1c1c083c716e211fc2b188f90dfe07ec39c8b29032619345998b470cb20a541538277131502ce0658acd040e2dbc08f806f077a02cc1cc82ef863e2dd42b1839c81672dbc18880b30745081e0138393071a0dec5ba8b7116da11fc17b86ff03f6101432686550d8618ac02f82ee83730c9406b80a1064203645b98b7116c206e41c9837b16ea094c5b641b992da00d40dc8387040d06e65b78b6116e22d545b683ad07c606e40be801a837321d465c83bc80cb019c037874b006a01941c9838707320c441c180d70642036422e81b907ee14942d4861f0962219a292cb5916fe2ddc2928b6488bb0ef429a828116b203bc5bf8b7716ca02c419983e3030221aa1c1c06507320e4c188838700de032c109874b023e0ef41c1853505022d6456883cb164207dc32686550cb218ac48b84d5045e13245b24383870e0ef422e8387077a0e0a292c33307c621aa22ec0cb08f602cc22ccad111f22caa1c1cb8116ba0e0c5bd40658196116422e847f00ca0cac0fc864d0ca21c3436185250a8a2b5447c8b2e8a8b13e467b87631659149604885b319660f84073837105de2de45bd851189f21d8a032c45d08b211fc3a580d70142036426f81f90c9a1964032850b84e609f465980f90161019603289670836255a26fc0d90142035c033806f0426121401a8def1966081c3168339016232e407c84df05c609c469b44df9bde03742b48465098e06fc1ef8d67096513560138a0488bb084c593874b16be123402384590196) (ReplayFast.packedGroup 6 0x4ee1c6832a82270194025813b00e1041e0d9816681d312cc14081c90e62047c00840c9960e34c457e40b5806a0dec1ef83c30da2047c03840ad80de118c6ed40658a9a0a1424884b28047019442e401f813e08fc237881680170f541e185c30b96174c2eb850302e900160058003000a0c8418f8485006a084c01180ad020a0f8418b8113083a05e400f81e708d612a46ed40ad820a069c150851f10c2045c3ad82af108609cc15982b7049e213443481710bca076c34340658696218a011c6dd060a147c08280230fea11fc015885d013e09cc13a824f054201942d988610476208416080b5015a006c039808f0192210c14e82ab10d22134202824115d603a460c40c982de160c0b8867f0d060fcc1f882f6815b05bc12780e7027e096c6f588311086073c096864502e10196082851f04ea09cc1f08319062e060400f801b1a2e0dc412d846b07f20b6415c84a90b8235546de8dda8047019c0248015004616cc18e82390eb620841208245109a219430184108047019c28f810507c20c5c00f81b900460da4212402380d2008c23584b306de027c1d185030c020f7a011c067002e0054254848f1bb61c5c6aa8816803f300c5728c070dea063c2ce86550dce1032005c00b000a000c00f8bf30dea19443868c0708fe12dc269859d1805007e00580050426000c3a5801f00462fe437a86510e1a14445fd4023804609dc5ca40238cea193437a401f80462f92005c0050426000c3a58381064a0e34005801f17ca2b8c12b8bee803f007c5c68bf701922fd200fc33300ca12dc23b801f15b22b9c023848d0a121db2032cc0f182a2e5423f8509075a011c246843505e9007e19989f30d66195c3a4400b971e2fcc5728be7180e08d45ff40058426000c3a58485000a0c8418f800b07260e1c00f852f0a6a12cc279875308d612d420885c3077608643638c14803f0c7c1c380350726084c3a58465095612441dd801f0b660c7400a806504322e4460a8bbb037a3002032c311058d007e01a8393070e1d2c24883bb095212ac18f832100060c6412a801f0036039c30f8c0315ca301c0c786c4803f019c0348ddb08e1002e6048c1b15de307c069818f08f61bfa002c0030e9600140058c0907260e1c5f38bf3180630045ff802b07c60eb407583630d96195c1d98c0680170e646044005800600141cc8325183e2bbc5fe802b08f628ba002c1ab00061d2c0028bfd17ca2e344e38bf907260e1c5fb8bf5087e0eb405680eb0c2e197c19a86a319861b5c1b1835f079e0f441f2814b04d10016001874b00460ccc00f800b07260dec60f80051821002e19980ad00160e1c60b401f803e3062011cbef003f00ac27c85b880170ccc0568c0b182a00163c784f90d3a11ec3848cf880071d2c1098003000a002c011801f064a019459c8b41168a0e4c102401f8e96084c00180050046007a032c395073e0e2460b8bf118222ff40328c1a803f0cac1cd801e8047002c190831f003e0e541cf8c17183e2bbc16d8c1a803f2c6c59b8ac916862d146af8393070e193459f801f1679002e59d839f1811001600182130e9600140058bf316762e3c5f3839b071212346018bff04a6301a005c32115ca2cec5c78be7180e009c6af83950712011c246847f055219346008bff04621b0c1d6850917720d841f085b2800b000c109874b000a041c0118bf90642002a011c39b063e2ce2005c00b16822fb45c98aeb18320e546af80231825041e0838b3906422b241798b42820f0e541c48207087e08b40838bf506422b9c0fe8c0e845b2f941908ae305e62fba103cbf706422ba41798c14820f081c1908bfb020e2e32103c47f040e2bb45ca802706a2185a103c43f09f207f43b18ad9003e1c22083c61709f21a843868762800b000c109874b08fe0cfc002800b0a12041c1cd8bed17260ccc023848d183212dc3b6410795920c945a0400b80162cf41c08b4080170e6c1c48c0c800b000c109874b07fe0014005820507122fa40838c0a815b10fc056420587fe2cfc59b8107887e0ccc056c8bb06220e0a005c39506f62cf2002c00304261d2c002839516362cdc24682531685001600182130e960f8c1ff800500ca2e440568c14800b11fc5f58bef087e13e42ce8cf908121b9c388400384261d2c002839507360e7c1c482050016000c23f8277040e08b428483e3020e317c2b1839d0e321c84361865708620d9a083c3e3060a084c3a5833300ca2ebc08388b9117e14fc1fa422d993231642b1822c840f318c6518bb3193a03261d6843b0c2d000e3a5800318ca0ccc42e40038006316c64d82071941000e1f180c909f211ec67c87090e261a7432b830f000607ea064cc6700ca329a005c205000a0e7c3a58279192e0e7c629839f07360e54064864d19260f1c64883ad07c6002a083c1070d4e0484158c619001a1f22116c333087e22fc21088ba840b00141c4839b072a1d2c1028357045a11fc0fc86530e2a0e742b18c5d18aa0ac462f439d8a46149c2848c570b3a31621abc20504f311fc002838907360e540fc86530e2a09e42b185230a4e1424643859d191109e66478c85191a1674207422d840a00141c4839b072a084c116827908fe31dc5cd8c7d0a120eb421a8d0e84f311fc190827903f2193432c86c3073a0d5c5d783e9122d0d5e2b1843f06ad0e762d983e10b2a)) (q (ReplayFast.packedGroup 6 0x3320d2c7a70f3a1eb44ae878c83431fd4434886312ba2132038c07104e9048e08a81230035065e1e28dd1031505f66c7817c831716a44334071824601c20c0c18107ed06266bb83de8233050408c417f804214ca073c1a104ca039a0bec17f0571023e0478181063905ee1e6818882f30e6c1954171898e03320afc5f50885044e06c8112815702ac141415987aa36520a5c4131ae904de194832f082616ca09ac60103da1412099c4cb08d504661b683bc8227035c0718cb2816b0a7c2c780b48223085424a8160821b174c2e28578821724ec07d41058b1e164c14341038e660852079c119003503c62bf81028023001400840ed8bea13fa074c17b016203e414f40e7853e0ae2064c3150cc102b62d580ac817f12242a9846a816b164c23540ad8b5a0332055c5550aa211aa054c4c50199024e174801a807f00fc453408b841e21fa044c1530f9d01e62bf86ce80e3045437b406f810602aa032c0d50ee5018e0dd81b30349012e27780f2802f1b2437a400d83de0382002c15902ba02c2001c0f5003500060008535001a0004002867b00ce12ac0018105006a09cc13a8781002e0ae414a825b04ba0ce437b801b050e0c6c0494017890a109c2f985870b5d003600181050002001400680a101ae03641908067006a14d4139827d06b632cc07c8dd701620a1c2e884ca801b0c942558def09be018c0ea4005800212c41098485006a00340088071000a02ac22380170f6e1cf40e681351a6d001600081b90e9600d40068071009618f40248017002212ac25880050426000c0bc8105090a01bc19582c30bfe027c03281bf0b1a0cda032c07908d2131418b837701e20e8a006c0010962001410980030e9600d421583dd015a00340328167036601be04f835880cb05e41958091011608e440b400d87ba10ac082800d017e205a006c06501550006002821300061d2c2428035000200340378089016a09fc0548463004502d66ec84511b6a00440cf40a9806a12140448321064a09fc1d880690152006c073809c81531bb42548085013e132c235852f01d902262548171069a0042037c00d00020014109806f014236dc13f813f1965019665a8cf4801b121400080650c061e24000800500ca36d40d78003042600346ec801103521d2c234802302f2345c18e832a80cb000c0828213000a000400684a9090a00d4032873709ca1c9439e81bb03660704024808900e2059c1c6837b020602a42348261045502a66a2832a813b062c6ea406584260014000800d09521214032834d013a02a4414824110b102a642682890482206a04ec7590eaa0a243b24065890a00d4008817104fd00360378db7023e09fc0b7828480030014109848500020034054809d023e019413f409d81520034000848506e6001410980030e9600d40898247013902a6006800106e6001410980030e9600d403780ad013b05e419588170e7a08ec69e847d0b6501fe04e8654801b000424284b308ca0dcc1098003020a0c94006806f00d206d401a85b701ba11040f080a91b1e044439e81a506f60a5406d400d800212142598491000a084c01a800d0142137413f400d822609fa000c48509661244243846506e6084c001874b006a35540008d3b05260b4c6ed80110156073a000c213000201bc1618485096607240af82d1000a3554248846500061d2c01a807f016a03a4085832b01920032085c0e1016e190c232831f063a098c1fc40c986560e641c0814b09f204ca03fc37304260004171806f090a12cc0e380051aaa124423280030e9600d404a8325064203740508cb309f6039c0be807f1016124426e82a11aaa21a4155802b1baa195431a810b021a0a2c2f08197107101fe0768393189a2e845e58c6b008e00ac03f860880030b0c24284b30392057c16880051aaa119c23283730426000c3a580351bb607f41928321055a066c1fd823b023a01c4000813d026e05641bb80c883fb00146aa8ddb0586121425981c902be0b44248848708ca0dcc10980030e9600d40e7806903fa07fc6d28205001a0caa102c0190292119c18c8377043208920ffc13b02b2022c04780b083fb059c1c6837b02760c740f3c18107f1073e01a801100e213ec05a803d002e323c5d0873d08f600ac114867d055107266aa84850966124410980030e9600d42e08dbd195634646ed801100e213ec0cf86b7007a02d45d08aff179600ac11041c78586119421385f90e8636f46558d1902be00440cf830c836b08ec40b41ab836a071c0704179864a0c7c006402380461d6a0bac58d07e9052e6ea81330c9a09dc363865918ea311c5cc8afb18fe116c07582a70d620a2c34a4133961e0be463e40c98056375432686550cb218d40a580c918962e7c20d8bc8819318d401580eb0266032403f8bca82e332dc142811302df170c1f340ed81da00ac23d81ff0c9a19640b78ba918a6106c5e9416f805611ec0ff86510e1a05bc5e68995178d05be23d868d0b3a31b41818ba281db2e9c64b8c7106062f4206dc017020604dc270409d804a18d4315809c819318d430980ed007a0c1a006c39907020e34064816f004a003406d416f820a32440a8835c801b1bd469885090c9a054434a8659189a00345d040db9912312c5cf8c8b18d211dc25b80db008e12340ab82450551032657f81510191052e634813318d5) (q (ReplayFast.packedGroup 6 0x1e405080a9009600fc023816b008e090c27c80070c7e2b82003c02703ae0aec36e80cb03ee193432a86590c560264003807300ee01d402182a1059e1a2c0d6812d04062e52023cc0917ce2e3c572847f048612340e9403f815202e410980a7001a00643a58079014206ac08f867b022e032c1a48c0917ce2e3c5728bdf08fe12342fb80dd008e009c32a8bb9055218ac1178707008601c419d803f180101c62b6857303ca081a025c0a9014e003400c867b022e032c025834917be093433485f6809702e408b80cd0f9e02a402d8213001a00643a580790142047c2a681ab0c8612bc33d84ab022e035c03880b705420b2c15180430256012c1118d3e816f17c42a1812d113901c60d5864303c6038405b80710542068408a813081af0f141e4833b11890336053811711a502a6109800d00f2047c2a6867b0172098a050c1ab095615ac2b7824103a901e6006853500ce028407980d901ae025449d850a808709d413780f51965006600684af00d602f4021809501b201e42b8856b015200640858197078202f429581de8153086c0214079801a01e42ed84390d7a0f541e04079801a12ac021807900d6019c06c801b0eba08dc08640798086036404a80bd035e02f4033804301b2006404a810b001a01ac25780790d7a14ec336800d017a036404a810b019a174428e80a8819b0064089827280f3174c1ad81ee80870034257806700d606ac021801900f20334252825f04e1033600680430d7a05041e040a986260a1a03cc5710ad615bc273866d034602a4143404380d6019c03c801a801b03bc00680a1008601e618a8328808702e4035800d014200640fe80ef014e010c0c580fb057d010e3a5800d014201ac00c81fd01de029c109849f00b602e41ef8557078a02dc05080e103c6047c08b832f065208ac1ff88f7012214f4381827f01f20694405817b046100360778117044e003405e80d7039100360538117017201ac033801b01de03a41ef8cb90afe089c006874b0392002c03c80d90b86172c2eb8dbd0a6e02c40898162801b02e4053811701de01ac033801b01d2084c1ef855719721abc00680d909060a3c02180b1022606e2021c63f0085003605c857f07be045c32181ab038e0cbc194822b001a0e4419e860701c603c41db80cd04b6165a077c1170002121405e86ae81d304dc03580670036029c10980ef0a2e045c113813f019608a407480b904fe088408b80cb0c3e073a077c13701de01ac033801b014e035c06c8113022e052c24186af0c3e0afa0a5c0ef056d04de05c80a7031504961c8832e81f702e408b816b10160d24146829a81f302e408b827f054e027c1718231058a17b4092859a81d330545f08ae9177611e447c40e3813e0d1a06ec48d008e0892053c0a705ae23f40d58001016e037429485fd0ada09040a540dd814e045c16b8227000223f405b82d70295029e0508cb3083e108c0f880d701ba355422785c10b9203a407180f904da029c15c40dd83e202e410982df026e035c00c8067022e037416482e30a1a03e407d85d30b8a1734261815f0742162c28e82870311037609b82df0032045c06e81e51bde198c11381bf0a5104de16b8001026d0b7e03586f71966021447e40519c0a014410842db90ca1d6c1a7886285b3170c289418d85b2372c0c642d996922bc40c78c2685a302f409c82d0846321543248882844b1f2c11882250cb90b460428d90827704ec19442cb85da215a163c0b9022e20c443388630f3e022c43242c58172045c352416382fa058a15bc0f904e50446088821c82d312040b442b380b2006a142c5cd0509058e07c826c827b0f5c09e8162855b00ac2d242a7910622243d4883b097e17a409242a580320db40cb429f841204e214ec75f0ec210043b342999576033c5834285819a12742c6415382a60a1214bc0bf09d106d62c681b482a703540698a8c82a305440a98a94817f170c05f42958cc20d0c27583008513004c226408f83760d1c04741d3804e074a0c9c0c1068d046e58086391799032600d80c10191030e08d80c3018e0bf20c8c19103262b32142cb01019e2ad2141c63f1695031626d870081830304062405180a20d1a05fc5cb0ba6175c05f42818e4a05ca13ec0130f7509e65518ae883b7076c1dc42698dc63422132c5391a11098e1f6879e84c312dc2dd41719bde05c4220425d8c06095e04f850284ab1d643b2828d0e81094e300894a849f139439e424988f60b140fd405380a60a920a7caa1029e2cea11fc733047d091e27181170eba3662120c0a9065108fe2ab82fb0ab61264142423985561142094c4190e8d03ce09480f2846b10143c2422d883e0cba115c427065d06be49d80f981f206ba112c66b049102a626080a8844302f40064205805e08120c6cb0d031a2dfa107c8e710c9081e06682e305310816013802b159507fe15781f483fb1bdc00641ef8b9a1474252414b82960cba0f6c5fd07b20e820efc4a5068d074e02382a8839f2f2c31c8afe838b119c0e2412f88d204ba0e6c1d30e7505060a083ea821f008408741c986520c740e3c419065d06e6139829704e906d61fe838505bd06be07e80b08343191c1ff81de832f32e41df41339a9604ca0afc06b196632e407d83c2822f02e40af8771059636dc2f582cb032e36dc08b81a0815f02bc41840bf817e) (ReplayFast.packedGroup 6 0x12c40088e1706fe012436883df1aaa007a008c0050022084c25884a902de045c04f82570c0618041ef8173047604e4392804d0115006e418886703b62132002c15b002209d4002815d02b63764034806d002212a4000838d027a138c02780c9062609a46fd83210976023c47f400582b600446ec806900da05bc04f807f04e605f40028daf003612ec08085fa802b1e7c433883110fe218a007c00f00060e54092400f8006045c02540038242005400184b10426045c3ad800f04f1005600184b10426045c2798121024e1d6c43385eb0fea06a42288239056a16a4431884310d213f40e8400f84a6062a001c0310006045c007400381e6084c04080850086000c04284ad010e00c425480150dda04ca00ac085010612b4254852f0c22096403b826f036202d42c28db50571000e04284ad010e020c00184a907160054234851b0a3202ac1c281b104ca09bc6da80e6802b06d43ca4003806212b41098003036206cc00a8037010a010c3078247047d00de01b801b01ee01ac0cb80bf0e39005601b801500b205bc4f34003806200dc10984a9022e01bc01b80550006020404280cd028e010a001c0551972000c00d80b119e203dc06580c700d500c60ce819900aa028c0914011822e084c1c783970062114406b80111b52018c140400b9afe002c1ef4031822e0df41cb80d7006200440cd819f018a006c13380da81af0e4c1c7832e817f02fc189806a804b009414840ad804a1bf203fc0ad04d203b2017c14d0ced009631f80248053061408440258e0a00bc01283250dbe10cc19080290d761ae4370878e805f1c3c31f802e802302040418010805300a41c38684804b18fc01786c10e0a1c3c012807f0dbe063c219842f085a200c40484a3100d01fe18f86b901b21aea012c32d030a1b043878025034e0abc36086bb0656357c69e8655059a1b52017c029073e1c12014c07f00521b0401783250e0900be03f86790d7611dc01486c1005e0b94348869d06120c8c35c407f8cf21aec36f807f0e0a102c37286970e5501fe01486c10dbe1aec33c832106a61ae2014c6790d76037436f80290e1e063c03f86f48053167406b870500520e2434240dd8d76037431f870481bb0c7c06c86b8805300a438280d90d72129c18f86de805300a417040d9886627cc50586b281af10bc21686890d0100fe020803e81132a6c0448a8e812f09f400780c905fd013e0278dfb0a59004604b801081a3025c08840ad812e02b2002c0970009015604b8054819f025c0df40cd812e06da065c09702c1031604b811c8163025c05840bd8de20da435a40a190421d6c122886481170704276407d82a20e92006c3cd039a1bbc39384db0de61bac203842d0bce0a2c1068541025a022c22f8ddf19760284006848b094215f403e40b7817a0e6419584a9090a14bc2358313000202da05ec39906560ba41c9875302de045c25484b1090a14bc6a5846b0a060c4c18d860303e60004266817709ae008c60040b787260e643a984b102ee062a054cd9502820aca053c4e300a614b2050c2c10189025e16482c300e102260c78ac480f7035414c40798e4a01c2004cdeb001205fa009c013054901de2a884bc806b00d46c2400b80160ef2029c49300a501c60b981170f8d01ae1df83bd09320bfa030c1e10eed016e010802b1529013e27583410926126c10b404d84e6153c4c5402d80d601340388a9d16ea00b45c584f900b500b6026804f16ea01c410a802d02b22d7a016c04d00e22a74020806116d600b41998ad7064a2e2c5c3837b16fa1e3c355869f05e2114c01f4061809a01c454e832115ae03445c5804100c1013e5ba8b45009e01340388a9d090a01dc2598567092612545af8b2700822e2c03c832115ae0344030c0610c3a193c6af407996be2dd45b58341012e0ccc35382b1117d013e03b804d00e22dd402781cb017212141ed83dd0d5e376a027c04d00e20592026c07b15ae2e2c03c8a9d006a2e2403b8b7509ea0c945c3804d170610fc02788d3062216d46c2404f97122e2c5ba808916d610545af404d80f62b5c5ba8325170e02245b58b89171613d403c8a9d006a01dc4c082e706f62df41f188cd03020fd4027804d0b961704142408980f60c8456b407b97162e245ba84f508ea357c2878156805b01ec00e80d1005a186a02dcb8300b601dc5a28165011101e603c80d516e901e65c48b8b09ee009c3bd807780ee2a7403c8ad7019e00745c584f305d6357c32a86510c5619ac125822f0b7623e404c84b5166201cc114407980ee2a74175802103f619443868b8b09e601e467c8b6a80f318fc1908b5080ef1404038c06b16ea00041098139164e2e2c17581f90ca21c3423d84f9037a33e459884c916d501ae31f8b5080cf0a840c88948805b1a743058041066600b4178404b824e0e541c88d99010e0c9a021cd6500860842023c4070469010e254821c807f03541f74027822e219200cc1a7031a1fd2006c3cd03b209ac0aa400780ce00340038001003202f419082950cda0f5429a810c8033009c006806b095e001c00080bd00ce190c08f8019000235b41ea839507821c2c0ef402780d600342578007000202f4109806705a2190c08f801907aa0e541e081df0c461c2a00cc01907820d1c4f681de803305042d884a50191001e05c800d014e084c08b80190e96)))) (q (q (ReplayFast.packedGroup 6 0x29c00980c0801f12c412b85df0ee2002425684a9000a00440e38329065e0ffc0c5801709e6081431f847b18622bd44fd8b4d001e034c0ab88f90c9a195437f845b096a2efc072862b0d7e061c23585b300be0264097833100ea2f6c1aa872f1bd604b4128401189621dc400484ad095200140c584f3002e004419183a90a5e11ac25a86c6802f18fc61e400f9abe2bd2005c145032e0c540a283bf03821c72004c09f001e00241908017001500260028177001e002404380051bb2084c0b381b300f100260028009002318fc6168c3d04ee30c2007c009000a13cc00d863f001e0c7c57a8c3d1862055c6af80d3097219445df866b049608bc264400f800a027c19781770002003c008401b813e002425684a9000a13cc31f801b18fa2bec616847b02ae12d414b801f98d6029c0298001188e00fc555401b8c7e027c004800509e6006c5878af5096e16ec00b8a8a803700242548005029205bc194817906560e041cc83751a6a0cfc1858333014e0bec23f8c60802f00041a0800f895200146fd800100d201b4298800f019100463118107068d002600281350011003e08c80130da6170c66a4009801601b40348213001e12a400284b1013e004417f81190e7a0022008c09f00da01a40028cd50192170c009400b800a002c0018214801f12c410c400b800a0592004c117031637640b940058c7e002c0028017154e003c5a780110292006c0b4800901aa30da00dc0110292005c005800f003e2d3a008c0170016003c5a784b10ee20f7c1d5801106fa30ec075801b08ae0d9436586571ba9006e005801700220df461d800f169e0014553802f17c50046258800b002e1dc40078b4f000a2a9c0108011187e09a40b483a703f61a6432a8635005a00a43c1400f800a003a00bc005002e003e0078214802f00ec005803102d212c43b88011000a0f1425684a9022e13cc24f832704ae351430185070072194c32887150cd61c3400b82a1099208bc125803d00360a7c011403d98721ca4619401789a2005c620859f184100ee005803102d2004400284f300761c4c32b8038807733dc2688bc30b3a2f02018c00b000a12b425484f3072e11ec01c86510e1a133c25a8030807307ec3498021152500c6297846a805b002c0028aa7029a2f8a00fc37d013a03ac61d40178b3a168c611401184ae180c03884290952005c02b82570c02180c04f838f06f20e440058005095a045c0f480c3018e0f5c0e181f50021005e258800b06f20e440028419002e18fc12b8601022e13cc00f80230506016c5528c37185e01042dd80eb0c1212d425b8073063a30aa00fc117004630a200bc2570c02027c0b7846d068e072c1ef40118cc202c41918313007611ac06480fd05b1002e1c680170072002c08b83210a5a05bc27184a90022025a00bc01f00170e3400b800b000a00b4190811709e600f4018826118d900f655a8277155900b61c6800b000a045c0168ab500631dc4011402d800a002c1c681530656005c1ca84b10952045c01682fb03d213241e98023023500b665681530656045c279877100462c04627847b0b76357c02088f90c9a19545e686c30c4218ac2d9809100ba017c0a480b30d32321a00bc38d00160dec64e8395170a005c0a48d310059005e0058395006200f41bd8016807b0e345c24031801600b61c9838d1951005e00584b10ee20f7c1c683ab193a1424075801706c9002e005802d007a010c1bd804501aa00c46444045807a16741ff851f04d221a2021c37b007a00b4005839509e603545b682dd16e500f6002800b005a0e4c01e832100f500f61c9802d001600f406a8c96807b0e4c016800b09e603542dd84b718e500b61ca800509e60e4c01e832106f6010c023802d008a2ac2023c4f304f62aa454b8045896e0ab2018c02b0061010e54d8ac7155e2af42848044807b002c002803d151e034c55c403d89e600141c9803d00160bbc0698aba807b0e545438a9108ee1d8c38986570d25002e1c98005072a0dec005877107fe12b42548117007a010c023804b064205d2021c4a9095a0dec1ff8269000a0e54005804d157a2a6c02180eb075e2a3a026c03d000a0dec00583ff072a09a425684a90b3a00b455f804301d60ebc548404b87fe02242ce8a91031e00b201ec11707fe00f2024c0370e9900f6134877e803f007c195400b84ae0ffc1c9826906f612b425480430015004605180050e3a0d140dd81b303e60342005c01105d20e4c1bd83ff072a0cac005801f862a007a005c6010c06170408b83ff04d212b42588049007a079c01b874d0a420184005403d807a0ffc3b3802300ce1d943b087590b3a20340878b0680930014081401186f60e54002801107260ffc25684a904d2010c56a8b19195a00c4584404387fe045c190825702ea180414e4037808e1e1c201878a803b045c68987670ebe10044d64011872a007401b839300860254279802d08fe23e46778b2f0ca219ac125822f0021010e075818f075d00de1ca8b7b031e125c04d40318dea195431a864d0d860bdc66f840519c9007e1bd8005095a12a41c9801f1ac6138c376838d06560c4c235807700a2085200fc6ed02de12b42548011027236b41a280591a8a147412f80928023132409d400582de084c2588117000a155c6b9814307be138446d822c800b045c002816f0426) (q (ReplayFast.packedGroup 4 0x33a000c501000a00040018009022e08541448033049e09740b9400189621dc4004818b001e0ba412b86030bea1dc404f8009095a12a400281170026000400584cd051200d40c9400b801611ec00284a9095a12c404f877104ae17d4301800f002605bc174800100220c7c00c82a10662002408b84f3002e32345bf86930caa194435f866b06aa093412a8646802f002c23d84ad0952045c002809f0ee2095c2fa800f0c06004c00086ed025213cc01b86ff15a200ac12480b71621002e25684a9000a027c3b882570bea003c3018013000205bc1748011063e323c5878b811946034c0c786ff08fe02dc6534001822e0004656800b0046323a005c001099a0ba40b784f308f607ec32a86510c561c3467c84cf096a11ac00b801b0656007c1c0800a803713cc23d81fb0ca219ac125822f0e1a33dc32a862b022e0c7c00d8249003a1cb437f8b2b006e060c6c3401d96222b741c383b4803732345ea803f038a317200bcaab15322a2c18f872d1581004e174816f022e13cc19080110002004c17d801708f6007c67c84b70e2616ec32b86931531005e6478c7d18be2b0c199806480270004192832105d205bc37684f3001602f41b5846b026612d404289e703d2005c00986c7191e03545614017994616ec5604013822e007402440118cc2) (ReplayFast.packedGroup 3 0x17e400280ff05561fd405082db10c621a4421855f1ac5001665585f90bbe35ec0f582d308560aac00480a110ca2174431875b10d2219c421847309b2077415e8581000a20c2008c869088a210a007c2010142082400a40058a820012005c0ff0fe9001e15581fe800b02b43754003811a000c04f82e3040202ec1638c450006001404f80bb0762045c003820e8007000c002c0b90f3d000e0f6800b001e027c171820b1ad6037c2df821d000603cc00240038ae6000c2b68170801f027c17180df0b7e045c30f86bd014a02a2005c0b9013e001c33d80bb004e098c47340098432048409e4005874a01f40a74003820a))) (q (ReplayFast.packedGroup 2 0x8cc01240018002001448440078a960652002c25d000a355443140058012001c21e8ddb000a02843cf886708e602ba004c007087a376c68d84470bfe06cc04f80a10fea08f436d82d5043e0042003cd550db603fc00280a105b6218c43487f50272358c007821f08c2346c2228007108500161698cab1af6) (q (ReplayFast.packedGroup 1 0xe0018070800b002c00080b90f3e355443181d90006208433d88671a5621a40c5811710ca36f42e182a1039a003437588310556210c2c0800702da) (ReplayFast.packedGroup 0 0x80050526000a002c001000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19709 : (runProg 6 (evenMask 217) (s19709,get4 s19709 0) p19709).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
  have Z755 := (m.upC 14 1 [6, 46] (by decide))
  have Z757 := (m.lowC 14 1 [15, 12, 10, 6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2470 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4273 := (m.poolC true [21, 35] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [21, 35] [32] 0 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6426 := (m.poolC false [24, 40] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [27, 36] [30] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [20, 39, 40] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 39, 40] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h18 h20 h22 h24 h36 h82 h86 h88 h90 h92 h100 h102 h104 h106 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R (R (R (R Z4273 u22 22) u36 36) u86 86) u100 100)
  have u81 := (R (R (R (R Z4274 u22 22) u36 36) u86 86) u100 100)
  have u33 := (R (R (R (R Z4275 u22 22) u36 36) u86 86) u100 100)
  have u97 := (R (R (R (R Z4276 u22 22) u36 36) u86 86) u100 100)
  have u84 := (R (R (R (R (R Z5198 u20 20) u22 22) u36 36) u86 86) u100 100)
  have good : Claims4 f s19709 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5086 u22 22) u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z917,Z6556,Z917,Z917⟩,⟨Z2351,(R (R Z7668 u92 92) u104 104),Z2351,Z2351⟩,(R u127 Z3298 127)⟩,⟨⟨(R u65 Z221 65),(R (R Z5410 u22 22) u86 86),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1389 u92 92),Z6708,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u49 (R u18 Z2551 18) 49),Z7814,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,Z3596⟩,⟨⟨(R u65 Z452 65),Z5958,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1815 u97 97) u100 100),(R Z7018 u104 104),(R (R Z1815 u97 97) u100 100),(R (R Z1815 u97 97) u100 100)⟩,(R (R (R Z2908 u88 88) u104 104) u118 118),Z3774⟩,⟨⟨(R u79 Z659 79),Z6166,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u106 Z2167 106),(R Z7165 u118 118),(R u106 Z2167 106),(R u106 Z2167 106)⟩,(R u63 Z3128 63),Z4890⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),(R (R (R (R Z5317 u22 22) u36 36) u86 86) u100 100),(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R (R Z1046 u17 17) u22 22),Z6600,(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2387 106),Z7693,(R u106 Z2387 106),(R u106 Z2387 106)⟩,Z3357⟩,⟨⟨(R u102 Z277 102),Z5693,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨Z1500,(R (R Z6822 u92 92) u104 104),Z1500,Z1500⟩,⟨Z2658,(R Z7842 u118 118),Z2658,Z2658⟩,Z3645⟩,⟨⟨(R u106 (R u90 Z501 90) 106),Z6012,(R u106 (R u90 Z501 90) 106),(R u106 (R u90 Z501 90) 106)⟩,⟨(R u102 Z1957 102),Z7063,(R u102 Z1957 102),(R u102 Z1957 102)⟩,(R Z2986 u42 42),Z3849⟩,⟨⟨Z714,(R Z6323 u104 104),Z714,Z714⟩,⟨(R u106 Z2183 106),(R Z7378 u104 104),(R u106 Z2183 106),(R u106 Z2183 106)⟩,Z3196,(R (R Z4944 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z5352 u22 22) u86 86),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u24 Z1190 24),(R Z6639 u104 104),(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨Z2470,Z7765,Z2470,Z2470⟩,Z3456⟩,⟨⟨(R u79 Z341 79),(R (R Z5774 u36 36) u100 100),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6874,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,(R u113 Z2738 113),Z3696⟩,⟨⟨(R u79 Z551 79),(R Z6075 u104 104),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z2024 u104 104),(R Z7114 u92 92),(R Z2024 u104 104),(R Z2024 u104 104)⟩,(R u63 Z3025 63),(R (R Z4735 u22 22) u86 86)⟩,⟨⟨(R u79 Z751 79),Z6448,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2240,Z7449,Z2240,Z2240⟩,(R u127 Z3248 127),Z5007⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R (R (R (R Z5377 u22 22) u36 36) u86 86) u100 100),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z1280,Z6671,Z1280,Z1280⟩,⟨(R u113 Z2526 113),Z7790,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3506⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z5826,(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R (R (R Z1735 u33 33) u36 36) u38 38),(R Z6972 u92 92),(R (R (R Z1735 u33 33) u36 36) u38 38),(R (R (R Z1735 u33 33) u36 36) u38 38)⟩,(R u127 Z2837 127),Z3742⟩,⟨⟨Z613,Z6128,Z613,Z613⟩,⟨(R (R Z2104 u33 33) u42 42),(R Z7145 u104 104),(R (R Z2104 u33 33) u42 42),(R (R Z2104 u33 33) u42 42)⟩,Z3086,(R (R Z4795 u22 22) u86 86)⟩,⟨⟨(R u79 Z785 79),Z6496,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z2295,(R Z7647 u92 92),Z2295,Z2295⟩,(R u63 Z3265 63),Z5050⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z5153 u36 36) u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u84 Z948 84),(R Z6564 u118 118),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z2369 u38 38) u42 42),(R (R Z7672 u92 92) u104 104),(R (R Z2369 u38 38) u42 42),(R (R Z2369 u38 38) u42 42)⟩,Z3317⟩,⟨⟨(R u65 Z232 65),(R (R Z5415 u22 22) u86 86),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1401,Z6721,Z1401,Z1401⟩,⟨(R u49 Z2597 49),(R (R Z7821 u104 104) u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3616⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z5978,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨(R (R Z1892 u33 33) u38 38),(R Z7025 u118 118),(R (R Z1892 u33 33) u38 38),(R (R Z1892 u33 33) u38 38)⟩,(R u49 Z2920 49),Z3810⟩,⟨⟨Z678,Z6256,Z678,Z678⟩,⟨(R u106 Z2171 106),Z7171,(R u106 Z2171 106),(R u106 Z2171 106)⟩,(R u127 Z3153 127),Z4899⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5325 u22 22) u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R Z1072 u81 81) u86 86),Z6616,(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R u106 (R u102 Z2392 102) 106),(R Z7734 u104 104),(R u106 (R u102 Z2392 102) 106),(R u106 (R u102 Z2392 102) 106)⟩,Z3376⟩,⟨⟨(R u102 Z291 102),(R (R Z5714 u36 36) u100 100),(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1516,Z6857,Z1516,Z1516⟩,⟨(R u84 Z2680 84),(R Z7851 u118 118),(R u84 Z2680 84),(R u84 Z2680 84)⟩,Z3661⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z6020,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z7075 u104 104),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R u106 Z2994 106),Z3861⟩,⟨⟨Z723,Z6336,Z723,Z723⟩,⟨(R u106 Z2188 106),(R Z7382 u104 104),(R u106 Z2188 106),(R u106 Z2188 106)⟩,Z3201,(R (R Z4949 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z5361 u22 22) u86 86),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),(R (R Z6646 u104 104) u118 118),(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R Z2501 u104 104),Z7775,(R Z2501 u104 104),(R Z2501 u104 104)⟩,Z3465⟩,⟨⟨Z349,(R (R Z5778 u36 36) u100 100),Z349,Z349⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6889 u92 92),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,(R u113 Z2745 113),Z3704⟩,⟨⟨Z565,Z6092,Z565,Z565⟩,⟨Z2038,Z7123,Z2038,Z2038⟩,(R u127 Z3049 127),(R (R Z4752 u22 22) u86 86)⟩,⟨⟨(R u79 Z755 79),(R Z6464 u92 92),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2249,(R Z7468 u104 104),Z2249,Z2249⟩,(R u127 Z3252 127),(R (R Z5013 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z175 84),(R (R (R (R Z5381 u22 22) u36 36) u86 86) u100 100),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R u90 Z1324 90),Z6680,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u113 Z2534 113),(R Z7797 u104 104),(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3546⟩,⟨⟨(R u1 Z414 1),Z5854,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u106 (R u102 Z1756 102) 106),(R Z6977 u92 92),(R u106 (R u102 Z1756 102) 106),(R u106 (R u102 Z1756 102) 106)⟩,(R u127 Z2847 127),Z3756⟩,⟨⟨(R Z617 u92 92),Z6136,(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u106 Z2110 106),(R Z7150 u118 118),(R u106 Z2110 106),(R u106 Z2110 106)⟩,Z3096,Z4827⟩,⟨⟨(R u79 Z789 79),Z6531,(R u79 Z789 79),(R u79 Z789 79)⟩,⟨Z2312,(R Z7654 u92 92),Z2312,Z2312⟩,(R u63 Z3270 63),Z5054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5166,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z969 u81 81),Z6570,(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u106 Z2375 106),(R Z7677 u92 92),(R u106 Z2375 106),(R u106 Z2375 106)⟩,Z3324⟩,⟨⟨(R u65 Z239 65),Z5495,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1470,Z6730,Z1470,Z1470⟩,⟨(R u113 Z2622 113),(R Z7826 u104 104),(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3632⟩,⟨⟨Z486,Z5992,Z486,Z486⟩,⟨(R u102 Z1899 102),Z7030,(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u113 Z2940 113),Z3816⟩,⟨⟨Z690,Z6276,Z690,Z690⟩,⟨(R u106 Z2175 106),(R Z7338 u92 92),(R u106 Z2175 106),(R u106 Z2175 106)⟩,(R u127 Z3164 127),Z4917⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R (R Z5342 u22 22) u36 36) u86 86) u100 100),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u24 Z1130 24),(R Z6623 u118 118),(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7749 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,Z3415⟩,⟨⟨(R u15 Z315 15),Z5739,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1533 90),Z6862,(R u90 Z1533 90),(R u90 Z1533 90)⟩,(R u84 Z2691 84),Z3668⟩,⟨⟨(R u15 Z524 15),Z6026,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1977,Z7081,Z1977,Z1977⟩,(R u106 Z3005 106),Z3873⟩,⟨⟨(R u79 Z743 79),(R Z6404 u92 92),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2212,Z7391,Z2212,Z2212⟩,(R Z3225 u118 118),Z4962⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5367 u22 22) u86 86),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1259 u17 17) u26 26),(R Z6652 u104 104),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R Z2505 u104 104),(R Z7779 u104 104),(R Z2505 u104 104),(R Z2505 u104 104)⟩,Z3491⟩,⟨⟨Z366,(R (R Z5782 u36 36) u100 100),Z366,Z366⟩,⟨Z1648,Z6896,Z1648,Z1648⟩,(R (R Z2777 u22 22) u38 38),Z3722⟩,⟨⟨Z581,Z6099,Z581,Z581⟩,⟨(R (R Z2051 u36 36) u38 38),Z7136,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,(R u127 Z3057 127),Z4767⟩,⟨⟨(R u15 Z760 15),(R Z6472 u92 92),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z2264 u36 36) u42 42),(R (R Z7472 u104 104) u118 118),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,(R u127 Z3256 127),(R (R Z5019 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z189 u100 100),(R (R Z5395 u22 22) u86 86),(R Z189 u100 100),(R Z189 u100 100)⟩,⟨(R (R u90 Z1337 90) u92 92),Z6687,(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R u49 Z2543 49),(R (R Z7801 u104 104) u118 118),(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3561⟩,⟨⟨(R u65 Z434 65),Z5859,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1788 u33 33) u36 36),Z6987,(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,Z2855,Z3761⟩,⟨⟨(R u15 Z634 15),(R Z6144 u104 104),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u106 Z2116 106),(R Z7154 u104 104),(R u106 Z2116 106),(R u106 Z2116 106)⟩,Z3111,Z4857⟩,⟨⟨(R u79 Z793 79),Z6540,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2319,(R Z7659 u92 92),Z2319,Z2319⟩,(R u63 Z3274 63),(R (R Z5076 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5182,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),Z6588,(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨(R u106 (R u102 Z2379 102) 106),(R (R Z7683 u92 92) u118 118),(R u106 (R u102 Z2379 102) 106),(R u106 (R u102 Z2379 102) 106)⟩,Z3328⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R (R Z5609 u36 36) u100 100),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1482,Z6743,Z1482,Z1482⟩,⟨(R u113 Z2634 113),(R Z7835 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3639⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z6006,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u102 Z1906 102),(R Z7036 u118 118),(R u102 Z1906 102),(R u102 Z1906 102)⟩,(R u113 Z2955 113),Z3842⟩,⟨⟨Z702,(R Z6304 u92 92),Z702,Z702⟩,⟨(R u106 Z2179 106),Z7372,(R u106 Z2179 106),(R u106 Z2179 106)⟩,Z3177,(R (R Z4939 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5348 u22 22) u86 86),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1176 u88 88),(R Z6631 u104 104),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z7753 u104 104),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,Z3434⟩,⟨⟨(R u79 Z331 79),(R (R Z5763 u36 36) u100 100),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R Z1550 u86 86),(R (R Z6867 u104 104) u118 118),(R Z1550 u86 86),(R Z1550 u86 86)⟩,(R u49 Z2707 49),Z3689⟩,⟨⟨(R u79 Z543 79),(R Z6056 u92 92),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨Z2001,(R Z7110 u92 92),Z2001,Z2001⟩,(R u106 (R u90 Z3010 90) 106),Z3881⟩,⟨⟨(R u79 Z747 79),Z6428,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2224,(R (R Z7427 u92 92) u104 104),Z2224,Z2224⟩,(R u63 Z3235 63),Z4990⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5371 u22 22) u86 86),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1265 90),Z6664,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u49 Z2514 49),(R Z7785 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,Z3498⟩,⟨⟨Z390,(R (R Z5786 u36 36) u100 100),Z390,Z390⟩,⟨(R (R Z1657 u88 88) u92 92),(R Z6920 u92 92),(R (R Z1657 u88 88) u92 92),(R (R Z1657 u88 88) u92 92)⟩,(R u63 Z2814 63),Z3730⟩,⟨⟨Z600,Z6112,Z600,Z600⟩,⟨Z2083,Z7140,Z2083,Z2083⟩,Z3071,(R (R Z4788 u22 22) u86 86)⟩,⟨⟨(R u15 Z765 15),(R (R Z6488 u92 92) u118 118),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u106 Z2280 106),Z7482,(R u106 Z2280 106),(R u106 Z2280 106)⟩,(R u127 Z3260 127),Z5044⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z5406 u22 22) u86 86),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1343,Z6699,Z1343,Z1343⟩,⟨(R u49 Z2547 49),Z7807,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3579⟩,⟨⟨(R u65 Z446 65),Z5868,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1809,Z7008,Z1809,Z1809⟩,(R u24 Z2875 24),Z3765⟩,⟨⟨(R u79 Z648 79),Z6156,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u106 Z2163 106),Z7159,(R u106 Z2163 106),(R u106 Z2163 106)⟩,(R Z3120 u92 92),(R (R Z4864 u36 36) u100 100)⟩,⟨⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),Z6548,(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2344,(R Z7663 u92 92),Z2344,Z2344⟩,(R u127 Z3294 127),(R (R Z5082 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5149 u36 36) u100 100),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R (R Z938 u17 17) u20 20),Z6560,(R (R Z938 u17 17) u20 20),(R (R Z938 u17 17) u20 20)⟩,⟨Z2352,(R (R Z7669 u92 92) u104 104),Z2352,Z2352⟩,(R u127 Z3299 127)⟩,⟨⟨(R u65 Z225 65),(R (R Z5412 u22 22) u86 86),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1390 u92 92),(R Z6711 u118 118),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2569 113),(R Z7817 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3613⟩,⟨⟨Z455,Z5959,Z455,Z455⟩,⟨(R Z1817 u97 97),(R Z7019 u104 104),(R Z1817 u97 97),(R Z1817 u97 97)⟩,(R (R (R Z2909 u88 88) u104 104) u118 118),Z3793⟩,⟨⟨(R u79 Z660 79),Z6167,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u106 Z2168 106),Z7166,(R u106 Z2168 106),(R u106 Z2168 106)⟩,(R u63 Z3140 63),Z4892⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5319 u22 22) u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1069,(R Z6603 u104 104),Z1069,Z1069⟩,⟨(R u102 Z2388 102),Z7696,(R u102 Z2388 102),(R u102 Z2388 102)⟩,Z3359⟩,⟨⟨(R u102 Z282 102),(R (R Z5709 u36 36) u100 100),(R u102 Z282 102),(R u102 Z282 102)⟩,⟨Z1503,(R Z6824 u92 92),Z1503,Z1503⟩,⟨(R Z2669 u20 20),(R Z7844 u118 118),(R Z2669 u20 20),(R Z2669 u20 20)⟩,Z3647⟩,⟨⟨(R u90 Z502 90),Z6014,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u102 Z1959 102),Z7064,(R u102 Z1959 102),(R u102 Z1959 102)⟩,(R (R Z2989 u26 26) u42 42),Z3854⟩,⟨⟨Z719,Z6328,Z719,Z719⟩,⟨(R u106 Z2185 106),(R Z7379 u104 104),(R u106 Z2185 106),(R u106 Z2185 106)⟩,Z3197,(R (R Z4946 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R (R Z5353 u22 22) u36 36) u86 86) u100 100),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 Z1191 24),(R Z6640 u104 104),(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨Z2477,(R Z7766 u118 118),Z2477,Z2477⟩,Z3460⟩,⟨⟨(R u79 Z343 79),(R (R Z5775 u36 36) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z6876 u118 118),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,(R u113 Z2739 113),Z3697⟩,⟨⟨(R u79 Z555 79),(R Z6076 u104 104),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z2025 u104 104),(R (R Z7116 u92 92) u118 118),(R Z2025 u104 104),(R Z2025 u104 104)⟩,(R u63 Z3036 63),Z4738⟩,⟨⟨(R u79 Z752 79),(R Z6454 u92 92),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2241,Z7452,Z2241,Z2241⟩,(R u127 Z3249 127),Z5008⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R (R (R Z5378 u22 22) u36 36) u86 86) u100 100),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1287 u81 81),Z6672,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u113 Z2527 113),(R Z7792 u118 118),(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3517⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z5827,(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R (R (R Z1736 u33 33) u36 36) u42 42),(R Z6973 u92 92),(R (R (R Z1736 u33 33) u36 36) u42 42),(R (R (R Z1736 u33 33) u36 36) u42 42)⟩,(R u127 Z2840 127),Z3745⟩,⟨⟨(R Z614 u92 92),Z6130,(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R (R Z2105 u33 33) u42 42),Z7146,(R (R Z2105 u33 33) u42 42),(R (R Z2105 u33 33) u42 42)⟩,Z3087,(R (R Z4796 u22 22) u86 86)⟩,⟨⟨(R u79 Z786 79),Z6512,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2300,(R (R Z7650 u92 92) u118 118),Z2300,Z2300⟩,(R u63 Z3267 63),Z5051⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5154 u36 36) u100 100),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u84 Z949 84),Z6566,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R (R Z2370 u38 38) u42 42),(R Z7673 u92 92),(R (R Z2370 u38 38) u42 42),(R (R Z2370 u38 38) u42 42)⟩,Z3318⟩,⟨⟨(R u65 Z233 65),(R (R Z5416 u22 22) u86 86),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1404,Z6726,Z1404,Z1404⟩,⟨(R u49 Z2598 49),(R Z7822 u104 104),(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3618⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z5980,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨(R (R Z1893 u33 33) u38 38),Z7026,(R (R Z1893 u33 33) u38 38),(R (R Z1893 u33 33) u38 38)⟩,(R u49 Z2921 49),Z3811⟩,⟨⟨Z686,Z6262,Z686,Z686⟩,⟨(R u106 Z2172 106),(R Z7172 u118 118),(R u106 Z2172 106),(R u106 Z2172 106)⟩,(R u127 Z3154 127),Z4900⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),(R (R Z5326 u22 22) u86 86),(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R (R Z1074 u81 81) u86 86),Z6618,(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2401,(R Z7741 u104 104),Z2401,Z2401⟩,Z3378⟩,⟨⟨(R Z294 u86 86),(R (R Z5715 u36 36) u100 100),(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u90 Z1527 90),Z6858,(R u90 Z1527 90),(R u90 Z1527 90)⟩,(R u84 Z2682 84),Z3663⟩,⟨⟨Z512,(R Z6022 u118 118),Z512,Z512⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z7077,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,(R u90 Z2995 90),Z3864⟩,⟨⟨(R u15 Z730 15),Z6338,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2189,(R Z7386 u118 118),Z2189,Z2189⟩,Z3213,(R (R Z4950 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z5362 u22 22) u86 86),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R (R Z6647 u104 104) u118 118),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R Z2502 u104 104),(R Z7776 u104 104),(R Z2502 u104 104),(R Z2502 u104 104)⟩,Z3467⟩,⟨⟨Z353,(R (R Z5779 u36 36) u100 100),Z353,Z353⟩,⟨Z1606,Z6891,Z1606,Z1606⟩,(R Z2750 u118 118),Z3706⟩,⟨⟨Z578,(R Z6094 u118 118),Z578,Z578⟩,⟨Z2039,(R Z7130 u104 104),Z2039,Z2039⟩,(R u127 Z3050 127),(R (R Z4758 u36 36) u100 100)⟩,⟨⟨(R u79 Z757 79),(R (R Z6466 u92 92) u104 104),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2252,(R Z7469 u104 104),Z2252,Z2252⟩,(R u127 Z3253 127),(R (R Z5015 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5392 u22 22) u86 86),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u90 Z1333 90),(R Z6682 u118 118),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R u113 (R (R Z2540 u81 81) u97 97) 113),(R Z7798 u104 104),(R u113 (R (R Z2540 u81 81) u97 97) 113),(R u113 (R (R Z2540 u81 81) u97 97) 113)⟩,Z3547⟩,⟨⟨(R u1 Z415 1),Z5855,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1782,(R Z6978 u92 92),Z1782,Z1782⟩,(R u127 Z2849 127),Z3758⟩,⟨⟨Z618,Z6140,Z618,Z618⟩,⟨(R u106 Z2112 106),Z7151,(R u106 Z2112 106),(R u106 Z2112 106)⟩,Z3099,(R (R Z4828 u36 36) u100 100)⟩,⟨⟨(R u79 Z790 79),Z6536,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z2313,(R Z7655 u92 92),Z2313,Z2313⟩,(R u63 Z3271 63),Z5056⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5167,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1006 84),(R Z6576 u104 104),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u102 Z2376 102),(R Z7678 u92 92),(R u102 Z2376 102),(R u102 Z2376 102)⟩,Z3325⟩,⟨⟨Z244,Z5497,Z244,Z244⟩,⟨Z1471,Z6738,Z1471,Z1471⟩,⟨(R u113 Z2623 113),(R Z7829 u104 104),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3633⟩,⟨⟨(R u106 Z489 106),Z5994,(R u106 Z489 106),(R u106 Z489 106)⟩,⟨(R u102 Z1900 102),(R Z7032 u118 118),(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u113 Z2943 113),Z3817⟩,⟨⟨Z691,Z6280,Z691,Z691⟩,⟨(R u106 Z2176 106),(R Z7339 u92 92),(R u106 Z2176 106),(R u106 Z2176 106)⟩,(R u127 Z3165 127),Z4919⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5344 u22 22) u86 86),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u24 Z1132 24),(R Z6624 u118 118),(R u24 Z1132 24),(R u24 Z1132 24)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7750 u104 104),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,Z3417⟩,⟨⟨(R u15 Z318 15),Z5741,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1538 90),(R Z6864 u104 104),(R u90 Z1538 90),(R u90 Z1538 90)⟩,(R Z2694 u100 100),Z3670⟩,⟨⟨(R u15 Z525 15),Z6028,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1978,(R Z7100 u104 104),Z1978,Z1978⟩,(R u90 Z3006 90),Z3874⟩,⟨⟨(R u79 Z744 79),Z6410,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2214,(R Z7393 u118 118),Z2214,Z2214⟩,(R Z3227 u118 118),Z4964⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z5368 u22 22) u86 86),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1260 u17 17) u26 26),Z6654,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨(R u49 Z2509 49),(R Z7781 u104 104),(R u49 Z2509 49),(R u49 Z2509 49)⟩,Z3493⟩,⟨⟨(R u24 Z369 24),(R (R Z5783 u36 36) u100 100),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨(R (R Z1653 u88 88) u92 92),Z6897,(R (R Z1653 u88 88) u92 92),(R (R Z1653 u88 88) u92 92)⟩,(R (R Z2778 u22 22) u38 38),Z3724⟩,⟨⟨Z585,Z6100,Z585,Z585⟩,⟨(R (R Z2052 u36 36) u38 38),Z7137,(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,(R u127 Z3061 127),(R (R Z4784 u22 22) u86 86)⟩,⟨⟨(R u15 Z762 15),(R Z6474 u92 92),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u106 Z2269 106),(R Z7473 u104 104),(R u106 Z2269 106),(R u106 Z2269 106)⟩,(R u127 Z3257 127),(R (R Z5020 u36 36) u100 100)⟩⟩,⟨⟨⟨Z194,(R (R Z5396 u22 22) u86 86),Z194,Z194⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z6688,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨(R u49 Z2544 49),(R Z7802 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3572⟩,⟨⟨(R u65 Z437 65),Z5860,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z6994 u104 104),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,Z2859,Z3762⟩,⟨⟨(R u79 Z645 79),Z6148,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u106 Z2119 106),(R (R Z7156 u104 104) u118 118),(R u106 Z2119 106),(R u106 Z2119 106)⟩,Z3114,(R (R Z4860 u36 36) u100 100)⟩,⟨⟨(R u79 Z794 79),(R Z6542 u104 104),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2321,(R (R Z7660 u92 92) u104 104),Z2321,Z2321⟩,(R u127 Z3291 127),(R (R Z5077 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R Z5314 u22 22) u86 86),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨(R (R (R u84 Z1021 84) u88 88) u92 92),Z6592,(R (R (R u84 Z1021 84) u88 88) u92 92),(R (R (R u84 Z1021 84) u88 88) u92 92)⟩,⟨(R u106 Z2381 106),(R Z7684 u92 92),(R u106 Z2381 106),(R u106 Z2381 106)⟩,Z3351⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z5613 u36 36) u100 100),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1496,(R Z6746 u118 118),Z1496,Z1496⟩,⟨(R u113 Z2636 113),Z7836,(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3641⟩,⟨⟨Z496,Z6007,Z496,Z496⟩,⟨(R u102 Z1907 102),(R Z7056 u92 92),(R u102 Z1907 102),(R u102 Z1907 102)⟩,(R u113 Z2958 113),Z3845⟩,⟨⟨Z705,Z6310,Z705,Z705⟩,⟨(R u106 Z2180 106),(R Z7375 u118 118),(R u106 Z2180 106),(R u106 Z2180 106)⟩,Z3184,(R (R Z4940 u22 22) u86 86)⟩⟩,⟨⟨⟨(R Z87 u82 82),(R (R Z5349 u22 22) u86 86),(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R Z1177 u88 88),(R Z6632 u104 104),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7757 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,Z3437⟩,⟨⟨(R u79 Z334 79),(R (R Z5764 u36 36) u100 100),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z6868 u104 104),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,(R u49 Z2712 49),Z3690⟩,⟨⟨(R u79 Z544 79),Z6062,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨Z2002,(R (R Z7111 u92 92) u104 104),Z2002,Z2002⟩,(R u106 (R u90 Z3011 90) 106),Z3883⟩,⟨⟨(R u79 Z748 79),Z6430,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2236,(R Z7429 u92 92),Z2236,Z2236⟩,(R u63 Z3239 63),Z4997⟩⟩,⟨⟨⟨Z141,(R (R Z5372 u22 22) u86 86),Z141,Z141⟩,⟨(R u90 Z1267 90),(R Z6667 u118 118),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u49 Z2518 49),Z7786,(R u49 Z2518 49),(R u49 Z2518 49)⟩,Z3500⟩,⟨⟨(R Z400 u88 88),Z5823,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1712,Z6931,Z1712,Z1712⟩,(R u63 Z2815 63),Z3737⟩,⟨⟨Z606,Z6120,Z606,Z606⟩,⟨Z2095,Z7141,Z2095,Z2095⟩,Z3073,(R (R (R (R Z4789 u22 22) u36 36) u86 86) u100 100)⟩,⟨⟨(R u15 Z766 15),(R Z6491 u92 92),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u106 Z2281 106),Z7592,(R u106 Z2281 106),(R u106 Z2281 106)⟩,(R u127 Z3261 127),Z5046⟩⟩,⟨⟨⟨(R u1 Z201 1),(R (R Z5407 u22 22) u86 86),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1364,Z6700,Z1364,Z1364⟩,⟨(R u49 (R u18 Z2548 18) 49),Z7808,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,Z3589⟩,⟨⟨(R u65 Z447 65),Z5869,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1812 u97 97) u100 100),Z7011,(R (R Z1812 u97 97) u100 100),(R (R Z1812 u97 97) u100 100)⟩,(R u24 Z2878 24),Z3769⟩,⟨⟨(R u79 Z656 79),Z6160,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u106 Z2164 106),(R Z7161 u118 118),(R u106 Z2164 106),(R u106 Z2164 106)⟩,(R Z3122 u92 92),(R (R Z4865 u36 36) u100 100)⟩,⟨⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),Z6549,(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z2345,(R (R Z7665 u92 92) u118 118),Z2345,Z2345⟩,(R u127 Z3295 127),(R (R Z5083 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5151 u36 36) u100 100),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z940 u17 17) u20 20),(R Z6562 u118 118),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2358,(R (R Z7670 u92 92) u104 104),Z2358,Z2358⟩,(R u127 Z3300 127)⟩,⟨⟨(R u65 Z226 65),(R (R Z5413 u22 22) u86 86),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1392 u92 92),(R Z6712 u118 118),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2570 113),(R Z7818 u104 104),(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3614⟩,⟨⟨Z459,Z5960,Z459,Z459⟩,⟨Z1871,(R (R Z7020 u104 104) u118 118),Z1871,Z1871⟩,(R (R (R Z2911 u88 88) u104 104) u118 118),Z3794⟩,⟨⟨Z671,Z6168,Z671,Z671⟩,⟨(R u106 Z2169 106),(R Z7168 u118 118),(R u106 Z2169 106),(R u106 Z2169 106)⟩,(R u127 Z3151 127),Z4894⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5323 u22 22) u86 86),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1070 u81 81) u86 86),Z6610,(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u102 Z2389 102),(R Z7721 u118 118),(R u102 Z2389 102),(R u102 Z2389 102)⟩,Z3372⟩,⟨⟨(R u102 Z286 102),(R (R Z5711 u36 36) u100 100),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1504,(R Z6841 u104 104),Z1504,Z1504⟩,⟨(R (R Z2670 u20 20) u36 36),Z7845,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,Z3649⟩,⟨⟨(R u106 Z503 106),Z6015,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨(R u102 Z1968 102),(R Z7066 u118 118),(R u102 Z1968 102),(R u102 Z1968 102)⟩,(R (R Z2990 u26 26) u42 42),Z3858⟩,⟨⟨Z720,Z6330,Z720,Z720⟩,⟨(R u106 Z2186 106),(R Z7380 u104 104),(R u106 Z2186 106),(R u106 Z2186 106)⟩,Z3199,(R (R Z4947 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z5359 u22 22) u86 86),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u24 Z1192 24),(R Z6642 u104 104),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2478,(R Z7768 u118 118),Z2478,Z2478⟩,Z3462⟩,⟨⟨(R u79 Z344 79),(R (R Z5776 u36 36) u100 100),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z6879 u118 118),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,(R u113 Z2743 113),Z3701⟩,⟨⟨(R u79 Z556 79),Z6082,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z2027 u104 104),(R Z7117 u92 92),(R Z2027 u104 104),(R Z2027 u104 104)⟩,(R u63 Z3037 63),Z4740⟩,⟨⟨(R u79 Z753 79),(R Z6456 u92 92),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2242,Z7460,Z2242,Z2242⟩,(R u127 Z3250 127),Z5010⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R (R (R Z5379 u22 22) u36 36) u86 86) u100 100),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨(R u90 Z1320 90),Z6674,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u113 Z2530 113),Z7793,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3519⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z5828,(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R Z6975 u92 92) u104 104),(R (R (R Z1737 u33 33) u38 38) u42 42),(R (R (R Z1737 u33 33) u38 38) u42 42)⟩,(R u127 Z2841 127),Z3746⟩,⟨⟨(R Z615 u92 92),Z6132,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R (R Z2107 u33 33) u42 42),Z7147,(R (R Z2107 u33 33) u42 42),(R (R Z2107 u33 33) u42 42)⟩,Z3091,(R (R Z4797 u22 22) u86 86)⟩,⟨⟨(R u79 Z787 79),Z6514,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2302,(R Z7652 u92 92),Z2302,Z2302⟩,(R u63 Z3268 63),Z5052⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R (R Z5155 u36 36) u100 100),(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u84 Z950 84),Z6567,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z2373 u38 38) u42 42),(R Z7674 u92 92),(R (R Z2373 u38 38) u42 42),(R (R Z2373 u38 38) u42 42)⟩,Z3320⟩,⟨⟨(R u65 Z237 65),(R (R Z5417 u22 22) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1413,Z6727,Z1413,Z1413⟩,⟨(R u49 Z2610 49),(R Z7823 u104 104),(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3619⟩,⟨⟨(R (R Z484 u26 26) u42 42),(R Z5982 u92 92),(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨(R (R Z1894 u33 33) u38 38),Z7027,(R (R Z1894 u33 33) u38 38),(R (R Z1894 u33 33) u38 38)⟩,(R u49 Z2930 49),Z3813⟩,⟨⟨Z688,(R Z6266 u104 104),Z688,Z688⟩,⟨(R u106 Z2173 106),(R Z7335 u92 92),(R u106 Z2173 106),(R u106 Z2173 106)⟩,(R u127 Z3162 127),(R (R Z4905 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5340 u22 22) u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1075 u81 81),Z6620,(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z7743,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,Z3380⟩,⟨⟨(R u15 Z308 15),Z5726,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1529,Z6859,Z1529,Z1529⟩,(R u84 Z2686 84),Z3665⟩,⟨⟨(R u15 Z518 15),(R Z6023 u118 118),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R u102 Z1975 102) u118 118),Z7078,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,(R u90 Z2998 90),Z3866⟩,⟨⟨(R u15 Z741 15),Z6340,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2191,Z7388,Z2191,Z2191⟩,Z3219,(R (R Z4951 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R (R Z5363 u22 22) u36 36) u86 86) u100 100),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R (R Z6648 u104 104) u118 118),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨Z2503,(R Z7777 u104 104),Z2503,Z2503⟩,Z3488⟩,⟨⟨Z364,(R (R Z5780 u36 36) u100 100),Z364,Z364⟩,⟨(R u24 Z1617 24),(R Z6894 u104 104),(R u24 Z1617 24),(R u24 Z1617 24)⟩,(R Z2774 u38 38),Z3716⟩,⟨⟨Z579,(R Z6095 u118 118),Z579,Z579⟩,⟨Z2040,Z7132,Z2040,Z2040⟩,(R u127 Z3051 127),Z4763⟩,⟨⟨Z758,(R (R Z6467 u92 92) u104 104),Z758,Z758⟩,⟨Z2261,(R Z7470 u104 104),Z2261,Z2261⟩,(R u127 Z3254 127),(R (R Z5017 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5393 u22 22) u86 86),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),(R Z6684 u118 118),(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2541,(R Z7799 u104 104),Z2541,Z2541⟩,Z3553⟩,⟨⟨(R u1 Z423 1),Z5856,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1783,(R (R Z6980 u92 92) u118 118),Z1783,Z1783⟩,(R u127 Z2850 127),Z3759⟩,⟨⟨(R u15 Z621 15),(R Z6142 u104 104),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u106 Z2113 106),(R Z7152 u104 104),(R u106 Z2113 106),(R u106 Z2113 106)⟩,Z3105,Z4836⟩,⟨⟨(R u79 Z791 79),Z6538,(R u79 Z791 79),(R u79 Z791 79)⟩,⟨Z2315,(R Z7656 u92 92),Z2315,Z2315⟩,(R u63 Z3272 63),(R (R Z5073 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5178,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),Z6580,(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1017 u82 82) 84) u88 88) u92 92)⟩,⟨Z2377,(R (R Z7680 u92 92) u118 118),Z2377,Z2377⟩,Z3326⟩,⟨⟨Z247,Z5504,Z247,Z247⟩,⟨Z1478,(R Z6741 u104 104),Z1478,Z1478⟩,⟨(R u113 Z2624 113),(R (R Z7830 u104 104) u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3635⟩,⟨⟨(R u90 Z491 90),Z6000,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u102 Z1901 102),Z7033,(R u102 Z1901 102),(R u102 Z1901 102)⟩,(R u113 Z2946 113),Z3823⟩,⟨⟨Z694,(R Z6286 u118 118),Z694,Z694⟩,⟨(R u106 Z2177 106),(R (R Z7341 u92 92) u118 118),(R u106 Z2177 106),(R u106 Z2177 106)⟩,(R u127 Z3166 127),Z4920⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5346 u22 22) u86 86),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1155,Z6627,Z1155,Z1155⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z7751 u104 104),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,Z3418⟩,⟨⟨(R u15 Z320 15),Z5748,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1539 90),(R Z6865 u104 104),(R u90 Z1539 90),(R u90 Z1539 90)⟩,Z2700,Z3680⟩,⟨⟨(R u15 Z531 15),Z6032,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1984,Z7102,Z1984,Z1984⟩,(R u106 (R u90 Z3007 90) 106),Z3875⟩,⟨⟨(R u79 Z745 79),Z6412,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2217,Z7394,Z2217,Z2217⟩,(R Z3228 u118 118),Z4986⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z5369 u22 22) u86 86),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1262 90),Z6656,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u49 Z2510 49),Z7782,(R u49 Z2510 49),(R u49 Z2510 49)⟩,Z3495⟩,⟨⟨(R u24 Z372 24),(R (R Z5784 u36 36) u100 100),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R (R Z1654 u88 88) u92 92),(R Z6899 u118 118),(R (R Z1654 u88 88) u92 92),(R (R Z1654 u88 88) u92 92)⟩,(R (R Z2779 u22 22) u38 38),Z3727⟩,⟨⟨Z588,Z6108,Z588,Z588⟩,⟨(R Z2054 u38 38),(R Z7138 u104 104),(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u127 Z3062 127),(R (R Z4786 u22 22) u86 86)⟩,⟨⟨(R u15 Z763 15),(R Z6476 u92 92),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u106 Z2271 106),Z7479,(R u106 Z2271 106),(R u106 Z2271 106)⟩,(R u127 Z3258 127),Z5030⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z5403 u22 22) u86 86),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z6692,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨(R u49 (R u18 Z2545 18) 49),Z7803,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,Z3575⟩,⟨⟨(R u65 Z440 65),Z5864,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1791 u33 33),Z6996,(R Z1791 u33 33),(R Z1791 u33 33)⟩,Z2871,Z3763⟩,⟨⟨(R u79 Z646 79),Z6150,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z2121,(R Z7157 u104 104),Z2121,Z2121⟩,Z3118,(R (R Z4862 u36 36) u100 100)⟩,⟨⟨Z810,(R Z6543 u104 104),Z810,Z810⟩,⟨Z2342,(R Z7661 u92 92),Z2342,Z2342⟩,(R u127 Z3292 127),(R (R (R (R Z5078 u22 22) u36 36) u86 86) u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5315 u22 22) u86 86),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92),(R Z6594 u118 118),(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1022 u82 82) 84) u88 88) u92 92)⟩,⟨(R u102 Z2383 102),(R (R Z7685 u92 92) u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,Z3352⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z5614 u36 36) u100 100),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1497,Z6747,Z1497,Z1497⟩,⟨Z2645,(R Z7838 u118 118),Z2645,Z2645⟩,Z3642⟩,⟨⟨(R u106 Z498 106),Z6008,(R u106 Z498 106),(R u106 Z498 106)⟩,⟨(R Z1923 u97 97),(R Z7061 u104 104),(R Z1923 u97 97),(R Z1923 u97 97)⟩,Z2961,Z3847⟩,⟨⟨Z708,Z6312,Z708,Z708⟩,⟨(R u106 Z2181 106),Z7376,(R u106 Z2181 106),(R u106 Z2181 106)⟩,Z3194,(R (R Z4941 u22 22) u86 86)⟩⟩,⟨⟨⟨Z88,(R (R Z5350 u22 22) u86 86),Z88,Z88⟩,⟨(R Z1179 u88 88),(R Z6634 u104 104),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2454,(R Z7761 u118 118),Z2454,Z2454⟩,Z3439⟩,⟨⟨(R u79 Z335 79),(R (R Z5765 u36 36) u100 100),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z6872 u118 118),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,(R u49 Z2717 49),Z3691⟩,⟨⟨(R u79 Z545 79),Z6063,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z2015,(R Z7112 u92 92),Z2015,Z2015⟩,Z3018,Z3885⟩,⟨⟨(R u79 Z749 79),Z6440,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2237,(R Z7446 u104 104),Z2237,Z2237⟩,(R u63 Z3242 63),(R (R Z5002 u36 36) u100 100)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R (R (R Z5374 u22 22) u36 36) u86 86) u100 100),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1268 90),(R Z6668 u118 118),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u49 (R (R Z2524 u17 17) u33 33) 49),Z7787,(R u49 (R (R Z2524 u17 17) u33 33) 49),(R u49 (R (R Z2524 u17 17) u33 33) 49)⟩,Z3501⟩,⟨⟨(R Z401 u104 104),Z5824,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),Z6941,(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1733 u33 33) u36 36) u38 38) u42 42)⟩,(R u63 Z2824 63),Z3739⟩,⟨⟨Z609,(R Z6122 u92 92),Z609,Z609⟩,⟨Z2096,(R Z7143 u118 118),Z2096,Z2096⟩,Z3082,(R (R Z4791 u22 22) u86 86)⟩,⟨⟨(R u15 Z767 15),(R Z6492 u92 92),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u106 Z2284 106),(R Z7621 u118 118),(R u106 Z2284 106),(R u106 Z2284 106)⟩,(R u127 Z3263 127),Z5047⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z5408 u22 22) u86 86),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1366,(R Z6702 u118 118),Z1366,Z1366⟩,⟨(R u49 Z2549 49),(R Z7810 u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3591⟩,⟨⟨(R u65 Z449 65),Z5882,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1813 u97 97) u100 100),(R Z7016 u104 104),(R (R Z1813 u97 97) u100 100),(R (R Z1813 u97 97) u100 100)⟩,(R (R Z2906 u104 104) u118 118),Z3771⟩,⟨⟨(R u79 Z657 79),(R Z6163 u118 118),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u106 Z2165 106),Z7162,(R u106 Z2165 106),(R u106 Z2165 106)⟩,(R u63 Z3126 63),(R (R Z4866 u36 36) u100 100)⟩,⟨⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),Z6552,(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z2347,(R Z7666 u92 92),Z2347,Z2347⟩,(R u127 Z3296 127),(R (R Z5084 u22 22) u86 86)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5152 u36 36) u100 100),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z941 u17 17) u20 20),(R Z6563 u118 118),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2364,(R (R (R Z7671 u92 92) u104 104) u118 118),Z2364,Z2364⟩,Z3316⟩,⟨⟨(R u65 Z227 65),(R (R Z5414 u22 22) u86 86),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1400,Z6713,Z1400,Z1400⟩,⟨Z2594,(R Z7819 u104 104),Z2594,Z2594⟩,Z3615⟩,⟨⟨(R Z481 u42 42),Z5972,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1885,(R Z7021 u104 104),Z1885,Z1885⟩,Z2912,Z3799⟩,⟨⟨Z676,Z6234,Z676,Z676⟩,⟨(R u106 Z2170 106),Z7169,(R u106 Z2170 106),(R u106 Z2170 106)⟩,(R u127 Z3152 127),Z4897⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),(R (R Z5324 u22 22) u86 86),(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R (R Z1071 u81 81) u86 86),Z6612,(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u106 (R u102 Z2391 102) 106),Z7723,(R u106 (R u102 Z2391 102) 106),(R u106 (R u102 Z2391 102) 106)⟩,Z3375⟩,⟨⟨(R u102 Z288 102),(R (R Z5713 u36 36) u100 100),(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1510,(R Z6846 u118 118),Z1510,Z1510⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7848 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,Z3651⟩,⟨⟨(R u106 (R u90 Z504 90) 106),Z6016,(R u106 (R u90 Z504 90) 106),(R u106 (R u90 Z504 90) 106)⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z7067,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,(R (R Z2991 u26 26) u42 42),Z3860⟩,⟨⟨Z722,Z6332,Z722,Z722⟩,⟨(R u106 Z2187 106),(R (R Z7381 u104 104) u118 118),(R u106 Z2187 106),(R u106 Z2187 106)⟩,Z3200,(R (R Z4948 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z5360 u22 22) u86 86),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u24 Z1202 24),(R Z6644 u104 104),(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨Z2479,Z7771,Z2479,Z2479⟩,Z3463⟩,⟨⟨(R u79 Z346 79),(R (R Z5777 u36 36) u100 100),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6883 u118 118),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,(R u113 Z2744 113),Z3703⟩,⟨⟨(R u79 Z557 79),Z6088,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z2028 u104 104),(R Z7121 u104 104),(R Z2028 u104 104),(R Z2028 u104 104)⟩,(R u127 Z3045 127),Z4749⟩,⟨⟨(R u79 Z754 79),(R Z6461 u92 92),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2248,(R Z7461 u104 104),Z2248,Z2248⟩,(R u127 Z3251 127),Z5011⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R (R (R Z5380 u22 22) u36 36) u86 86) u100 100),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u90 Z1321 90),Z6676,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u113 Z2531 113),(R Z7796 u118 118),(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3536⟩,⟨⟨Z406,Z5853,Z406,Z406⟩,⟨(R u106 (R u102 Z1755 102) 106),(R Z6976 u92 92),(R u106 (R u102 Z1755 102) 106),(R u106 (R u102 Z1755 102) 106)⟩,(R u127 Z2846 127),Z3747⟩,⟨⟨(R Z616 u92 92),Z6134,(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R Z2108 u33 33) u42 42),Z7148,(R (R Z2108 u33 33) u42 42),(R (R Z2108 u33 33) u42 42)⟩,Z3094,(R (R Z4798 u22 22) u86 86)⟩,⟨⟨(R u79 Z788 79),Z6524,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2303,(R (R Z7653 u92 92) u104 104),Z2303,Z2303⟩,(R u63 Z3269 63),Z5053⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5156 u36 36) u100 100),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z951 84),Z6568,(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R (R Z2374 u38 38) u42 42),(R (R Z7676 u92 92) u118 118),(R (R Z2374 u38 38) u42 42),(R (R Z2374 u38 38) u42 42)⟩,Z3322⟩,⟨⟨(R u65 Z238 65),(R (R Z5471 u36 36) u100 100),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1452,(R Z6729 u118 118),Z1452,Z1452⟩,⟨(R u113 Z2621 113),(R (R Z7825 u104 104) u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3620⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z5990,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨(R (R Z1896 u33 33) u38 38),(R Z7029 u118 118),(R (R Z1896 u33 33) u38 38),(R (R Z1896 u33 33) u38 38)⟩,(R u49 Z2932 49),Z3814⟩,⟨⟨Z689,Z6272,Z689,Z689⟩,⟨(R u106 Z2174 106),(R (R Z7336 u92 92) u104 104),(R u106 Z2174 106),(R u106 Z2174 106)⟩,(R u127 Z3163 127),Z4916⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),(R (R Z5341 u22 22) u86 86),(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1129,(R Z6622 u118 118),Z1129,Z1129⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7748 u104 104),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,Z3412⟩,⟨⟨(R u15 Z309 15),Z5738,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R u90 Z1532 90),(R Z6861 u118 118),(R u90 Z1532 90),(R u90 Z1532 90)⟩,(R u84 Z2688 84),Z3666⟩,⟨⟨(R u15 Z519 15),(R Z6024 u118 118),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),(R Z7080 u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,(R u106 (R u90 Z3001 90) 106),Z3868⟩,⟨⟨(R u79 Z742 79),Z6348,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2210,(R Z7390 u118 118),Z2210,Z2210⟩,(R Z3224 u118 118),Z4960⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5365 u22 22) u86 86),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1235,(R Z6651 u104 104),Z1235,Z1235⟩,⟨(R Z2504 u104 104),(R Z7778 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,Z3489⟩,⟨⟨(R u24 Z365 24),(R (R Z5781 u36 36) u100 100),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1629,Z6895,Z1629,Z1629⟩,(R (R Z2776 u22 22) u38 38),Z3719⟩,⟨⟨Z580,(R Z6096 u118 118),Z580,Z580⟩,⟨Z2050,(R Z7135 u118 118),Z2050,Z2050⟩,(R u127 Z3056 127),Z4764⟩,⟨⟨(R u15 Z759 15),(R (R Z6468 u92 92) u104 104),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z7471 u104 104),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,(R u127 Z3255 127),(R (R Z5018 u36 36) u100 100)⟩⟩,⟨⟨⟨(R u84 Z184 84),(R (R Z5394 u22 22) u86 86),(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),Z6686,(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨(R u49 Z2542 49),(R Z7800 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3555⟩,⟨⟨(R u1 Z426 1),Z5857,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R (R Z1787 u33 33) u36 36),(R Z6981 u92 92),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,(R u127 Z2852 127),Z3760⟩,⟨⟨(R u15 Z622 15),(R Z6143 u104 104),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u106 Z2115 106),(R Z7153 u104 104),(R u106 Z2115 106),(R u106 Z2115 106)⟩,Z3108,(R (R Z4849 u36 36) u100 100)⟩,⟨⟨(R u79 Z792 79),Z6539,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2318,(R (R Z7658 u92 92) u118 118),Z2318,Z2318⟩,(R u63 Z3273 63),(R (R Z5075 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5179,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92),Z6584,(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92),(R (R (R u84 (R Z1018 u82 82) 84) u88 88) u92 92)⟩,⟨Z2378,(R Z7681 u92 92),Z2378,Z2378⟩,Z3327⟩,⟨⟨(R Z269 u38 38),Z5593,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1479,Z6742,Z1479,Z1479⟩,⟨(R u113 Z2632 113),(R (R Z7832 u104 104) u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3637⟩,⟨⟨(R u106 Z492 106),(R Z6002 u104 104),(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u102 Z1905 102),(R Z7034 u118 118),(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u113 Z2947 113),Z3830⟩,⟨⟨Z695,Z6292,Z695,Z695⟩,⟨(R u106 Z2178 106),Z7369,(R u106 Z2178 106),(R u106 Z2178 106)⟩,Z3175,(R (R Z4937 u22 22) u86 86)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5347 u22 22) u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1168,Z6628,Z1168,Z1168⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7752 u104 104) u118 118),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,Z3420⟩,⟨⟨(R u79 Z328 79),(R (R Z5762 u36 36) u100 100),(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1545 90),(R Z6866 u104 104),(R u90 Z1545 90),(R u90 Z1545 90)⟩,(R u49 Z2706 49),Z3684⟩,⟨⟨(R u79 Z539 79),Z6042,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨Z1990,(R Z7109 u92 92),Z1990,Z1990⟩,(R u106 Z3008 106),Z3880⟩,⟨⟨(R u79 Z746 79),Z6426,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2223,(R Z7397 u118 118),Z2223,Z2223⟩,(R Z3229 u118 118),Z4987⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z5370 u22 22) u86 86),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u90 Z1264 90),Z6660,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u49 Z2511 49),Z7783,(R u49 Z2511 49),(R u49 Z2511 49)⟩,Z3496⟩,⟨⟨Z380,(R (R Z5785 u36 36) u100 100),Z380,Z380⟩,⟨(R Z1656 u88 88),Z6900,(R Z1656 u88 88),(R Z1656 u88 88)⟩,Z2806,Z3729⟩,⟨⟨Z590,Z6110,Z590,Z590⟩,⟨(R (R Z2056 u36 36) u38 38),Z7139,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,(R u127 Z3063 127),(R (R Z4787 u22 22) u86 86)⟩,⟨⟨(R u15 Z764 15),(R Z6484 u92 92),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u106 Z2272 106),(R Z7481 u118 118),(R u106 Z2272 106),(R u106 Z2272 106)⟩,(R u127 Z3259 127),Z5042⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z5404 u22 22) u86 86),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1341,(R Z6696 u118 118),Z1341,Z1341⟩,⟨(R u49 Z2546 49),(R Z7806 u118 118),(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3578⟩,⟨⟨(R u65 Z441 65),Z5865,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1808,(R Z6999 u118 118),Z1808,Z1808⟩,(R u24 Z2872 24),Z3764⟩,⟨⟨(R u79 Z647 79),Z6152,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z2135 u97 97),Z7158,(R Z2135 u97 97),(R Z2135 u97 97)⟩,(R Z3119 u92 92),(R (R Z4863 u36 36) u100 100)⟩,⟨⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R Z6544 u104 104),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z2343,(R Z7662 u92 92),Z2343,Z2343⟩,(R u127 Z3293 127),(R (R Z5080 u22 22) u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R (R Z5316 u22 22) u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1023,(R Z6595 u118 118),Z1023,Z1023⟩,⟨(R u106 (R u102 Z2385 102) 106),(R (R Z7687 u92 92) u118 118),(R u106 (R u102 Z2385 102) 106),(R u106 (R u102 Z2385 102) 106)⟩,Z3355⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z5638,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨Z1499,(R Z6786 u104 104),Z1499,Z1499⟩,⟨Z2647,Z7839,Z2647,Z2647⟩,Z3644⟩,⟨⟨(R u106 Z500 106),Z6010,(R u106 Z500 106),(R u106 Z500 106)⟩,⟨(R u102 Z1955 102),Z7062,(R u102 Z1955 102),(R u102 Z1955 102)⟩,Z2965,Z3848⟩,⟨⟨Z711,Z6314,Z711,Z711⟩,⟨(R u106 Z2182 106),(R Z7377 u104 104),(R u106 Z2182 106),(R u106 Z2182 106)⟩,Z3195,(R (R (R (R Z4942 u22 22) u36 36) u86 86) u100 100)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z5351 u22 22) u86 86),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1180 u88 88),(R Z6636 u104 104),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2465,(R Z7764 u118 118),Z2465,Z2465⟩,Z3452⟩,⟨⟨(R u79 Z340 79),(R (R Z5766 u36 36) u100 100),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6873,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,(R u49 Z2719 49),Z3694⟩,⟨⟨(R u79 Z550 79),Z6070,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z2016,(R Z7113 u92 92),Z2016,Z2016⟩,(R u63 Z3024 63),Z3886⟩,⟨⟨(R u79 Z750 79),Z6447,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2238,Z7448,Z2238,Z2238⟩,(R u63 Z3247 63),Z5006⟩⟩,⟨⟨⟨(R Z163 u36 36),(R (R (R (R Z5376 u22 22) u36 36) u86 86) u100 100),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u90 Z1271 90),Z6670,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u113 Z2525 113),(R Z7789 u118 118),(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3505⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z5825,(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),Z6945,(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42),(R (R (R (R Z1734 u33 33) u36 36) u38 38) u42 42)⟩,(R u127 Z2834 127),Z3741⟩,⟨⟨(R Z612 u92 92),(R Z6124 u92 92),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨Z2102,Z7144,Z2102,Z2102⟩,Z3085,(R (R Z4794 u22 22) u86 86)⟩,⟨⟨(R u15 Z768 15),Z6494,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2293 u100 100),(R (R Z7645 u92 92) u104 104),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3264,Z5049⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R Z5409 u22 22) u86 86),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1388 u92 92),(R Z6704 u118 118),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u49 (R u18 Z2550 18) 49),Z7811,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,Z3595⟩,⟨⟨(R u65 Z450 65),Z5942,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R (R Z1814 u97 97) u100 100),(R Z7017 u104 104),(R (R Z1814 u97 97) u100 100),(R (R Z1814 u97 97) u100 100)⟩,(R (R Z2907 u88 88) u118 118),Z3773⟩,⟨⟨(R u79 Z658 79),(R Z6164 u118 118),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u106 Z2166 106),Z7163,(R u106 Z2166 106),(R u106 Z2166 106)⟩,(R u63 Z3127 63),(R (R Z4867 u36 36) u100 100)⟩,⟨⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z6555,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z2348,(R (R Z7667 u92 92) u104 104),Z2348,Z2348⟩,(R u127 Z3297 127),(R (R Z5085 u22 22) u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19709 ok19709)
