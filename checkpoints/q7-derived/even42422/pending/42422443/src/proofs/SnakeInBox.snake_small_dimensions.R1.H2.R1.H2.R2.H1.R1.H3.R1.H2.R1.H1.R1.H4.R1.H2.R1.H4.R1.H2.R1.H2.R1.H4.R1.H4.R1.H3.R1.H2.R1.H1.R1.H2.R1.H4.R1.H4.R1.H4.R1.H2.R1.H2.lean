import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1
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
private def s34885 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3424633) (lf 57349) (lf 57349)) (node (lf 12550791339) (lf 1080966172666970152) (lf 12550791339) (lf 12550791339)) (node (lf 102157552558725185994768402) (lf 860290892853379092) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16577781975) (lf 6936642381429482881036) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140957189) (lf 878307492667850806) (lf 1140957189) (lf 1140957189)) (node (lf 16443138197) (lf 9150548926545760272430) (lf 16443138197) (lf 16443138197)) (node (lf 12765696389844702937114) (lf 115461539381296) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 2105583) (lf 801722100888240148) (lf 2105583) (lf 2105583))) (node (node (lf 14295474325) (lf 7822122127965194256400) (lf 14295474325) (lf 14295474325)) (node (lf 1423205656265465914) (lf 9150593972437638709312) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15638257863) (lf 1062957271447494724) (lf 15638257863) (lf 15638257863)) (node (lf 3326229) (lf 8560118003799113007142) (lf 3326229) (lf 3326229))) (node (node (lf 1319063) (lf 1080949679992406044) (lf 1319063) (lf 1319063)) (node (lf 98531217821735768159698950) (lf 1004406080123928584) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040714415) (lf 8560036922513145774088) (lf 16040714415) (lf 16040714415)) (node (lf 3195211) (lf 7453367409167124955186) (lf 3195211) (lf 3195211)))) (node (node (node (lf 872488965) (lf 107215269134371) (lf 872488965) (lf 872488965)) (node (lf 129754989936780) (lf 963886874261880872) (lf 129754989936780) (lf 129754989936780)) (node (lf 8929206032956583854226) (lf 1098983322371915796) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 141303956185273) (lf 1044912086343614476) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 9731956871) (lf 1135014320964337722) (lf 9731956871) (lf 9731956871)) (node (lf 93696104730989123407855638) (lf 7896161326730020814902) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 15101239453) (lf 1004413779524010034) (lf 15101239453) (lf 15101239453)) (node (lf 8658067569) (lf 8707664924895688933396) (lf 8658067569) (lf 8658067569))) (node (node (lf 172041) (lf 1134986279256391696) (lf 172041) (lf 172041)) (node (lf 12953559197) (lf 9298167932724164952142) (lf 12953559197) (lf 12953559197)) (node (lf 13282196226605860044840) (lf 1004418179181199434) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3326247) (lf 8560199070791429079082) (lf 3326247) (lf 3326247))) (node (node (lf 2214830097) (lf 9150422815860589019164) (lf 2214830097) (lf 2214830097)) (node (lf 127556637982856) (lf 666609717040283660) (lf 127556637982856) (lf 127556637982856)) (node (lf 1153054011731837160) (lf 1044909887320358920) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3293523) (lf 8707746009480191049784) (lf 3293523) (lf 3293523)))) (node (node (node (lf 11208351879) (lf 878301993364799516) (lf 11208351879) (lf 11208351879)) (node (lf 35737416622121) (lf 1117024657037197352) (lf 35737416622121) (lf 35737416622121)) (node (lf 134704470319301) (lf 1062954526560845862) (lf 134704470319301) (lf 134704470319301)) (node (lf 16846315707) (lf 8560172032700990390284) (lf 16846315707) (lf 16846315707))) (node (node (lf 10035244966473436872712) (lf 1008919579315667022) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 4362543159) (lf 8855392020763685584954) (lf 4362543159) (lf 4362543159)) (node (lf 1827031) (lf 945860937456959544) (lf 1827031) (lf 1827031)) (node (lf 17248952545) (lf 9002857866071852417044) (lf 17248952545) (lf 17248952545))) (node (node (lf 14698111115) (lf 9150422809263519252496) (lf 14698111115) (lf 14698111115)) (node (lf 35738222010417) (lf 9150566962934502342742) (lf 35738222010417) (lf 35738222010417)) (node (lf 16040943787) (lf 1062977070374420584) (lf 16040943787) (lf 16040943787)) (node (lf 3326259) (lf 1098979471933243440) (lf 3326259) (lf 3326259))) (node (node (lf 319523) (lf 8855401011470265925660) (lf 319523) (lf 319523)) (node (lf 7315480589) (lf 846753702135431180) (lf 7315480589) (lf 7315480589)) (node (lf 9224480056519836713138) (lf 7748461248061741924360) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3473761) (lf 8560235109484052758588) (lf 3473761) (lf 3473761)))) (node (node (node (lf 1812045835) (lf 107215269134376) (lf 1812045835) (lf 1812045835)) (node (lf 12282388627) (lf 8265006131814288850990) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553853078) (lf 1062972119015325738) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17249050869) (lf 6789149498030877360148) (lf 17249050869) (lf 17249050869))) (node (node (lf 14161191059) (lf 1080983770423492698) (lf 14161191059) (lf 14161191059)) (node (lf 33539064487979) (lf 9298086860234290741312) (lf 33539064487979) (lf 33539064487979)) (node (lf 1925315) (lf 1044957721713770556) (lf 1925315) (lf 1925315)) (node (lf 3178761) (lf 8560235087493820203028) (lf 3178761) (lf 3178761))) (node (node (lf 88521223348365) (lf 9150548910053085855760) (lf 88521223348365) (lf 88521223348365)) (node (lf 614467) (lf 122609103093823) (lf 614467) (lf 614467)) (node (lf 138554573168874) (lf 8559919828922833928200) (lf 138554573168874) (lf 138554573168874)) (node (lf 3473729) (lf 1044946171204288560) (lf 3473729) (lf 3473729))) (node (node (lf 31339370061863) (lf 1080959575597105192) (lf 31339370061863) (lf 31339370061863)) (node (lf 8781650092016033906830) (lf 1062926485121916940) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662549) (lf 8560181037701221892104) (lf 16443662549) (lf 16443662549)) (node (lf 3260781) (lf 9003074065242245660740) (lf 3260781) (lf 3260781))))) (node (node (node (node (lf 90119) (lf 3219847) (lf 90119) (lf 90119)) (node (lf 15772115115) (lf 954868679756480552) (lf 15772115115) (lf 15772115115)) (node (lf 120410953392339) (lf 1004410478975811604) (lf 120410953392339) (lf 120410953392339)) (node (lf 2039929) (lf 7748299120674179547148) (lf 2039929) (lf 2039929))) (node (node (lf 86321394720907) (lf 1008913531129298998) (lf 86321394720907) (lf 86321394720907)) (node (lf 2007225) (lf 9298167915131978907694) (lf 2007225) (lf 2007225)) (node (lf 16846119115) (lf 134153237332016) (lf 16846119115) (lf 16846119115)) (node (lf 2056431) (lf 909808493555744788) (lf 2056431) (lf 2056431))) (node (node (lf 712727) (lf 9150287701274697891856) (lf 712727) (lf 712727)) (node (lf 12953559227) (lf 9298276011418640646208) (lf 12953559227) (lf 12953559227)) (node (lf 16577781959) (lf 1099000917779185732) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 8560199068592405823526) (lf 3440925) (lf 3440925))) (node (node (lf 1269911) (lf 7084333436405832597532) (lf 1269911) (lf 1269911)) (node (lf 15503909063) (lf 891787499385962504) (lf 15503909063) (lf 15503909063)) (node (lf 13577380161132323242088) (lf 6936741458422261956616) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3342667) (lf 9002920932959310135346) (lf 3342667) (lf 3342667)))) (node (node (node (lf 4630618117) (lf 878301992559493136) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060971) (lf 1117009263874179112) (lf 61026184060971) (lf 61026184060971)) (node (lf 7852433491) (lf 105014500917286) (lf 7852433491) (lf 7852433491)) (node (lf 1121531563521933496) (lf 9002812825677532119052) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 13892706443) (lf 963877535526600768) (lf 13892706443) (lf 13892706443)) (node (lf 135802102669479) (lf 8265123229802647207990) (lf 135802102669479) (lf 135802102669479)) (node (lf 123159933780124) (lf 1062972119552196658) (lf 123159933780124) (lf 123159933780124)) (node (lf 8658034785) (lf 7305739396888977145876) (lf 8658034785) (lf 8658034785))) (node (node (lf 10330428900450144256008) (lf 7822203192758487072784) (lf 10330428900450144256008) (lf 10330428900450144256008)) (node (lf 2072765) (lf 8855401042256591503444) (lf 2072765) (lf 2072765)) (node (lf 16712016103) (lf 1062960575552520266) (lf 16712016103) (lf 16712016103)) (node (lf 3195179) (lf 909824986230177840) (lf 3195179) (lf 3195179))) (node (node (lf 532513) (lf 8043645193033766928412) (lf 532513) (lf 532513)) (node (lf 5302214667) (lf 860280996711710732) (lf 5302214667) (lf 5302214667)) (node (lf 7852679219) (lf 6936777487219280986120) (lf 7852679219) (lf 7852679219)) (node (lf 3277145) (lf 9002920936257845018680) (lf 3277145) (lf 3277145)))) (node (node (node (lf 13356032135) (lf 963877533110681628) (lf 13356032135) (lf 13356032135)) (node (lf 62126769446959) (lf 7084369475098456277038) (lf 62126769446959) (lf 62126769446959)) (node (lf 14295802005) (lf 1099000915765919782) (lf 14295802005) (lf 14295802005)) (node (lf 9298289549712696230074) (lf 8707754992490189996044) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 9731940489) (lf 963886881576763476) (lf 9731940489) (lf 9731940489)) (node (lf 8120639543) (lf 8265123232001670463546) (lf 8120639543) (lf 8120639543)) (node (lf 2105569) (lf 1044957721445335096) (lf 2105569) (lf 2105569)) (node (lf 3162371) (lf 8560172037099036901396) (lf 3162371) (lf 3162371))) (node (node (lf 15944730714125) (lf 7896071233846752313360) (lf 15944730714125) (lf 15944730714125)) (node (lf 96718788228421268288176160) (lf 9150666042126304673878) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 9224444023324234301610) (lf 1099008059235991647) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3326265) (lf 945859281344233520) (lf 3326265) (lf 3326265))) (node (node (lf 30239724216359) (lf 9150593952646429409308) (lf 30239724216359) (lf 30239724216359)) (node (lf 182526178574348) (lf 1004410478438940684) (lf 182526178574348) (lf 182526178574348)) (node (lf 68727329300565) (lf 7231970428395444469768) (lf 68727329300565) (lf 68727329300565)) (node (lf 3162467) (lf 7453376426261984362564) (lf 3162467) (lf 3162467)))) (node (node (node (lf 5033517067) (lf 131954482479144) (lf 5033517067) (lf 5033517067)) (node (lf 16308920467) (lf 7822347324439237607470) (lf 16308920467) (lf 16308920467)) (node (lf 8120967255) (lf 105015708942384) (lf 8120967255) (lf 8120967255)) (node (lf 16980484285) (lf 9002758786880050085908) (lf 16980484285) (lf 16980484285))) (node (node (lf 14161240211) (lf 1080987063388209219) (lf 14161240211) (lf 14161240211)) (node (lf 94905178124558541550665754) (lf 9150539929242110165056) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 7852597349) (lf 1099000917242314812) (lf 7852597349) (lf 7852597349)) (node (lf 3326217) (lf 9003056024455457079316) (lf 3326217) (lf 3326217))) (node (node (lf 10537312397) (lf 9150593946049359642640) (lf 10537312397) (lf 10537312397)) (node (lf 1663171) (lf 666607518017028104) (lf 1663171) (lf 1663171)) (node (lf 7584211023) (lf 666607514862911496) (lf 7584211023) (lf 7584211023)) (node (lf 3178821) (lf 1098993765584617520) (lf 3178821) (lf 3178821))) (node (node (lf 57728185999399) (lf 864791188308672552) (lf 57728185999399) (lf 57728185999399)) (node (lf 16175079631) (lf 860278798225293332) (lf 16175079631) (lf 16175079631)) (node (lf 16980549845) (lf 8707773004689676255240) (lf 16980549845) (lf 16980549845)) (node (lf 3457393) (lf 9002956974950468698186) (lf 3457393) (lf 3457393))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3441021) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1053944579064422538) (lf 1080969471201902632) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 120410819158163) (lf 1004413777510744084) (lf 120410819158163) (lf 120410819158163)) (node (lf 66528306077753) (lf 6789149493632830849036) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 85771571798154) (lf 878307492936286266) (lf 85771571798154) (lf 85771571798154)) (node (lf 16443220117) (lf 7084387493895012302902) (lf 16443220117) (lf 16443220117)) (node (lf 9224371956382669815962) (lf 1004403883919212594) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2023647) (lf 1098959680723877908) (lf 2023647) (lf 2023647))) (node (node (lf 12282159239) (lf 837748699420753936) (lf 12282159239) (lf 12282159239)) (node (lf 12685107357) (lf 9150539936938691559502) (lf 12685107357) (lf 12685107357)) (node (lf 1908841) (lf 1004418178912763974) (lf 1908841) (lf 1908841)) (node (lf 3408159) (lf 945849385739485226) (lf 3408159) (lf 3408159))) (node (node (lf 1237135) (lf 8855220867485170778140) (lf 1237135) (lf 1237135)) (node (lf 1630405) (lf 945830694914506760) (lf 1630405) (lf 1630405)) (node (lf 13577380161132188991536) (lf 9002776794681489833992) (lf 13577380161132188991536) (lf 13577380161132188991536)) (node (lf 3359055) (lf 7231970454783723536440) (lf 3359055) (lf 3359055)))) (node (node (node (lf 4764803079) (lf 954870333050617872) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 1117010363385823272) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 64327135158293) (lf 1004403883113906214) (lf 64327135158293) (lf 64327135158293)) (node (lf 8389615707) (lf 7453313345080875483148) (lf 8389615707) (lf 8389615707))) (node (node (lf 7600842263877932630150) (lf 1080969471201927232) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 135801968320663) (lf 7822284280641524072506) (lf 135801968320663) (lf 135801968320663)) (node (lf 138553499222172) (lf 882810542673657912) (lf 138553499222172) (lf 138553499222172)) (node (lf 8657838145) (lf 8707691946493453205524) (lf 8657838145) (lf 8657838145))) (node (node (lf 6107389979) (lf 8855220860888101011472) (lf 6107389979) (lf 6107389979)) (node (lf 516155) (lf 8855446078252865290324) (lf 516155) (lf 516155)) (node (lf 7315742795) (lf 1044950569250971730) (lf 7315742795) (lf 7315742795)) (node (lf 3326251) (lf 1098976173398310960) (lf 3326251) (lf 3326251))) (node (node (lf 6510092321) (lf 9298023790048298139676) (lf 6510092321) (lf 6510092321)) (node (lf 129207314768011) (lf 122604942131212) (lf 129207314768011) (lf 129207314768011)) (node (lf 16846332147) (lf 7748434226463977652232) (lf 16846332147) (lf 16846332147)) (node (lf 3440987) (lf 7305793462074738245692) (lf 3440987) (lf 3440987)))) (node (node (node (lf 2751537159) (lf 1080971123422527516) (lf 2751537159) (lf 2751537159)) (node (lf 62125695639569) (lf 7822257252446690033710) (lf 62125695639569) (lf 62125695639569)) (node (lf 1761367) (lf 860288695306485802) (lf 1761367) (lf 1761367)) (node (lf 14020102025499227619436) (lf 9002920912068589207564) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 1204243) (lf 1117009268907638868) (lf 1204243) (lf 1204243)) (node (lf 8120639529) (lf 9298239979323086733370) (lf 8120639529) (lf 8120639529)) (node (lf 876647) (lf 1098979471933562936) (lf 876647) (lf 876647)) (node (lf 3260675) (lf 7748524305053594992660) (lf 3260675) (lf 3260675))) (node (node (lf 10477894764999764770828) (lf 9150449830861283524624) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 869299194305118368) (lf 9150593986731289870426) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 8389501035) (lf 630578717843881992) (lf 8389501035) (lf 8389501035)) (node (lf 3522875) (lf 891820483057057840) (lf 3522875) (lf 3522875))) (node (node (lf 127005875364007) (lf 9298275991627431346204) (lf 127005875364007) (lf 127005875364007)) (node (lf 12322848423038629232654) (lf 909832137485139980) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 13724918087124272316500) (lf 8560136001704948105224) (lf 13724918087124272316500) (lf 13724918087124272316500)) (node (lf 3342691) (lf 8560199085085080240196) (lf 3342691) (lf 3342691)))) (node (node (node (lf 13624254603) (lf 927848737299611694) (lf 13624254603) (lf 13624254603)) (node (lf 12685090995) (lf 9298086850338686091310) (lf 12685090995) (lf 12685090995)) (node (lf 794709) (lf 107764957872176) (lf 794709) (lf 794709)) (node (lf 1056863) (lf 6936741465019331723284) (lf 1056863) (lf 1056863))) (node (node (lf 1946329107) (lf 1135030264486920288) (lf 1946329107) (lf 1946329107)) (node (lf 9224227824150620029082) (lf 8855401031261475225664) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7852564549) (lf 909834889686761540) (lf 7852564549) (lf 7852564549)) (node (lf 3375377) (lf 882796790993518630) (lf 3375377) (lf 3375377))) (node (node (lf 270351) (lf 9298275985030361579536) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 105012487651336) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16175194347) (lf 7305577260705321746440) (lf 16175194347) (lf 16175194347)) (node (lf 3293509) (lf 6936804531906789441586) (lf 3293509) (lf 3293509))) (node (node (lf 57727649128457) (lf 1080963973643681832) (lf 57727649128457) (lf 57727649128457)) (node (lf 1843345) (lf 105013292957716) (lf 1843345) (lf 1843345)) (node (lf 8121147447) (lf 9002956938666584981512) (lf 8121147447) (lf 8121147447)) (node (lf 3178869) (lf 9003074072938827055186) (lf 3178869) (lf 3178869))))) (node (node (node (node (lf 1204363) (lf 3383707) (lf 1204363) (lf 1204363)) (node (lf 15906201741) (lf 1008919572671741992) (lf 15906201741) (lf 15906201741)) (node (lf 133605361344659) (lf 1044957719029415956) (lf 133605361344659) (lf 133605361344659)) (node (lf 136905775554793) (lf 828739301008605196) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3154255887) (lf 981891933633462330) (lf 3154255887) (lf 3154255887)) (node (lf 31339772796967) (lf 8855301946572114755638) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980336853) (lf 882810542271004722) (lf 16980336853) (lf 16980336853)) (node (lf 1827007) (lf 7305712375291212873748) (lf 1827007) (lf 1827007))) (node (node (lf 188437) (lf 981863889644093456) (lf 188437) (lf 188437)) (node (lf 139100906021021) (lf 9150548944137946316878) (lf 139100906021021) (lf 139100906021021)) (node (lf 13282196226605860044900) (lf 1062972120894373958) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3522847) (lf 7231925411090868355114) (lf 3522847) (lf 3522847))) (node (node (lf 1826959) (lf 7084387479601361141788) (lf 1826959) (lf 1826959)) (node (lf 1630345) (lf 1062924286098661384) (lf 1630345) (lf 1630345)) (node (lf 141303419347177) (lf 882780298319101960) (lf 141303419347177) (lf 141303419347177)) (node (lf 3539279) (lf 9002857885863061717048) (lf 3539279) (lf 3539279)))) (node (node (node (lf 9597689991) (lf 1080971122617221136) (lf 9597689991) (lf 9597689991)) (node (lf 1071961176664260774) (lf 1117012562409111592) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 64327135043605) (lf 1004411579695415334) (lf 64327135043605) (lf 64327135043605)) (node (lf 16980599019) (lf 7748479264659274694668) (lf 16980599019) (lf 16980599019))) (node (node (lf 26939175837705) (lf 1116999922857476160) (lf 26939175837705) (lf 26939175837705)) (node (lf 9076653869361651826838) (lf 9150449853951027707962) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 778327) (lf 891813887665029176) (lf 778327) (lf 778327)) (node (lf 17249050817) (lf 7453331363877431509012) (lf 17249050817) (lf 17249050817))) (node (node (lf 14698127515) (lf 7084387473004291375120) (lf 14698127515) (lf 14698127515)) (node (lf 1564859) (lf 9298239993616737894484) (lf 1564859) (lf 1564859)) (node (lf 16846266603) (lf 1098993765584724050) (lf 16846266603) (lf 16846266603)) (node (lf 3244337) (lf 909828284765110320) (lf 3244337) (lf 3244337))) (node (node (lf 12953329809) (lf 8855392004271011168284) (lf 12953329809) (lf 12953329809)) (node (lf 1053962173196812426) (lf 860288693293219852) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16577880243) (lf 6936804508817045258248) (lf 16577880243) (lf 16577880243)) (node (lf 3318163) (lf 9002893916859104002108) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740061023700435124228) (lf 107214597963816) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 1466419) (lf 7600923345159537033262) (lf 1466419) (lf 1466419)) (node (lf 118211661586583) (lf 1004410480452206634) (lf 118211661586583) (lf 118211661586583)) (node (lf 139105067245805) (lf 8707908114877520871436) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 5570453523) (lf 1080981571400237142) (lf 5570453523) (lf 5570453523)) (node (lf 136902151184567) (lf 8043708263219759530048) (lf 136902151184567) (lf 136902151184567)) (node (lf 1925351) (lf 1004410481660166204) (lf 1925351) (lf 1925351)) (node (lf 3326211) (lf 7748542319452104507412) (lf 3326211) (lf 3326211))) (node (node (lf 86322065875085) (lf 9150539902853831098384) (lf 86322065875085) (lf 86322065875085)) (node (lf 1153027620231119008) (lf 9298240000213807661152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13429788193594314408036) (lf 7231754255613330292744) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3350935) (lf 1062957271447273520) (lf 3350935) (lf 3350935))) (node (node (lf 126456052433063) (lf 954858784151683112) (lf 126456052433063) (lf 126456052433063)) (node (lf 16040714443) (lf 1044940126306500620) (lf 16040714443) (lf 16040714443)) (node (lf 136905641320661) (lf 7748515291257270468616) (lf 136905641320661) (lf 136905641320661)) (node (lf 3260777) (lf 8707809066472044118084) (lf 3260777) (lf 3260777)))) (node (node (node (lf 13624500363) (lf 1008913530592428078) (lf 13624500363) (lf 13624500363)) (node (lf 1548467) (lf 9150539919346505515054) (lf 1548467) (lf 1548467)) (node (lf 1794139) (lf 122608834625584) (lf 1794139) (lf 1794139)) (node (lf 909407) (lf 7748398204264028389396) (lf 909407) (lf 909407))) (node (node (lf 46731190509573) (lf 702640709391581200) (lf 46731190509573) (lf 46731190509573)) (node (lf 35738222026781) (lf 8855419045659984740416) (lf 35738222026781) (lf 35738222026781)) (node (lf 7449927751) (lf 1004418178778546244) (lf 7449927751) (lf 7449927751)) (node (lf 3522833) (lf 9002812839971183280166) (lf 3522833) (lf 3522833))) (node (node (lf 188431) (lf 864776894657396764) (lf 188431) (lf 188431)) (node (lf 12027736550504854511682) (lf 860288693024784392) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943823) (lf 9002677715489687502856) (lf 16040943823) (lf 16040943823)) (node (lf 3227975) (lf 7748479285549995622450) (lf 3227975) (lf 3227975))) (node (node (lf 10920940896786848227336) (lf 927843783054671912) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 50033618231379) (lf 1004400583371014164) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712130775) (lf 6272559594774731063308) (lf 16712130775) (lf 16712130775)) (lf 3309941))))) (node (node (node (node (node (lf 155653) (lf 3449251) (lf 155653) (lf 155653)) (node (lf 11745452171) (lf 1116994970222805032) (lf 11745452171) (lf 11745452171)) (node (lf 102158438002440724053245970) (lf 1004406080929234964) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16577781943) (lf 7231790286609372577804) (lf 16577781943) (lf 16577781943))) (node (node (lf 1946296333) (lf 927848737836482614) (lf 1946296333) (lf 1946296333)) (node (lf 1548473) (lf 9298122879135705120814) (lf 1548473) (lf 1548473)) (node (lf 14698569931) (lf 127558314950704) (lf 14698569931) (lf 14698569931)) (node (lf 2105567) (lf 828743699055116308) (lf 2105567) (lf 2105567))) (node (node (lf 116558702747794) (lf 7895909104260166680592) (lf 116558702747794) (lf 116558702747794)) (node (lf 1423205656064114716) (lf 9298167925027583557696) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 15638257831) (lf 1062972120760156228) (lf 15638257831) (lf 15638257831)) (node (lf 3424537) (lf 8707691956389057855526) (lf 3424537) (lf 3424537))) (node (node (lf 1319055) (lf 1116978477548240924) (lf 1319055) (lf 1319055)) (node (lf 14430101703) (lf 882810539452432392) (lf 14430101703) (lf 14430101703)) (node (lf 8855513644349823500462) (lf 8707610875103090622472) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3244363) (lf 7748515314347014651954) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1409359877) (lf 878287698908119056) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 981901273039798312) (lf 1433647) (lf 1433647)) (node (lf 8929206034056095482002) (lf 1099000914557960212) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1153058410315284712) (lf 1062926485121531916) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 11745239183) (lf 927848738507571264) (lf 11745239183) (lf 11745239183)) (node (lf 93696104730989123407757334) (lf 8265096208204882935862) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 16980385949) (lf 1044940128856637490) (lf 16980385949) (lf 16980385949)) (node (lf 8658067553) (lf 9002812830075578630164) (lf 8658067553) (lf 8658067553))) (node (node (lf 466965) (lf 6862972500923845558288) (lf 466965) (lf 466965)) (node (lf 16980123837) (lf 9298276019115222040654) (lf 16980123837) (lf 16980123837)) (node (lf 13282196226605860028456) (lf 1044946177043005514) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3424553) (lf 828760191729549360) (lf 3424553) (lf 3424553))) (node (node (lf 4362346525) (lf 7600923335263932383260) (lf 4362346525) (lf 4362346525)) (node (lf 1663051) (lf 1004384090159480844) (lf 1663051) (lf 1663051)) (node (lf 1990771) (lf 1062924286098276360) (lf 1990771) (lf 1990771)) (node (lf 3342675) (lf 9002893914660080746552) (lf 3342675) (lf 3342675)))) (node (node (node (lf 13355835527) (lf 878307490923020316) (lf 13355835527) (lf 13355835527)) (node (lf 26941189333009) (lf 1135039055815114792) (lf 26941189333009) (lf 26941189333009)) (node (lf 117112149942421) (lf 1062972118746890278) (lf 117112149942421) (lf 117112149942421)) (node (lf 16846250203) (lf 9002893890470824935436) (lf 16846250203) (lf 16846250203))) (node (node (lf 10035244966473436856328) (lf 1080977173353726030) (lf 10035244966473436856328) (lf 10035244966473436856328)) (node (lf 66524816023607) (lf 9150539925943575281722) (lf 66524816023607) (lf 66524816023607)) (node (lf 1827023) (lf 945857083193573432) (lf 1827023) (lf 1827023)) (node (lf 17248952513) (lf 7305793440084505690132) (lf 17248952513) (lf 17248952513))) (node (node (lf 14698373275) (lf 9297996761853464100880) (lf 14698373275) (lf 14698373275)) (node (lf 96716463925156082222497824) (lf 8855446079352376918102) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (node (lf 16846250187) (lf 1099005860212703327) (lf 16846250187) (lf 16846250187)) (node (lf 3424567) (lf 882808885621522480) (lf 3424567) (lf 3424567))) (node (node (lf 352291) (lf 9150548916650155622428) (lf 352291) (lf 352291)) (node (lf 7315431437) (lf 1004406080392364044) (lf 7315431437) (lf 7315431437)) (node (lf 2007157) (lf 8560117987306438590472) (lf 2007157) (lf 2007157)) (node (lf 3490145) (lf 9002956967253887303740) (lf 3490145) (lf 3490145)))) (node (node (node (lf 2885787659) (lf 113262784528424) (lf 2885787659) (lf 2885787659)) (node (lf 16308953267) (lf 8855301942174068244526) (lf 16308953267) (lf 16308953267)) (node (lf 9076798001593970114710) (lf 1098983323848310826) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 17249050861) (lf 6936723450620822208532) (lf 17249050861) (lf 17249050861))) (node (node (lf 12013723795) (lf 1117012567442522202) (lf 12013723795) (lf 12013723795)) (node (lf 33539064422427) (lf 7896161332227578953792) (lf 33539064422427) (lf 33539064422427)) (node (lf 1990851) (lf 1062954528037240892) (lf 1990851) (lf 1990851)) (node (lf 3211529) (lf 8707809040083765051412) (lf 3211529) (lf 3211529))) (node (node (lf 10805813397) (lf 9298122862643030704144) (lf 10805813397) (lf 10805813397)) (node (lf 680003) (lf 127558314950719) (lf 680003) (lf 680003)) (node (lf 1957999) (lf 8707493781512778776584) (lf 1957999) (lf 1957999)) (node (lf 3506497) (lf 1062960569982206000) (lf 3506497) (lf 3506497))) (node (node (lf 26940786663433) (lf 1116988373152940072) (lf 26940786663433) (lf 26940786663433)) (node (lf 1843407) (lf 1098983321835044876) (lf 1843407) (lf 1843407)) (node (lf 139104933028053) (lf 8707754990291166740488) (lf 139104933028053) (lf 139104933028053)) (node (lf 3285391) (lf 8707773038774536716358) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 155655) (lf 3375485) (lf 155655) (lf 155655)) (node (lf 15771984011) (lf 963875879145439272) (lf 15771984011) (lf 15771984011)) (node (lf 133605092925651) (lf 891794096455729172) (lf 133605092925651) (lf 133605092925651)) (node (lf 66528440393785) (lf 8559955859918876213260) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 9731940491) (lf 1080971125167358006) (lf 9731940491) (lf 9731940491)) (node (lf 16443187349) (lf 9150666020136072118318) (lf 16443187349) (lf 16443187349)) (node (lf 14698504347) (lf 134148203995184) (lf 14698504347) (lf 14698504347)) (node (lf 2056415) (lf 945837291111579668) (lf 2056415) (lf 2056415))) (node (node (lf 5838921751) (lf 9297861653864642740240) (lf 5838921751) (lf 5838921751)) (node (lf 106115557187741) (lf 7896161339924160348238) (lf 106115557187741) (lf 106115557187741)) (node (lf 16577781927) (lf 909835982755938374) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 828755793683021866) (lf 3490077) (lf 3490077))) (node (node (lf 1269903) (lf 7600842270470639566876) (lf 1269903) (lf 1269903)) (node (lf 14430036103) (lf 1004411577682149384) (lf 14430036103) (lf 14430036103)) (node (lf 13577312605488510992432) (lf 7231889363602151653384) (lf 13577312605488510992432) (lf 13577312605488510992432)) (node (lf 3375437) (lf 8560235103986494619698) (lf 3375437) (lf 3375437)))) (node (node (node (lf 4630683653) (lf 878304191582781456) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 1135023662652096552) (lf 61026184060967) (lf 61026184060967)) (node (lf 5704933397) (lf 860285396503117862) (lf 5704933397) (lf 5704933397)) (node (lf 1153058410315186360) (lf 6936804511016068513804) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 11745222791) (lf 981891934036115520) (lf 11745222791) (lf 11745222791)) (node (lf 100617327796375) (lf 9150593966940080570422) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266031145116) (lf 1098983324385181746) (lf 1135030266031145116) (lf 1135030266031145116)) (node (lf 8658034753) (lf 7453313349478921994260) (lf 8658034753) (lf 8658034753))) (node (node (lf 1269787) (lf 7895990169053459496976) (lf 1269787) (lf 1269787)) (node (lf 16980091037) (lf 9150548947436481200212) (lf 16980091037) (lf 16980091037)) (node (lf 16712081641) (lf 1062960569982378058) (lf 16712081641) (lf 16712081641)) (node (lf 3244331) (lf 945853783786012720) (lf 3244331) (lf 3244331))) (node (node (lf 794657) (lf 8265006121918684200988) (lf 794657) (lf 794657)) (node (lf 58829979639883) (lf 765688908842614796) (lf 58829979639883) (lf 58829979639883)) (node (lf 8255332403) (lf 7231925392399170682888) (lf 8255332403) (lf 8255332403)) (node (lf 3293529) (lf 9002956965054864048184) (lf 3293529) (lf 3293529)))) (node (node (node (lf 7305658333200028598407) (lf 981891931620196380) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 62125695688721) (lf 7822239238048180518958) (lf 62125695688721) (lf 62125695688721)) (node (lf 16443416725) (lf 105014769352746) (lf 16443416725) (lf 16443416725)) (node (lf 2072701) (lf 7748542315054057996300) (lf 2072701) (lf 2072701))) (node (node (lf 10805715085) (lf 981901280086278228) (lf 10805715085) (lf 10805715085)) (node (lf 4362543145) (lf 8855446063959214129210) (lf 4362543145) (lf 4362543145)) (node (lf 1843361) (lf 1062954527768805432) (lf 1843361) (lf 1843361)) (node (lf 3187075) (lf 8707745989688981749780) (lf 3187075) (lf 3187075))) (node (node (lf 18143888187405) (lf 8043645186436697161744) (lf 18143888187405) (lf 18143888187405)) (node (lf 96718788228421268019740704) (lf 9298239994716249522262) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1941613) (lf 1099008066416705644) (lf 1941613) (lf 1941613)) (node (lf 3359035) (lf 1044938474622779440) (lf 3359035) (lf 3359035))) (node (node (lf 88859811084653856798556166) (lf 9298167905236374257692) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 182526178525196) (lf 891789698409218060) (lf 182526178525196) (lf 182526178525196)) (node (lf 112434676557187077582389332) (lf 7305757404690416893960) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (node (lf 3195235) (lf 8707755023276515573828) (lf 3195235) (lf 3195235)))) (node (node (node (lf 9597722763) (lf 136352529055784) (lf 9597722763) (lf 9597722763)) (node (lf 133602945163411) (lf 8265069182209072152622) (lf 133602945163411) (lf 133602945163411)) (node (lf 794711) (lf 122607894986800) (lf 794711) (lf 794711)) (node (lf 9445872513900345131196) (lf 765693303735009300) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 14161436819) (lf 1080987068958376032) (lf 14161436819) (lf 14161436819)) (node (lf 94905178124558541550600218) (lf 9298113881832055013440) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 7047258181) (lf 891820491177246788) (lf 7047258181) (lf 7047258181)) (node (lf 3244301) (lf 9003074038853966594068) (lf 3244301) (lf 3244301))) (node (node (lf 12684861589) (lf 9298167898639304491024) (lf 12684861589) (lf 12684861589)) (node (lf 1728707) (lf 1004384089891045384) (lf 1728707) (lf 1728707)) (node (lf 7584210991) (lf 6789068426640514777096) (lf 7584210991) (lf 7584210991)) (node (lf 3195205) (lf 1062977062656868400) (lf 3195205) (lf 3195205))) (node (node (lf 57727112241161) (lf 927841584031383592) (lf 57727112241161) (lf 57727112241161)) (node (lf 15101190289) (lf 1004393986301149204) (lf 15101190289) (lf 15101190289)) (node (lf 1135043461982863572) (lf 9002920909869565952008) (lf 1135043461982863572) (lf 1135043461982863572)) (node (lf 3482023) (lf 8707908148962381332554) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1138823) (lf 3506557) (lf 1138823) (lf 1138823)) (node (lf 1548459) (lf 1116998268757737512) (lf 1548459) (lf 1548459)) (node (lf 133604958691475) (lf 945837291984273428) (lf 133604958691475) (lf 133604958691475)) (node (lf 8121131065) (lf 8560036924712169029644) (lf 8121131065) (lf 8121131065))) (node (node (lf 1171471) (lf 927848738104918074) (lf 1171471) (lf 1171471)) (node (lf 2007189) (lf 7822284278442500816950) (lf 2007189) (lf 2007189)) (node (lf 15101288661) (lf 860290894866645042) (lf 15101288661) (lf 15101288661)) (node (lf 2023615) (lf 6789203541226405904404) (lf 2023615) (lf 2023615))) (node (node (lf 14429642887) (lf 864770297587630096) (lf 14429642887) (lf 14429642887)) (node (lf 16980091067) (lf 9298113889528636407886) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642343) (lf 1044943972181205062) (lf 66528037642343) (lf 66528037642343)) (node (lf 3440927) (lf 1044928579018031146) (lf 3440927) (lf 3440927))) (node (node (lf 1564823) (lf 9150368772665060474908) (lf 1564823) (lf 1564823)) (node (lf 15637995717) (lf 1004418174752014344) (lf 15637995717) (lf 15637995717)) (node (lf 132507192107241) (lf 801715503818473480) (lf 132507192107241) (lf 132507192107241)) (node (lf 3408207) (lf 7453331383668640809016) (lf 3408207) (lf 3408207)))) (node (node (node (lf 2617368583) (lf 963877532305375248) (lf 2617368583) (lf 2617368583)) (node (lf 131403384971431) (lf 1135024762163740712) (lf 131403384971431) (lf 131403384971431)) (node (lf 7852433477) (lf 860290894061338662) (lf 7852433477) (lf 7852433477)) (node (lf 8389615675) (lf 8560117989505461846028) (lf 8389615675) (lf 8389615675))) (node (node (lf 1187857) (lf 1080971125838446656) (lf 1187857) (lf 1187857)) (node (lf 7010591510958326464662) (lf 8043645209526441345082) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1826911) (lf 882806688410271800) (lf 1826911) (lf 1826911)) (node (lf 17249050873) (lf 9002839851673342902292) (lf 17249050873) (lf 17249050873))) (node (node (lf 10537361555) (lf 9150368766067990708240) (lf 10537361555) (lf 10537361555)) (node (lf 516151) (lf 9150593983432754987092) (lf 516151) (lf 516151)) (node (lf 7315742763) (lf 1044957723190165586) (lf 7315742763) (lf 7315742763)) (node (lf 3359023) (lf 846777889042399280) (lf 3359023) (lf 3359023))) (node (node (lf 10805813393) (lf 8265069172313467502620) (lf 10805813393) (lf 10805813393)) (node (lf 1053962173398212802) (lf 860285394758287372) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16443662547) (lf 8560090965708674318344) (lf 16443662547) (lf 16443662547)) (node (lf 3473755) (lf 7453367414664683094076) (lf 3473755) (lf 3473755)))) (node (node (node (lf 1140924421) (lf 1116999920441557020) (lf 1140924421) (lf 1140924421)) (node (lf 62126769446929) (lf 8264979110216524578862) (lf 62126769446929) (lf 62126769446929)) (node (lf 5839151175) (lf 860290894329774122) (lf 5839151175) (lf 5839151175)) (node (lf 14020102025499227619388) (lf 8560235083095773691916) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 3422724115) (lf 1135023667417153620) (lf 3422724115) (lf 3422724115)) (node (lf 11511308769138242404392) (lf 9298276008120105762874) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 942183) (lf 1099000916973879352) (lf 942183) (lf 942183)) (node (lf 3285391) (lf 8560181044298291658772) (lf 3285391) (lf 3285391))) (node (node (lf 10478020867438799962132) (lf 9298023783451228373008) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 1153027620231151800) (lf 9298167939321234718810) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 68727060930661) (lf 6567671468958578475016) (lf 68727060930661) (lf 68727060930661)) (node (lf 3178813) (lf 909834881834975280) (lf 3178813) (lf 3178813))) (node (node (lf 127005338427527) (lf 819750793317302312) (lf 127005338427527) (lf 127005338427527)) (node (lf 12322920488879339945998) (lf 909804096918732812) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 13724936101522781798484) (lf 8707709954294892953608) (lf 13724936101522781798484) (lf 13724936101522781798484)) (node (lf 3178857) (lf 8707773037675025088580) (lf 3178857) (lf 3178857)))) (node (node (node (lf 11476787339) (lf 954870335063883822) (lf 11476787339) (lf 11476787339)) (node (lf 1515699) (lf 7896161322331974303790) (lf 1515699) (lf 1515699)) (node (lf 991317) (lf 107758515421232) (lf 991317) (lf 991317)) (node (lf 1007727) (lf 7231889370199221420052) (lf 1007727) (lf 1007727))) (node (node (lf 46731190509587) (lf 1117024662070427760) (lf 46731190509587) (lf 46731190509587)) (node (lf 9224227824150619963546) (lf 9150548936441364922432) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1892455) (lf 909834883244310596) (lf 1892455) (lf 1892455)) (node (lf 3408145) (lf 1044926379994775590) (lf 3408145) (lf 3408145))) (node (node (lf 778273) (lf 783712100156768284) (lf 778273) (lf 778273)) (node (lf 14228693186) (lf 122604673695752) (lf 14228693186) (lf 14228693186)) (node (lf 16175194343) (lf 7748299118475156291592) (lf 16175194343) (lf 16175194343)) (node (lf 3342661) (lf 7231952437086679138354) (lf 3342661) (lf 3342661))) (node (node (lf 57728185999369) (lf 1116992771199516712) (lf 57728185999369) (lf 57728185999369)) (node (lf 1974417) (lf 81370236190740) (lf 1974417) (lf 1974417)) (node (lf 7986667575) (lf 8707908112678497615880) (lf 7986667575) (lf 7986667575)) (node (lf 3195253) (lf 9003074085033454960744) (lf 3195253) (lf 3195253))))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 1548429) (lf 1080977167783411752) (lf 1548429) (lf 1548429)) (node (lf 8929206034056162730178) (lf 1062954525352886292) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 136905775456441) (lf 846753699786522636) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 5301739535) (lf 1008913531397734458) (lf 5301739535) (lf 5301739535)) (node (lf 31339772796951) (lf 9150449851752004452406) (lf 31339772796951) (lf 31339772796951)) (node (lf 14698586269) (lf 882803389875388466) (lf 14698586269) (lf 14698586269)) (node (lf 9445859000902036996286) (lf 7453286327881157722132) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 3825393673) (lf 1008885487810969616) (lf 3825393673) (lf 3825393673)) (node (lf 1581245) (lf 8265123242996786741326) (lf 1581245) (lf 1581245)) (node (lf 108807751488355205487820840) (lf 1098987168514957382) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3162407) (lf 9002812842170206535722) (lf 3162407) (lf 3162407))) (node (node (lf 8191210140627507527822) (lf 7822257242551085383708) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 1908933) (lf 1098953083654496264) (lf 1908933) (lf 1908933)) (node (lf 16175177961) (lf 891787497708060680) (lf 16175177961) (lf 16175177961)) (node (lf 3162451) (lf 7453367412465659838520) (lf 3162451) (lf 3162451)))) (node (node (node (lf 10134560903) (lf 1116999919636250640) (lf 10134560903) (lf 10134560903)) (node (lf 1071961176664260750) (lf 1080987063388209192) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14295916741) (lf 1004413778718703654) (lf 14295916741) (lf 14295916741)) (node (lf 16980599003) (lf 8560136003903971360780) (lf 16980599003) (lf 16980599003))) (node (node (lf 10035172900632860393480) (lf 1135014321366990912) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 9076653868811560468630) (lf 9298023806540972556346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 778319) (lf 1004411580903374904) (lf 778319) (lf 778319)) (node (lf 17249018097) (lf 7748479269057321205780) (lf 17249018097) (lf 17249018097))) (node (node (lf 12550627475) (lf 7822257235954015617040) (lf 12550627475) (lf 12550627475)) (node (lf 1564855) (lf 9298276022413756923988) (lf 1564855) (lf 1564855)) (node (lf 15906726091) (lf 1099000918718709842) (lf 15906726091) (lf 15906726091)) (node (lf 3162419) (lf 945857082320945200) (lf 3162419) (lf 3162419))) (node (node (lf 15100813457) (lf 9150539909450900865052) (lf 15100813457) (lf 15100813457)) (node (lf 8634058124478159274122) (lf 828739303625916428) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846315731) (lf 7231952413996934955016) (lf 16846315731) (lf 16846315731)) (node (lf 3375457) (lf 7453376421863937851452) (lf 3375457) (lf 3375457)))) (node (node (node (lf 9731907719) (lf 107214866432040) (lf 9731907719) (lf 9731907719)) (node (lf 11289920813158002606098) (lf 7822284274044454305838) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1108007568553951430) (lf 1004411579963850794) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 16980599029) (lf 9003056020057410568204) (lf 16980599029) (lf 16980599029))) (node (node (lf 10134659219) (lf 1117010368419266646) (lf 10134659219) (lf 10134659219)) (node (lf 16711688377) (lf 8265069192104676802624) (lf 16711688377) (lf 16711688377)) (node (lf 1990887) (lf 1004411581171810364) (lf 1990887) (lf 1990887)) (node (lf 3350935) (lf 8560199058696801173524) (lf 3350935) (lf 3350935))) (node (node (lf 10537361557) (lf 9298113855443775946768) (lf 10537361557) (lf 10537361557)) (node (lf 1597507) (lf 9298276029010826690656) (lf 1597507) (lf 1597507)) (node (lf 16175177963) (lf 7305541231908302716936) (lf 16175177963) (lf 16175177963)) (node (lf 3375425) (lf 1098986069003108400) (lf 3375425) (lf 3375425))) (node (node (lf 126455515504774) (lf 963865983540641832) (lf 126455515504774) (lf 126455515504774)) (node (lf 13893197967) (lf 1044912086343999500) (lf 13893197967) (lf 13893197967)) (node (lf 16712114419) (lf 8560172030501967134728) (lf 16712114419) (lf 16712114419)) (node (lf 3309929) (lf 9002956971651933814852) (lf 3309929) (lf 3309929)))) (node (node (node (lf 7453250302387237781643) (lf 1080971124630487086) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 16443220147) (lf 9298113871936450363438) (lf 16443220147) (lf 16443220147)) (node (lf 12765696389844703002698) (lf 111055640977456) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 115457138689183988937637950) (lf 8560054943508725055508) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 10182981046450943836164) (lf 6420169578360718196752) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 68723839311931) (lf 9150566950839874437184) (lf 68723839311931) (lf 68723839311931)) (node (lf 6912794663) (lf 1044942872669577284) (lf 6912794663) (lf 6912794663)) (node (lf 3178773) (lf 6936804525309719674918) (lf 3178773) (lf 3178773))) (node (node (lf 778255) (lf 927827290380107804) (lf 778255) (lf 778255)) (node (lf 12027664488512300269574) (lf 828737104602660872) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16040943791) (lf 747672308155727880) (lf 16040943791) (lf 16040943791)) (node (lf 3260743) (lf 8560136024794692288562) (lf 3260743) (lf 3260743))) (node (node (lf 1400875) (lf 954865381221548072) (lf 1400875) (lf 1400875)) (node (lf 63227757764691) (lf 860288693830090772) (lf 63227757764691) (lf 63227757764691)) (node (lf 16712130743) (lf 666609713886167052) (lf 16712130743) (lf 16712130743)) (lf 3342709))))) (node (node (node (node (node (lf 286725) (lf 3539321) (lf 286725) (lf 286725)) (node (lf 15772016811) (lf 1135009369000722472) (lf 15772016811) (lf 15772016811)) (node (lf 102158438020455122562727954) (lf 882810540257738772) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577650871) (lf 7305577262904345001996) (lf 16577650871) (lf 16577650871))) (node (node (lf 1946263557) (lf 954870335600754742) (lf 1946263557) (lf 1946263557)) (node (lf 12685090965) (lf 8855446057362144362542) (lf 12685090965) (lf 12685090965)) (node (lf 16846119123) (lf 129755190755376) (lf 16846119123) (lf 16846119123)) (node (lf 2105535) (lf 846758097833033748) (lf 2105535) (lf 2105535))) (node (node (lf 1237015) (lf 8264843985735028801552) (lf 1237015) (lf 1237015)) (node (lf 1423205656265465884) (lf 9150666030031676768320) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 16040911047) (lf 1098986074036666436) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 8560172046994641551398) (lf 3375389) (lf 3375389))) (node (node (lf 1564833) (lf 1134992876326158364) (lf 1564833) (lf 1564833)) (node (lf 15503843527) (lf 882780300131205128) (lf 15503843527) (lf 15503843527)) (node (lf 1974385) (lf 765686706665242632) (lf 1974385) (lf 1974385)) (node (lf 3260747) (lf 8560172053591711318066) (lf 3260747) (lf 3260747)))) (node (node (node (lf 4630585349) (lf 107212047712272) (lf 4630585349) (lf 4630585349)) (node (lf 26941189349415) (lf 1008922871206674472) (lf 26941189349415) (lf 26941189349415)) (node (lf 1744981) (lf 860280998456541222) (lf 1744981) (lf 1744981)) (node (lf 9445854497302812360888) (lf 1098955282677366796) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 13892722831) (lf 954870336271843392) (lf 13892722831) (lf 13892722831)) (node (lf 101717107957927) (lf 9150539923744552026166) (lf 101717107957927) (lf 101717107957927)) (node (lf 16980287645) (lf 1044957721042681906) (lf 16980287645) (lf 16980287645)) (node (lf 8658067521) (lf 6936804515414115024916) (lf 8658067521) (lf 8658067521))) (node (node (lf 466977) (lf 7084333429808762830864) (lf 466977) (lf 466977)) (node (lf 139101174472861) (lf 8043744303011894837332) (lf 139101174472861) (lf 139101174472861)) (node (lf 136905372803303) (lf 1044946171204460618) (lf 136905372803303) (lf 136905372803303)) (node (lf 3506473) (lf 846774590507466800) (lf 3506473) (lf 3506473))) (node (node (lf 6509830173) (lf 7822284264148849655836) (lf 6509830173) (lf 6509830173)) (node (lf 6107553867) (lf 860278797688422412) (lf 6107553867) (lf 6107553867)) (node (lf 8255348851) (lf 1098953083654111240) (lf 8255348851) (lf 8255348851)) (node (lf 3178841) (lf 8560199078488010473528) (lf 3178841) (lf 3178841)))) (node (node (node (lf 11208417415) (lf 927848736091652124) (lf 11208417415) (lf 11208417415)) (node (lf 62125695688745) (lf 1135043453861691432) (lf 62125695688745) (lf 62125695688745)) (node (lf 134704470319253) (lf 1098983323579875366) (lf 134704470319253) (lf 134704470319253)) (node (lf 16846250171) (lf 7453376395475658784780) (lf 16846250171) (lf 16846250171))) (node (node (lf 9731956877) (lf 1117005970372755534) (lf 9731956877) (lf 9731956877)) (node (lf 3825655849) (lf 9298113878533520130106) (lf 3825655849) (lf 3825655849)) (node (lf 1843297) (lf 1004418177973239864) (lf 1843297) (lf 1843297)) (node (lf 17248821441) (lf 7453367392674450538516) (lf 17248821441) (lf 17248821441))) (node (node (lf 8043618171440365453450) (lf 7600923328666862616592) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788228421268288241712) (lf 9150593984532266614870) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16846250155) (lf 1099005867393450088) (lf 16846250155) (lf 16846250155)) (node (lf 3473719) (lf 891816085010481200) (lf 3473719) (lf 3473719))) (node (node (lf 417827) (lf 8265123215508996046876) (lf 417827) (lf 417827)) (node (lf 182526178574404) (lf 882810539720867852) (lf 182526178574404) (lf 182526178574404)) (node (lf 68727329415253) (lf 8707691939896383438856) (lf 68727329415253) (lf 68727329415253)) (node (lf 3514795) (lf 8707908141265799938108) (lf 3514795) (lf 3514795)))) (node (node (node (lf 5033271307) (lf 117660831105064) (lf 5033271307) (lf 5033271307)) (node (lf 12550824083) (lf 9150449847353957941294) (lf 12550824083) (lf 12550824083)) (node (lf 6510272597) (lf 1098971775352168490) (lf 6510272597) (lf 6510272597)) (node (lf 16980549869) (lf 7231871355800711905300) (lf 16980549869) (lf 16980549869))) (node (node (lf 14161207443) (lf 1135026965952036954) (lf 14161207443) (lf 14161207443)) (node (lf 32439015923739) (lf 8265096213702441074752) (lf 32439015923739) (lf 32439015923739)) (node (lf 133056612319426) (lf 1098983325056270396) (lf 133056612319426) (lf 133056612319426)) (node (lf 3227913) (lf 9002956945263654748180) (lf 3227913) (lf 3227913))) (node (node (lf 10805813389) (lf 8265123208911926280208) (lf 10805813389) (lf 10805813389)) (node (lf 1614019) (lf 860264503768612872) (lf 1614019) (lf 1614019)) (node (lf 7584211051) (lf 9002641686692668473352) (lf 7584211051) (lf 7584211051)) (node (lf 3522881) (lf 1098989367538040880) (lf 3522881) (lf 3522881))) (node (node (lf 57727649128487) (lf 1135002771930857512) (lf 57727649128487) (lf 57727649128487)) (node (lf 1974479) (lf 1098955282677751820) (lf 1974479) (lf 1974479)) (node (lf 16980582645) (lf 9002902895471056437256) (lf 16980582645) (lf 16980582645)) (node (lf 3375473) (lf 8560235117180634153034) (lf 3375473) (lf 3375473))))) (node (node (node (node (lf 155659) (lf 3391869) (lf 155659) (lf 155659)) (node (lf 129205167055019) (lf 981890277923356712) (lf 129205167055019) (lf 129205167055019)) (node (lf 118211795902611) (lf 1004411578487455764) (lf 118211795902611) (lf 118211795902611)) (node (lf 70926621122617) (lf 8707529812508821061644) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10537246859) (lf 1116999922186387510) (lf 10537246859) (lf 10537246859)) (node (lf 1548437) (lf 9298239972726016966702) (lf 1548437) (lf 1548437)) (node (lf 16846119067) (lf 134155384815664) (lf 16846119067) (lf 16846119067)) (node (lf 2056383) (lf 1044916484390125588) (lf 2056383) (lf 2056383))) (node (node (lf 12282159251) (lf 783705503087001616) (lf 12282159251) (lf 12282159251)) (node (lf 139101174472891) (lf 8265096221399022469198) (lf 139101174472891) (lf 139101174472891)) (node (lf 15503777959) (lf 1004413780866187334) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 882798990016774186) (lf 3522845) (lf 3522845))) (node (node (lf 1564827) (lf 7822203199355556839452) (lf 1564827) (lf 1564827)) (node (lf 15503777927) (lf 909801897895477256) (lf 15503777927) (lf 15503777927)) (node (lf 13577380161132323242032) (lf 8560054936911655288840) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3391821) (lf 9003056040948131495986) (lf 3391821) (lf 3391821)))) (node (node (node (lf 1105927) (lf 878307490117713936) (lf 1105927) (lf 1105927)) (node (lf 25841409253391) (lf 1008923970718318632) (lf 25841409253391) (lf 25841409253391)) (node (lf 64327135158341) (lf 1004400584578973734) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153058410180968632) (lf 7231952416195958210572) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 13892706439) (lf 1008913531800387648) (lf 13892706439) (lf 13892706439)) (node (lf 135801968418983) (lf 9150666024534118629430) (lf 135801968418983) (lf 135801968418983)) (node (lf 138553499271324) (lf 1099000916571226162) (lf 138553499271324) (lf 138553499271324)) (node (lf 8657969249) (lf 7748461254658811691028) (lf 8657969249) (lf 8657969249))) (node (node (lf 3959660571) (lf 8043564121643404345360) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 8265123246295321624660) (lf 1564735) (lf 1564735)) (node (lf 136355549880550) (lf 1098989367538212938) (lf 136355549880550) (lf 136355549880550)) (node (lf 3260715) (lf 1044932977064558640) (lf 3260715) (lf 3260715))) (node (node (lf 4362346513) (lf 8855301932278463594524) (lf 4362346513) (lf 4362346513)) (node (lf 99740291233317385788735498) (lf 105012756086796) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7718199347) (lf 7305712368694143107080) (lf 7718199347) (lf 7718199347)) (node (lf 3359067) (lf 8707908139066776682552) (lf 3359067) (lf 3359067)))) (node (node (node (lf 1122313) (lf 1008892084880695324) (lf 1122313) (lf 1122313)) (node (lf 35737416572945) (lf 9297978763947629002798) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470204565) (lf 93464864096298) (lf 134704470204565) (lf 134704470204565)) (node (lf 70926889558125) (lf 8560199054298754662412) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10805715081) (lf 1008922877850550356) (lf 10805715081) (lf 10805715081)) (node (lf 66524816023593) (lf 9150593969139103825978) (lf 66524816023593) (lf 66524816023593)) (node (lf 843877) (lf 1062950674377728056) (lf 843877) (lf 843877)) (node (lf 3195139) (lf 9002893894868871446548) (lf 3195139) (lf 3195139))) (node (node (lf 33537050976269) (lf 8265006115321614434320) (lf 33537050976269) (lf 33537050976269)) (node (lf 106115557171361) (lf 9298276023513268551766) (lf 106115557171361) (lf 106115557171361)) (node (lf 68727060930667) (lf 5460866824533992112136) (lf 68727060930667) (lf 68727060930667)) (node (lf 3391803) (lf 1062952873400696880) (lf 3391803) (lf 3391803))) (node (node (lf 88859811120682653817520134) (lf 9150666010240467468316) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1695823) (lf 1004411577950584844) (lf 1695823) (lf 1695823)) (node (lf 13724936103172250681444) (lf 7453331357280361742344) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3260771) (lf 9002902928456405270596) (lf 3260771) (lf 3260771)))) (node (node (node (lf 10403029131) (lf 878301994572759086) (lf 10403029131) (lf 10403029131)) (node (lf 133603213598867) (lf 8855364992568851546158) (lf 133603213598867) (lf 133603213598867)) (node (lf 991319) (lf 105015977410608) (lf 991319) (lf 991319)) (node (lf 1056891) (lf 6567806583544469602324) (lf 1056891) (lf 1056891))) (node (node (lf 7748434236364146507923) (lf 1117015860944044067) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7010609527555859234970) (lf 8043744292016778559552) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 7852630117) (lf 891820484734795844) (lf 7852630117) (lf 7852630117)) (node (lf 3293453) (lf 828753594659766310) (lf 3293453) (lf 3293453))) (node (node (lf 12684861581) (lf 9150666003643397701648) (lf 12684861581) (lf 12684861581)) (node (lf 1613893) (lf 860278797419986952) (lf 1613893) (lf 1613893)) (node (lf 7449960527) (lf 6936642379230459625480) (lf 7449960527) (lf 7449960527)) (node (lf 3227973) (lf 1099005860212703280) (lf 3227973) (lf 3227973))) (node (node (lf 31339370061833) (lf 954863182198259752) (lf 31339370061833) (lf 31339370061833)) (node (lf 16174932113) (lf 860280997248581652) (lf 16174932113) (lf 16174932113)) (node (lf 2023543) (lf 8560235080896750436360) (lf 2023543) (lf 2023543)) (node (lf 3506545) (lf 9003056054142271029322) (lf 3506545) (lf 3506545))))) (node (node (node (node (lf 1204359) (lf 3539325) (lf 1204359) (lf 1204359)) (node (lf 1400973) (lf 1135012667535654952) (lf 1400973) (lf 1400973)) (node (lf 133605361377491) (lf 1004418175557320724) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121032761) (lf 6789167508031340363788) (lf 8121032761) (lf 8121032761))) (node (node (lf 1140973579) (lf 954870335869190202) (lf 1140973579) (lf 1140973579)) (node (lf 1098981675520901268) (lf 8043645207327418089526) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16980386011) (lf 1004406082942500914) (lf 16980386011) (lf 16980386011)) (node (lf 1958111) (lf 6936777493816350752788) (lf 1958111) (lf 1958111))) (node (node (lf 14429905047) (lf 954842291477217296) (lf 14429905047) (lf 14429905047)) (node (lf 12685107357) (lf 8265105228598277226574) (lf 12685107357) (lf 12685107357)) (node (lf 62129454243881) (lf 1044957722384859206) (lf 62129454243881) (lf 62129454243881)) (node (lf 3473695) (lf 1062942977795948586) (lf 3473695) (lf 3473695))) (node (node (lf 1826967) (lf 9297942725255005323292) (lf 1826967) (lf 1826967)) (node (lf 13356277897) (lf 1044909887320743944) (lf 13356277897) (lf 13356277897)) (node (lf 16175194349) (lf 828737101985349640) (lf 16175194349) (lf 16175194349)) (node (lf 3457359) (lf 8560136028093227171896) (lf 3457359) (lf 3457359)))) (node (node (node (lf 4764852231) (lf 981891930814890000) (lf 4764852231) (lf 4764852231)) (node (lf 131403384938639) (lf 1008926169741606952) (lf 131403384938639) (lf 131403384938639)) (node (lf 5704818709) (lf 882796792805621798) (lf 5704818709) (lf 5704818709)) (node (lf 8255135803) (lf 8707691942095406694412) (lf 8255135803) (lf 8255135803))) (node (node (lf 26939175854093) (lf 1116998268757737507) (lf 26939175854093) (lf 26939175854093)) (node (lf 9076653869361651925158) (lf 8265006138411358617658) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 794719) (lf 1004410481391730744) (lf 794719) (lf 794719)) (node (lf 17249050865) (lf 7231970434992514236436) (lf 17249050865) (lf 17249050865))) (node (node (lf 10537361547) (lf 9297942718657935556624) (lf 10537361547) (lf 10537361547)) (node (lf 516143) (lf 9298167936022699835476) (lf 516143) (lf 516143)) (node (lf 7181262891) (lf 1062964968028889170) (lf 7181262891) (lf 7181262891)) (node (lf 3506479) (lf 882806686598234160) (lf 3506479) (lf 3506479))) (node (node (lf 12953329821) (lf 7896161312436369653788) (lf 12953329821) (lf 12953329821)) (node (lf 981897982089117834) (lf 801717705861644300) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16443662515) (lf 8707664918298619166728) (lf 16443662515) (lf 16443662515)) (node (lf 3490139) (lf 7748515319844572790844) (lf 3490139) (lf 3490139)))) (node (node (node (lf 2751537157) (lf 1135014318951071772) (lf 2751537157) (lf 2751537157)) (node (lf 11216124835161333678120) (lf 8855274920576303972398) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 5839151127) (lf 882810541734133802) (lf 5839151127) (lf 5839151127)) (node (lf 14020102025499227553852) (lf 8707809035685718540300) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 5570207763) (lf 981902379597906006) (lf 5570207763) (lf 5570207763)) (node (lf 12953526455) (lf 7822347334334842257472) (lf 12953526455) (lf 12953526455)) (node (lf 942187) (lf 882810542942093372) (lf 942187) (lf 942187)) (node (lf 3293443) (lf 8707754996888236507156) (lf 3293443) (lf 3293443))) (node (node (lf 10478020867438799962124) (lf 7896161305839299887120) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 9445602264933595545760) (lf 9298276025712291807322) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7584194661) (lf 6789032397843495747592) (lf 7584194661) (lf 7584194661)) (node (lf 3277117) (lf 945863679390810160) (lf 3277117) (lf 3277117))) (node (node (lf 127005875298439) (lf 837765192095219752) (lf 127005875298439) (lf 127005875298439)) (node (lf 12322920488879339913230) (lf 945832893937762316) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 13724936103172250566740) (lf 9002857859474782650376) (lf 13724936103172250566740) (lf 13724936103172250566740)) (node (lf 3211625) (lf 9002920942854914785348) (lf 3211625) (lf 3211625)))) (node (node (node (lf 13624270987) (lf 963877534318641198) (lf 13624270987) (lf 13624270987)) (node (lf 12416606357) (lf 8265096203806836424750) (lf 12416606357) (lf 12416606357)) (node (lf 991329) (lf 122608700391472) (lf 991329) (lf 991329)) (node (lf 1007711) (lf 7305676346494193844244) (lf 1007711) (lf 1007711))) (node (node (lf 1946329093) (lf 1135039060579942512) (lf 1946329093) (lf 1946329093)) (node (lf 9224227823600260169882) (lf 9298122889031309770816) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7047274567) (lf 1004413780731969604) (lf 7047274567) (lf 7047274567)) (node (lf 3457297) (lf 1098969576328527910) (lf 3457297) (lf 3457297))) (node (node (lf 221199) (lf 819740897712603164) (lf 221199) (lf 221199)) (node (lf 1630279) (lf 860285394489851912) (lf 1630279) (lf 1630279)) (node (lf 16175194319) (lf 8559955857719852957704) (lf 16175194319) (lf 16175194319)) (node (lf 3162439) (lf 9002839868166017318962) (lf 3162439) (lf 3162439))) (node (node (lf 10920940896786848227366) (lf 1135007169977434152) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 131956429406352) (lf 860285395295158292) (lf 131956429406352) (lf 131956429406352)) (node (lf 16712130803) (lf 9003056017858387312648) (lf 16712130803) (lf 16712130803)) (lf 3228021)))) (node (node (node (node (lf 1597587) (lf 3441023) (lf 1597587) (lf 1597587)) (node (lf 1941693) (lf 1117005965339246632) (lf 1941693) (lf 1941693)) (node (lf 8043744303020015894674) (lf 1062930883168428052) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303956283625) (lf 882782497342357516) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5301985295) (lf 1080971125435793466) (lf 5301985295) (lf 5301985295)) (node (lf 65424767508531) (lf 9298023804341949300790) (lf 65424767508531) (lf 65424767508531)) (node (lf 16980336797) (lf 1004410480989077554) (lf 16980336797) (lf 16980336797)) (node (lf 2105473) (lf 7748434233061047418900) (lf 2105473) (lf 2105473))) (node (node (lf 270357) (lf 1080943082922639376) (lf 270357) (lf 270357)) (node (lf 12953559197) (lf 8855446074954330406990) (lf 12953559197) (lf 12953559197)) (node (lf 13282160193960349040680) (lf 1099000917913403462) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3211559) (lf 7453367404769078444074) (lf 3211559) (lf 3211559))) (node (node (lf 1318945) (lf 8264979100320919928860) (lf 1318945) (lf 1318945)) (node (lf 1613961) (lf 1099000913752653832) (lf 1613961) (lf 1613961)) (node (lf 17248952557) (lf 909801896485978120) (lf 17248952557) (lf 17248952557)) (node (lf 3195219) (lf 7748515317645549535288) (lf 3195219) (lf 3195219)))) (node (node (node (lf 11208302727) (lf 1135014318145765392) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664227982) (lf 1117015860944044072) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 16443416787) (lf 1004418176765280294) (lf 16443416787) (lf 16443416787)) (node (lf 16980598971) (lf 7305793435686459179020) (lf 16980598971) (lf 16980598971))) (node (node (lf 10035244958226898321416) (lf 954876383787122766) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 1515577) (lf 8265069188806141919290) (lf 1515577) (lf 1515577)) (node (lf 1843423) (lf 909828286174543928) (lf 1843423) (lf 1843423)) (node (lf 17249018081) (lf 8560136008302017871892) (lf 17249018081) (lf 17249018081))) (node (node (lf 14698111123) (lf 7896044212248988041232) (lf 14698111123) (lf 14698111123)) (node (lf 1564847) (lf 8265123247394833252438) (lf 1564847) (lf 1564847)) (node (lf 15906726059) (lf 1062977068226936936) (lf 15906726059) (lf 15906726059)) (node (lf 3227955) (lf 1044936275599491120) (lf 3227955) (lf 3227955))) (node (node (lf 15101075617) (lf 9298113862040845713436) (lf 15101075617) (lf 15101075617)) (node (lf 7315480645) (lf 1004403881369075724) (lf 7315480645) (lf 7315480645)) (node (lf 16846315699) (lf 7305739390291907379208) (lf 16846315699) (lf 16846315699)) (node (lf 3408225) (lf 7748542341442337062972) (lf 3408225) (lf 3408225)))) (node (node (node (lf 9664798854) (lf 105557411561507) (lf 9664798854) (lf 9664798854)) (node (lf 11289920815357025861650) (lf 7896071250339426730030) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 999917328870719638) (lf 945849386612178986) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 16980599021) (lf 9003074034455920082956) (lf 16980599021) (lf 16980599021))) (node (node (lf 10403094675) (lf 1135024766928781398) (lf 10403094675) (lf 10403094675)) (node (lf 136352328261814) (lf 8855365002464456196160) (lf 136352328261814) (lf 136352328261814)) (node (lf 1892547) (lf 909830485197799484) (lf 1892547) (lf 1892547)) (node (lf 3482023) (lf 8707773011286746021908) (lf 3482023) (lf 3482023))) (node (node (lf 10537361549) (lf 8265105194513416765456) (lf 10537361549) (lf 10537361549)) (node (lf 565315) (lf 9298276037806919712880) (lf 565315) (lf 565315)) (node (lf 16980484331) (lf 7453115184498247565320) (lf 16980484331) (lf 16980484331)) (node (lf 3408193) (lf 1062958370958917680) (lf 3408193) (lf 3408193))) (node (node (lf 126456052375686) (lf 981880382318559272) (lf 126456052375686) (lf 126456052375686)) (node (lf 16040714439) (lf 1044957718492545036) (lf 16040714439) (lf 16040714439)) (node (lf 139104664576213) (lf 8707745983091911983112) (lf 139104664576213) (lf 139104664576213)) (node (lf 3178861) (lf 8707908145663846449220) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1155085) (lf 1135014320159031342) (lf 1155085) (lf 1155085)) (node (lf 1466517) (lf 8265105211006091182126) (lf 1466517) (lf 1466517)) (node (lf 12765570287405265141786) (lf 111063492804656) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 2105595) (lf 8707628896098669903892) (lf 2105595) (lf 2105595))) (node (node (lf 10537312403) (lf 6862891436130552741904) (lf 10537312403) (lf 10537312403)) (node (lf 68723570860061) (lf 9298140903429819285568) (lf 68723570860061) (lf 68723570860061)) (node (lf 16040927463) (lf 1044957722250641476) (lf 16040927463) (lf 16040927463)) (node (lf 3277077) (lf 7231952430489609371686) (lf 3277077) (lf 3277077))) (node (node (lf 86441664369572614215221262) (lf 954848888546983964) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 12027736546106338197510) (lf 1004403881100640264) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16040911055) (lf 6789149491433807593480) (lf 16040911055) (lf 16040911055)) (node (lf 3293511) (lf 9002857882564526833714) (lf 3293511) (lf 3293511))) (node (node (lf 10994736874783047434250) (lf 981886979388424232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 47834460741651) (lf 828743701672427540) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880279) (lf 6567707499954620760076) (lf 16577880279) (lf 16577880279)) (lf 3252619))))) (node (node (node (node (node (lf 548869) (lf 3187075) (lf 548869) (lf 548869)) (node (lf 12550758539) (lf 927847081589604392) (lf 12550758539) (lf 12550758539)) (node (lf 102158438020456222074355730) (lf 882786897200971796) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9150697582724241866934) (lf 7453151215494289850380) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 9887580933094851559428) (lf 963877534855512118) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1515669) (lf 9150593962542034059310) (lf 1515669) (lf 1515669)) (node (lf 14698569883) (lf 129757338239024) (lf 14698569883) (lf 14698569883)) (node (lf 2056439) (lf 882786895388868628) (lf 2056439) (lf 2056439))) (node (node (lf 450583) (lf 8855139796094808195088) (lf 450583) (lf 450583)) (node (lf 12953559227) (lf 9298239982621621616704) (lf 12953559227) (lf 12953559227)) (node (lf 16040911015) (lf 1098986069003329604) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 9002893904764476096550) (lf 3391773) (lf 3391773))) (node (node (lf 1826977) (lf 6862972507520915324956) (lf 1826977) (lf 1826977)) (node (lf 13893165191) (lf 1004410478170505224) (lf 13893165191) (lf 13893165191)) (node (lf 62129722695729) (lf 6789167505832317108232) (lf 62129722695729) (lf 62129722695729)) (node (lf 3293515) (lf 9002893911361545863218) (lf 3293515) (lf 3293515)))) (node (node (node (lf 1409392645) (lf 878297594512916496) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349391) (lf 1080980466318344232) (lf 26941189349391) (lf 26941189349391)) (node (lf 5704933445) (lf 1004396186532397094) (lf 5704933445) (lf 5704933445)) (node (lf 1153058410315284664) (lf 8560090967907697573900) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 11745222795) (lf 963875879145439267) (lf 11745222795) (lf 11745222795)) (node (lf 101717107859607) (lf 8855401025763917086774) (lf 101717107859607) (lf 101717107859607)) (node (lf 138553499271380) (lf 1062954527366152242) (lf 138553499271380) (lf 138553499271380)) (node (lf 8658034801) (lf 7231952420594004721684) (lf 8658034801) (lf 8658034801))) (node (node (lf 466953) (lf 7600842263873569800208) (lf 466953) (lf 466953)) (node (lf 1548445) (lf 8265105231896812109908) (lf 1548445) (lf 1548445)) (node (lf 16175145191) (lf 1044957722653294666) (lf 16175145191) (lf 16175145191)) (node (lf 3162411) (lf 882803388063301680) (lf 3162411) (lf 3162411))) (node (node (lf 270353) (lf 7896071240443822080028) (lf 270353) (lf 270353)) (node (lf 7181295691) (lf 1004393985764278284) (lf 7181295691) (lf 7181295691)) (node (lf 7852679251) (lf 6789203534629336137736) (lf 7852679251) (lf 7852679251)) (node (lf 3211609) (lf 8707773031077955321912) (lf 3211609) (lf 3211609)))) (node (node (node (lf 13355901063) (lf 954870333855924252) (lf 13355901063) (lf 13355901063)) (node (lf 35737416622097) (lf 6863008546213539004462) (lf 35737416622097) (lf 35737416622097)) (node (lf 16443416773) (lf 1098969576328912934) (lf 16443416773) (lf 16443416773)) (node (lf 16846119099) (lf 8560181039900245147660) (lf 16846119099) (lf 16846119099))) (node (node (lf 9731956873) (lf 1135020368882270286) (lf 9731956873) (lf 9731956873)) (node (lf 66524279136297) (lf 8855401027962940342330) (lf 66524279136297) (lf 66524279136297)) (node (lf 1585337444088922144) (lf 1044936275599810616) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 9482761497348356702400) (lf 7748515297854340235284) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1286173) (lf 7822284257551779889168) (lf 1286173) (lf 1286173)) (node (lf 96718788228421268288241696) (lf 9298167937122211463254) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15772246187) (lf 1099008064269221996) (lf 15772246187) (lf 15772246187)) (node (lf 3506487) (lf 909830483788398640) (lf 3506487) (lf 3506487))) (node (node (lf 1368103) (lf 8855446047466539712540) (lf 1368103) (lf 1368103)) (node (lf 182523896823820) (lf 882782499154460684) (lf 182523896823820) (lf 182523896823820)) (node (lf 68727597867093) (lf 9002839845076273135624) (lf 68727597867093) (lf 68727597867093)) (node (lf 3539297) (lf 9003056046445689634876) (lf 3539297) (lf 3539297)))) (node (node (node (lf 2885804043) (lf 123158389325864) (lf 2885804043) (lf 2885804043)) (node (lf 16308986035) (lf 9298023799943902789678) (lf 16308986035) (lf 16308986035)) (node (lf 712789) (lf 105015306240048) (lf 712789) (lf 712789)) (node (lf 16980549821) (lf 8707610881700160389140) (lf 16980549821) (lf 16980549821))) (node (node (lf 12013756563) (lf 1080987063388209187) (lf 12013756563) (lf 12013756563)) (node (lf 67623924949035) (lf 8855392024062220468288) (lf 67623924949035) (lf 67623924949035)) (node (lf 7315726437) (lf 1098981670956818492) (lf 7315726437) (lf 7315726437)) (node (lf 3293449) (lf 8707908119275567382548) (lf 3293449) (lf 3293449))) (node (node (lf 12684894365) (lf 8855446040869469945872) (lf 12684894365) (lf 12684894365)) (node (lf 1630403) (lf 630578720997998600) (lf 1630403) (lf 1630403)) (node (lf 7584211047) (lf 6124985639985762959368) (lf 7584211047) (lf 7584211047)) (node (lf 3547567) (lf 1062964968028782640) (lf 3547567) (lf 3547567))) (node (node (lf 31338833174537) (lf 837769590141796392) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695889) (lf 1099000914021089292) (lf 1695889) (lf 1695889)) (node (lf 16712114389) (lf 8560199052099731406856) (lf 16712114389) (lf 16712114389)) (node (lf 3408241) (lf 8707809069770579001418) (lf 3408241) (lf 3408241))))) (node (node (node (node (lf 286739) (lf 3416479) (lf 286739) (lf 286739)) (node (lf 129204361715851) (lf 1008911876090232872) (lf 129204361715851) (lf 129204361715851)) (node (lf 133605361361107) (lf 909808494965243924) (lf 133605361361107) (lf 133605361361107)) (node (lf 8121131113) (lf 9002677717688710758412) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537279629) (lf 1135014320695902262) (lf 10537279629) (lf 10537279629)) (node (lf 2007229) (lf 9298276001523035996206) (lf 2007229) (lf 2007229)) (node (lf 120410684874907) (lf 860288695843356722) (lf 120410684874907) (lf 120410684874907)) (node (lf 2023663) (lf 1062930883168043028) (lf 2023663) (lf 2023663))) (node (node (lf 14429642899) (lf 819734300642836496) (lf 14429642899) (lf 14429642899)) (node (lf 1548475) (lf 8855392031758801862734) (lf 1548475) (lf 1548475)) (node (lf 9076870068535266164902) (lf 945864779774967878) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 909820588183650346) (lf 3359007) (lf 3359007))) (node (node (lf 1826971) (lf 8264925057125391384604) (lf 1826971) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1004413776705437704) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 13577380161132323209264) (lf 8707628889501600137224) (lf 13577380161132323209264) (lf 13577380161132323209264)) (node (lf 3457357) (lf 9003074055346641010738) (lf 3457357) (lf 3457357)))) (node (node (node (lf 2617319431) (lf 927848735286345744) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 1080981565829988392) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 46734814781461) (lf 860288695038050342) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056315) (lf 7305739392490930634764) (lf 2056315) (lf 2056315))) (node (node (lf 13892968591) (lf 1080969471201902627) (lf 13892968591) (lf 13892968591)) (node (lf 135801968418967) (lf 7600923351756606799930) (lf 135801968418967) (lf 135801968418967)) (node (lf 138553096568988) (lf 860290895269298232) (lf 138553096568988) (lf 138553096568988)) (node (lf 8657969217) (lf 8560117993903508357140) (lf 8657969217) (lf 8657969217))) (node (node (lf 6107144219) (lf 8264925050528321617936) (lf 6107144219) (lf 6107144219)) (node (lf 532543) (lf 8855419056655101018196) (lf 532543) (lf 532543)) (node (lf 1925227) (lf 1099000918181838922) (lf 1925227) (lf 1925227)) (node (lf 3309867) (lf 1062947375842476080) (lf 3309867) (lf 3309867))) (node (node (lf 6509830161) (lf 9150449837458353291292) (lf 6509830161) (lf 6509830161)) (node (lf 129207314800843) (lf 76972189679628) (lf 129207314800843) (lf 129207314800843)) (node (lf 16577896691) (lf 7453286321284087955464) (lf 16577896691) (lf 16577896691)) (node (lf 3391835) (lf 9003074058645175894072) (lf 3391835) (lf 3391835)))) (node (node (node (lf 22541129293831) (lf 1008913529384468508) (lf 22541129293831) (lf 22541129293831)) (node (lf 62126769446953) (lf 7084387489496965791790) (lf 62126769446953) (lf 62126769446953)) (node (lf 1098995421161226388) (lf 860285396771553322) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 68727329366077) (lf 8707773006888699510796) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 720655664502898824) (lf 1080980471888609364) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 8120705081) (lf 9298167921729048674362) (lf 8120705081) (lf 8120705081)) (node (lf 942181) (lf 1098983324787834936) (lf 942181) (lf 942181)) (node (lf 3219847) (lf 7453376399873705295892) (lf 3219847) (lf 3219847))) (node (node (lf 85835946946058649289785356) (lf 8855301925681393827856) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 141300197695649) (lf 8855446081551400173658) (lf 141300197695649) (lf 141300197695649)) (node (lf 7584194667) (lf 6124949611188743929864) (lf 7584194667) (lf 7584194667)) (node (lf 3506491) (lf 1098981670956531760) (lf 3506491) (lf 3506491))) (node (node (lf 100617059360903) (lf 9298239962830412316700) (lf 100617059360903) (lf 100617059360903)) (node (lf 61028197556295) (lf 909804095509356556) (lf 61028197556295) (lf 61028197556295)) (node (lf 13724936103172250681428) (lf 7748479262460251439112) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3309923) (lf 7748542345840383574084) (lf 3309923) (lf 3309923)))) (node (node (node (lf 11476770955) (lf 878307492130979886) (lf 11476770955) (lf 11476770955)) (node (lf 1089973376620322962) (lf 9150512897748741242926) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 8120967253) (lf 103360468844592) (lf 8120967253) (lf 8120967253)) (node (lf 1056879) (lf 6789167512429386874900) (lf 1056879) (lf 1056879))) (node (node (lf 1220629) (lf 1117015865977405536) (lf 1220629) (lf 1220629)) (node (lf 9224227824150620029098) (lf 8265105220901695832128) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7315693637) (lf 1004411581708681284) (lf 7315693637) (lf 7315693637)) (node (lf 3326221) (lf 846767993437683750) (lf 3326221) (lf 3326221))) (node (node (lf 6936696433977169445004) (lf 9298239956233342550032) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 6778691653) (lf 1004393985495842824) (lf 6778691653) (lf 6778691653)) (node (lf 7449731119) (lf 7231790284410349322248) (lf 7449731119) (lf 7449731119)) (node (lf 3260741) (lf 1099008059235991600) (lf 3260741) (lf 3260741))) (node (node (lf 57728186064937) (lf 1008906378532012072) (lf 57728186064937) (lf 57728186064937)) (node (lf 1974497) (lf 1004396185324437524) (lf 1974497) (lf 1974497)) (node (lf 8121147479) (lf 8707809033486695284744) (lf 8121147479) (lf 8121147479)) (node (lf 3539313) (lf 9003074068540780544074) (lf 3539313) (lf 3539313))))) (node (node (node (node (lf 1597575) (lf 3359103) (lf 1597575) (lf 1597575)) (node (lf 1941675) (lf 963883575726948392) (lf 1941675) (lf 1941675)) (node (lf 133605092909203) (lf 1044916484390510612) (lf 133605092909203) (lf 133605092909203)) (node (lf 113643749955258445950943288) (lf 801717702841729036) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1140973575) (lf 963877535123947578) (lf 1140973575) (lf 1140973575)) (node (lf 1499191) (lf 8265006136212335362102) (lf 1499191) (lf 1499191)) (node (lf 15101288605) (lf 882803388063408178) (lf 15101288605) (lf 15101288605)) (node (lf 1958079) (lf 7231925398996240449556) (lf 1958079) (lf 1958079))) (node (node (lf 963870385950048390) (lf 963849490866176016) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 16980091067) (lf 8855401038958056620110) (lf 16980091067) (lf 16980091067)) (node (lf 66528037642281) (lf 1062958370959122502) (lf 66528037642281) (lf 66528037642281)) (node (lf 3490079) (lf 1098971775351783466) (lf 3490079) (lf 3490079))) (node (node (lf 1564815) (lf 7084369465202851627036) (lf 1564815) (lf 1564815)) (node (lf 1908935) (lf 1044957718224109576) (lf 1908935) (lf 1908935)) (node (lf 16175194345) (lf 846751500763267080) (lf 16175194345) (lf 16175194345)) (node (lf 3490127) (lf 8707709980683172020280) (lf 3490127) (lf 3490127)))) (node (node (node (lf 4765048839) (lf 1008913528579162128) (lf 4765048839) (lf 4765048839)) (node (lf 855780147877691534) (lf 1080983764853276712) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852433429) (lf 1004410480183771174) (lf 7852433429) (lf 7852433429)) (node (lf 16980599027) (lf 7305757406889440149516) (lf 16980599027) (lf 16980599027))) (node (node (lf 26939175854089) (lf 1116998268757762112) (lf 26939175854089) (lf 26939175854089)) (node (lf 9076653869361651925142) (lf 8855301948771138011194) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 778331) (lf 891817741928415288) (lf 778331) (lf 778331)) (node (lf 17249050849) (lf 7305757411287486660628) (lf 17249050849) (lf 17249050849))) (node (node (lf 12550643867) (lf 7084369458605781860368) (lf 12550643867) (lf 12550643867)) (node (lf 1581247) (lf 9150666041026793046100) (lf 1581247) (lf 1581247)) (node (lf 16040960235) (lf 1062972121699680338) (lf 16040960235) (lf 16040960235)) (node (lf 3211569) (lf 891813885987192880) (lf 3211569) (lf 3211569))) (node (node (lf 15100813469) (lf 8265096193911231774748) (lf 15100813469) (lf 15100813469)) (node (lf 1053955576127045770) (lf 1004400582834143244) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577880275) (lf 9002812823478508863496) (lf 16577880275) (lf 16577880275)) (node (lf 3539291) (lf 8560172059089269456956) (lf 3539291) (lf 3539291)))) (node (node (node (lf 2751602697) (lf 107214061027368) (lf 2751602697) (lf 2751602697)) (node (lf 11216124826914795094032) (lf 9297996778346138517550) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 135804116164807) (lf 882798991828877354) (lf 135804116164807) (lf 135804116164807)) (node (lf 14020102025498824900668) (lf 9002956940865608237068) (lf 14020102025498824900668) (lf 14020102025498824900668))) (node (node (lf 5570256915) (lf 1008923977362178134) (lf 5570256915) (lf 5570256915)) (node (lf 16711622839) (lf 7896134310629814681664) (lf 16711622839) (lf 16711622839)) (node (lf 106994141370981130044981282) (lf 882808887433527356) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3318163) (lf 9002902902068126203924) (lf 3318163) (lf 3318163))) (node (node (lf 10478020867438799912972) (lf 8855391997673941401616) (lf 10478020867438799912972) (lf 10478020867438799912972)) (node (lf 1153027620231151776) (lf 9150666047623862812768) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8389533805) (lf 6936606350433440595976) (lf 8389533805) (lf 8389533805)) (node (lf 3326269) (lf 1044942872669356080) (lf 3326269) (lf 3326269))) (node (node (lf 100067236438150) (lf 864786790262095912) (lf 100067236438150) (lf 100067236438150)) (node (lf 13893198023) (lf 1004418175020449804) (lf 13893198023) (lf 13893198023)) (node (lf 139104933028083) (lf 7453367386077380771848) (lf 139104933028083) (lf 139104933028083)) (node (lf 3228009) (lf 8560235113882099269700) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13624369291) (lf 981891932828155950) (lf 13624369291) (lf 13624369291)) (node (lf 16443187379) (lf 8855392014166615818286) (lf 16443187379) (lf 16443187379)) (node (lf 1549304248956272724) (lf 108858027065392) (lf 1549304248956272724) (lf 1549304248956272724)) (node (lf 974959) (lf 7453250299084138692628) (lf 974959) (lf 974959))) (node (node (lf 5704491029) (lf 1135043458626453624) (lf 5704491029) (lf 5704491029)) (node (lf 1548349) (lf 8265123235300205346880) (lf 1548349) (lf 1548349)) (node (lf 7047274535) (lf 945863680263340100) (lf 7047274535) (lf 7047274535)) (node (lf 3490065) (lf 7231925408891845099558) (lf 3490065) (lf 3490065))) (node (node (lf 778267) (lf 837755296490520604) (lf 778267) (lf 778267)) (node (lf 56630687948871) (lf 1004400582565707784) (lf 56630687948871) (lf 56630687948871)) (node (lf 16175194287) (lf 8707529810309797806088) (lf 16175194287) (lf 16175194287)) (node (lf 3211591) (lf 7231970451485188653106) (lf 3211591) (lf 3211591))) (node (node (lf 10920940896786378440712) (lf 864793387331960872) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1728595) (lf 801722103908155412) (lf 1728595) (lf 1728595)) (node (lf 16712130791) (lf 9003074032256896827400) (lf 16712130791) (lf 16712130791)) (lf 3277173)))) (node (node (node (node (lf 106662426919046) (lf 3506559) (lf 106662426919046) (lf 106662426919046)) (node (lf 1941645) (lf 1135020364117164072) (lf 1941645) (lf 1941645)) (node (lf 8929188018558074372242) (lf 1062972117538930708) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 136905641238713) (lf 909804095509233676) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 9731956875) (lf 1116999922454822970) (lf 9731956875) (lf 9731956875)) (node (lf 93694038668630720082395158) (lf 8265069186607118663734) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 16980386005) (lf 1004411580500721714) (lf 16980386005) (lf 16980386005)) (node (lf 8658067577) (lf 8560090972305744085012) (lf 8658067577) (lf 8658067577))) (node (node (lf 3825377289) (lf 1116971880478474256) (lf 3825377289) (lf 3825377289)) (node (lf 16980123837) (lf 9150593980134220103758) (lf 16980123837) (lf 16980123837)) (node (lf 13282196222757368004648) (lf 945866978798223434) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3227943) (lf 8560172049193664806954) (lf 3227943) (lf 3227943))) (node (node (lf 270365) (lf 8855274910680699322396) (lf 270365) (lf 270365)) (node (lf 1908873) (lf 860268902083624972) (lf 1908873) (lf 1908873)) (node (lf 17248952553) (lf 945830694041813000) (lf 17248952553) (lf 17248952553)) (node (lf 3277139) (lf 8560172056890246201400) (lf 3277139) (lf 3277139)))) (node (node (node (lf 13355786375) (lf 107212853018652) (lf 13355786375) (lf 13355786375)) (node (lf 8781505959233624260750) (lf 1135030259721961512) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 14295916693) (lf 1044957720237375526) (lf 14295916693) (lf 14295916693)) (node (lf 16846315739) (lf 7748515293456293724172) (lf 16846315739) (lf 16846315739))) (node (node (lf 10035244966473436872716) (lf 963883583041880142) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 35737953558569) (lf 8265096210403906191418) (lf 35737953558569) (lf 35737953558569)) (node (lf 1827035) (lf 1004413779926663224) (lf 1827035) (lf 1827035)) (node (lf 17249018049) (lf 8707709960891962720276) (lf 17249018049) (lf 17249018049))) (node (node (lf 12550627467) (lf 8855274904083629555728) (lf 12550627467) (lf 12550627467)) (node (lf 1581121) (lf 8855419057754612645974) (lf 1581121) (lf 1581121)) (node (lf 16040943819) (lf 1062977062656868447) (lf 16040943819) (lf 16040943819)) (node (lf 3309875) (lf 1062950674377408560) (lf 3309875) (lf 3309875))) (node (node (lf 1008911880453062800) (lf 8265105201110486532124) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 5033730061) (lf 860290892316508172) (lf 5033730061) (lf 5033730061)) (node (lf 16309182643) (lf 7453313342881852227592) (lf 16309182643) (lf 16309182643)) (node (lf 3440993) (lf 9002920938456868274236) (lf 3440993) (lf 3440993)))) (node (node (node (lf 1138699) (lf 105557613084712) (lf 1138699) (lf 1138699)) (node (lf 12550856883) (lf 8043645202929371578414) (lf 12550856883) (lf 12550856883)) (node (lf 1108007568553951382) (lf 1062954526829281322) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719085) (lf 747678905225494548) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 12013707411) (lf 1008926176385433690) (lf 12013707411) (lf 12013707411)) (node (lf 1531963) (lf 9150512907644345892928) (lf 1531963) (lf 1531963)) (node (lf 1990891) (lf 1044940129527726140) (lf 1990891) (lf 1990891)) (node (lf 3383707) (lf 9002920916466635718676) (lf 3383707) (lf 3383707))) (node (node (lf 12684861595) (lf 8855401004873196158992) (lf 12684861595) (lf 12684861595)) (node (lf 581699) (lf 105014501302310) (lf 581699) (lf 581699)) (node (lf 16980517101) (lf 7748263089678137262088) (lf 16980517101) (lf 16980517101)) (node (lf 3440961) (lf 945866977925742640) (lf 3440961) (lf 3440961))) (node (node (lf 1035927981531652230) (lf 1008901980485435432) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13893165199) (lf 1062954524816015372) (lf 13893165199) (lf 13893165199)) (node (lf 16980549875) (lf 9002893888271801679880) (lf 16980549875) (lf 16980549875)) (node (lf 3244397) (lf 9003056050843736145988) (lf 3244397) (lf 3244397)))) (node (node (node (lf 1140957195) (lf 878304194132918326) (lf 1140957195) (lf 1140957195)) (node (lf 2007219) (lf 8855401021365870575662) (lf 2007219) (lf 2007219)) (node (lf 12765696389844703002650) (lf 111057050353712) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 2105591) (lf 9002776801278559600660) (lf 2105591) (lf 2105591))) (node (node (lf 14295408787) (lf 7084252365015470014480) (lf 14295408787) (lf 14295408787)) (node (lf 68723839311901) (lf 8855446067257749012544) (lf 68723839311901) (lf 68723839311901)) (node (lf 16577798375) (lf 1062957277017636932) (lf 16577798375) (lf 16577798375)) (node (lf 3293461) (lf 7453313359374526644262) (lf 3293461) (lf 3293461))) (node (node (lf 1319067) (lf 1008892084880736284) (lf 1319067) (lf 1319067)) (node (lf 12027736550504384708614) (lf 860290892048072712) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16040911023) (lf 6936723444023752441864) (lf 16040911023) (lf 16040911023)) (node (lf 3342663) (lf 7305793456577180106802) (lf 3342663) (lf 3342663))) (node (node (lf 10994736881380117200906) (lf 1008908577555300392) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 102158438020456222141603906) (lf 1004403881905946644) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577880247) (lf 6789068428839538032652) (lf 16577880247) (lf 16577880247)) (lf 3408249))))))
set_option maxRecDepth 524288 in
private def p34885 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44ce1b2837287770da41dd43b586d20ed21d9c36907650ad619d82b485730cec15c42bb86760aea20dc36b08350bd619c82f485df0ce417742ed86720bb2211c36b084510761b5841c88c7130423144618982118222fc4c108bd0ace19d82b2856f0cec15b438f86ce0e3a1dbc369076d0ee61b483b888430dac210445b8982116a22ec4c108b90d4e19b835286ab0cdc1aa4351866e0d42248c4bf09213e861b48fa0a21f0d9c88750d586d6435284bc1b5212d40e62609038a07b0cec81e51318fe21742401c7bf0e07200c381423b83ae0774283823aa25f1b7c0ee8503074144b611b80ab01460172895c48703351c46388817ca25300ac1b8512781f6413c1b8472390061c8a3a1c8030e854496812825aa24715dc2d0512184020bb288fc13702dd44762e8911b86e244663b887f8a22f06d41ab51158dfe1fe2889c041221a076a888c03d00920e8211ac69b046a066a887c0490a1a0e3a886c0ab014e007a1b8c35d06e13b1e214843708663b1a20fc36b083d399621b84331cc9442e0d182f9221304b40a9470d8ece1c321fcc1310c6a0fe423f51078c7a0bba882c5730ae21392400c8031001440e16882cf059227a2880c2d1059e218287fc5030a5939461de83c31ca13f6e766842b1fb543f6509898305f2280a20fc5bf083d43ee1b58365089d43e68748852a1ef04d4046816ea1eb1ad42af866aa1e71304300838908c143c626086df21ae18042304fc39d823f0c2178fb8a1df3d6c748842f1ed1107e075841ea1db0e841eb838ea1d721ac16588b8a1d322e417c889ea1cf0da42a384e4a1cb28f402b8968a1c7137400b81dc85e30ce417850e1807a01726b3c53300c6135c0fe87d10e631d643984a9b95360b2c16089f29537284c1628a9a9a9f35fc6b3814d1a9d437e0708420a1bb005c02e50dba1a6435a86cc01500b9435e01e81dca1ab12fc260841aa1a7142c283869aa1a30804177425b838a096a867c24b14c92b0e4dd8ac305f22ba2866c36b01c2107a865c63d05e1412e35a904aa1931ae41aa50c786d6107a862c55d09c9430e3ed86e78f721b9a7ffc6930d223ffa3bac50303b11cce3ba8732a183026411842f386720bca85fc3390c7a0bca11ec33d047942f619b81b506a142ee275851ea17308e485bc57f0af6139285ac1c300c607fa859c3a107ba0e3a858c127024237fa1acc6c506b142be2758370a15b3a0c0908d94a1571a1c33e862aa1531a8432950a7838601a40ff47718f721dc237fc7b90dfd429616885d0a09f1dcc380c7590e011f0e26c84db0c911c1e35882f9034604c419887bb0f7a1f0c40c880f0f8a1d2c3838763209e054c7fa825901de0af414a46df8a1a1b7a851c68d0d121a1c0e882bb032208fa850c3370d8a06f41aa509f8d8a42760de8356a13715ac19a824b013208ba84cc80d101e1f9a84bc325212b1ae41ab50938d4a0d1a848c4b50d5a131a847c1b906ad3fe6047808d1ff2010400f508da0d61acc34d508b86ce130c260838ea113049c0908ea68c43186c310869aa10f01a40fe473b900e1cea842c245049e2492841c4e50bae1582840c0eb08450a8619982a0a0ff18b43b55051865e414283ec367008602bc1c7507b854a1b7a135c01f200609ac15b507980e20ed283bc139026a0ed283ac8190e6541ce25a84c702a241c63de906f901e1c1a836c7750f2141ae31c863709c941a603883b6a0cf150c1d9863f09c9419619b8358a0c7187c296506182ea02fa82fc12f090141762b582450b1d416e2b581c90461416603883b8a0af12d40d89051098e41563b190538f8a1f0a828c1b10695413e31a813105d1413619c8645209715c434d50498146411e0dc80cea08b10e4821c0d301f51b8e27d803706fd18b640486e28c5318b433f8628a0831b2c3b4476d8eda1f7e3fe87dea07f193c2e946d38da61fdc2e9503d8c0a045415b503b8862035407d50398c0a045422f46fd8fc61bf281bc6190c3a1a6a81ac577047940be1b4902ea067140c153c2a7206301140ee502f8a8e01e41db502da05a3b041448ea4a05b0a3c1418eb2a0570a3c13c8ea2a05319141774721800a000c390502781ba036c0cd50258e76201c3f85023867a08ea810c4c30b020f827fcc15902c202340cd80db0122007c0ac81611ff1407e023801ea03b1f4c28f47218b52096a36dc6db0e411df63dc877ca03719ec2c788170eeb20643f246cb8d961dd2809c0050006404a80cc775100e1f4a3c7c7eb0f1d403e1b2900e8e4f201c39346d78efa147c36b87da8e931b6c3a44f1d8a6614c478e479f8da61e7a80bc4f506f91f5628f86cf8d9e1f5280ac51f09a6172a809c2e10b520972808c3911c8d1dde36787768e3b202438e500f889a0dca11bc33d046d1e1e36b87868e37201c38d472b8e7a1ff4395500d89ee147a805c1ab096a015c26390098186401e3e086f58fd61bd2802c10f0226007a801c111021a007a1abc33706ad400604c824701811b7e02481dc86930cbc1a446dd8ad61ab425b8099035e131c3dd87c10dbe1b743d686f50fd2120405f8fa7878216327d0c13502720ee27cdcfa11f4e0f0c7cd4fa187820efc7d04fff82b6058c0cd4ffd8d0a19f409b82f09ff73fec459882d049621ba7fdcffb10f6091c41c4ffb8492094c4134ff9808a066a7fbc24904a624ca7fac1b1068d) (ReplayFast.packedGroup 6 0x418290fc083034246b490ed007017d476e09b91da8e2b02ac0e7823c8e131c5405f414f835e12d406086f102321b6205bc40908bd02d60968331034202dc0a780b501721c3c3818128816f1c2438287030db202dc094521b805e0732903c581240d48660c882baa42f06948d652158c621952909c24b0b1948069008152a423155c8bf520f8f2a1f02906c46b15e5482e08a8460a2831a8c8a05209a21a08f2903c0af047948163898798a40704f40cd5151a2a20302900c70b0e9d45fe096863322fe05528bed17d0ca547fe1288057227547f61019022a3f30bac8fc8480a3f70cc43a586d905d2041412c82b6a3f31d643a751f78d9e1f2a8d2c30923494536057914c8dab1b5439751f58c8a082417951c78672471a8f9d0d100b9457e0d8915ea3e3050c17851ef81ee05428f6c7af0f7947ae02b80c0a3d30d248f3c15523cb1c2c3b151e3813602fa8f0c557237546968d5820106ae05fc0c191a4a3bf1a248c151dd8d86423a8edc201217d468609691a0a3b315ac80087330b19475e0998135003d468617e91a0a12b06e484a47158dea1c528eac1c70571474e3d78792a3a304dc85f51cf877e3d628e6c5fd0d35472e1d291c98ade0f4a8e3c64105e216e62dc869aa38b06d48e1c6c306ad47062b7822ea37f1a0411e51a7826e469a8dec64505e546ee04c856b217146e61009183031642fa8dbc12d05f205528dac2ff0d4a0d228c4c1a1235a0bf48c451b38132091c05f51b184b20a828d7c1cf05721a3c11f51ad8d46131a8d5c2010cfa1a04179818b230546a63e087e90dea1eec83a8251013215ac82e881b03d603028d3c201234b460c34482f2a34704b48d0c63305d5467e352919d8692466e32a91998fee1d722c8c09302ea16428cbc17505e9465683a86f0a32718d41d28480a323400c15c518f813a0f528c6c6470921462e045801ea31304b40d287bd20de020c0aa515d8ad245728c3c24701320bd61a49165017d09b6320813b04da0bd28c2c0a32307080481151818fde16328b8c5570d4204bc31883a50caa45c42404711a0de1c428bfc65522fb1c3440a517b826212028bcc03d03b545068a084c6a0c341840aa51778a06076a8bac56907a545ce3188480a2e31d64409516f81ee054a8b6c68f08c1164617581fb2045162e2c8866f0b1545ae0d284c6a2d3068c8b3c6af0691459637b8762a2c7028c81151618d620d228afc6b10692415682a84c6a2bb026c1e9515b8fd2163a8acc15520e2131a3f7c7650fdd455e2b4858ea2ab131c8a9d0530fd945463c886f0a29f15dc811514d8b02408a8a5c56f046143be76390eea2930304857858ea28f1e7c3b751458c6211fa8a1c5690b11450632a913f8fee1ef289ed1352277401c0604359866e0d6289cc3a508f544863b88716a2031cc438c50ed9e7e3cd41e18e18a1d706d483250d1807200ec0cd5009a01244d2860c17d0fa142e605f858d215f1be43f7509380260172843c4f1223942161c18460a0e718c440350678136030282fc23d206a15fc296505b8056447282bc5770471412e3a887c6846b0cf411a504586d243b26b3c1c31acd09ae19d826aa02b13a480a502b867a42e280bc1a520e53f6e7638fdaa003091482d4ff5865e415a54dc33922410fe625b83f8903f009485746398c72412a40ed10121d5206e19a90c090330cf48684817a2062a6a407c251210920361979092901314d48434807896e417a3fec35f202d1fae1b490668f8b00ac82247b9851a40aa1a5c32f069508be19a822e83ff070c0ff41fd838607f21d6c36107591ed60d69000898f12d4263437986be0de21bfc35f06fd0a8e19982a2839b07040e641cb8382072a118c33504610a7e199829e84bb071412e4767865e3fd21a3c32f068d0d16197834486870cbc1a1440386c6100a1bdc35f06f50df61af837c87030d7c1c043ff86c60ffa203c363080d10061b1840088fb12dc23e4481896e12021e9c4bb07a511ee25b847a8e271d9c38947658ece1d923a8c7670ea11be63b386f882fb1f140be470b8f8a1c2a3cbc7c50f2d1d663e287b48def1f1437b40118eb200423abc7590ead1bbe3ac86ee8dd31d6437447418eb21d0236ac7b90da91eae3dc87aa8ddb1ee437647a18f721e823f4c7eb0fd11e563f587948fef203c40647af901e1eba3c6c80f0f191d36407874c8f9b20643e646d990321b623d6c8190f591e4640c87908e9720643a547e38fc61fda3d4c7e30f511d563f187548f071ff43c147398ffa1ce2375c7fd0dd51e9e40487a68e6f202439b47c9900e1f22364c8070d911e6e403879a8cf7206c33d47d1903e19ea3e7c81d0cf51f3640b867a89af1f3426b47cb8f96135a3e4c7c909ad1c663e884d68e2f1f3c26b417d8e2e05f238ac71502f91c4e38c817c8e1f1c4c0be46d98e1e05f2008c6d900211b5636a80108da31b4400846cd8d9a0042364c6c9002144de224913285d30cc417442eb86620baa23fc4b708fd0f4625d83d087ab12ec1ea440586c61012883c339220d432619b90c886b306f41ac50cb8672432a86fc36b21bd41ee286907aa26b06bc84850518d624142853c535214d41de1b49076a0f30da483c50818b7e420282cc36920b141a61b490688dc70d7c3715035867a40d2814c339205108e619e8238847f0cf411f43e189860f821b9c36906e5)) (q (ReplayFast.packedGroup 6 0x4afe14c8ccaa50f03642d684049a8f4a1c3e8400d801a0972672c24b039520163b28804999f1f8c3f0471984ba1d0438c4cc18e761d4a631c6ab0695317e1eb81c180e2019e24183b480670704033803300212f8e26f85ea85cf1fc41734ba98056051c8934b9f975209f46a3899904f209cc5f18b9f19622fec6608caf005610e488d92b6973f09e413e8123173e300410a8bed255e2fc25f1c27304f209fc5f18ce5199e085463192af19112ea65d48bdf04e6332c13c8ce3042a317c64292af868200b40f0833d066e4aba5d4c21f175209cc5dc4ba984f2085c5d4802d067a0cdc5df8bad257b0784112834113ad351e6a384f109da2f1410f8cfe9a8f4af4277827f17c6087c6a352bd84fe341295dc01901214ae624884aca56f10c481fc5a7207d42e62ab90b8a56b10b42e852b38c221742958c43506e14abe11289d696cb2d94012802117892d965c1802916c94ab627a851c829316cc863402d82920cec19e877500594aa60b48090a0ff00941b8907f00b100b601692a902914aae369877aa20314d488090a6a55349a494083a0a54f07cc3b586cf059242ea387c7430e1d4a9626c8560a54717ac950c4df0ac12a9612592130e66206a15fc2bf15494a7e29d9068a53b19942f5529b81720162890d12106e14a6626c84f320d20f341be529786720cf4946c54700f20842939c5870a3947de8fb851e996f14cc3e4402d82924a0419c868506761a4c19e8337226649a41cd81d703b24a14016801509b613cc315826f102e323c65b8b79252e330494685ad24e54a5e221929582422fea939c42506fe1dec3cf812117f6110c9398cc0a52711d459e528389d24a0a948c79f0ef51b7609886350db94a3e2358b50a51b32dc2298cc08daf00c427a845309d2183c36b837e92bb11b423a895ca51725842358968a5130cec19e8774a50b1a1419d8693066e4a12943c4bb013a05f2942c2dd0bce188a941c5a917494a0619d833d24ff143402481de988b14ac3114c4187660ed426c801303bd30ce2129132985f004c0484c2b87ae40ba614c4f506f13096241905897d3161c5084ba58c1e10dc2e84b6d8b6617aa5afc4472265266619c833b0c9b03ac2df826e865b14ec2b042e78c261742113c7df0ab1052e58282c91531052634683390d0a0cf419b8149042a087c10d8c29184a3104619814b185e0a241398c450cd630ac32782e1140a295c1208aba8297052410d8c33042a3094614821f06720cf419b8341044e09fc61582e1149e27dc12181ed029624e2113cc3318520d04620868d0d0a0cf419b8c450cd6193c5338a15048607b44a9814b81922db20a4d27f17d230a44cc8c2f250630cc1948279051e08741098327185631146208c2509da052421b85a901a60b0412d873b0fe20b3c2e8414989da2e945af8339065a0cec19e8337250205240a58437214a27dc4f489d7142a0b9c14d829d0452089c32690c0a14b16a406982c504b61cec3f890a4a5030cec19b9280a50730bc6148be9174a06140c6833b066e0bdc0a6834102de4a064bc8997858a265a4cccc2924fe2fa45d2868d067206140c6833d066e0a0c1448273186605bc6228c2b029a4a0c4bc899913120b841228c25135a085c87a928118814a0e6198339067a4a0c10b8c2505c225dc1208986a5073114619868d0d0a0cf4620866b0c9e26541208984a503193c4d8527f98520a34619827d18560a1c617829306721a1419d8693066e0d0493f9281042e30941708a91058e189c55c5281986630bc622868d0d0a0cec3498337188219ac3278a9d058e189c584527f851a30cc13e8c2b0526311434683390d0a0cdc4fb82e1184a085c620866b0c9e285293ec2e1216b14cc85a527b89ea00c41bf52798d0a1a4c315527789ea42ea93ac5ad24e7036420152718d0a1a4c313526f8b521742936c5b321bd49ae34286930c4549a619d833d24cf00f40eb52138ad6484a932c3310c661f3217ac6af035a094c17a45bd882e118a2dcc5bd0b7119563198654a3fb007c88691fc8dbb092c36e5263810606840aa52618bba42da8e4c09d2391497e3cf84d6a4bb19fc34785a0a4b705d4240501f8336039480f52598d66178c31352578d7a189a92ac09f0142007a929d16506954946096863305d1493e18b90bea49b180c15d523786420d5a913c5f302160a8a824c1b9014641249139022a0930854824513f837248da32bd13f0cad492e16d92498d7e41928bfc2fd22fd484617e9210a48f11d42358b4ca48b400c00f8261056d489e3409226a48709941785241a00a118291fc5f10592185a91ec46d168d48ee1648107247317c4151523786360d427d7cfaf1f5a184c7f94faf8c1e18547d7523388da11cc59351578a2e455a914c11508c548963189140a093412491480a30d0208f401e86c50372489484a831b04060d4416a839d21c60a1c144801f246648d6099816ea46748cc25840e581d203940cd5233889e48c620884aca45f280452191a3130148b6204845aa45704040b74803900604a2914c1b9244f0c6c1ab5225a04608dc340857f20ca0b5486b5095863e42528e8c137062205ba8cec6a50c62467288cc13705e51d3688c85ca85d70bac3a6875c86330c648e85161836245828bdc63522f5488e0d6909b0d5e41d43ad834aa4430684350808323c141860d086f70e16) (q (ReplayFast.packedGroup 6 0x114c37181db186d15362a685189a070f0c6304b198786303458c8cf897bb01f434186950b42066425e818709860e745ee4c618966307c63084eb25f931862598005183e4c9c69b932318c234cc25f84c3076614bc89b8d03005244c43b48371085a47a2898c1c32261095e11282569a67130426184f709ea34ca898c3630f9216b42d38ca90502352a58cc5ad0b4e32741408d08800f169c21685d2800b2c6460684b3226200140038029240a44dc67a8cf91a2a48ec212844b1a1213a42d3860f042e316429a8cfca477303489b8cf90d061a4499586231a1210a4670520580524bf489b8029078233d2898cb19181a12cc8989205247634dc2d38429251e4bf689b8d02a51f183c274911ca4772c6489b84b3240a13a4606923b19ea33e468a83610b4e0a3466c821718b2070c88082e104fa327291dc5c3032a1a0c0c38691077e0a341ab82870c4609f415b8817197d48ce06c825ca40b2c6489891e9240a4cac6975205877e44dc9958d08a3d30a4c6a55131a3d20f0489991308ea31d443b551e9963211241e09131878633d281dc4f7005e07ac0e54d41851a19aa699cd19221e310a255c16b097a12fc22584aa981b10fc9864b1998223034699807d09661a0c3488b5f18460f0460f92fd0c46183c21d8b1908a63052606cc0d1a820e446044d41877e3042699c3bf18112fae26084c309ee13d45f5910f1819349e90283d29a2b130426184f709ea30dc8878cee99fb1f248984c83a21e0e8260cc4c1098631248878d1c9633130425f84c316820e9458c4bdd819e0fd23a8c6cf0a3112ce3a88cfd09662f741df84b317ba349c3a88cfd26024c425cbc4bf098641e2259c75119fa320c21284b3097e130c225843d183234cc015812101aa2e5c6a0814720f2349c81d83991a2a435437d80faa1ab1b2c3cd84030802134c1d28378a077320c259844b183204845cb843d265935063a88cfd096640ec98e8d40a07712f425f86650959320e641931e99c3332425e84c116572cac2358b32999312f42608ca588ea48ca641c4b3261e34cc21384b3051212cc0ca8683030e1a446648ca5056e0a3c67083551906351616282cb1525320e6418a08994b09fc2594b63806e13ec1be44b3897a130425f8d450ea233f498a84f11a4e0efc5ee84b3264212a4253814702d2192c60c802b0b5634cc1b5908121aa32942d193288b57169c98c903a896712cc5cb85ab0ea233f42598b97004a109498a8d27077e2f746a284f1097a12fc21f81691a6612b42d3864b06e21dbc3f185cb08da11d48f444b38ea233f498a8d27077e2f7498e8d41097a12fc26180c907ea4c5c3a88cfd251e10946a284f116c6130425984bf1832113c87d802b07ee42041b88ca50ed21dcc3b7873b0fc600ca3a8d133073a1d445cb51a388ea2c62368c79f0da11d4622485ab82423062019c5a90e0213c41ae87c501a6174c2e8819f025e16ac12e825b08fe0bf408387b10f6e1d0c3a88713247600cc8d1528f8d0612f42608691097e188c998928f16814cc625e84c1097e11b4949532f807e422a990c439085a4c8460c532d9a66114c1cc8d148da71b4c3b75329897a12fc8999329094e12a467e864b028e13c42e991150f894cae33284bd097e112c25352fd897a061c0c784bf09524bf40b75329884a10e498f5327898212fc26183b507660064992c4df08454c8e25f84c3077701e42a383ba8957199c2555321a61a34ca98fd13319f94c7698a83bd1a4d19be33784c6a637130425f930aa63344542e951c1813a47028f4c4c1097e12f459e84c323d22c52641c34119054c0e98184c6a62f05a42af84aca62b12fc261907926022f74988c3c31a814c1e8ad834aa607454c2c752c784a6282a8add15b0ec147a683c83a51a4d2f0e11281ca977b4c44149931117ba13ac5f384330c1e47a488e9303177a2f0a8f4c4c1097e168c2d38bd701c2108a5dec4eb258e09f45de8bb7260e16a48f485d126271f8c3ec531197ba13ac5d1802b086a0dc43b7876b0fc61b3c9888be70c1e47a49838bbd250609cc5db531197ba2e8c01584eb086a0dc43b586cf262647a49839310a6271854988c28917794c3626084bf26194c3e2d990d4a61b038420e52c7850e0a241398ba317ce2edc01584390b52034c1b887690ee61dbc39d8701258d4c2e1b59080a6130a5c12d530783de2ec2672c51d19ca0162982cbcd221e2e9a981c02b051a2e8a980c4bf09864bfe29d83b2a5fb12f425f8669094d47a627584c1098649dc5e6910f201a2e9a8cbc08303421a8417f8253232e47a297dc64702860bca97cc4cd06e11c8627887f10ff21cec3b8872106e14bde6fd8e89077e3a1a2d5c5ab0c66097297ac31321954bce35d862aa5e313ac30a81e90a3d49ce0f8927292bb257494552ef89d22e92976c03703954bae12e872b21694ba607d840525cf1e6c37d52e58f421cfa971c00b06fd4b863078476a5bf053481d52dd8a760eda96dc5cb0aae146296cc60f0a314b5e26c81da81af151c1dc406186c6035c03086c8a5ab161c74452d3894e04e425852d182721242967c4f500620df2966d2b7029a1fe437f903aa5970a940ee522989ea147a39cc60524511c7e103813f05d9095e0e582570e721c7a964c48321bd4b1e3f192c584ba1f1417e85d2a5871f8c9414bdf877a2f7a960c1a323d1) (ReplayFast.packedGroup 6 0x16a4069825ca567034c5d34ce5805e1da43b9876b0e361ba43678ce496330d8c58c45ab886216aa880c361220146ee12591ba84d7138c13551258bfa4492947c4e9256549ce27692cca4db139c9394aa58ad62a928c3c1ad230d436e93490daa4bf10cc8db525189fa3502686c4731a1931e60d78c78a47713ac894523789ee4bc2911c02725bd482e1299222a39702748e551a7862a469a8c9c131232546ce0d691b2a0030cd480045bd8bfa16f2902c2fd24a1476e18b91daa36b068c8da481f86ba207a404c1c310111d9e3588766987f11149364b6f96de30fa901c06323d314cc0fe51b789e20dc2898c483077144962719005003e0e2c230511d8c0a482a87ec4fd09fe1a6a845c1b5246d0a862f882a0a1030c5482dc20125f54026037806b2045195e35685570cae485a7fac019019605940484d678d1e1a242e091049a8314dc27240438086066a1e8c09b07a134de16b81d8839713dc0e54d1986ce14348354969950e02644b44d0d88e2119c5a24cdb8a8e01e424e83b8999315e42724c798496026490e913498931ac47fa4c43813615a41ea4c3d80ee122c1dc4c3b8d66188a61cc4bf240530de2f38628985b068c8db4ba78b52096a01acb5f00692e3e0908b8e974b1e6c201411d88a649d201ac5111746340c34c8123006a114c1448cc4806b2dbc5d38ba518721a64275802b06e21dbc3d484bd098200d423b811d1686309e1f990e0823b12f42608517145900d6275802b06e21dac367811d0ed21b2c68a837906fe00d400584750a3215a435684c70f761e441e985850f36309c06483a508020efc5eb4c27897a130c1fa4bef84a203025d3c69906ea14441d04ba5a3d20a240918cb496df130425f851116de30dc2758ba5084a2fbc1b59081185a2e9c1b8876f0fc62e8c9418d0318910006000837097df30f434c8453174a10945b78c3709d614446138c3b1a2a2fbc3b48371174f00ac5d14ba598862e945d34c4396de30dc61383bf18752e965b78c3709d61a641ba85110742345425e84c301920fd42c28ba3187200ac1b8876b0d9e332428c4b6f873a2e945b74c278d320d7c68a85112646309c0e18b97174e001461c93011886139c2998c792266111c21d8c49187a035422985a724be100a63cd30118862e5c5d383c3186d316e06985a9224a4a0a61ccc331833306421a84371a1130662158c33084a4c3c21a8cf897d30adc1aa8816974b14440908ba28d3314445d1869902422e2a34cc399187200f45d281950d06061c348828904fe0a3c6188355056e336c63c81d70d320664341851103de0d0411d82171a32448c5f44ba5974a137426084c30a2230642748c5b221e0e5461b860f1a1934ce0778ba29a1b30642198d0d20b62e8a686c4c1097e169c2d48d372102350262dcc39007a30646998c310a222e8c1398d4101a616a480492830fe21cec12e8d0d05c2316a699c511174603bc61c8c1909d21a0c34882bd0c2218946b38295263634dc1b185a70862174469987f09acf1a640cc81950d2209e410982b7047534ce3088511174603bc68a8187031e343462d8d6717ba05bc10f8d189a1b4c8c10b82151a1a34641e08d329acf336c0c382bd0d060d54345818f05e643f40f78c78974b14449978c39007a2e946a0931b211634dc6188ba321ae45e4111827f183218442d3826104c6359c27484310ba233bc3f883650e4e007c272805f040614bc0fe8c5a9acf169c275802b085e44725d2d32f187200f40ca869104b22e9415b81dc974b4cbc61c90d723d20a2460c84e9187216a46b3873b0fe22e92845d32f2409350626084c31a8140261418cda9acf0a5c1528c9f01a6096a68ac6910a221a0c84586232012359c27a84f709e6338489891e901de048468a844f17160e54902cc39007a4b2a8f4c511174544c626084bf0a220dac8408ba31a2b13d427b908b1832183c80484cd09a617443f8873b09e604845c591311a2a0e5461c8c9f21ae034c98451318c1e1334269905aa1170a246b3500989ea13dc212900918324c3c5af8d37084e3452804c511086e2e8a6b3c511174613dc27a81231861350664f910f185934de26084c3187a443c6884b8b8982130c5c5910f16dd30c626084c31976443c6184d338982130c9824cfd8e361b82601c1c3044a20225f7d0d50d964b8a5f5c6e90efd2ef65de8bc8974733f42598ba31a66087c60f8b5f181213ac6818c1517d612fc2619079182214c41b1828f04fe300c5fc81c50b5a036438c82e1042a2fba699ccfd174634cc10f8c1e9a67152c67e84c3174612fc6119079182234dc25986830d22188c30782831a6534de2598cfd17461a0c348862518462ffc30884bf098641e4608821f043634ce60f8c230d161a0c25f84c3180619ac3278b23074a2d5228dc5d12626146a67ecba3043e2e8c0b4868b0d0612f425f84a9095a112c6a04c618cd612b25d1c00518c22e8a65bc1af201131865de913717912f760e184e7196d2c6606c85ad0e31001600293011632318400284b31a66308c307932317de14cc0e18beb09ce34dc2128bdd087630541b185a719f934ce58c8c611a6634de8998bdc9a67111c5ee4d03887a4c3a5eec3c318112c662598c6109ce001499184bf09862f746068b191a06316468a8cf9038614cc1b187cb1ace1ddc11183b50766004c26c908b19de)))) (q (q (ReplayFast.packedGroup 6 0x4fc60d493f0a8cb1a24340866b0bbe15f29d9c3e72765456e357915b22d1518e09692c0a8c317a425453d586260bca99ed3d526794fc60d593f0a2571a5c34a9039022a44aaa2fc6970d2a5176072841ca81b4f3ca0653d18d121a3c9e8545b8d5e0d2aa2cc46d15dd515e4e382f915954f3e16793cea8ab1abc2c65153a2a6162aa29c0df020547be0cf91ee959f048475249cb86ce0d941d0499d93960bec17f899c93972b3c17c89caa8a303ac227544f8402513609b944b862a0bcaa24c3290402099c883544781c21702a22c78d0f79510e19486890d0219aca20c5df216d412e90b904b234102de05b84aca80704f4a014ad395a60bec17f89a095a7274417c8ad2a87f103c258543d91fa254aa18c53f07b20ecaa0ed43104a650728acc1af01064562a1dc46d15e923f647e88ff05fa24e2a1cc5570ca950de28285829f2f3e447cb83bd1f2550d641b8879048e22b2a07c6ab281d23f617d82ff11f950ce0d4819f11fd50c6a0e8247151950be29b8560a85b0c3c1795419a832254aa15c6890d02087c10d866aa8531fdc3285007a00e131aa13c68927ea4412a12c383223939be1128e6ea84703ac210542184962622a0fc6890d1e0c3c9eec25f27ba0bc2a0ecb070496299a9aec03726b9506e00d8090a83324d4124896ea4231a849085417a836505c49550cfa19e5062a0dd41d0496091c57850cfa19e094ca0d541d94ba094c53f5419a832259aa0bc9490492257a867caff048e2a127fbd4171fee2c141238a8a9fef3fdc8675417a82e25b2a0dc24b14c1506649782491299505e7fb8950950311ac54053d788ea4f5aa0ac3870095504e13185c0a46716a49195411864e03f40b7540f8d3e2c0aa06c8b9058222329fcc30f04be1c7a9f3c315044138ce7d68e3307863e7a9f2c6af068d4d364d58ab505fa2c0a9a2c0e102050a7e083829ea66f4cdc9f3847127f14cde9a2933708e24f9a074c6970d2a1a3c04580c501964014920819b08be0e2c074918aa6974d3423a846d168529f653e93e526964f9a9f2d3e514fb11d42368a7ca7cb4f9c23593e4a81714141c75409877e3b2a912c5572449500ea018490a80f155c8a054058d521aac57f5403882212c2050c0a100952ab627a926c82972ab40a554018aae2c0a9ffc54104214ff60d9808f019d4ca60c09328a7f70284088804aa7f32ba41248a78a7ef2c1c4d682fd156d4fd619485df21e949069ca9240a7e717bc33d53f1833e26aa9edc5b527b54f96540824915e529f69f28a7ca16742cc28283a0a7df08841788210a7db2bbc9138a96a7d71a2434784e30b82104c00f53b389ba4eca9f4c53f076d4f9e5ab8b0104922a1a9f2cb4304922bba9f1c06d00d6066a9f0c46515e54f7e12f92f527bb062415b53dba722113a9a0c36b26814f6600c8102a7ab11d49ea53d788da29f29eac47315c94c3e18f909e86230c44133930ea7a711a450553d18bbe17029e7c2c911014f362f4866aa7974f2439c8367216d4f261b590b6a78f0b6c1ac53c58d021a3c62253c3882a17029e0c4db09be160a9dfc31d213d19ee25d91930c6a19ea9dec18108bd33066608302a3e3099c8f853bb856e0ad408881daa773102c22f53b782fe0d5a9dac5e50c4d4ece27085829633071458c53b18706116a9d7c13706224eb612f82f0a7570db41d0467b8f5e19ea9d4c2790cd54e9e27e852ca74b1a5c34a815b24aa066a664d20505fa04b4900457d8afa33229d1c5c3089d4e8613382f0a73f3b8c2138ecaa47f1a5c34a902702051ffe3ff923ea73b04dc97a539b851219aa9ccc6890d1e102c2f085c0a72f103c2e0539586d60d9c22d5393822a0aec81c939186d616fc272538f84c60ada9c6c2d70c494e2e340868f0bb60b5c31353898c6a04c423f5387871e0e829c2c41509514e0e205845aa70313949bfc40b20714df617d863326f7171c32940b18162066a366c4610d9a116a9bcd20f23954dde51f847514894dd68c991d323954dce23a8a64a6e3006400a80b0a6df045415d536d863a47129b5c1ab034e246a9b4c6a9148128c62358a3097d700c493d8beb00b14d9e23a8a3a955b0b3c1608aac8d9b043c21042a1820e0a82316c0590c5a1b3282ac47514251d9e35890550ecd1ffe3fb87fea6cb464c57b536388d62ca29b0d321255938d681381169c6340bc716cf9b1c6a38b41de8e30a6bf37cc6f383c11ac14d7627d8380a6b7050c09d8420a6b31f4c38d92eca6af045415c5007a00e02ea976c4fb25d94d567f58e59077e3f729a9c1a305fe20329a8c7af0eb94d3e3d6919282af485c8388156a0fb443c83e8236a69b2d5c9a5c46b16913c067808dc303ca35f2780c1f103c63c029a4ca11058227c29a3c47512cd4d1699b8b36a687289c2388a3aa683103400f533fa66e2cdc2388b56a67b2c042388ae8a67701240ed533988ea24ba99bc47508e62cc299ac6810d1e18aa999c39908c14cc62f8810721814cbe01e803b05754cb6373872ea6570f041e953298322033a990d0c300b14c7e0dc9064a63b12841fa531781ca108a98ac6810d1e188a988c3d9205d4c3e09b82f0a61b028c11b53098f821fa42c453058466160a81dc17f0316033a72ecfe11fde0efc72e4cfd804a00bc81d8cfd00b14bf60d9816ea5e30f6483452e3805610e496fc5a9210d4b3639d825ca597) (ReplayFast.packedGroup 6 0x157c599946b274e152c8959442a94f45549a554a596020b2c51e54a38c2618547b6539b88b2108a599cb330abe4e6a599cb33273551eea3d8433086a3a42a50ce8f1ed63cbc62d8f6ea92f14fc1d954918c1e446aa24d449216d2cce84a8b32a46b28f42368a2c96670f9c02a82170a6e1a2434a8681166613f49d3858305ae436c9864b33966601541f8868f28da0b741cc911d14fa0154347946d05ba0a241cc911d16660a0c3448273042e0bbc143821f00b60fc42a586970d2a15fc051930d054e03340cd934b2922129409a9235267a007c127949ea9234d2c2b193f12922093ca2b93090a2e4832a48c56329224e142439496a93f21ac432846910cd2cce1f38055042e0a2429b86890d2a1a043478b3321b60b749868c3b09fa160a599c54b057a0b5c599548d917211d445654438d1e51b4599c3f100aa0e6488e8b329fb73f6c7638435084e3b929b1d36316614fb62188e3ea733294452d82f913194dfe09f942ca23713c4015843920ab446c2ea4fbf8482093c53b4fb3865243d202ac3f300a90b0e16189ec80ab0fc402a4ac784e60aea074c0a3019d015619480e90d121a0402a9398833b027480040858a0e076202ad0550652425407486890ac61a3c2a5853726fe18242f2805520764ca41f3946b057a0b5ca36851109fa0e6c1cb858308c2028c06793fd033a4d945639443115a26ac5778adb156a494423385a315ca12641d98af7074a464c3d887b30e861e3c9f683c50792078c04290871bd52b1e29b824f158e23ac58e8b43138e2b2c928846705f2168c598849907662d3c1d28fbf1f6652046e64ac7a6c61ac424c84c708d61eec59f87ad158d4d96100942c958f2c5c8c98ac680ab4dfc29b854b212a03a42b1868f28da144427e805507ce0e5c2c180a3019e4ca40ce8461288622b457f8aef15b642dc2c5846728921fb45728ab50eb212649b25443a612521a02ac68f26fe51b427e946b057a0ca42f286090a6e152c82a80e90ac631241f3839b072e160c05180cf27fa4ca40ce8461276623ac5a190b708ce168ca2494431b2e3d3c7a18055210d521e2358af0a6c711c49b15475858a2a5a9d2c2c515314dfe29b9055212a03a434793a726524dfca4e89cb293651d49d283dd290d4e9684a905501d24ca49bf949d274e272ca4d9475065240ec9d282170d2e1a3c051930d04761b7c8888461226e4d2ca468dc302423abaa46c24f03e2145c6aa8d6b1b7205344d75475a74e152c3478d951e7a07ac77686df08c22cce599934aa8b351d4120824f15094e960d993a4a6ff03a481d83e7265214dc1949095050e4bf49bf4b338ac62ccc25293f127664554a2bd4591601455635691550b19510e9d99456a7e70be455e53d593ae47245035055865203a4344868120aa4e6633585e90bca4e9c4e5944322664e642a08220a0ab5234074932928d64e9c84a949d0d12085c81d93d507ce14dc2b1868f293e0f749cc84612266126453e905527e5527e344948d01d24ca4a3593a71396526c84a821720764f541f385630d1e4c3436f83a108c244cc24c9496a9371a3ca4d549d8d1e205c40e949ba71e0ae428390c4a74b4bf4a0893a4a92321ac23a8866a91b0ca484a80e90ac61a3c15e939b051209cc143854b0a6e085c883903b26520f9c97e93f126fe0b5c61d8511072e1184a4884992936283ca468a3aa9374c2450894730ecd52469f89490a6ff09cc14486890d1e4e9c16e89cb0576141c2c184e5039e17049bf83a1293310ec899487b90f6283aa4bd3f3146311d451853b3a766516aa4ac25f220d524e2358a2ea923158c9a19309144a523e2338a2ca6131ab498484c6a91b28644ff89ef145a28d419786af0be619ea9f9ca0f147628f450c89ff145a28d419786a727e5522e23a8a24a0ab312482a5489a8e62842a43c46114f94c162839304a90b365479e81eb1dd94ea6344868104fe4ea29cdc6890d020a0c9cd43dd8a0a0f742c15465a766459a599d33d1a1a312459954558c1e4b7a9d9c7ef28a935062788d40a25706e418f90c89a8305342d540e987e6350484a942b0bca44ac10a930d27660fc40748a7c99fb089467e543793b228241248a26a65b4cb402c4d4187e63502a09cea71d6610b47564d418d1e4254194808b285617a42f291331a8244ac10a828904fe4c3415a93b328ca4fa440b940b9e6a3cfc1de8f38a25750ac2f293a70bd244cc047912a9a8350ac2f293a70bd244cc29b82191a824c349cc4d418bca4e9c2ef8507139635029e5c02525bd4e661d083e7286d4e16344868f0a0e0774a419413216d4dfe344868f0b0242dca0585c127324e12895c50707e2272c88890b3018a032c0ee948322564f2c9bf84a8a907141c0ed5481804a421a67ec1eb19f951fea3f8439085e3eaaa3fcfa308623e72a3ec5a70b5236c26b9d47d1ade35cc2168d78a8fb51f421c842f1be151f66ef84311bb151ee7ad84371d0d51e621f9344a8ef169c2e9547595fe0914530547394020be44c0487b947609244ef486990d221ec459824510dd21ee127824110f521a6434885704922182a38c6890d0219ac2ef9104a8c70be4a31546f8d5a4c0aa36c5e518752cce6528b32a8d71a0434793b49fe33fc47f084291fb13fc621384331fe151a60158439210d508e2df9422913f227c44d887f05863122a33c2f91135)) (q (ReplayFast.packedGroup 6 0x40e436f4b83a23a476491f4b65867a1b042bb869a94af17ec15b4a4784c20aca4c3d1d702dd1c7688285a08dcf1c743738b9f19322f146388a472a76315419c833d0436335417089d48e3b1b9c5cf8c99178a31c4523953b18aa261c67f802d0d1a0ce4342833d03c232c410d8cd505120b84682866b0c9e295a373ca47130e31c4016807d04421b9c0f0828319611b9e5238c55130e33fc638953b24061cbc373807d005a1c745c18b65005e4a6a38eca4718aa261c67f8c712a76480c394871d005a4bb41cc8cea948f0cf419c928d19e2261c67f821507822f124c3d53d05ee31c40c2818d067a0cdc10b821f18aa54ec5e28987193209f4602816f029a26241a082731961261e5e282f7005a0ce40c2818d06760cf41708a47053232c41438c0502de05344c3553f89ee1472a9ec21d19a954ee016822518a94e7e9cf843508563f62a9cd0c50cd5073627b829903d2147c3e9871b0e760734005825aaa6f02e49b05535897a130c06483f4aa67114c93d440581aa10c42d38404aa631b0c2d055118bf2116a54fc2db2a2117662ec84e482ef0cf42bf869a82e712ec25a8b0d1366230425b8b1b0b8619d40bb81730ce254c430f8a9f0b661394a9a85e516412a7e25c84b509762c5481c8a9f2a6632cc2138cc2aa6b45f417b82fd157a082497d5531897612d4a985533858a2862a98cb1f08e62c32a97c121173154b613f82f0aa5740f4a119038a33306e41a84349a3320d22a94c08325814b9e97380faaa4f0b5485055258286191c17855239a6a10bc6804a2d859628b2a90c5f9210920164028616a2fb45f48b7550186d25402a8fc5b10b6616bc0c9845eaa3b11cc591551b886610a42418cf6aa33050409e801e87631024978922d08ba1a1c3008189200a13941d88490a337466c1a35517a3ca0d1aa8ac18b0921544e31d8490a31b050c8c65511863e0d52a87d38f1a3d543631f864309c9542e948837aa28f13c48a3550980ee0ee2a83c4ff0bfa1392a82c5c71641540e0388090a9db09cc65952e1985253b497047a58f4a53caa80c53b09c953fe25d84b700d214d41d654fd897612dc25c84b5167a0e0c58d54c58d765312a7dc6bd298953e600a8102a9ef34d49c78c1ca5c312e425a92e0a9eb10fc86f52c9887e4b228a3c42d06e2451ca79c4b70972169c1ff54f188520ffa3d2c79b0f4953be94894eaa9db1ea43bd4c29897612e461454eb896e12e406a8400a9d3038400f54e780620deaa72c5ad04b54a9e35c8352a43713dc3b492a70e36486aa71c64f09da15628c0c09d23011d9e0d88766a9c30cec2fd869aa9bf156c27240d780f2035aa6ec60108c1480609692012341536e05581dca9b3077481a54d7a05e53441db54d58b7616dc34d54d38bfa1a6c2dd8462a9a3029c81154cf8a0607722d8c5b10b5e1a6a5d3c5a901b22e9c9728402a99b18c432854cb81fa44328a5c09d229553262fb85f509c9531e35f82db21d516362b4858ca4a706b492954c58bf2188aa61c1ad00ae0934929d25301815306129945aa63f1afc98f54bf8a5241aaa5ec63b0c6e1a1c61d85e30d9a0e2483545d78bae30eaa5dc5f908c1106620c8490a97313c43e285a926312786a5a89e1123a091c50854b78a121a6aa5ad4b504a6092448654b593ae092c48954b3803e443401e823ca963284c48f8253148152be0d683488e6715ac2c68733046146062b791c9230208c2a56d253017d52ae0c1818b011e504492a54a78a860ecaa52c6890cfa1682a4fc52720d5527633e86870c45526e8e091c923031e5c39a4035806a12ca1a2c6af23020d12a46c4d90a72188429653618062161c27381f126c1517ea2f86af04a6248448888fd0ca9517e50a934d13ee1a8432a53038d5a06949815443874a15a435085570c6216243f687590f2e1204a19c17507a5503e4b98981049225e2a02c2fb12ed4fd696992fd09614ee618d909ea48701e49469243003d2abe4d18aaf05fa2b829a6c979142a0bf44fb49cf85f6273a4cec99d26994ea635686a3160d21eea2c887aa6ff3d5c71083bf1ec14ac601192b0a56f13b495b5273804e49ca910c24b2441081e103937ea71f05a4a3c53858d52503a9c1c1a728654d5e2fe93b8a6771a9ca0253378c6e4fd2982c5ff271d0a8616482a0a3e3191c8f852f18bfa4e0a8c7c56f231d497e012925e86231904188523f8c0a4d5a8ecc50d2675436e29f92f08b7b043c2de501f86ce407a693c4bb1a4d1c660e28718a1670cd48ec4b33939642ca155c0550d121a0415583290cd617a4899405585560154599946b22561a3c1f980c907ce4ea419482210a824c1481782b5102e38b2155c6650555415699f933d266e093c23a887a85570ca42af8055166651ac9d3854b2256158c347821f042e0fc40638399055644b486d9055102e527415a818904fa4bf49f88a7d2946529ca52505580aa087c10b80c70732436c2af82ab225a0e741f88b3328d64e9c895864b14fa415286dc68f08b61184a559240a0ab3d0479e8f351c3213a4307843300524152155c05500b60e6406680c70d020fc410b86890652157c599946b22561a5486d911d295a510ca4d82ab052a48fc252849d28be4e1291fd23f087e4e16a469384a937526ca46d49f2696093ca4654ad843e1a3c40e949d270a4914a55c18900f652a62419430a887) (q (ReplayFast.packedGroup 6 0x52a6903902ea94f0934573540384a2094c504523585060882518ca3124694ef64f1824b123d4e6e087845e9f473e742148fa2a70310d42198eea839714242fc838e8013089429981cb001207f29b7c48309593efe7df8a5b048a2b9a996d32d048609044a3532d94b60934494528f896212b4918c483089d43c691884b0a16b500c256414f89be053a80ec21722c53e061b383892701298e4078f8114c53e0e0c1823c9f03090c120894e94c724c41268a629eff1b7c78cc2612079029618e90bc813f029404f83b69def4bfc03d4c9786ce0e24087845f082e13925e2c67f2779258e04693d88efb0c6ca72472f84464762006c2e1001a07fa377c66506591b968ec86df229a40f4887454d8cca158228ec0a304790dfe2fc845e839b16a40e6434d8c0a4dba16fc4832845053e102902a80cf15341e1851d1b560e647bf82df1f0a019c7c183c11f02053c03c84e7001e3e1c2a5807d051e08820a7c54d078614746d583991efe0b7c7c284f500ce3e0c22983c11f02053c1db83cd06f23c9c36587d30a9a0f0c28e8dab05be3e1427383991efe019c7c1800f1f0e161c95681ef2ac1053e2a683c30a3a36ac16f8f8509ce0e647bf80671f06003c7c3845309ea0f047c084d90a8e3c641a68479029e3bdc8bc822324061cbc3be87a106fe002c200842b12c50d361e083c30a9a3e042a3853f09b214746d58e99069a053c77b434da04645e20a7c3c30a9a0b7c3728f8480cf0f0c2a682df1f0a14746d583991efe13d41af834d192e1b9c64e83c11f02120c06b8e991e3203940e180632ab63e1c3078bc50256062403b8c3d076a137c1e694f50842108c74b842508a24474013837921e21dfc3bd8ef70e621bbc3d48067006e480c23b8011045a03c40a78086978b15341e183c11f023274373834d090614746d590d1178a0ecc1f3805c9ee71fc49474bc587861534373834d0a3a36ac64e83c11f02120c74c80e507320b7c7c284d909be108c88e90d71dee1b960338f268a3b0b7c1a683c30a9a1b9c64e83c11f02013428e8f8309063a6407283a107ae0ed41d9807709be4e6c0cd451d8a9a0f0c28e86e492c70a4c74b451d86c60fdc1e1854d05be3e1427383c11f02169c28e8f7f18560f5c78c860f0dd63bdc27b81eb17ba4072375cbc5221d14761e1854d05be557c7c242df878615341e08f81073e0e5c6d58f7f00620b7c2a38079205e035c89883cd08f23e0c229837b0ef61e7c28e854d07860e7c6d586e582423a5c1498f8685bf15341e18f1905be3c9a28ec5a729e10b7e2a683c3072e3dfc1cf8dab0062008405c82df00b207b40908f73050e3a5a16fc54d07860e7c6d583971efe00c428e8ef70a0602e403181c306be00841a686e7193a0f047c086e10dca1c9c36486eb294e480c85a80d1010e088c16f814703b60114020819b0916051228ec0b90042078c996954e869b0f0c2a683c11f023c9c28e839f1b5602e41a6854b00fa258c831c28d0441258e2a683c30a3a0e7c6d581211d2d0d361cb8f7f073e36ac0c0854b0a8e01e481792db22620f941f38f8308ba114c4af89170aae093c0f181ed12c6252477b8f730d720d3428190630cd514762a683c31e4e060c1e08f811f0a019c77b851d07e60f94817914f2222476402e83a08a3b15341e18f271f0a019c77b8587078252a47c040678a9a0f0c2c384e707823e040f284f70a3a1f4c39386cb2a9e3c6403c8c2b00ce3dfaa54d1112952033402e54a9a2223e147938dab074244bc05c81f118560f5c88791d9123a40e4a54916280cf1b8c5b18453079a019c7c1556185123dcaaadc43d2ab5557ea9b8f26a5af0ee479592d6aa6f0084a9b54a787820f0c2a68f81002601e40ed8f190446480a96dc54309120ee2795c0d7229a0ed274cc07507b60ed23e5c489294d172e0ee87750082408a2a6c39b1d323cac89b8e9f09ce526474e800f16be3a8a007c45309ea0d7c30784290b4e4b6c007800b06fe1dec36587770fc61f4c3e5854d0b953a667958391226e3a62795cf2b073a0e440908dac9e5744cc21280270876557cab09563073a3cac6d8556381aa4b6e2d384f509da114c30784030f3a1e6c36787f125b55586090839b073a36caaafd133088e04841ce8db69e5754dc795555d86c600c422980110f46100aa85c03108a6542c200555b8b6655662418420aaaf17ac14a5165a2ca02f2387c1070e1e0a82aaac1a1010646eaaa9c12d05fa0552aa8d5511242094c50a5551849e09444a9554f844a480aaa6c59b0ac1552e22493d8a39b13048e655498646470aaa3c5b904dd42e635090b88903094ca324171874a18d4098919309021ecc0b8879507a55516898844eaa873c2c79182e11e654ba6187905a8187133c97440bd817a05c406152c18666041c38951ed83120bc28a8c6a5025e4b0217ac09b05e9310e04d9151188545a62ff82630575120626391ed09010bae17c9169025a0baaaa0c2db29c954f635f953b85b60d4a0fac723038e07d2a72c6c306a54e8632093a0a8ff0c8c953524b8372492aa1cc6a12871504e16a8350a5db13ac83f5153a2a644d294dc5e50c513fce2fd862a9c6b51fca094d0581b2539267fc53b077133c671a819a99d713bc27584f11fe5335621384331cad32c6638856099330b2c5824c7189b214b262ac4e10ac130161938220978b) (ReplayFast.packedGroup 6 0x195447ac8c10e9f11d423588c52b3622fa32ac2fd025a041c19982970342005c26e84bb01364b0436c817d102a1c143a79553234201f40fd82210a96077432a90570d421a8c47548a18636068446388a111e212ec04d812d25821f1c89a847511ea550447b482b86ce0dac22e47d186b61ae4191947f06ae060c3e8903505aa438a3e8c7d106b5208e1b3836b020e0424444873911ad1f4698795a28bdb17b49dc88368bdb005c26e836706d6432c41185ed10721f4441e947f0646470c0c1903503ba1ce416c883308d220ea3e8d1a51056412c0fd914f0636060c8e145eda196208c0d28857105e15a435684c720a6492441d86bf10ae20bc25d836706d64694415833123a61f442f6831b2b1e0d5c41481810be6118c41952498d5a432c41181a510ae20bc26390530ad212ec1b3836b234a20ac19891d30fa217c42f788290e7220ca8e9c36906d618bc3198635107a20d435c8323276e1242890c17f06a9432ea638475107543260da831d28253f367e688ef0d5a23ca7e6c6a70d5223aa3c5c8ef08da235a37cc1b524910c960da8325219119be33e83568adb1ae418693b721950d6e1ad85770df113e61008220879f45d48e9880686b70d6c45683ef0df10d6e41688571146138c1b2836706d20dac0d7878b11564634448835b09f222ec3518633098e1ef483787f70ada0f3c33788b91042210c24d88a50bd6171c32883bd1f99208604195528cdf1be429586f910ae228c41681af09f222ec35184c70f7a1fdc3dd836b06d21e2c455918d1122026c25d866f110256a41b58369231a2244198810b0db2119409688a50936210a337c5fb104115b64168857114606bc27c88bb0d46131c3de87f70f760dac1b4878b1156463444886f9097649942f6856d117219bc45485f3110214ac410c6bb1042152c89148218c6619442e1938c8cdf17b49ca456d86ce0dac2f885ef11021ce445444f986d60da43c588ab231a224425f882d0df20cf435a849d0c761264421869b114a020c09684f911721aa407b901689f317e41b7c46511510d6e3c588ab105a06bc42b88a30136006c1b4836b0cde0d6c1e3836f0d4613e21b7c82d10ae228c04d81af0cde0d6c1e4854b078e1e2c45586f900360da41b584c70f7a41bc1b784f99176127424c8091114a109c725436f86d60da48c688912aa6210c24d92d1114a19f4891852b08de22e21adc857114620b404d81af0cde1e2c45586f910420d941b4836b0106210c24e849b25a222ec452862f0cfa1a8c26387bb0f7a1e443fb83d107a613e42b6835b0a960f0c8918f53073e02e46eb435b8b0a0d6c1b4836b078a19441b7842d0b8e17143e48fe70fa6166c28c8fe48f1720b40d784c510ae228c37c809b10420d6c23c83a5269e152c33783c9078a02042af88bb094e1a8c8d68631084a1eec3de87910f5a1fdc1e883d308f6194427c856d0b4e13c4890466f8f161e3c3c887c10cde0f4a9a7c857114620b40d786f901364d3cad584c727ce1eeaad5c69d0d52448c29588b8a7cf215c45183a50f221eb41e991930ce62244403820127ce210a9a7c82d035e215c45186f90136006c03e8091269e448c29588b90d52209c803534f90ae228c34e867d098e513c3dd934f11211be637c8860ab3b11744544e4f914622cc1b283691176315435085571c9e125cad588ab074a3f4a727c82d00360da41b588430122020c8bf8e4f11220e94ace55ab9166155c350882d1146026c24b88ab0c620e948ba8793263a1fdc45284330ca156a6acd88a88df3215c45188b3105a094486e86f9104e22cc45d86a106ca0da462a85571bba37a42c683bf0fda569e37b80bcab4b0bf432a55a390ae0fd237cc8570df222ac24a83f48df320b441388b304a2215c451809b074a45d43cc86f9034e0302ad0c083196d215e2c08856ab3f2244318959da31a22aa42bc36706d202bc1f04827905a015c4304825904a09341208826904b20941238856ab3717e49ca559986ce0da42b1856907c222f2439c36706d2026404d8872ab2f11d4235959711a217e4464559186ce0dac08381092b21565e2359395119156562fc86cca04302bc8104ffd9ffa445aac9c25f14ad56464428739119121ce45e902110e5563e16c8352ab1b136c292871ca98b14aca62558b8aae4552ac4c31b05aa53924e8c2d113a1561e1298a0eab0b198c32e869a816f02dc2585583a9aa1082abcd579147534f669e83c317b1560617d86549a530f0c1df8d28aaff06948a0557d8d7a18aaabdc4850c91463e4eb918f140d54ee35f831b2a7555e648d824b13bd55de29b85390d3502c69f180b0aaeb06040c891bf06ad4e4e1c48605272555ce5098a0305f62912ab8c96f049a2c1aab7ca0d13ee464c503556d849e251aab5c24d15fd55a685b84e50a7a408a568c46f15a1559e33e85c0a4b317ec92c55658d6618aaab1c5370a7a458a9fbca3d08e62892568c4751451273e23a89ae933f4fdc4e7899f05fe2b424e7c2f9139d557e90393e92abd521ea438afe841f083c2bd9162aac3060c3409022aabf40bc11c4b4988ce2d225a1c47116850dfe206810f06fd490e946830f2485553e2d9842080e701cc03a8548a9e34d9c520541788d6505aa58d4b129e209441278950a9e325b41268b04a94f255ca538a269f733ee475a84331d813ee621a84371f71))))) (q (q (q (ReplayFast.packedGroup 6 0x225c8c688d482a7068c0978152904f18c43528652903b11ac46f48078bf6495a3e8c18f0d351e2e27885a91a0a1d043fd92b48e5717ec15a46f381b21b76170825d0e56429a203c8cd11de496444443ad897212dc203401180221e241d6466d86aa503232ac6bf211d17b617c810a87f30aac8b143ed8d7e0d4a1b7c25f056a0acc34391ec86b741041b8431d8d0e19f431343198d664ed2092c6870cd5042e08583e7063222ac09288bb06b6062424c88a5063a22b41b3836b08ca567218cc31d114622b40858125117605c443783a523964dd43c9879111221ebc3dd836f10860c640fd949b07e621a21b7c8070cda45aa18ec3f1021720b409288bb07da22b408584a306dd042e1f688ad024a22ec24a88ab096e05c418e8ffb116621bc4168099066a128c24f8843114a068409780bf0e121bc437985ed20ea1eb483788a9213605541fc810b03f60bdc448949511010fb618e88b3105a05c44378c79105a049445d83ed115612741b743ed905a0fb423c817110de0c74459882d226a1eec83a909b03f6131409288bb09521b7418c889087db049445d84a506df020c421431d863a19521adc36906d6544a18ec82d07de22b40d7831d024a22ec35a817110de157c1ad88ab23964dd43c888910f7618f418b84c70cd61aa42f288b886b7049445d855f02e2006c270836506d20dac8c68499042222941108667051a3f6a18ec125117620b400d8091063a1294452431d863a22e409288bb094611bc456431d824a22ec0b8886f06ca0dac2f2816910c2090c877412586d20dac18e8843024a22b41b792d109361a1c1ad88a486df0dbc40e878b11460fb43e8478b86de1f4445581710f1621ba40ec8ab024a22b4351817110de20b40d784c70f761e4440e91cb114520761f2836f0fa3155c459478ba6f21e2a1adc46506b519561f288a286df192c09287d108f2129c32a88b3063a210c3c5810106dd1e2e09288ad0d461e2c263436f824a22b4351836f06ca0dac3de87f7274619423e8c125115a1a8c18e884306de0da41b588ab231a4b4424d81390d0e19f445287d1098e45043de82f70f1a1fdc32885c30b8e171445c881d00fa05a41e59469085a087c771481d863a210c3258171002e0d941b5881d25fa01744138d72903b006c27082110442553414386248fa30494456865511661e2e0d783f31059195609288ad02e221bc2b58585035621a48aa4125824a192c1f783e307e2393a092c3ef063a210c250864b116631542ab88a5063a210c1b2836906d64e7c7f881690516049471645ed820a20aa1b7c36906d618ccacf431d863a17b432a836f07da22ca32ac8ad034a1a8c0b8886f06d20dac45184c70f761ef43c8906f0fee472c8e488ab231a2244aa983c12b4917b618e88ad034a1a8c0a3864b06d20dac41684c7095a1ef48c6906f104222421b7c17110de48841f3882c863b0c741f788b2863b05c4437922107e220b20b8c31d0caa05c48248843117617b4459836f0fa2224431985572afe1e2a3e8c36f02e20c7432a9049117617b445988571146210c1b4836b231a45c4455436f863a19540b890491176210c05182f705fa22448c28201046e1a24177825f21c505c618e9049063a0fc4456885711460c743e888910146005c26e836706d60fcc45985690d5a05c44558499114a0aac11e81dd0e720dba3e8c2ab2309195618e80a310ae412445191a71122195424e88ab0946464c45687ad0f760fcc45981ab2121195618e90490caa22ac45d85ed11661a8442b88a30ad2028c8d3889102e21e2e1f888ac8cab0c7482485ed0366023c07480a3067a0d9426e836906d612fc968813903361a2462a839f047a0a9c855881d1c5917b61f9831c86b74e54454431d86b6195418e87d086170c2c7fe431d863a0fbc9b6884f06ca0d9c23a90dd10a614ac1d0431d852e21642f68857063a211442a88510d42437443f883e863b17b418e94c7034e0a5c00b84dd06ce0dac84f91171f9a19fc34081dd2aea08f423180930f16131c3e086f510d611d4479486b90c62194234886a90c7069c449485990b20c7c35c801709ba0d5c0c194d890b317b442b885890b71a9c42d4859863e1ae443183568fa319541ad85ed10b21ae418f87d110ae0b54ac4886306a921661b3836b10b21ce416a90dd2b12220c42888d9298e11b4479488390ae220c42288bf298e11b44624883910621fc052883e90ff069c02b887e913b1bd43e084c691071a7435090eb10a921fe128809b01821bdc3f685690b1e14444e54863834e06d40de8845107e213c428809b00ae1ab445084c690b3069c42b88411106223c0da94c7063a223434f885900ae216c8e1888a90b7026c2b482510a2e4522411c2a903b91f4684b88408cab0d6c2f687d10caa0d9c1b593b91046223c478873908d62372411c31b10ae216c17e88231106562486e88631186015c1288d969047216c096833127720c6c0d084bb013621fc44488232b121b6443388eb0de2224e02b8bee90ff0bf431981a12afe485c825854b0f7a07ec837822100fa554a42dd3b9234a068442b889310fe226c04d958910b622748ff92169143094489d4655a34a17b40d08857002e13741b4836b052e0ccc083831b2772228432a8893113612ec04d92170f761b64095812f1132124433e868906ae07747c1465590ae) (ReplayFast.packedGroup 6 0x22223ccc15711ba21240aa860902a6006c2f684990122235419483e70f3222fa0abc84902aa06a40a9807d06ca0dac17f881311ae17b42f3844f01de055a409c15300361c461f8809082ab236c23984751192235c24f84a102aa2372387c4a111162322379cfa30866109c7d546d98b5a1bca203c2ff0ecd054e20384750e1e101c0a9846b11b5054e203846b02a513861e0919c82a7101c262870f0db221fc38885e706d60d9422782870c5203bc270852b10ca23640a988dd10861d3e1658171849e31220a9c1a502e20b2c17f815327c905c635681a502e2042c43a8655106646a490b4711910a2122387d3950d0e0da41b5836708ba0624248959b080e11d4471868f03220f843a784e10e7219fc0c0866d0db213141b2922b10a60e9425685e9089e0a1c13e83551f260bc487446d9880e11c4acb45ed898a220c23888c889c3101c1b2836b051e0a3487d8fdb2b2d101e38884e10bda235c2128407109e11b444044078e2213842f688d7105e101c10e8147106e11e425644078e2213842f688d7097210941b2836906d6129424c884f11be20bc0978665089e11b414388ef080e51ac92c86290db2438c29588c110ce085c11c83a528fe0b14a2c8f388bdb1c44270836506ce0da41b5939508ba566c414867f0d0e1a3c0c48181032223bc164849107c2237c4608813074a23c4252884f0e1e09642f492f5089e226c14682871f260d542f648138c961c442708367272a0da41b5845d0d0e0624248889109591386418882b0926127c250836506d20dac409844f050e4284085884509c2566c35e86271092235442b85fb05fe22fc44383a505823e4a270c49f10560dac1b28813089e0a1c41890a1108a042c25084e106ce0da4423484589c20d941b3836906d6237439c959b1089204e418882b093e13841b2836706d20dac2f382892142212c46e88f70e724f3c409484b90624284085882b093e1284270836506ce0da41b5884782aa1ce4422d40d1027204c71641559092055446d483186ca0dac147828d089d20ae24f84e1105e204e1f785608e232114388882b2b3623241f883ef1066236440983e310d62122415c36706d20dac41588c911a24e5422e88292b221a1c347818903220ccc1f8849107de0f8441888cb119e22f40d388732b320e944468d27025e211a415c47311b620ac1f78876908b233444188d72b3611cc477483d8d4a494a41cc6510c6618c444c48358d5e09242c7482f86ca0d9c1b5882f106a20e41e0883d1c7d20be1b3836b105e21b41df8e5508a6392241ec4531c7920e61b2836706d20dac42c483587860ef4438482f86ca0d9c1b58fd908a63f2a388c3ef07e20f8c38884a1093e124c62a8835108a230c41788c6906b212c41a8839107a0e942ab886c9097212c1d2886d10e2020c428855710a921c61b3836906d639142298e4a9097212c472887111c11c46084846709720da41b588cf10de20c445e81a10106026c2b488a11196463424a889511a60cc409687111041228609783a5179e349a449c5692611223662a8367272a1a3c1b4836b08ba06441f081890d0e1244acd84e3119622f446788d30bd60e94a2185570c1e3fba43bcc5509c60d941b5842508e617ac47b888d11e5211e251849f1126211a438d221232e05c443b482f905e48848cb817110e1224e1b3836b08ba06241b493950d0e1244212882b095d22460c08189064e48aa447c8d10942214a445c3ef1027128c46e849711aa18c41b2836906d6236462a85570d423fc42e194cd10261d64445847b084e3f4a435c8bf10d60684041888e90d7094c125886a911f15a404d90b9017e237437884950f2223541d2917482ab0bfc0d186ab08ea0b3c46b935309261d8c3ae88d50e161d643fb812f02aa41cc1e0921482a747940a94843893e126446b88d50f32210a446c5571fe1222e23888d7092e0f8c46a83a5117d22262f28fda910b11ac427488388ce11ac466488191de233443fc1010bce43ea436c36706d20dac436486f86ce0da41b58467108e125c25188cb07de0f8c46988cf18aa22f42ab83a510db3f9c2298fe290d705c443a485790ae0fac1f488751066488446c486999aa38fc2148e4290c310ac21a8fb490b33f3c2298fc8906f0d941b3836906d6237c8c68499113623c417e879310b20efc7da84531f611b6642b8879066a04240cf83e7106e02641f286d911d61bc4041824b017d21661b3836b1c6e114c71c484382e221d445f83e710660f9446c8841810631e241fc8d923ba20ca3c9c36706d20dac7dd84531f7911561d28335239615bc04e87931a4e1ebc22a847c8f33069409784b706ca0dac23588db0bc6113c077883f02e2042c43a82db2396027492c87992582221a41fc3a5034a04bc35884c7202e1eec38380830f22225c41991c90556461443a483b918e472c472482d874a41ca414c36706d6566c39c888d08e611d4442888907de0fc4250849f111620a4420888f232e48840b8886c8cdb0af4336470f86ce0dac22e819106d24e5434783e103121a1c248873908ea213c44488df1182067c0978333054212dc3878747013602743ac883710f2464c8c2889a90570d9c1b5845d03220da49ca868f07c2062434384912b360074239847111c6231447784a307e2040c429883b01ee020c1d28e0682a70da41b5910b02a6)) (q (ReplayFast.packedGroup 6 0x114c3714c5999ea4c8c62c4c9599d249bc64a4d4b9a12352c1de8d2e857f0b3415f4fc98242048c5be4fbd800a2f5a7ddc5a70b5233e498d8c9c90cf3e8c31342f185aa0bc49ee82b70cfa219a7d8c6bf10ce295a7d5c28f2a593e8e2ed84e49f3b11c423a8a7895a34fdc5688f9388e228a27c1c247049a277a72ed1d92239395623591a29ca316a4276864f0a66174c3f887270e760032240d27b03e61202727c76f0ed61f8c36790149c971a948c34e498ad6562a722c6a10aae484a71fc5f90c4d163e356858e9c7b155c9d948218342208271cc40908b92cae2b5881a808f32946868b2a8087011c0214e378a5213926b3c6ad22d5351e04190609a4f050c323830f27593156056801e988b08242724bef811a228a5e7c1af22792e9631d866a86cb15a41b24b658d42155c90a45458d1e1a0431245238a06187481b85b10a8a1392290c523099a1482282c505296d005e00b9242953f005cab44a47802e56324f0c0172411272e00b9440829f005c0a74987802e53a22ecc0170bb123de00b953891eb005ca8643b1802e0ec2479c0172a0d1c7600b871c91e3005ca8c48ef802e261a475c0172965239600b91d691c7005ca5548e1802e52fa46fc0172979237600b94c891b7005ca6548d9802e464246bc017293d235600b94de91a7005ca3848d1802e509a2bec0170af9233e00b8d66919b005c92848cb802e4982464c01723f9231e00b9254918b005c92248c3802e42da460c017231522fe00b9112917b005c88248bb802e40aa45cc017218922ce00b8ff8915b005c84648ab802e420a454c01720d5229600b90029147005c802401f802e007a272c01709c922868178f2b292e534244fc5bb090a108a38cc0d30b521c623e8c18d0fa121e6350887891371a94ac048358ad620d244cc3172371225e17f9150912b079c90d48918982547a407c80f2969223e16b9592911b1afc54f488b897a2d9220cc10d148d04f609e84188baf17d42eb48898d624ea2443c3132929221600b910c806712dc019488386664cc2440c1af200d21fe26d93da90fb091485948798496478243bc19f22dd21d6352937c90e7070c880426b8bfe09aa438c133282121be05694148e8f453483e422b8be2041c19a84b7026205f4998874704560a8a436d21d098d21ae1f784ac90cf06041aa48658136494a42cc2cd0a2e206a00dc1ad0035215e16594c2879f0e941e74855a0de1d741a14853834e015c094466f85da05fc33782ee90a32144213842b1d4d214675684351f39213e0cf812319910bc6343867f060e4484178484b802e5122424c91f122e11a448d48478a06435a422c5a90e421742421c0170bc61a1ca5f8c3a907f05a4a81483b806213ec0f18256907316542ce85b0906f17dc2874833a8fa36dc2d68df0906306940419006905f298c4f0482b892218ec25848299c3e3d4c1e18f62904b529c40ed4032ada245240dc6af260d204e2f284a68ffb1aec89147b5a306062c54d47998d7631123c9c7b5232a206a39cc5fb05711c3e31e831721e919ee85e91990121138e72e8e511faa0f04721433186621a9c271405589760152336c2cf0bdb06a4a6044e38ad219ea26ec0910441120680c922888ab0aac28e436b8f361fc4a3b436989d24aac3fe41b38366023c07443678d8643aa1b2c7970eb20e94a19917282af0bf4884415589d216aa0a9cba50fe1042e17682ef02fe19f41aa40558ade351a00ed4290f79006e2b48480802f005c00e846b002e00740aa846702a6006c23680551102024202ac155002e00740ab88eb1106054c1b283e711ea023c442819f06ce155c47890950932042c40e812f074a1154194805510f21e4c8c285ec86cf055400b801d02a6023c442819f110601f41b4836b06ce463424c889b11e21a848bf436782aa005c00e8153103a0e9410f886c82af055400b801d02ae11ac23688ee82af005c00e81551106054c00d836506ce14ac1d080c910fe02420aac15300360554250871082ab005c00e815300360fc4048814710dd005e0a984e306ca0dacacd8155028e05a400b84a109460fbc2f58fdb111a223a00bc36706d611740c08739272a19fcacd815302aa1a3c1b481910d0e0624248816d0cda0d9c1b483e1011e0fd48e1810b011e0d9c1b483e1002e0d9426e815703ba0b7411e88252815055e085808f02d205b42a582190abe44648a784a721f6170c0ab943503621ac426387bb0f7a1e443fb8839107621f20abcc49113e21e446f9375118105560aa93950d0e0da41b5836708ba0624248867f02a6204c25684a902ae42fc10c93cc82af566c409801b02a602441f98fcd02aa4e5433f908f27e2042c1b3836b08ba060439c866d00fa055c3b1834721f211d42f6d467109d055e829870b098e213c616889a82ab054c00d809107e24e54343836906d60d9c22e818909220ca4256401d803a042c0ab8323003a042c0ab86b902aa054c00d908f0121055e0aa8157003a042c0a9807d0bda1c3c059883f11ae23743518849034a0da41b584ad0aae46348bf88968e1f0554a0d81528bdb007418d810a82af204c0aac70f02a605940b4816d003a042c46b85ed21f6055423a88da82ab0d941b386bf06aa187c1d080c921b900760aa801d10fe23242f6888b11ad00760aa801d06ca0dac0ab88dd0f32235c24f88c90206) (q (ReplayFast.packedGroup 6 0x654669419980ca0db460c84eb0c1e51a494185a30332113c670419980ca0db460c802b098212fc98d842301a2048c07d8c91032b05341418c94830f2f5c681931b17ce4a0c5db408780ca0db45d18c190966001491d876b0d9e00cc03284eb1a2a063ca9a858508da1462002c065031e0d5425984eb0d3200140c38087179a54d45d1858500560dc43b586cf246e3f3465d82891a39061e1cc818e800b0d540c7839909661a6403284eb005201f40fc83710ed61b3c91b8cbb0ede1f8c00282891a3a4a0c1398c9e810f01941b68b6b084e2dda019c18f010e0654019839f097a0194260836d0d061a442598187172e07e49938b270332188c2278b4501de183c0028be6833312cc03280350dc62e8c36587692475061e2598065030e340c01a8d210dc61b2c3b4842724762e8a0c3c4b30d0612f426086910c4634bc3078b448067021c0ca84bd0982061c0238d0d06aa06645b084b300ca0db426084bf174634cc015923b0ed21dcc3b7847502461cec3f18b41197e0a24139844f1a5e32841fb80328333130c25f8065098212f40c38355076613641da8013172e4c0499184b30d2a0664518902303b62dbc0f28c8707862ec20c3c18f0d061a440c3839f0c550dde0e49180830f0af426082db06ee061c5108ae31892093c1268b2907e625521bbc18f0d061a442f386ec810f1a0c25e84c10d22130c58a808708e22c2c2f386270f320af416d8b17142e05c456b41f980ca0db45b584271832340c7de418780ca0db4341869116d6109c60c8d03182a0a2c31581871989065603284c1097e0ef41d281951682130425f84bd167a1a0c348847103562c942f386230f3214444498b3e832b130425f84bd252501960ca8064810f12f426084c3010e2c52007c4e9001d06561ce818e80cb01940ca818f009a1a0c25e84c10d22130c1bb8b1508da2c7c31386230f320b6c15e8511163a286456d86af0352093c1a5875f0e4607e21bbc065032a2dac6848fbb031e1a0c25e8691097e130c1cf83990966188c67784e90c1e23b41bb8b510a5e0eac1d98cf486ef0d7c2e887f10ff21f243d5837708ed01960ca818f0d061a4403286ed873e188a032c18f073e0192043c4c109863952032c19516d634247dd84c1098612cc68a84e90c1e17443f986cf1f9a147c72a81951a123eec5b584b30c1e13a42e887f90dda063c25e84c110264a2c0648c75179207bc5d18065004e021c65a814d05063362409c18f009a026c1288bce895713ec3e4419585122d7c65a84bd09820654023844b024630221aac39f031d065625e84bf0bce204a0c3c683030e12ac30f8355032a12f42608471145a2bba0cac683030e12ac1aa819509821a44571828105820adc550406580ca018c62c4b779a0634425b9c453174d2dae60c8b6b1a12308c2138c0d1a752dae60c8433085230246068cf8831f2dac0c78b73181a2dda5b5c18f16e62df45b58683097a1304348862714622e040c78b6b16e62e1c5be8b8b08922dda5c5ccc519a6109465a844f004a46dc13e87691fb232425c0cc3103c631aa5b9c1270d22063c3418b6b0c4e2e7430984c1097a28c40ca818720ca2dcc40b81e1056e2e2c12c827917262e04229834115e52e3e3ea87f2970f2dac0c78683097a13043488627008d2dae5b584bd098212fc409804696d7112c0c78b6b16ef3f245ff4b6b831e061c0ca86830d22179c147827f17d11a2e2d38bdc831f2dac5d1818f0d1604845c3468b8d16087c5b5818f177a130c25f92ff17460efc5c7468b96d61a0c34882890506188c144868b0d0619ac25e84bf094e12b40c78287098212fc5bb930b04fe113a5bbc18f032a2dac34184c10d22130c1d0910f0576422c16e418f96d61a5434581990d0612f434884bf09860a241418623031e19ac89984ad0b424ff498e418f84e60a0c14482870d1606640ca8683097a061c0c78691097e130c97f821f2266085c1ab816f087601ec16e84ad0b8203b415d88b903aa007a5b5c39b16ee09cc1418289050e1a0c0c38c61043e0d5c341868b0cd62dac25e84bf09862fe416e8147052e41e42538425193a30446468d4a9823302460883bd183d32366469042993b327465483bd1941323637d86fd0e761dbc95991b7193931861418187050e063c0b78b7704e60a24341835717f31a2c0ca8683097a1a4425f82dd057643fc2cd8c6096ef0a0c0c7827305120a1c15e8199030e0b6c5fc8b6b191a05bc0678fcb1fde51ec5bb4fef8d2a1a2c0cc84bd097e085c811882f1f6612b27e5c28905060b6c143827317f22dac64684bf030e063c0b784bd0d061a2c6304c8d8d161a0c25e84bf043e19ac6468425094d323634a8199042a087c34584bd097e130c83c84ad0a924ff430486910f3238dc7e585a319192fe634a868b0d222fe410f821522662e5c21d85491fc7170471b4bf98d1612f40c3818f0d2212fc0b78bf9226610ec25685c10aba38da5fcc68b0d0612f425f8c6096ef3fbc5bb8fe302422e725bbc5a917f204845bb4fef96d618247f78ff9024230227fcd08702423f8a7f7cb87210e2e72646cc75210e32327f3c1e51fcd2e4e26084bf16ee4c2c5c94fe799ca207a7f1cc23050e334a5b5cfe3005600945b54fe39812008c5c34fd98f3604727eac45319d24a4493a4fcd9a2a4b627e5c695033220bc10a902299d3) (ReplayFast.packedGroup 6 0x237443352198d76189290ac55b17913e567ca8f3303e236e212bc02f09ee095a904cdbb07863712780cf0129092816904934d05fe0be45025209930a50144bc51ff84ca0bb28fec26705dd47ce319919b8d4a466a5d2cba5095147b6256843f23c323d42e050f9a1f24a32862c8a308bd37a645e90c49abb37a46ae83bd1ac537a61e183bf1bd1477617e8a4ea3af039446044858962121422751d38d763fe28e3c8e327f93fe67fc85a0803b1a8c00e84c6a37f1aec7fc86230b4217d42fb88d4a3730334063819a9c9f393c1d54a478d76291a8d1c5b301d946562bb80849877237461d519191ba40dc32c83aa80ef01dc1da40898112007a8c6c63b07553ed607e801e886310e42188fb4a09f1a1c8274ff98ae215cc7fc4e5d838e0764310c02d0c41123672e834c827f136c09f848d003e04ec3e1518b831201ec45248ed91ca23b20a0c41f1fb504fe0a0813f0c91460600f92dd02793bd64789508953b28541628a9c9de3397c77894691de945d650782c113dd27b650482c113d928ce519846b147d30263418c089027204ca6e84e4a04b40949374d338c0234ca8b7cfb71f8e3dec9718ebca2d737546e48d6d25c636a2563cac70571454625980e5089d452645282dca27b136c2f5513b85a20b2c4d7512980e2122c1da51218676139467285b92775445e214955ca227004c0eb510d8c0a045415c8273069944267a58d9703d63bba882c27905060ada44fc89f089d440627f8606a1fb1ad433550fb9e9e316c74250f9a742439a874c5f9022d438e92e92f2a1bb2d4458f8acd26ea2a1a869ce1700ce3cba868c123024e35a268ecce5056d33d668e8cf4a1970ec42565035a43240d2862c54909c916f68928c970b7942e62358a0aa16f50fc25650b3a7ae2a1a858c9ff0c6628fa231c463008d42367ce8a74a10741e42a4507d80e20f82559c12f156541ae2d88723089d419634786810c4d395e28094dc897b0ce41d584bd1cad4186349819308c1413e2a488f2a09b03fc00f5043a5ca49d2815c687205540de46e8622a057152467241df8bee077a813c8dd0f3117662b885d92789407e39190c6a02b06140cb80ce8d2b1a541d0500d9652075a803d0050f560512802c0cb018a066a801cce507553ff698a8fc9867a08e481180411f913fee02081dc9847004c6114ff99f464c527f7c6df07413f6685a801e9f9b0b044874fcb858227d27e4c62103b93ef6076801e9c0f381c5814fbb8a72395e32084e49c9f473430084e49c0f11ac57a4d4b9a5e34ee571846b15c934ce1c4850e9a5f11c42338aee9a430e841f2910e890318442404d1da162048c6a64d1587ea0e841c180469a2323d49e14d09885e10e472b4d0381ca431a67cce031c1e10b47044cf5a1623552678d4091db933be7018e0d077a381a672c6030bfe13922bfc57f0af6176498a4ce18a860eaa65fccbf0741083610684e499b347348734cd388ea2cc2662c53d09c9021e27a8086997f0e0c1fa4cb58d1e1a0465a4cbb9152316263ac12718e932d62bd8866993b327430a86131f8d32b634286970b4132a66298cfd19bd328698c80fa993f0d441a98183237d32767cc860f1f29073630881cc992b40ec97e4c9198b21a1cab248db8316060c46d816e9047142c41148d38d6a234c2d04c8d986e44ca643c64d16da0a5263ac1231ad92b3e5678db898d7071c01685b9055a28b42724c61905612a262cc5e518631acc3354c23802a23aa60fc6870cfa189260cc1d3003d30569e98a12982305940ae819a981b45341fa4c09822e066a5b5d25f0c1e2dac3b544c191ba13025ffc6b30c4d2fe61f083f497d3183c2198e4f24bd2f9e23a8a8497af0a9493f4bcda78223325e4c8dd25e52ef60c5819101d92ede15584c0976301ec00f4ba3925e09044a64b9d889210ec7564b97914611725c9d3eb11852e3e3d48476971717640c34b8784e60a0c9f74b81849e091453349db848e276a0ceca6115b6067454b4b7d827e2dde09d801e96df1fcc5b5c6cf0a412d8608680ec968b4beca11464391e64902183c3af0c8654541f042f184be0c1c1784b41910a08fa59fc3d7221d2ca6022804103352c9e274900c839b13a40e64b25a49a04342114b1789e244a2585c1f109ee33923e2c4390f8a413c8db4ad782b2066a021c23327fd00160028042954300148f94523800a148a282c0050a0920e60028838816300140584a2d800a55da510c0052b05285e002958491db001467848b3800a551a0bbc00502ed22b6002945c90270014a6947ab800a4f8a391c00529a916c600285b08ddb0014a46469b800a538234cc00521f916e600285b88d2b001480f40e5800a0392348c005238d1a0e00290d0846b001411a4639800a18e2310c00521a5174600288b28987001431044c1800a22b225fc005206d12f6002904c8967001481343ab800a1a6a0cdc00503350d5634f937a83f3068c17c95172215066612082431291065600294d5262d063e0c78a2508d628820c7c471291d061e46e8626810f13a45c785d080cb184c84340358052421a002c18f073e0012019c55f0b41001625980050066114c032836d1746306491d87730ede1dac38087e30d9e021c0c381951a0600d4144923719890656032836d174630640158d33096613ac34186910c46066469d931b195a034c09180fb08da)))) (q (q (ReplayFast.packedGroup 6 0x10ac7aa45158a820b7428a839904e64cbc1f8911d14fa0b7428a8289050e1504139932f07e2016c066930707324474063833b246a080c00f80e5089e063a983c399223a150410b92b514f9499e2ae91c599ca385a8b4d267238a093ca074e178556285a28ac2dd05120a0c1438273052e1504a3d9169073e0e641f38f6d223a385c1f8934b1462011c28a844f042e1c6424192fea2d30a0c1448273050e0b7414b854121264364870930700ba4c5c452910d249a45a433f86870d1e00fc01c8c7111ee50341f194131c2f385c91a54139eda51ec10b92dd28231c645e4860f1525503602383f525b24a3c1f05409a8120eda70bd02f1c2d50261f19545008d385e70b8bc8a7ff12bc985844e9c3b0f0470e4fcb9f962a720e8c20503a14e361948c90a58717ec462454591d615149c6529199ca23127dfd2c3044209e488282b30c0645e264ccc992522284264cc2d11931063e0c78fbea7b73cdc7768f3b27b63f5479153f79f464192697c5db051e439c11043bb851a09f41dd8220831f1094697818f049e2d0e2338b42a78b09449e24fbfa6c634ec127818e9edf3efca1b4f2f9e5e3dba7acd3ff07c13cbe7118f591d1e4fdc79743bb87764a32a02c0d72a4a4a32933d26713594cbe997882ea807118422d810f2ab54fde0a687c4877754941dd53eb863620ba997d0d921260174475868f265d4f9e26d852c93d727ac1608a069a8b285412489e493db35144f653e593f6282417d8a2aa7c7282451582ff12f915162ed8544a7b73cd4741842f1e754f4e81083f49ea7085c7a953cfa1264364475882ea79b085c9e153c5849e25329e1cf53105d4ef6155942ea76f21ec0c784711f7d4ed698a83f1250a113c8c880e5275b4944604d0cb18114b8e7a18f4f1d0a4b8c79251918aba26f635991909337266c4de82fb13494ea60c2816ea4ef406493b4f6d9eda3d2a9c9c96d17cf2f9c518496d92da4e4a9d1c64d05294e7ea518f3d0c1e3d029cac24b13a525be4b7824504a224d299cc24504a224a27b6ce211d1a05347b6496f92de090c5464f6d9eae3cb47b687c51d1925b64b6824504a224ca4b6ca8b048625b25f3cbe7048a094499c4be7a68e090c5f35393a77a29029c6c8c304794df670e80271d0d4496879912511714de62b48aaea5874c348b18f29260a230a95ad56322c60aac2b05291859e2902934c7151191499ea07824113214716a07824513113fe63e186209ea743848964f29a4d200f493380a3047507460e884e49de3339446c4e25914a0aca613c44f0926108a363c6c7170f28b42b04639a3b214343a34141884a05022a0c5410efa0fcc1f28639205e0e741cf8c2723a61504716925d2126205c87088a5158d15061f9839d184e18e41cf94a507de424c71286c32a624db48918541170e234495a4e2587e6309c1cf91d324ba4c1a70bd2f726fe316c8694d0d98b63892613c2170c712f267ad8f65077e3892549c4d309ee3bc231cc39f0c721aec7fc86390d760e7c2ad8bc9051240da3a8c4eb0ea20dc231cc3f3073a0e7c8498c2720ae017400a8a931c2e088418d83f3073e424c1ce805d002a385c656925d1a1a205c1f99093073249041f2839d07de3ca41db8639064e0a347a8c28f251d385e68683e507de0fcc96e8595043a539440b8e171e532574518934f1e1b093412193789c2f34cc89288d49a1b23642ff860311aa4972549c3f300ba00ec613905707ca0e741cf83ef0732424c026828925224dec16e91c504420cdc361828704e64b742ad8595102608842af83f31a1a25740238a3120d623542798719048642cc72a809b1c2e2a4c4184e1788ea264a38cd37f25ee1c64275802b06e23ca43b78e172586389238ccf511ea63c347a18f271eb60d7c29a87189e530efc7b294551e514a461f9805d00760e7c9be925d25214df61f9855b05aa4c5a9bdc31b05b94de6532846d14b94d3e79c8e19077e3cd29a6c89f008d4d0612f82eea66306040b745d98ae617625e6c59317991f1601587c491bf238446f521d887252e243fc4df10fd486e90e921a8c8319048fe43078af20c1a7d8c2d91f6104f631f813c8c43071c31053278a160eaa115c635045500461b08010a2fb067c8be4055866a0152991c53b2a89455e35391568f27091c3c95201a7264472376c2fd240114de29b86eca63705940ae8aa0a633235445e850e8e3313a41708718a62f0b74672930785ba424c8709149158d44868908816a6030b444a84ef5a07a07449c840178a8e3bd400b52f5811a007a549c6a90d462a3a392c6f70e490b1e22782950c9a4bec98542bf857e2a4c1638ae8a5cb109c21a8eac999f28c44ae824d0486333a8d1d32d23454b66227849b0845468e5048915048e27622dac5b523454b0616b8a56a56b0a241439250a5674a1c9728d04a55729742348a64a4ab229415b5253a4aa494a949c491087612c2667d3d714c90f161e29445098d15666678558a5234414110528b859e25e293fc3b3076a1364930c01303b5496651482cf1411495616582d11601494e50782cf1479466e858919aa4a312c42568487089d49269fd88c0a48b10ec248476d8eda1562161ca2905862822921c32918b148de5188ad12482117c1c5934081cf039c0cd521d805a079c0f08b70a43700b463481e316f1219e64283c31759149629285990ab6) (ReplayFast.packedGroup 6 0x11cc571498b8ad615a44c548038356200c848462395a626ba163c65f0cb230220b3c1892661057e0b3815f0335005e1cf8016807f2e5c023403d91e2124200bc03d0192005a01ec01700ba00fc01e86bf211630ba01fc0172126024401e803f24f24c6a01fd093007a005c048803f058e1a4c342828b0c4500fe00b909301220e7415e805d007e00f401d94bb0c1201f402682830512087c10a9315293a44648df827324864f3c971947b19d234ec35e86230d264c6a69dcd3b168606a4a2d87630dee02f4776c95b05f624ea674d285263532b6a26826e807b0e7401e4c238d1e40aa5eec0a5012100f600b80c90079039e015912681c7038c07348799a6622a201ec03d066e3ca400b403d802e424c01e8879043e08549e18cad058e024243cc03d002e01745ee887917ff0cec40b8c6897bb00f400b805d05ba0cec43ccc2f058f05640b08aa0807b005c02e8039007a00ec163821f042a4f0c11b83ef24ba4ccc66742c79e5e005c02e803d007e436443c881717fe3bb47418f3d1e6e3cd427b835f24761da43658ce90dc63cec228821f1e7e086c10a8f0b17ba168c863843d058d21e6797801700ba00f401d90d9212601f415982b9247e19fc343868f1846087c13c821504fe4974a3d939f0cd640ac70e895915d229e459b8b3b035a21e2797c01705ba0cec794d093263602422bfce851e863d3c3e28f248a3b15fc28e4cf18d7a3fca677ccef19e20f041e18ec496872d0c9b14e2397ce0eca70ec44f2a8a120c9924d2f97ce0ee24ded0af0b1920a681785428adb07ec90545438ada20a2283c507137914fe29f8543098631c2670d065274d2ffe79a84351d0522ae46e88ab17fd332e35c918c97cf14fc6704bb989061072153d37d005600a46fd423584024c320bbc177054e08d22ebc5d7118626f2475d0950ac120de06f9450902742dc227454583a2476200bc39d002d15068b688128a2b2ee41e18cca861727dc12489d4819b19cc8cf40c7829a487202dc2dd26f6423a00bc01700b6031c185913f0a820e7c1cc8359212643641fa851507b2033228ad02127d60d4c1a8868103060f82185c0c7002e016c2b68829227e15041cf839906b20fd41ec90d92126033687088eb06360d4c1a882210cfe05fc28790f8818f016c00b854128fe0c6c1a8818323320d4c3408359065a0e645fc405b819a151428a854500b60c2c06680171c5a0e7c1f880c7106e4e343148c37051e0a4c9fa48378732150440b911d14fa20dc1018205252120de8c58fbe8a8b0c2c06680170a82424c86c90e1105e053c442955f1de20e7c7168545102d0c2e06680170ada43b4414830b0a2b0fc41f3902f04420a3c1468329064e4a3a185c399073e424c870805d00760c2c40b93350c5220dc697430b9de20acc2a382790441033600b8541042e0c2c9e692b5073e0334196929b0a82085c18593cd256a0fc400b80cd065a0f9c9de83990cc60cb497f863b0a763872066c0cd018e0fc41cf93bd00b60e6410b851517ce18a48558c370bca47c25f3c0c707322f9c2ae86630cba387653e90611c9d302619d900297cf158425685391e5d145643888e517610c2e10b821d002e0e7c1cc830b00b60fc41f385150c5230dc14985e527e914562a0854b0a2a14ec19692ff25f62f9c40b833b23892f9e79984830cca127424c86f3273e2b0a28ac0c70a824d3c40b8c9924a60cec88e918b1caa46e42b488e527e24552185c399073e005c86c90e100ba00ec1858629186e4cd439c8837297609fc14985db218e540497b93db260e27b2185c05d0076436484980170a820c2c19692dd19fe44941f18499008d0c2e02e803b21c24d3c40b82b304fa048c97b41878d66061a108c91f232e284a00bc515066e0b541cc828305120a1c84f82110616016c82481b9212a0d5c477867d246a005c06393f5216a4eb2185c283213e09cc1cc85412126438402e923500721c641fa830b20423d6238cd55f2809084628a82db0506427c14382890422150410b871900b606e484a908f11de0cb433e80c71e5e12b2549c6cd008d1c6684f83990a82424c02e8f53007225b41fa87190a764c8c8988fdb29164ce4669471992da0f84347924117cd084614187190ada20a410883e715250846139909321c2557c91a85470422549406b47198a2a0b6c144828705aa0a0c13983990a820e7ca3d821718124254794832d0e31302610b83990a820e7ca3d909321b2438402e803b0e3214ec196912528111c66a088f6c8adb38748e78e22861754942b6830b09591456896828705060a242a087190732145416b839f293a4c5462c93cf00b60fc406680c707ce23bc91a902f27ea494485a9285181144b614382830a821c6428a82d7279a4ef42a093cd07e2016c10b8f29225a0a241cc839f019a031c41b949d11de4ed47ec832d23e3158479784df2b2a4eda7ecc5d711713cbe478807b1fb11c6628a86090a8247c41448283050e09cc97187191e5e0f9c70e8829152740bc91a471984e60a1c141828905ae085c79482170c1251ec1cf83991eda2a4c98b8718a3e31454304828905060a1c13990e100ba4b8c01f932f1e5e0e7c98a8c23106e48d470e882901ae439c8f8928c9c3b0ef470e532f84e60a1c14182890a2a017401c803f21c2424c2a0839f262a504c1f093178a7630ec1965307886a)) (q (ReplayFast.packedGroup 6 0x3152516ca2d07ba0eaa205d30108161702980c27510fd4b8e30785ce9167038c45952978d02143a7f5cfeb11f14a4692682dca4f306a49d94fe98c4222e21a2c56b06893356721845e927733542138433077e3fa23a6d1b709e21d320adc16302b6066a2c1c65d142e14142c145bb8cba16ecabd4901928e240417c893aa4cf4bec4ac52598676499a91fc07b114548f69529215865a3422906c3f517630e1c1ef83d7176147c69e888c2a3db1a64296519fa5420fd4a9090cca317229415d48798d1221e27fccff903b5449639190cca2430b7481c8046a1fb4beca1182ef05da16ec9ad50f98a2e162a827c51720b940061d0838507e93fae49082fd12213eee04180bc937738041df8eb8936b26d44dd45378a6e158209fc2ef05da04fc7dd4e438d0e1a3c3498e4e968b14eca844aab968a19324b4caab150e25a48004941877e0f0c7f5490992820be44844b298c8a4d02058c1c7005a05940ae8b2902ca05740584d0991ea124267cd04f05290b0e67c8d0927da390a15fc2bf058538ae7998db9017238aa865c3af0951420e01580251ad941f6454866a99b333640f681e11afd415e34890fc897b0fbc25e504f883e38d27c8cf9122493f3681782209eb34a341104a9185960b145484f199242244c17d89108bef17dc8cf4d219f9a244a66cceef03ce365a667c06b20f91c6603c8718972f244c47c82ff124122469048d548bfb17a47d985fd141521ae0c8918a8b7316e42d882948e3b42fc97d80768bfb1a1c2874525a52e336225ec71d097a149490a44bd8e3a12f42fe8ccf0ab62e5c10e8ce529ca205a2fec5930b32149c2ad821d042e539482b9120897b1c7443583a11e0216742ca8a3115a2156c2af8d33247e23542fe889108164d5c64b84bd089e064c459810123d921ae2cd871c840f081c177826505e6007c0c4818b00951c7638e886b0742348488891d90dbe15dc78c88c88e3b0fbc435925d25e62e5c38e8ccf946248fc3be88168e3b21ac1d0925d25e60f945cb8a3107122b44a52871d02020c9c24d91c5117a1394865821521051c7643583a124ba4bcc5cb8a3107162b44212877d294a1c74149828d04fa03fc7d98f59003e081c502471d871252941f991c50e3a22f427286b5209e0a3c66790cb9c5a30ac110504f889e116487c502b84de19349cd4b97a5e63c043be881708323bfc5cb501f811a23625cbd253102e2e0c5cb47ab8f560242505c8a91f6521ae1f7886a93b7276c5054fcba4b20b2c1688ae89f230b2c9804eff8aee49a277ec2092859333e551809090d714ac43545d181fa1742643ca13048e278a551c07104161522435c86b0efa205c6438aa31461321e435877d102e2a8c3be9253172f0b2c168920c95472e0c30288f38aee1c548f8486b90d644cc5cb886b15a2486c023852707ca0e5c2cb859f1f2223cc0a78293154612c40b48cce972f21ac899886b0efa2b4490d80470a4e0fcc1f283970b2e167c4798f91203e3bf40a783c3077a3bfc5cb90ed1bfe10d48d14b97a05e447410d907900e24bec0488b97093a321a667c3bb1c5921ae4358a31072e0e6c1f28ccf1c5a40bc1108329064e432a667c77d0a4e0e5c4358a3125e213942cb859f07360f9410d8215076241e47cb8fcb209e152423088d717de28123b6c4ef0eda0dc2435d21b0b3e165c1cb839b07ca149c1f9877d10d640ac08080ff117e3e4466788c9229e30bc7184ccf83b6333c61790ec9f233e44479502b90d61df490d859f0b2e0e5c1cd83e50a4e0fcc83584e51f22487410285cb229e1c540c588bf23e209845b0902b082222827c8d11d158a08142e5486b8efa167c2cb839707360f9429383f3203e3bf47c8810101fe0a4c8e78aa310d6333c1de90ed2a063ce2435c3b110d53e4680f8efd09de1df490d842507e641ac7cc84e5077a0dc40a787690d960f0c77f8f91243b333c8634f9188a20ec483c8f909dff3ce477f81e31b7d482e4519236a3e3231400c88c8a39f15dc4f051c58bc2102c227501f9b8a3c0c0f18f3e9dfb3cd46dd81e31df920ae254901f105546fe32785aa91e71394479872308b5424e9d1844e9f970ce425e86871bd216e41774ad3933a11d4311cad30c453ea600a9092984f3e943078fa8953b2a741658fca832b113c6139371032926d623689b4a37315a4ac5519f8d0e17d46f4518d872e2fe28b6cce5057144b62c080af047d449648f82cf122543f68de84e4a1f3113c22b80b6a18f434485645cb8a06172a599d34d22222ccc1d5509380260514594500399ca0ad27f9d3bb0ee93efe2d394809f3300940158d6a9f2338443718e2e9ee3447469d4f6d98b21a1c18c4f599f223e646dc8c9d27963dc242dc057034e216a5c7c76f0c1e2e3a7a9d23d16b5175625981028b9f175426785ce9e6f06a4a2d4f2f8ad64c0a794cb2922ed34ee36f903129752b9681c86df08b611742859030958b2e0c0eb91d903b2044ca6e4abf940a267c56285170c4526de4db8ae505f22afa5abd45b06964cec5ab46238c462ae417e8b0895634fe45bb82ec93371794a4e924292b325644cd8aeb05fa2ac2562ca05133e145c569495993360bfc17c8ac492ab255423689589547235c19490fc91bf17e415586b311be0eaa1bbca25154629d41bb8b0c99d32b7c5328afb26ea2ae2571cae308da119c5744ae395e6) (q (ReplayFast.packedGroup 6 0x24f2516ca6723922b820cac3e30992132c249819491e323c4684484b8406212a4b7d3d9268a4312063c017018d256621986e68c3f25bc4f28a430496248229bd41d283109b645d826d1095031e06383f10a6d107621e8b6c818f031c20e89590c3e32c24acc21d145a182429b909f083a2562516c0c7083a32c2375c23910961d1c3478c96883b14dc251853707e2087c14480c7050e14dc987855d0c9628b43048e3711c2168c20e882f28f60a9c1f18bcd09861b9c3a68c88883b14dc063855d261e085c10e8a2d11c2125471b85a30c120a1c24f86b7067a4534450841d046e06448fe83970a822a0441286eb1aa12a067dc947b15022ccc5a48f0703c6377a5a4ce65086e078c6b74b33886610d476f83bf1c1d2a06a448467258e245a20ec61b092a14a424f82d704e617040ee8d3b002a1072516c6b7274e197460482dc8817102c877493b88e62d2229bc21f0a6d226685993d7150114de49d8337113214dc063493b818e226449d90150a6d24ee063893b0c3e182444c8959818e14dc19e86e7105e32245b88273086652042d48c669277226465880c69133226435c8337018e197434c82db0a59226610f8899202a031c49d861b0a522eda49dd01511db14b49d384ff142d226649d832b028e15740638287043e085c999865d0cc61f44304861b1c6e168c4ac8237050e20bc1fa82a70cca51ec1398899181a23b450b49598a52186c9448a1707ea160469b47d18a5a4e9c27f86990fa24ea249dc55d018e24ec19d82d719ca4e9c50b493b8512085c10f80c7050e157416e88e11c6e06fc2d1860907ea4cc441782a728f6354444c84c311db0f6437548998dce421c6444117a9524a32063c0c72772031c18d811690f319cc8aa484b910a08da415c1b511dd0f7e9058a30822f031c08b9095211e19f410f8287208e325419690b5118d045e14480c705aa045a1a7c08312e504f69ca89f0822f0e841fa838707ae0e0c1ef813d2542031c08b8337211606d433e88ed0cb206d419b8d0325a2129a08bc13d254a0fd41d083832542031ca9d86070dbe481c1c383df066e0a1c023844f095a43c42438485022e066c1a78a2c8cb3454496c438590f2393a09ec3f50cb2031c35c835702fe425c09e838507411bf6128824315090f7642089e2870b031c35c855d066e0f741c288b9050e41aa09ec6b9066e0e841fa855d07ba0e0c1eb8385117220ac09e84a88cb3031c16a83f51fde481a2c1c9830106247a20bc93b179210a47aa40c7843a031a205cd7301720b0a063c289043e102c1f88417105e031c950840b042e0a1c1398561065a50bc81486590b06051c60686eb82424bda32cc44f07424a1424984cb07c6132416384570329160ea3d895884eb09d4a924417818e105c0a785608a0f386c7a183bf1e8d105e7ec8289082d06ee0dd80e8882f102c10b84170d7a0b5ca4e8ffc882f031c0e3802d08160b7415482c789922e1a0bbc84b113105168a680d72041031e194840b07421574063814507ba05dc2f282c705b905de1d0855d028a1adc1f1903705ba0cec6728582828b0e842ae833d0bae0b7490082171665031e20583e30d6e0fc41d084a30aba192c8ec8507262e41ec3758c832172143468c86591032115c9e484171a2250c42658177028a01b49ec916f28f61bf456180c7179145be41290cf88e652c2592c4db26162c9285cc3a10d6e320c9408d191c9d102e10b840a9fd30b5c36f4fd9a3b20e82776ce170cc6390a6a7c60f0b99197e95092a52a0250bc1f0440b843e102a32cc6590cbe177c7f445d1838e00b42e84507838e00b42ae85071fb129568b482f91a9e52241208a549a9f093c1854b338c722cca65fc99f140a554412888fc9763015c4ef4b339176136c3a346ff917222a42e0457f8e3e462a205c40b043a2ccc2bf903b0dfe0a1c64a828904e60bb44ac930128f525664ac8f6f0df91bfe144857f043a0a1c64a93f1084a40ec599840b0a960af42278561254a12b48de840904e61bfc3048d37176228144ce899f07ce4c9498d930922d207940f88d4e97631bf48b5916f10f607c43b390b88dff2b4c53e86fd854e3d3c7a58f4328aa3c922bfc2890dfa2ccc10e840b050e1bfc304949d1762051c88c90cf28f609cc2bf93e5181a015c7768946981b35a46cc8d930f8a36925d8c273105e0bbc153947b12b23d3c7a192df1e491bfe37e8b3304e6303416e46fd85122ec4599840b050e0cb495090cf04e632fc0a3842525b2034415392f726fe2f2407d84e90dfa1bfc3b787f906e24a0c79350cfa19e0e841fa8383282d35466a88d99006a36925d8c28908160a1c5d8844ea667062c0c1816e87bf0f7c1d0530188e221ea8cdc76723352ec692883a117620fd206fc239117608dc3478689110a037ca234c3b910a408a205c55d051230ec20582dc818f183c7468f571c423cb40638f4aa56b20dc15d440b85ae09cc2058b33181b12340234b33a56a3032205c27305120a1c2ae8ce50cc6197424c933306760eac227914d11862284205841316664c02999c33b19ca28b651683a0a66303a4606532fa5f61c7c1dc53258ad215ac557898b05fe29c2641c3e319054c8e8ec81d7010a01041f0531b98924de48aa53178dbe3e04887530798aa0f82981c387003d2ec68788bb099d3312423a8ce8a60321ac15d4c558152) (ReplayFast.packedGroup 6 0x48f495081390322467a6c3c057026913062ae84c0977b369c6c38dc10db236fa5c5c2cb28e92d0646e862b0a522e2a11fc23f177a2d0269dc39727a5340e38a845c99ff111c94e407ba66601ea4ddc9bb1d69095e0f18256954b0094552400983ca00220aac1e902a91c76817871c99970fcc9de48eb87e623aa5ffc2d7258523f630088fc8b7714e42dd46458c8a3bf231dc3371995121631d848484570b241154b458b4e445a593c0cb200d146e274851a955723d492242578b0e095a552c4f71fcd21162788844919b0af47d7441f883e2e0c555486b872e012a41bc3532ac20d423e8d1a512d91c560c48191247d175e67285d68b7f03ac2df88948baf21ac15b4385947a0b244f74139919a4632003c21f070a001c16381b5050e031c0b78139168a4ee484590970cfa1a042eb4007843e001c38a8385094244cc25190a1102e273c1968cf88e2b087c0038385036e1284438821722661c5413e84a306764a94196886b056622fc0ad4715836e21c4250849721420a5487b9333284633fc38a882f21de3f2c9a7471590d601ec8d7801e82ab18445934007870a055410f8217002e001c0b19330800f001c3e88385042e055413e821f064a040489980fd105e20dc38a890b89b617fc9dd4837a7ce005c2ae8fa11549001e00b815504fa085c10f83850fa20c943258101226603f40a388b9112a20bc41b80070e29225644287fb9186408a003c017105e20dc40b95431e663d0479a8303259213c43ab8f3b0ff6001a41bc603056a43fc80047d1870a029495092a502aa0e14080913301fa087c13e832d0fa2221454f47d1905e011c81e8715902e4d3a153c715039e1a3c46c4155870a051c14a821f217a20dc32584a5093a198c32e913328461f440aa882f104a225440b8e3482ab0a9c8778fcb1d063d0479e81551e7520de1c28017043e4ccc10b829519621584196942f0a7201ec5c388371a764b4c1308aa4906f0fd41f0883726051bfe79d8f331e163ce436c8f228c4719fc721438592160e1431180c70ac214e4a17832d0dfd188e485832d0c460d440c1942f070a2e1c10b890b043e188c1a8817f2542158429c82f306a619fc658838517fe0a5400b8aa5106e0984815804697ff242c311835106a619fc0bf8017042e087c6588385154a03fc4b780469217188c485947e91db005c681489584c2098c6cf46238c46085c10f8385058e06fc00b93311a051b1e87f93e71175188e13e821711da15848148cb1043e0e14163854b037e005c998882f0c462ffc9cf8f251e9e3d2c7998d970d8e43940e688170c0a222444a49a185962992484c9e3059e275a476c21704fa441c2ae821f070a0b1c2a581bf002e4cc441788ed273e386c7998e192a86242404189a09c37205c9298c991706339415a86ad038e2252476cbff11d9367e4619268954b48341d0489591324d2c552895c870b427c1c28895058e0a54a1780171b3e09849348d029b3f0b1c4e78d03905e431a44ac017226e0e1465883a119620b1c10b827d0ac21b94814814f0c4620bc7a78f431e963bbc7998d97112a497a311c1350c46267c9cf8253049614dc8ee8d029b3721ac15943858d6e42741c24cf9905e4d3a5ebc6a70b110e1624f83848dd720bc9cf438599f2157416386b7043e085c899838527b24d143798495104a33fc9a743858c960a545eb8e431a822aac47e8ae508b61394296838507061bac9e04d419706443477a903899f30b1c24f855d102e339467c827d27b2495267cd1331f96205c2058fdb17063bd4886440b852a087c899841f002e3f2c2058f9097af0a5467c841f104a3ccc7a08e191d063cd41538d411e752f26900911d17ae1232485c2c7261e031ca4c82c70d720b542ae80c7042e09cc1ab8181030633544859133084a197472e8017146225749c983911287015c5e4490ba3e2408a47ec38908b504d6a1e88fd12860be4485407b826a01ea69dc4b1094e2aac9684385870a064c4cc8cd49a07094ca1045d7970e4ccc37f42c7818e0e6c163453d8736031a163c21d058e49ac98a9191254a031c16b89cf0ac214f419685d7050e087c69b801704e640a46814d199b0a367c6c986d91b39340e98a839122661094a4c8b491792340c99983e12639340e50281211d1a07ae0f58e5e9793366c6cf8d7b1faa364a37fd0b51799175e06382c705ae20bc4e7833d0aba175c46e8a1709fa09cca4c86fe9653094ca3949cf8ac24a94950814f29b62a7a3dac2010c82230c13987b4927b1b7c81093229207190455881d509c90b1e063839b058d208e79290fb1e950b1e10e82c7018e0b745fc83911a06158429e8297002e2f2421282871652087c1398823094210ec5b98a050c46240c02b893c90472fe42b0853d285e0cb42a582bd07ea45344e742c785ba340c2b0853d285e0cec41782390e2a453441182c707e9340e5e482dd1a32031c69d854b057a2fe42528d029a772f244178d19842e453424f83f4939f0e441fa89cf26660f82681c49f139f4d2c4ae88990ad649e4a2b8841139d320e0fe880900c6387a606d5512ae2290a5fcc39122392f361c8930707e92dce7a48f4f1e4a2dcc7a24bc9a266031a5c3c39117f12d267a28eef1e923f547924b339e623da478b86d91ec92426484895095033d2c3078f4e927b36943078da0920711b4481894905f2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a340f58d689073012400f441789221a2420b41d983b2368a414cceb10523f7c2768fdc9053139c2748fe090272ccc7898e511e591f0e8838499164d1926324915f12f2275c7978a108917122c03b479992820f047e84725908630c2369c4f10da519264bf89df141e192451d471591824ca232fc2f9136519262b5915a8baf06a40d3894c8b2b0bb40c5818920522ac4481804a8aff28ec2ab8a3e8a8b24742ab8920891f28044ea824b12211216126854285df123c1da41f79b0e281209fc287027e48c403d83e5205e41e491a41d99b0a365c6d28e511b2504fe09f8527141614ac2888287050601ec15e83ef0b2e0f942cf839705de01f410a81d926da023416e9149067644746118c110b2a024c0e38a3112ba069c02b80bb0e4a07da0ecc1d9095a12146f442ef941608842a2936d05ba0cec88e906b05de13922a2c221089e076425684e508120bbe10285d714622574121889884170ef475c413f80f60a1c1f7828311a6192492e879907ca09cc00b82dd07420bbc10a820b09b2104c1c4924d206a15fc0b3813e84170b7414387150a8a1394563820b22910bbe00b83a100f60a1c1f7828311a6192492e879905ba52941f2844f04e648d4177865f0e2a22f42728de9154648c41da471589be471498b838f02222b1a32fc01707420fbc26c841307122c9481a849b027f04fc4ae8ad31e1a4422324d36d2a62076445e45bd8b7a3eda2ebc829044116f67ef8f851e3e39447ee45bb9bba375c1e08d58881b006420690c48b330fbc023459586760eac44f810d2569107e8a78ffb0471107681e8046881712d425c84bb16290e1e0c89304858f090c532413987de12c203dc21d000f01ec332800680f7001c149807b083a001c951953b25424a94662942f058e09fc20f89cf11d902b600b90c680f701ec1f18007083a17842f3931d19fe427c00385e1083a4a9466285e71962158419682c704fe087c814801707421b940a78d9b105e205c780813880f7001c20e85e1254a331419683f5015a087c13f8293087a01ea056c0ad070e197a03dc8f1095a059c03d840a8b2719fc94b455b867a0cec3ba8017097914e634f8650883b001c29c82c7226610720eac1d5118914e60038447000e0b1c20ec017097a071c016841310722352209c5270a1a0e82205c8e51f790e362758aa4858f0a2400340a9883a03b2042d13d16da3422003c0a9010a157c0034085802e02120ecc8130961061e176871f16ed02160c383ef010904fe5188ad11f024472042c1870ab602a410b821f027e5394042827d058e190497d82ef05da1c7c99788d50d0e062406e92550a4e43cc40b81d908462ef4518805712b90b1e0c3855b042e04fc04280a9058e09f4a7288171a8234748018191008a18e48a79177226e0e82163c085030e04fc10f82170152166c13e94e503b22b4c080913307421b9425e41d9993a38ac7ca891e810b061c09f855b01520a5404285270b32164c46a93910b72064c90d8cd51461021609f8295030e539410b80a9010a190413288d5117a225490e8ac51a65021609f8295030e156c04286231a821934572845b072212f2042c13f052a061ca72855b043e085c05482c702ce4ccc8a780850816205c24d8ce504c62b1c46a86490b3a1882042c0471462126c90d8f010b3a021420981d51ff102160ec80850f864c9a163c13f052a061ca728217015208ec40b826304c222540c380a9027e539411d8f911462226412190c6847728c45698f94827f09cc0c3855b043e085c054813f0c4608ec8e182dd223a2f2464b8efe8477156c311817f0302060c879908511aa344477b85bc827f04fc0548046827f085c09f864109b610941398287057a061c2ad821f015216742ca859b07ca4a14391906b07224bc411d8ce52b123024163863f2666453c518895d1132090c04c8ce928ae43749c2885684770b748e18183229e076429c413f830e156c10f821711aa04fc311838921e648b438a83e525fd04fe0c3855b11aa149c94288bd04e60a1c10b80a90b3a0f9409f839104763394ac48c092632428c481864909360a5c212843b1462257444c8ad304862dca11dd28504e60a1c16e91c30302060c8a7842508760e3411d85399462257444c824312850e36009804b076e142c91b895d1132090c1c68d970a1f0484742438d80ae346209fc44f074214141c6813f0b75141e12389d2832b49a40ca81d0878b06bc1e244178756143c47a44138b3a16541f28c0918d61fac2eb42c7895a42dc8f0419588262d820c3c0070153061c20b80a90aba1acc1638b408153367c2b085390a524a84662832d285e061c212860907360e7c1cb80c707da49c405484a124ae1af42fc85fb1f9206542e5882f043e09f41038139087e2d2409a80571066354209cca050a0d02a6938839b0a524a84662832d0ac204e41fa8d3b0316060c0c880ad01523ca48de8739209a424a6cfc2c70c51061e0c384178ab6409a0c3c187058f54ec1634187882e15740c34a9f92c64aa220fc5fb2776534492a4417882e156c29588dd2431105e1f6841f24ae18a42fd832d139e20bc20b839b28f627b410f934e882f107c35e92570bf641942fc927107da449489989cf065a087c417841713da4d3a20fd2a52542129c96984b11b3e331491e821f26662a7c20f82949b3f4b4c253832d0c52) (ReplayFast.packedGroup 6 0x44fc7be8295068212cc2ea8a111182155c02287c31429056e77c80df08ae3dd410a821b227e3cc478d930d257a3df206fc4571eea085410d8f311e363df414a834101de056c77c80df03c208944eb877d27720294a3f866f0c3e123c4b9936b1991056e0858f8f042a086c7be84571eea3cc414a85d121c236dc0f6815b04460244009871f03b645dc0eb850b056e06041a8882f11a628120adc2950ba23df47ba8f3106823c6c0f695031f122024394873704aa161c7c6839b0839042e085821f1c51042e00b8f3108ae3dd410e8f7d06820a5410b807d195636dc05c81ed0216466481d932905da056c502855d0556347450b88dd102d042e48980a528fe042c7f548ef84ea031a415c0671c51118e24180d688af005c6db828702423a8a20ec3bd1f0d0dde31982fd2afd0cae93e82e106071cb43aa8302864b094c8b285ec847f0f5c1d040cf864a063402584a3271a129447780cf083a205a067c8ef094a012c0c6938d09461074415832b11de0a540c680cf0cb61984192846300960cac469823f1c5a336c110423f811e085441789cb1f91033e067882b065623bc14a8661093a1294025818d271a118c11f954f003204cc1bb8e2d25fa34bc86c845707410dde0478376847f033c415823f011e05741bbc1651542431a11fc82b065623bc2318851093a1294025818d271a0c9425181671c5a011c99e83a319b650c4572845d189208fc1c1837695271c9c3a940cf90560cac477939d064a0634025833d019e08546478c51195e0b84469801718d2486c47648ef893a1294a11827f0656063409284a51056012c9c684a3008e117c471cbef02cd20ae025818d0656234c00b84a30096118c0c6938d0202471c68a4463894a44ca0c6c18d0373005c8e3418d8656001a025c32b0096023c003818c824b19fc092418d865612742528ab10946058c9f3852d09fe1404549404b894a0e7c1cb804a819f06349d4404b8656033c0b3849d1562128c0dc827f284609cc025852d09fe118a025c32b02ce4ccc415804b11ca4bf4470c0071ed920ae3598503251232ec45488f7000e17d470b41b987362ac4195882b21fe140c2f28cbb03720a52415c32b02ce4ccc1cd8ab1009620ac477818511c20a540dc8163252214b2470c6610cb617948f640cf85260cac558839b050e09f459389cf093a0c9407e816318e243fc801881711c2005c06748e18442278406b8cf882c7238462c40cf82c6238c0674b27802e471c03d4ab1894a44cc5584b25840a3f22558c52715624cdc2724ab1873e0cac46b90f50abe1294295828909be0f94293849d094612f45588205114237a2558cac5008d291e74d83bd1d2d282e1f8800681b7036c80249158d86448a478cdb51b52193c6db48b38ad215ac53742af855e22ca345c3630d1522ae42d8ad8827f0fcc09f484991ba55f234dc69b21d120d615181c7240d208e2ab90f890270e948ae47ef8a2218a23dac07b0b411ebe2d480d319411e5e35085570b191ae62b48e3c8d2b4ecc3b186f70f2e4cac05f46898d121ab49b4468994761a9c51e462d88e2289a2ecc3370676205a2cac8e1186107fe29981fe8b27179c9384513849220d43f791608a1f34a45ef8bd088cb01241c7841787ce01ea1dcc5130b990d361f983b9069a247a1dcc3f307de11d448d43578652234a1a6c3f3069a245c35d8a470b4215c47d194c4869b0d341f986bb0b420fbc48d85d908ca24521a6c3f308a20fbc42442ef8a7655342cd852d018e22aa142c0e52ab509d61f9807a83d70a1413a41b98abe031a0cac14522260ee2074c1a101060542021c043011e0c9c64a40698f5e1f9a02dc9ff1432277c9ba8a3480870f9c0349235205e282c03483e707e20a0c1c8805b17f20b5414b8273246a40ec9949133205e010c2c9862d21a638846868dfa80871ed410282030085016e02d82dd0d7206e40748273246a40ec8998719082d01a61f880c50196022c0ca909500d212c4928869480d30a0c065819507ce0fc41c8827301160d5c33f9241212a412416a83f3042a44cc21281eb05760764518934b0a1e52648948b3305de145c1a6864f1d1e3c547b18f5d1ece008c06a81c300d22d121a6cb4d08d62d6a177c8131ed507ae212900d05760764518812103d50aee1f98a31113209149a5419584e60b740ca848d0506085416e808b2292401415d819507ce0fc41d091d9069a2ac400a82ef1c3a448215dc2dd052e0f9c1f882bd07222fe434482bb042a44cc2ca84250b2652844118ad3093252648948ce91666204c30790dc8d13098415292488577022c10a9133261a458c0e78b92832b028c0658215261a458c154868911e1010e67282bb00860652478c8f111852c5602c90c324512b1e33f956682b703f40ad4ab198460aea552c6b720f90286451838b01411a5634a844e95470fcca4346599822228c32c459387e629f220bc4ad08762aac94985930d0e105a316c62d078236740908e88941716ec0908cee8c5b3a3c0908da28c0f0d7c018862c8b6f0f9c9c345099aa6019c6da445788ae14242db86068a3f4c8428f415b918e056a4e7c6810d1219aa4a1c63d0d6e19aa1a6c34d249a0e3a04fcc71013d250699d8a410d5a28f22ddcd5d0b7523c615281cf23ae1702476c30b1401227e06b893c81d303a481d900c8f17373c3c58dc883d7)) (q (ReplayFast.packedGroup 6 0x941fd43fd806e1062177c2e5007e031c22f83fd05ca3b3401f8c21077e3b7c196865d0cc61a6417743fd802e35e47488eb303da0b947668025007e3084774821f042e383c73f80b90386018c67e8e69077e3b7c196865d0cc6188445c84651dae00c45f5860725da114406883fd084a2ee477244658c4211948e68ccb00f50b961cd82e507f7005c6bc42e59d223ba40f882e51c1e087c77584e70b0e1672172cee90ba202e401081f117d6114c1fd403f802e35e413a8eeb1d2200fc70785f71dd254dc76b83c305c917de13a8eeb007e383c1cd83c31d9900fe2fb839b04ea3bac01f86271dbd17de01f8edf04ea3bac2fb8627877a3b322fbc2751dd63ba427380171af23a440f885850b3b0e4476b92ad0fa61b2ca9983fba9323b9201fc3f300e2024401f837307ca126c1da403f84ea3bac1f9803f042a39fc29981c300e2024477484e7002e35e474881f124ba16146108ecd06ba00940ae81650bee3b5c956859d09ea1f4c3ed83cd0f921b2c3b883b524f60dc424183fb1dc917de03883d7000a0ed4834848309b24314822403f872e0e6c038852b07ca0fbc1da9231090600fa2e8c3911dad106627d8b63178610622cec4eb03e24b3c80c92ac88330f3420c445f843e383a20cd02f1cfd0b961c88ecc856b14ec24191312862006451086630b3a0cb214ec1c7005a30bc020804518210a6e5f8842f190108ee0c882b71ff507de1708d9083b30d445e2835283a7229452b4197832e085410f821b050e09f414d829d05ca0bd40ec81f703a632fc22f41f783b2086c10a828704fa0a6c17a82e5053a005c7998d95056a07da0ecc21b042a0a1c13e829b05ea0b9414e80170526065c10f81d90ba208ec15a8a051b0e0b2c6c98d8505c22aea15ac21b043e0854149828704fa0a6c00b8193024a50ac89b82b5056e495480486e50312060479483a084770b9414b85f7002e01f44b1810329f210645ff90ff047517de7a78f4d09da3c942d484250ba61fc439d8d05271e3d222e8c1d31819076610d8215050e09f414d82f505ca0a7414b8293032e087c32585d10c1217ec92a93d9084a07642fb882f201215ee340857b168117de2128f251e9a3d3c89b84ed24de1c847a141d9802e32fc0ec45d18c96086c10a828704fa0a6c17a82e5053a005c0cb855b0ba232fc5028abf1b0e36822e8c197050e09f414d855b0436085414e8017052601f411d8c9d2961156e87f8c7120050f86945898285eb40a4481836e85cb02342e88e24853b0bd41a884d90302347214dc28704360a6c052909f28fe0d441a9817f0cfa20fc9c792b8853709f414380170526065c10a821f043605a41f081d3105e45340c38cbf181a117c14d81271ba90a6e88180ef226e4e3c14d88f11eee3de42168fbe8537440c9c1855b1a424d244f582530d4212ec2b4809b13d227dc4bc833305360a7431990c105ca1bb22adc1ed058a1e2a22fd137107e3e5a1f0c21f0526086c10a8197050e09f441f938f0dfe205c3148ce1063a152446e8fe283b328146c381d8827b04f448742f586a620dc13e867f277508ee6cb8f331e963d3c0f986111482284c48f86af230e0bd44f1914d1439061e0c380ab0ba9065e0cb8287002e04042e891330979065e1438215043e0a4c0cb95030d7617dc3134197802e086c143827d042a087c0489503185e1c7c0358197226e12f20cbd14f002e53940e386e503ae45dca41903d11a616841f0869d0d824fc40cb9253098e1eec83a8ad3113228c472a84b32295065e00b823a8327156c0cb86e7032620fc19e8337043e20bc64283bd18f9064e1f8828d0ab60a4c0c98693067a0cdc388938f08be29f414392708e230a4c6448711032e2562388c07d032e2e7c10a871118ce31b46258e51043e3212388c2931911065e3888293032e00b40e3819306761a4c19b8017073649ac16e88171e02022c91b41978e2205a42ad8697032e540c5c3471182d2552c388455b8d2e1a142ad881984ea16822adc2870736156a30dc13123f1158626c807b07e615822dcc4f321ad016e2dc805b0c36198c40c461b838e00b432e866307e647b430d8e1690330fcc2ae8b4121fd16e626086690cc6016c0e3802d0cba188400b88b9043e4ca41f39357221e0e8422482ab0b71016e32e8663103219a42ae8b411056129424f909527e2126400b83f307ce087c10b932920764c348b690bf102e3c044a0805b098e1eec3d6956f0ece2954624482b802e0fcc8f6821f202920661f980c7073613062ae90950cc640dc92c82dc85e73384296927109810abe0cd82f3055e0eaa3e1cb7d217d1cde16582d115711ca6131890a8cdf2354a98461f874a4574836915689bb4f144b341d3802e20bc13e82870526033c30f84dd0cde074c10b8215240e40bc89985bb024e38b2337c287052620bc146827d0c3e074c9ec94f900f604944628825299e324486744dd852620bc146827d0c3e074c9ec807b09b9074e13e828d01fe278461d88c9042e08140e9907d09ca10fc563461f918651e49e845d5a3be2062259cf9503de07b46e8448f8abe234a22bc163133510762f286b31749052e551911d2976052a12ac439162d07462818d3721fd056e68484ac8217080c13581d081bf042c7c7882b01be031406584571eea3cc400b8db703da056c1f9810b1f1e32ac04782150436) (q (ReplayFast.packedGroup 6 0x16a400644518c9e16a472885590a6239da1cac3950b0e1144728839b1d3d11461cd8e7a844f089c39e437385120a1c01f84ab0b52071410a837322660e8c154864f09da0af42288e510ba639cc5f687f106ba1cec3cd84211cf248cc682928724ea11e48bd907920b21ec41eb852f0e8639d43e484fb244d11461438289007e10cc143828906e644cc373845089570a1c144827306e644cc74b84ab1d02436c10a8e6d0a66070c1ae8bf500e24b6c28d84211d39146e139828717ea0a2401f82a90c9e13b42d394770ab21fc42c285870f923a7c279853f09864f9c27244ab886600fa1b9c42505520a24143803f042a12ac31a8e5106e62fb428d8e7a8c6b0a1c1398289007e0aa421282150956193c7368e9f0a6618d4a7187e10fc6173c304807105120a1c1cd92312a8a41e41f28c708c6b2fd428dc5850a7e41641cd9230895709cc10a842505520a24143803f09560e561ca8e80895709cc10a842505120a1c01f82a90c9e161c1b98e6d0a66538c3f087e325c50dce212864f09da16a472885d30ab21fc4297879b20b211e494384831cf10aa61448287007e13b414182731d2a005c6b6851b1d720aa475e84ab1d6a0dcc2128e8503e2161c3078b6f24dd156627685590ba512ae6b68e8503e2161c5b542a98c6a0a0c143851b1d72005c6b68289007e09cc74a84ed042a39c4299839b05520e5c75b42a9980201c496d90db098600c475a803f0b5207147dc925f0ed21b2c3cd84ab25320474731852d1d76172c2cf83e509060aa4711451b850e0a0c00b8d6d051200fc1398e950b52146c1de839b1d69146e3498ebd1d0a161c0f8839122663adc212860f09ea146a349c3bd1d6918d614382830c6a16f475a4635873a18d2255c35f095518d631a854b246918d614182870d2618d475a46938d260a0c1438e011ada09cc74a83c11d7201e42a3928d06e640bc08b8f2b226210941e684791d764acc06c82972a161b7c75b469385060a1c700827304020f04a028eb88c7f0e6c75e463585060a1c2dec3c31c0116e66bb8db51bee1f146ee45518bc61c92201c4ad0952210c2f1805b18610ea616b8738872b39447354363a62614620fed133084a18d472984031c4e0ea489b8b5f1c16396c0fe8e47072a16f20fec4ed038a0d8c08e8fd508a61e7c3cd8e13174e1fc414b812103fa35842a885b909ad100e2018b5f1cb6193c31f44038806404231fc2791c75100e31a8e532266109489b8b5f1c16396c06a84ed0b4e114c1b584028c6b44cc2218e0b073a16f60908d60875316a42d68e5b0882394a032c06507820ef41d48e4100ba3b240cb80c9050e376c0938f9e80bb01941de83c11c82086c7db854b042a3c7c31a8f9f00ba16f4325855704fe3e1436c82e11fae10f487e8b6d1eae0fb48718341156d16f67cf82151e3e3d5c1a085bd05c209fc7c245bda14e2a4c180405d80ca0ef41e08e41043616f431a8f9f00ba047c6ed405d9eae3edc10a8f1f1fbe3e7c02e8c0321c23c1202ecf570682193c3968755060a051c617805c8c6b0a247db82151e3e3f7c31582731f0918ae06985a90db916f61de83c11c82086c0648ddb042a16f4144862a8b7b03246ed854b0b7a18ae08f8f9e8b7b3f7c21b82730b790ea603283c10c4e2d7c1d49133084a112421d839d072235d46f68df51bc2035422990d50fe24adc10d8dd0875344dc03283c10c4e04841d48e9f04e6049c75743a987223b4c01894991dc2114c899842500ca04743ce877706f60ea4a4c8ee107223b4c8998425023a1e8c39882151cf6086c0ff82e11d79189e1ce91371ac2048470540658a960194726862b0f3107f621494768207132433084b080cb18ac08186351fa201947e884ef1db600ac21a83710ed21c9c10a80911e423d8402f853303fa089478490e10c4d18d6081862b1fa2019476d8d2302ba05940908aa11bcd040e0648de70c563f4403281211db5037632785ce80cb348c0b4938f1fca036c081842508963fb42d381970192379c01280650c69036e06e80db257518ae3158edb073a379c0938635850e3e92315c39d0c4f04846f3461b8c6a186a02dc66500b5181e27592ac827704ec8ff45d78356175a0ebc1dd09b61fec0eb45f782c2064c56b45d1a0a22d5a2cec33f14a9150683085408b1f18fc8c0453d89d2353a23dd029265d1196318847a88bf0fc403d44198286191ca1642318f7641d43e383350e2608c408291d483bf1af43158cf103bd0ff62128ad087f74c5429e9064871b087c81d42ef8ed246da172c0c1215e163a11fc82f018e0d4201fc2e51d9a0bbc775845f07f60bbc7758e9107fa3ba42c3841905ca3b34277803f184201340f883bd1dbe11441b8838d0ed639a436792ad144e3b5c11f9231114247621fece9105de3bac1728ecd007e0e7c6bc83fd03c607b47348eb321fe1194707821505ae172c86d83bd1dbd11961728ecd05de0f0c77543fd85ca3b341778eeb07fa117e1e18e0e87fb308417282ef1dd63b341de8edf08a20ff423c84ef08320dc43b4879b09063b9494380df246201c474887b904e63b0433d8eb3068228221fec2e51d9a0bbc77584ef083230841de8edf08a20dc43b4871b0d9601c41cf8d791d2200fc83c8f2b07ae3b5c09383fd1d6607447344451884a3f6c210cc250906137c74c84211fea039220cc2e51d9a) (ReplayFast.packedGroup 6 0xdc4073876905fa4b3202ec289002e0a1c6b98273106601e401180d300ba377c6f8802b06e21da439d879b04ba4a1c17084791b220ef406b8dea80bb0a2400b82871ae609cc419802300ba01e206fc289002e09cc419802300f20a1c1cd8d7303ee193c06f41f780f2008c06980170512377c01584ef06e2039c3b4814d0e76359412e821503ed037e276805d9ca2174c3fc877104aa37646c59273042a3562011c017010e01e414182730512008c02e82a911e20e6c06f8dab005610e4284911b0586182426a88330eda0ef42c283cd1b5d104601884fb03c62f0a1e6cc711849054e09f83f480bb01e400b808704e60172011c273002e021c03c802300bb04846da4023882209cc14480df002e01e4011913329320e4421282a91b6220cc6d680d5256e114c0a9402384e60a2406f84110c9e005c0438079050e0f346d98ca31f0a008c2288609008601741e18e2680bb328c06f864f09da01740388091028e10c42d58f8a88a3446c7c243cd84e60a2406f84110c9e005c0438079050e0f346d58b750a1211440218609223511466d5802b16ea037c32784ed077a36bc0388091028e10c42d58db0886305940388483184a108474c84df0cb10f36139828901be183c139828901be104432783cd09da3c9c0f885870a421f643eb87e30fbe173426a94e2879b09cc14480df00f20f34208c079002e09cc14181211b51103e128861e879b193ca48435f8e760d7c09092831ba10ee666092ca86bf10e41af439588623f0a1bec24d16510dce5338a150486254a1b4c1a318c50d8e728862b1fa50d7e27880d30b524b12063cdd51b921f146d4408785060a24143821f00f60fcc00b8c952076031c1cd8086861732a401642c38da646da154c12100f1056e13a832c80f30a0c03c821f002e00dc144828711de01ec64a903b010f282c0ad4079810e005c01b807905120a1c141827305523b9c6bb8e8f03e200fc27486090586383401080b906020e4476a430180622c52161cebf1d42085473e82e106be00fa154c289050e00fc03c82731d4216a404380171aee18241618eca810f0a24143803f00f209cc1858ea10b520aa46bb80371dce0c047478391226607c476a84250c1e021a180c363050e0aa403c830b1aee00dc77382831d7e09cc7508289007e3b2c01282151d1e39f40f882e106d23b7423d830086d339f401f853509561da49c091b686c70a24143803f00f200dc1858ee7055235dc60d8e0d1d1e07c405c80430c1e247a1afd133084a13a4a4c8ee32466183c812430b80f60fcc063821f05060aa481d83f1050e325401b828902b70fcc2609499065a15840ad43018c1e280a154c39d006e01e41448287007e0a0c13988ef1d423afc7738ecb105216a4307938124de421c3f880290e76383480982151cf900de01b839b11dd00d62198034806f0a1c03c8037072e3b5201bc079050e09cc7508289007e00dc7718429023a114c7ea879f174e399c3b78297108e35dc92f82a8806f0e6c1cf828900f20a1c76580370506149c01f82731d42306c75f8d7724be167c2cb87690e46139429784ab1cfa151c10a8cee806f0a24143803f00f209cc75085a9006e182400b8d7705520b0e9c09480806f0a1c03c8037073e35da01bc079050e43fc733852d0a0213cc638828904e63a8476a803705530e6c7654037806e0d7c01f85a9038a13c49c0925f1faa1da477186cb0f920df41d383cd1dba120c1d9407980f20f0c1438273060237f403c8289007e0aa41618df908663942161c28704e60c046fe807906da0c2c1b98289007e0aa432780d706c6120c161436388f200fc27685d30fe21e6c94384831c1101e6185837306020a24143803f0552193c13980791c0637f41dc8df907220e7481791331c0a35341e6839b084a00c41b48e0a80f3005c1858289050e00fc154864f09da01e46b78d69072244cc6b8839b084a35d42e9860f09ea161c1b14079872a01e4373830b06e60aa41448287007e0a0c139840f262240bc06b8c2b1d863a1c38c95371d92140c47a84c307ca43fa207c6e70c9e39cc19582e11ca2051c97584251d8e03442419559286212a425786b70e4501e60e2830b05120a1c01f82a90c9e13b41dc839122660e6c21285d30fe61f8c36780791cea39ec1af860f09ea14642a784d680f30a24143803f09da0c2c154864f226610942e987f10f360dcc141827300f2035ca02871908f24a1c228840f0822306487344519d163b44a9b8ee0872b09cc033430b86020a24143803f04e616a4185437386020a1c2a58cef06020a24143803f0552193c1b985a9072a14c401f9133084a15641e08dfb0b0e0e6c313439585120a1c01f82a906e616a4327839b07220e521dccc331ca10e562768edb1d123b3c2c384f50a7a183c1b1437386020a1c139830b80ce37f2180c289050e00fc154864f04e60dcc180949922660854212839508a23a6c74e85310b4e1562180c37305120a1c01f82a9050609cc1dc8215148e146c2998e51084a0b842d4864f09da12ac3a987dd0fe20c04a7185cd067e161430486c70a5a13cc4398b191d123b6412790fd0615146e73b83bd1ce50ee61b98289050e00fc154827300ca291c10a85a90c9e13b428d8ec51ce63c7417084ab10e61f743f883b929c5146e1de8e770a6612ac3ee92d529c512ae393873b001b)))) (q (q (ReplayFast.packedGroup 6 0x161c00b8d6d03e22daa017c0211d7e08fc75a85bd005e04fc11f8eb500423afc045808f077a3ae496d8c3107e24a3a017c02d002e35b409f803f00423afc11f8eb509de0fcc05990ff1cc600bc74281e3078641fc1de8e01084a10b475c84211d7504fe742813f03a63af400b8d6d07e643fc731802f03c6005c6b6823f1d6a02cc0108ebf09de0fc41fe907e83a700b411f8eb50166008475f80171ada420c0e98e01011608547428e7126c2095c1de8eb71cc63ae441c8b3f07ae41e406280cb114630e20e9c0211d7e08fc1e18eb4827f18242e180211d7e08fc75a84ef0166008c13f902d0bb6082c75e80171ada420c0f98301027e3adc731850d23b21b7c7d1820f03a5082e016823f1d6a187430c80211d7e38dc5f3820a847f08fc31f426d87e6156c40b423f8722526475b8ebb00423afc5af800f007d089e9ac86068043005c6b680211d0a07b40118ea4804301ec00b8d6d044e3adc018821f1c02008405980590dc21ba43658773047e44cc1cd8ebd2a6610ec75d423f80f6087c00b8d6d07e63ad44dd925f065a199401f422780f6087c00b8d6d07e63a141cb83911d7a3ad44dd81f1044b0cb4325866517d200fa0fbc20104d9073633492a6838b0c5c4a1419395d6155c573418792b6155c4ab41858402061a0aac02d0f5503ee1cf886a80cf0fc4258402d804600b489991370b26019c2ec929516f1019e1ce802d802e03ec0168bad03262fc40118c69023e2dc2016c0fb005a322414980fb004631a40918bf0805b1b9c01480fb004631a403384eb005a07340aa8c670fb6266413e877105360dc207dc02301f6061403385110d2e1a1419e8337043e168441740fb830a01f45cf821500ce144437380b307e6086c047821f002e03ec1858b7e81f700b40f2833906760cf419b859d291227a42c380fa830b008c00b802d038e0cf419b84bd202a20ba033c23f005a0ce419d833700ce061403e8215173e312c633802305c231a414c8a9113cd061603386e7044e219a033c0670dce0ce419e81c5030a3d642874185838a07dc0338185067a09ca0e2c23f00ce00b419c833d066e01f410a8b9f00460a0c0e28225255e323c17089d5149e093449142838046087c0c9868d06721a1419e833707e6005c047921b140a19ac2f4924322d23dbc2ec80f717f508fe033802d06760cf4636823f00fa08545cf8c531926008c1128caf03c20a644e9423f80ce337c63686e7030a0cf40fb8bbf0786338c2cd823e84e709d411f422783ee01ea0e2c023189e089c6284067838a086c0fb8273044e087413c8bb300ce329a139c0230dce087428a4227805a0cec19e833703c20a644f48507121d07160e2822704362eb2113c6e700fa219c2cd86e7077e31f4334832c83ef005c80a41c58dce071403e821d1a79071610d8bd8827f00bc01284eb09ee147a07dc02d257e329a06fd2891e51034e4da846708e6270a063c5031fe5021e572863880f3193c0fb405d869a2472011c0790242008a013c3d720d1008e0118017010e01e4141828900ba37dc6e985a9004e363c17092cb0e7e1cec3d087710fe209546ee9133293210946f7811d25de378c1c98df2804f0a0c043801700ba374c03c827305120a1c06985b92266031c21280271be5034e0a682151ac5031e0118289010e005c02e8df70b520a0c6e98079293208546f78d632446445497740278506021c00b805d1ba601e401180d304e60a2414382151ac6009c0a680fb0b721beca4c83930f3637bc08e8de280bb031c89984250512005c141805d1baa008c03c94991b9e037c0fd82151aae04fc1cd8dd0827f16a497787f10e761e6c96592870782186a06fc05d0506005c06394991b9e44cc2128023051237542d480791b12037c6e88c5b25de0a5c3f8879b0d16047427b8dcb0dbe35fa06fc05d0506005c06394991b9e44cc21282891baa13b401182730726372c08e8fd508a61e6c6bf8ba70fe2140c14b926f0eea182487f88cf083d031e1448017050601746ea84ed004616a40e2807904e60a1c6e480c722d60d7421c825504ba051c30487690ee61dbc325879b0e021f8c1af846d24ea373c06f8d890a661f24279852d027e04e206fc017010e0854154405d8046005c043807900ba037c2d4864f04ba089ca4c8d59029a0cac6c582a988c616ea113c07901be008c2d4864f04ba017400b9499044d097601584390585089e10a86e71b16394431584250842375a0fbc2e10771037e02e80790046005c14480df2932377c0fb8147077a37ac0388483076a0f9c04841f79bbe13bc069843501cd037e6b294990786377a02ec289002e09cc419802300f2037c02e9133084a07dc11384ed1ca2174c3f887f30fea1e6c36787df04ba0aa410a8d851b1a161c30794e309a21462154c02301be01748998425002e357c08e83911ab50976013814d0f5d089e06f805d22661094144801704e620cc03c802301a637d46f882271aca009c0a682a8844f139c03c802301a6005c14482151b4a36442c382e10a66089c12e41f781be017489984250512005c139883300f2008c069864f1be20f3412e873f0f4207da1e6c64f2266109403c802301a6005c14482e105fa364410a8d65004e0aa607d86fb0f3607de08e83911bc90176144801704e620cc03c802301a6021c14388291ae601743278ddf0056) (ReplayFast.packedGroup 6 0x4b9ca7540279916319403890db0982024405983f322c6032c02c8d1b07ae009c24584d906720014451838e80b3009425d84b900624d841bd8d430efe1b6c374841100b2311c0f681d119a113060b48121007d12fe2dd81f3084112ae165899688f70fcc16593a4884301949aa441f89c60f041e184291f9d0bc60d694ac80cf3dbc412822300cd06f621081bd2a76468a0dec1bd05e2296c16589d885e306f415e947f08421afc0de82bd21d629ec210898d13b20b1452582f114a2213c18d82591f6106f620f8a5b08f626340de909714f506f60de8a75083e296c1a38929034e108435184c70f7e1f0438186f513b2015c805846b20ce030403e8a7314d205e4a908129064203bc0b3447b837a107c52d8421028e12c4228c2db28fd06f620f8a5b084206f4228888d14f5114622883471252026c1f78a770d42155c2c687ed0dee218c4ec441f883e0f8c1f78a69097e29da20fca7522be12ac53a841f08f629da25fc347041a24a2255c41f14ee12ac3b19053068e44d4494441f868e24a420f83e514d2026c42b89d8883f0cfc21086b10d4a29d453d841f0bca1c3a255c2f7067e0d1c49481a708423cdc1a5905114ee1a9453a8a7b083e18f42af8c588923397401b4431a2660e82210c4211f3a0fbc53a4421a11a10c453b842114b611ee1a38929041a11461f18a688863108452d8a79059a2762210d3b92119107e52d8a5127320bec2518a7a883b144401b434780ce10c420f833f07e6019c7b78347059629dc79b876320a606a48484067868e107c03382cb083906ee1fc8017042a06ea20ec3f9042e0f9c8179133042a008c71640678146005c9fe8066868f107c4ec834707e228921a3c4c50146005c9fe842112fa06a41f98a270d5e0cfc84887bd0f8e1fdc3b283471f9627b420e8a2b0aae2d941bb8a231a4e27ea20ec32924b21072210c97d067e4f8c17c817713f5107e210841f2496114452d4457861e13e2228c3f11a960d7c00b81b309611086210904908ea10c61f88a74884318241f8933c883f2ba48248a7888071aac402836885d304b41744105820a066a016c02d08410ff6016843081b700b406d42af805a0aba15ac02d05690a160168284808700b402143cd805a3bb21dcc02d18210ede0168fa8875700b46974393805a4542071c02d01c5057e016815e86bf00b446f434d805a14fa19ec02d176d0cee0168e4e867300b48024005805a001219bc02d0a090cae01688ac861700b43914301805a16c217ac02d0d31039601680e4858700b434142bb805a12fa159c02d0755066e016819a855300b40ac8fb502c2001214ac02d0466148a139c1a5242e41c4aa9423f805a4f04391420d835a094c2b4809b0d2a17b207dd221232e275a024c023227e086c10f82150116023c02480fb055209cc10682950a520fc447a84b10bce01f4011906522c608fc3ba9177158a17ec4529305002a495471b827d0a920e6c70e423f847e229439c42a9a5f60a5431e9242852b0fc425642838af6458a07dc049002e022c01180fb0bf6495413e90c681f709cc024808f01f6008c106cc3700cd03ee0118049042a03ec2e587750a0632d207dc39b005a0124011808f04e60fc425885e720ca14a410d840311ea44fc9f88017042a4c342888a9d043e0fcc06280cb07ce454446080fb03120a0c1068cd90c910a0e2a48491216e38da139c049043e086c22b4049811e022c10a821f0436008c89f8817052a09cc14182a90116008c89f88170436087c10a808f052a09cc14182ab114a4c141f98c99002e01f413f8261024a230446c83f1009243fc0ea93f124a622a427290910a921ef41d1878d27560f1a139c2150046022c89f8817114a4c1414d821f043609cc5c182a904fe049446c81d5154a0aea154c817114a005c92a826d056604943728b5f07410a6e4619162852b085410d802304be0bd2141c3f3193201f41f893f124a6222484887c10fd20a0c2ab8f4d157e162a141d3770e6e0b444e89463161109ce011808b227e205c452930507e632640478215043601f4141925505ea1a3c8b182728507326440b825f04c22254139d16904d6067c2ab86a122fe1cdc47641d58a160752135cb811a89095e6e281e31e0508fe1f99169153a067c00b820f19b24d2490888ec841f2a7417e8a91140908368348645133a267c992958a841715dc3488527041a415a0f3c5df09c9079600c884a83a70c3c2ea413f8276190444a40ed804651fa019c6b5006501560848054806f005c01b404b84424a342a14037809603b40f7803681db03b40258d8103c200da076c04b03da00da025c04b006e07cc0f38ef2809735ec6d081e9006f008c780402f80460a52004c009047e3ad2004c0371ada002401790e080133a140108ebf00963af42c38e6303ca13bc0768e712a7e1f4c393871b001103b60108ebf07860854700404b806e0e7c6b6403780460084017836d009a3a1401b8ebf078638041de8eb921b601c433d802d00e202440ae8165042a04fc14e801f25ae120c025882f201a4974462404ba04645340c883b701da136413081dc806f3a14026836d005e008475f83bd07863ae4700807121b60854048804b02ca057401b867b027e037c14e85cb11923cac1358bff04c2126caab413faabe12f4417402f847e3ad40108ebf027e00fc0178ebd1d0a)) (q (ReplayFast.packedGroup 6 0x1401394f30f361fc41ce80270b4e00ec002839b172a4bbc5b4403b800a0e741cd8027072244cc2128443031900e601d80390bed04d60cb8c16800b05ac09a81c3180e0014064800d82422e12002c027026a070c6038437000a0034680816b042a086c0488c5719ae01c40bd83630c9e1e1464d87e30b9e184ca76417b80e201bc0bd41c383864e3c0b541c3804e003409a8d0109da33dc0e194f30f361fc40e6903f19ad073610d816a80f30e7c5c24005826a009c0068d0109da05ac25b816902da301c66b84370c9e001467b836b0809001609a802702d605b466b8169180e00346808147042a315c03c8c9b011a023c0ae816507fa03ac679801f29fe0a740028781186a33b43bb81cc850f30741de8c0e826b0b7c0b58027097212d421982e1026a4e3c1a68b9129e61e743d384770c260a1c5bd434d804a451c0938287198504d61b08255026a2e340908c0e84ab00940158b68826b0fcc0138433097212d409a9147236e1dbc3d484770c26095409083cd18262ff41a68c2485c30b7c0b5836105c22e3441f825596d2009c219802b026a2e5425c84b504aa451c3b78b910f52120c612847720f2184c5bd83e506990b86013802524be04843b491470d9607441708481181e317c6094481907e543a1b0c027001a0d840128121077a451ca7b4361801a0ef45cc42e19a1620fc60542df82d603240cb82df004e10cc1cc8c0b25c20e7c60b42df804e10cc0b580c9001a03bc0159147026a0e7c69f8d31077a34941fe950282d705ac0138bc705be2e840158439026a2f6c090839f16cd0b7e0b582df17aa05ac170828d17810b86013842d29e61e6c3f8816b001a2f84276903e85bf05ac14682df06c22f4a16fc16b178210fc25b84b50906118c16f92c928622eac87e8bb506160b842648ac886c305ac00683bd17c10d0625d84b50816102458641cd897612e49ae416b801a05ac2408d0100520d0468b800d004e10cc0e691b71a7e1da41cf86cb06c11206006802709720e441cd839d1a2e34fc5cc84e90902008c666416b804e05ac1c8839b073a30cca4c818d897612e4261877b09a2063468944d1897212d43078c2908ee1e9468744c3897212d43cf87a929e611dc3078d3082d7009c25d84b909860e7c1cb83c3170a33b4018837b0efe1dec39887a9078233cc2688425086e10a4a8d8c0719ee508c86f84631936137c62b927d2262335c0b593d889a312e425a84770c2604846598287180d130e26183c319f5130e01384c300520732261c3eb002e2e121f5c023024e32ca1e6c121182d0d860e88b98868300341cb836106820f0c69f43618866009a1a0c027005204d2169cd31073e2e420e6c433026906361bd8031172905ee62b94ff19e504d625c84b50319003610f800d026a14ec1c8839d00f60f9c1f893290816188c2304135801a009c10f839d097612dc25a807b07ce0e441f8932920762c6c20590f31a122aaca5d841511722c34a828b1e801b23bc006817b004e0734169834100520efc09a8d25197a07bc30882e789e246dc843876b09a61f5209ac341039a009c006802905a623bc29d8135198e130c65c83d70766120c8a38cc2826b009c006834109e20b4c09a83611a6253cc2d3879b05cd0d8615a843f0246305a09ac53b004e00341a082d311de05ec0f78611026a0d841e68d0f0906105c1d943cda9e6169c3cd8f7286c30f5c1d98629097612d45888493163d0d06013817b001a23bc65982d319f618440f784b7096a18a451e8a39092628a2169c21f001a0b4a0e6c00d043e0b4c0e643058c4648b2169c4bb096e12d403d801707ce0e5c1f8932908162c3471c8b1a839b087c4778bbb004e12ec25a8bdb0c2201ec1f383f10c522c7a09ad27718510036477817b004e087c2198bc7084a32cc10e8cd7068200340a380830976085c0e684b1095e0d6497d813507d62aba0e6c4bb096e15740e682d3092a2b641f5894a85a712e425a894d079a2bba006c02702f610cc659800d038710a467b400d842e315c0e18425043a335c1a082b521fa33cc1b094ff0a6a1e243c387310e921d041828809180600342e385c50b92088c61a8c9b0e2e1934279829705a645e40f68b84860b1d5c10e8cd706820c120bdc17b00f5130e8db84c1a08230a20c6cb8f236d05ee10f821d175e085c626854b031a31fca7f85350f121e04398877719060fcc25d817b0ce212e425a83f107ce2c741df873318e61b8c1c88c76831b31bc1f984bb096a14ec19688eb031a0fc41f3871d13664fcc56d44118d7a38fa1c7cf83141e090c5304059a9d603543684027804e352413a80271a9212ec25b84b5042e01ec10e841707e2339c58d92fb157a016429d832d11d6127432f8ada80b3009c6a4807b07e2105c205821f17ca085c69683bf1a0e0e44a4c8d02804f016401383991735009e02c83911a0e104402c838f1a5a0e446838c2b004d0e3e02c83bd0722341a02ccd1b00b22e6c1ce8d07071e10461e18be4871f01645cd80c9032e00fc1c787690d9630a41cf8d42871f00ac2778371077a10942178d2d005a34e202cc38f17ca10441de80591a59104625d84b900620dec36587d31a0e0e6c6a184f524da322a1c7c3c31a0e0e6c6a195371915074625d84b929cd01661b68071042a009c5cd80c9032e024401f83fd028e00ac69c842f01aa) (q (ReplayFast.packedGroup 6 0x1ec7c8821504120fbc562804b1e1a28c2118c2d1059e285210cc52b057a005c1cd84bd03a2140c07e88bf04320ac47ff421981fa3bfc13e80c683a30af40528816839b2e2c8ba41c38cb61984159418d87e601ec29587fc82fb0964174417b871e2e8c48d41738582279a0b5c30f04ce00ba0b0c52b04ea474a0adc1cf17fd056635582f082a717a40a9406f80460f941c88399097a443c0ac806b00de453c562415987e602441f28391073212f41cb9111221e3dfc97a414d87e6465416e86c30f6904d615988f5075502a6054802e81cb321c12682c681c318840ed40dba8ae11ac23a8af28003000411840d98002406a05ac0011105023e000926481130004384407f800202d203cc00123f5016600087ce807300040be402980021c4a013c0010f9900367438e89077a3a3a005c023019d00163128c1f0bf632b2001c2a51cb9000600080030242048c0118b7a80030e640008003000a0a240918cb880070004001800b069a301a005c003004e002c046802700de01c400293d900721134140829119ee33cc62b8c9b0db2335a005c00b001a0e44002803919ee0a041458c9b005232ca01cc445268900a6005802701b216b40c687a30e82096c14c80db107230d2006c00b0552009a005c00105be0012001c0030016009c00284450b6643340cb80e1268a05640b08089118e044c0cd400b8006000401380051816002c06580c501ca0fc400684250292553c2438459067100361f3834129f9002e001800500f6307421e83bd0051000e00081c318160e640e180011816000c1cb8c168007070c5b48c13084e000c0938bfc8007001440f87690f36063413b8bf68003002c00183750742002c0138001001a032409a4001804e03240008c290d961f4c27a800d0072023c5fe8615217607bc5f9403985120012006c0010016001421a816b0512048c6634001800600041f58b848003000c0058cfb18521de43c1802702f6000467b80c9012200346038039130d0036001800c80170164005839f00f22e6403f808f02423072047c197004d01fe01384bb096e12d406580c507ce0fc4047808b01ca102c58d801f02421024a7c8c1c80f301640018375004e001425d84b7096a01ec047808b082e0fc42058b1b08124904300817280b3002c00080271a6a0e7c5c881d10ef21e0c0a68d1f29fe086462e400b873e002a014c027005a303a005c00300020014005805919ee2e14222802880b313bc2128001000a016412a83710ed21b2c0e8843d1721016622580048017000c0008027001633dc5c2938f00530484603400b80020ef400583bd09de152c0138029005a0744365876925620014143828b024e32f2014c1d10d961da400080052562049c609828b1985002e0138b91005a2e32001c39d000a000480791330882304c0908b9080030004002800b084a10ac0018059031a00a2005c00100161e743bb805900f2301c0908b8518520e7c67d407980161e743bb839b073a073202cc79d0eee0004002900f185201e467d400b800212ec25b84b929d6063420083ff0016134c1c0877b0f52001425c84b508ee016403f8c0717ee0e6c60b861506c501fe002844d0502326a02cc005000600a6140900f1935000e8998c06800312ec25b84b9084e000420083ff00060a12000c4bb09721e743cf87770ede0de41bd84cd0001009e02c82e102b6009c1b08029097612dc25c842700fe10041ff82858016133c1ad837a80ff0d84170815b00b2109c0138029097612e43ce879f0eee1dbc97c837880b30b840ad800500fe0164265828503860d846098435024205ac16942e180b20fc403d81c306c2009c17083c318390b8602c83f100f60e641b0802702420f0c5cc428589063a64142415b86c2016401383f100f60f0c68b407f804e0d841df83c31a56117c02cc4b7096a056c02c89c509762c6c01383e706d50166013805906c20f0c0e1801700fe0534a978c1c829b0b84002407f804e0d841e183bf0386303c695814d043a337202cc15b097612d44d9805907ce241202cc02706c212d40ad83c3097626cc42684b9137e070c014836d06ba02cc03f83ad00f60e0c2418c1d1a6a345ca91805902d600c469f839f1731056e0ad841703860d8401384b7096a0f34a7e83c3183a345c1fe84a5086a2cb21fed4fd096a12dc25c8b3d000a170c33a8671094e2d4c212843d20725444328816b15521ffc5a843cd82b60f9c1d6849d0936056c1f2802706c20f5c24183c303860d841b680050b8619e433a8671096a307468b952302d62cc459a8589213219420adc1c306c20db401384bb096e12d458d83cd0786120c24d849d161a056ca918c1c879b12dc25a84bb1636070c1b08027077e303c24d843516190eb61b08027077e0f0c03d8d2a86d7020c4b2436183860d84603800d802e00321b0c1c3000a0e741c8839b22661094220836116d22e245c894ef03990d86090800518260d845fb812706c709dc5fe4361897612dc06c950b069b0e4460542e184ea1bba16fd00f19d901e60e88078839b30a40e88b94804f009c5d081c3852600120c6c5ad01b20eb2013c027178e10d40138bc702422d9c1cc8bcb073e2f6c0b5c4c1247500ee3e584c90565009e1ce812116cd00160028c33000a44cc002843b00760134002839b004e0e440c6403b800a00ec1ce8b908077) (ReplayFast.packedGroup 6 0x62c1ee898285ab08b448f820b02a629040c58983234a0f72169c7d1296108b6105815314824254509822d049205dc4f1422da12a284c0a9818b13060694262820b05a617443ad9075055646144f182d5055646144f1875f0e861d8c169909514260cbc18b81fb249e441c443812b04b227cc14f810704590b568e083e714390b4e84a82bd102e4f7c44386030bfe3112164c58323dd082e7c98a0302a629041058a13212a247c0c589831082278c6b387bb28fe1eb416a8499147245ec8c983a3143a24f4903420b8316260c096815314820cfc17c820b123e457c3b38249057a205c4f183f902161152105c4c502a61a240c591591305054e2628ad102a6284c35883f3123e062c4c1820b05ee0c5c5018265825a4562105c15314261ac40c58983034a12642f48a390e1e131c3838a0282a7157c1f984c52a920c8c0c094e515a228c4879935704160f94337839b02a5082e4e785dd1179062e15c8a1304ca002c0c589e30416457a0c5c2b9142606c4132818b1482002c7248a4484cb062c15c81b39482284ca58824913c6005c0d9418b80160fcc9b6891f1426062c072820b00961d9a105c2f72ae602ae0c291a704ca02ac97a88da83174db4509804b189101ee05994b100f608048a7818b061e4d948d5820b29490846522898304220fc4164421184222902164ca41148a155c52089831426291451e82ff034648943b383771472205c6938a02858f46d417f91e510ed0ae601180a4856b04dc12f8a9a838b117c0e242a98bca0ca42ca899a854b1acc3928ba484eb09d4010421d843a12f214dd383181a0a6437689791302094c47c4299922227dc1298a0082e72a440b989f6827b04f4164896c8523149c272428b8aee15cc2ba926127d10a1e25e850307e630bc05381da850b1b7c93491d8850317ec187941f04be0dbc9ee9185018e42aa13bc3291ed907860f0873884cf0c6435985e506521a1c27f88f684b71a941a48826845b08b401c42559142310211fc58b215e3eea107c3f300410776227930b005d042e0e7810a81bb062c44285b501b9063610784ab1409043602290330a0645dc0ee810d02160632112d0ff043b029c8bb403b87c600ea10cd065204505be83b81b7092e41e40b740779e8e3d0c1de8f4c80e71fac03b83b5292e01cc0cd42098d561a945ae40e181c200da0f0d3fb00b7043438a402188be01ec00b83e7164e008489b82090cc6197402d81e109524f64a7c858f117108260108b2700f6005c22f84ad254a12c421f821f20764852010cb2700f6005c22f80210cca0cb425692a5096210f41c68d08804301ec00b83e700460084331865d00b6157489981e104120ad494f92dd2652004c66a82f30b6d0826010807b002e198c32e821700b644cc0f088b9164e117c25483e7043e40ec630823f06161054986874707f643fc1d041e185ea0cdc1d0402188be2c9c256807b042e087497d83e700460784950845f27e2085c00b854b053600844ce899f264a4c242888629157d00860108123159d078610e919883832294326415b82b6172a0c6d4cf22ee49a477f889527164e9a08ec049032d03f68218d0481bb09a401740a7831a09d41cf839b097a03743be83ef07ca0e5c1f980a70406081481786431462036c242895c814f063413a8577073e0e6c25e80dd07de453c2e58221180a02ac05388c5051e0ca4146928f184503762bb83f32012085404880fd0b9503261cd84bc810f06bc172403f807e0e746e3403f824200c674180311d4e005c6b5839b22663abc2238b9d072207c401f86d71d5100c60188eb10192166c0438dff002e3e641df8eab0a760cb42a6821d0c96198c32e803f01ba0bd445c839700f6282c2d1932900b61d342a08ca481933abc74180c900623ac400b8d6b010e37fc0f883bf044a3aaa06ec0311d620db421282b51c69032601882751d61021e12a803181923e646b580311d5e08243b586cf078637fc2778e8316162ab41de8e611d52085475583d70382021a018c0c91f3235ac1e18dff077a078475590db00e24b6c10487690ede1b2c3f183971d5200c494c811d0a5a086c30482bb1d4a037401f411d823a0326064839f1d5d03261e18dff0192152c28890e10431095ea8e8b1284ab087c758422783ca557a10cceb1073a3a9c1cc8ea9078637fc7308eaf1d0600dc2c38227042a39ba104c4ef03c20dc209ac52b191904761b68f9909de12f420982091d520e842cb859f07ca07841e183bd06e237fc755876900e204d481790790f36172c24182ad1d5a04747494209878601bc6ff41e1884a44cc75383c3077a37fc755802d10a1074612b81e103da360a0cac1951279012e15e804b03a2075613a90e283a309d40e882bd03aa005c25e804b24ba0ae40c48181064e407c915913283ab09d4025925d04320af41f981d103aa3014038829d1189075610c8c050096529410c82bd03a20824394808d03aa37a210cc2bd06ce0fcc02581d10412085ca5293af251a476400b82192266040422390c71f220394466861500c9086600b83a08413074407ec00b064e073c77f88e5021a03f4104404b80160af400b839b097a086429581d1064e012c0e78eff11ca0434104c2610151012e1f9839b057a14ac1b3807b064e074400b84bd0a06076c394804b053a0882025c017057a12f428183f309ca))))) (q (q (q (ReplayFast.packedGroup 6 0x7ac03383f10209096e12d81eb857a07ac89f8ae684b70fc412d8ae724964cfa12dc25b07e22d0a12dc25b07e22cc41af8475166d096e1f88b311372101c59c41c583520bfc16484e1112d02f64ab824d059602f4082cc49166102f60e289b912ae015c165824d035a128c59c86a506961d8c37b8105017907164ab8083038904164ab825b054a041458742a5849a06b402b9066820b0b2c12681ad1372128c59c86a506961d7c38181b700fa015c24b8b2f054a0bdc17d8ac1223e04dc43880ef18aa041442942a5835a1a941a587630eb218c48ce83c124b620f212dc08312ad07161658957049a06b412d82a50dea1d848da834306d22ce417c8b37158217940e242a592ae093402b80bc84b7015c165824d1662459482841ff810608b20f5c2cb000d077ea9d806682ef026441e4153941e054c4ef414d8aae0c0c0ff41318c0a1182057c275055101fea9d82b480f3053401b4007800e289c1b0807902ee02bc4c0807f067e24740d38007144e531c5089349101a1d8c3ae87590fee11c451d8497146e0f8c3188827143610a489c4079800e01e49a14109811a2ffa03cc177015e2604084807f067e24740d3952714221a940ef8a010c6607ac15e8c990bf6495c2e185db0ca6202c40a874b0eca52bc41788c30b2201e40988497146d07ae03f86330212549c50886a5067e24740d38007144e20343ae87f70ca621d42e1801b05ae201a0efc1092a4e28440bb80af130201fc19f891d034e001c513820b1a4e20bc51b825b03be171c79982d70035077e9d7868704be082c15e8c9906de0adc02280c703bd05de0039343015e26040bb81eb003601fc50882fb140204dc3228311000e289c2338497145e38dc2fc94fb0d9a0e247d141eb800e11cc5134177815e26040038a27298e006c23793bf147502be03f8007144e02bc17f8a1108e654ec00d40af800e02bc0848007144e03dc004814700fe0cfc508817714020a94163812f146e349c0f593491e650a964179453030905de03f8007144e2844239801b0d4a051c9ec94f901ee07e45ff9348821301fc19f891d034e001c51382f706360c9c1878a111302280435280f708e604b431986ed02ae07e400d82c703f61c1415e9349105e45342fd8a1b013601e2057d3b9268501fe5218329000e4d0c52181770bca001c513807f0822119c517407f9486002c4c08007144e05dc0848a1101ee0cfc48e82bd05ae27c408382a5105e02bc1b1807f14010a965218177057a0a9431e845f18b10a960848a11000e289c521800b130203dc19f891d034e2804a448855221505de0038361144d0426521845100364ee49b340af82ee20ba003c367000e290c19f891d06b628ec0d791ad0f7a1f1c8378765021226044108a012a76284405791b5146e4ba44174109864e040424d8a3702120a945f7837f29760e2c97a42a588f20cfc48e835b147606bc0038a43235a1eec3c883270202059c08495212976286c1ba82f28213179c19f891d06b628ec0d78007148646b43df8743145e0774084835d073630da003c35b14760d9c2f184a5067e260424c8a37025e0dac191800705490dae4c0833f123a2844358915905ee522431e800718610d9ea78835b8942127c1ad898086c7051c19f891d02ee0df21add3b9015e124c51b40af867e24745088a4305fe051c097835b24c61c143a587ad105a286c0578581229a460c0fd922e863f0c7c850433f867e28441b193b914750d8e19f8a1106360cfc508865505690cfe1f88a3b08ea0cfc00d436188e6006a19fc3f1147618b419f820f0ece0bdc2a88a4305fe06e44c0433f867e0af49a485fb0632290c3168017067e30dc8e383971302101c9a4911d29250d7615e82d70bce27c401785f323610b2616491b486b702cc4178a110d4a54a21a6c2f722bd0cf62fa84db067a062a1a4c5f50b81073e00981cf11b10d1606e83b88683419411c4339a346029c03343379f5e0cb6314801a861731d45674309841e04920fec1fd1cb10bd644e8fba85e70e941e842e98bf24ec2172c1a101064842170c3e312f50b7e10682d587c6287a169c2cf04190b269a89072856b11d400d427784ee43fa09ed53b233204f2116d35305fe479a108c615003506c60d881af12a1082e18782b48413008c64642078d4e413a0dec6af041100862cd802083770d1c0de41b3861e081a0d2c69b0565042e011810a83170ca4470415384920d1203dd14d113e481a00dc07b147a4ee40a98a411426006c12489e3296201ec51e81b30376084200dc22d0316247c509807b147a054c1058a41148a155c00d81a4845b054c1058a1300f628f40d48a41148a155c357957307c6287435c858d102e1fb469383651471082e03d8a3d07e201ec51e81531482247c24a8a3904161c143c888130349082e03d8a3d0946260c24a8a39025e127c1648a28834b0f8c50e418b80f60fc451e40cd819a51920a9c07b07de28f203dc18b1306054c522807b1406082c520863305fa0694a03420b8316260c03d8a03025a054c52282fd0d460fcc8ac891e80f7008c03d81530316082c48f83f304220c248cc420b93c6054c522818b1306210404c8a41243e1df4072407b82a629140c58983234a284c10882ff07e6247c03d915e82a7054c105822d05a60b5450982df04023124443881685bf054c1168a41123e) (ReplayFast.packedGroup 6 0x514165814a828b0fc49f883f308d60abc551822d1381044e02180171fb200da07ac039037203c41f98c9901ea044c203847516b9044e23a89cc81eb11d45824039807203c6011913e80730f9c10780f107e200e456d8b030d42283c07a83f3022621ec530809d028a054c16b8a970aae21f20a9c5571e7d051607a83f1039a17ec0dc801700924ca44479105133a049c6cb411387e203d400b8113057a07342fd81f882270fc401c8adb160606e44d58a0f01e2005c08981450a22043a0a2c5690d421624a2187e715ee1fdc97495a51569044e07883f1280200e61f383f1007228fc16580f1049e03d40dc93f102262c8201cc0f103720fc41f9814512fe0bfc0e580390afe054a01cc03903720fc40a2897f03960bfc0be830f00463cca0bec03903960fc40a281b912fe03c485889ff05d607ec8a681d0807306e41f8814512fe072c9a9875b0e961d7c3a1876305fe0cbc078824900460fc41f9887b01461c2c0dc897f01ea4fc40be89ef020e087412c81d3216227fc096887700720d1c2bd8590843b0a7c90281c7046a27fa0bec3f107e621ec0dc897f01ea005c2fd81cf00b6223c96090b102fa27fa0e5c3f101ea005c1f982bd039a17ec0e5887b03f3073c02d92c1260a09845ff82031129072e1f881b9028a25fc17f80f127e20fcc2bf80cc828b03c40dc83f127e20514165824f07e24ecc2b185690ad6072c1f38a6a839740740cec0231e7d05162ab80f0822715a440d80b78a220fc40dc8043002e10741d091110dbe443c0e5805b016d03d607881b901ea1a841f88113141e26ac580851707ce2b6c2b494430aae2bdc5eb87e50fce41d43fb95a5156a349c974819c822706e407883f107e60514127887b037203c407a83f124a625fc9a9875d0fee0bfc9f883f307ce28642bf9171022650e451a905b13fd051607a83f124a64fc471e83f127e2494ca2d86730ac615a42b58145150e46148b18acd03f60bac4e441458ec21fa407a83f107ce208c50c40f587e24fc451f8b0316b608742b483e7164103c61f883f316b22bfc35281b9138e239c4748043002e001c16593530ec61d6c3ae870b0eb21d2c3fb82bb28b2090410783e7163a20b45a792e9159646840fc8c2d113601460fd80f501e201f40a283c3246a01446dd42bb87e6001c16583f107e606e44e38b59038a2d3c021820f07ce008c9a987630e160bfc15d8acb185a01f487642bb861e10648178f96856f2a7417d817285670dd48c742278e56156a087c023021d066e0cd8f6b03e6368a0cdc1ef03da37ca021c04316be083c1cd83f1002e066c0118337227e043c165822701b50abe1f98b4b08d62d620e8cc4903a22862089c2f7061e466a087cfad1b8a07c479f404396be0e441f3839b07e20fcc021810f02262fe4568801b000e0abc15a8385143227bc84a83b10be20b7451a83a50662309c4ff83170e390abe1f984750afd044e087804307e228c2087c04307e20fcc003810f0aae02bc519410f872252ec00b810f02261c52021c043044f0e6c01b949915c90876127885880870fc41f9819b2696155c0d2909501b60b2c12783f1008e2d7c107839b002e112402183f1008e005c22490ac834b491c7a9419b8736082200cc7cb09160ed4a188e990336004c00c81a483b321a420f8ff083a306a435c415f8aae03320a6c587000d0366305860d0c220362031c0630299051603186d52405043613092c0816745749079134814b18a401b82370dd6006a04fc09904962f3a010d0ed1c5a010401080a51b760eec8444041a1da0e5c71682270a0601041ec83e7229a05142318547091243fc10984e505760fb41a486f3067209f491840419c5a089c876902f1142027c110848321fe0a344288067092615ec8b183f48043008402090ed072e38b41d1810d22ee0294817822105ee027c41780b307e221ec44481ab098e1d9c3dd879127aa28b40e883c30aae35547178e111076385204fc35907ea411c98f809e814b0e5c1f383e3105e02949b784ad09620c1c182831b07da4e4a086d0ed1c5a004c08683e707c620bc052831b2a764dbc0ec9392821b43b4716902f076a0eec110848325ca0c6c147923100cd010671684bd043a0fbc1f2810d008240bc110828d02be3d42156c55722a50aa6233847312c1021e2b58099010d0a5e99f933d27e20f9c22a9055103619dc40d88b30806262a13dc979048623fa07ec2751b8a0e6c1cb8dbb241236f41de8d551b7e01c486d92db05760a946e0827b08a603f401d82b30b3e19849a58557169a11d45a340fd84ea0e5c6de839b241235546e28dbb077a36fc1528dc108a609ec21390db00e24b6c15d85af22020a5c15482ad01fa369a154c275073648246aa8dc51b760ef46df90db00e24b6c15d84ff097a14b213dc275073636ec9048d551b8a0ef46df82a51b82109c86d807125b60e5c6de94030cfe13fc292845d031206040c8810d1afa3f546d3827b055d0a9621e802c83d7226459580da83bf17ec3ba4105937a419a05ec1df020a001c05e93b915cd077e99f82a51662077c0f589b9020a0aa4573915f18920bfc15e818b16710aa60f589b9054a2cc408289570106001c0ef82db20161a8ca3f8b38854b001c08280bd278e2b9a0f5c10503d62b9c05e800684b706bc43641eba98e422c59b86c519a5041612d82b915ce)) (q (ReplayFast.packedGroup 6 0x8c149830a818f43fc0ef80c681cf09d46e940df81ce005c06f802316be002c14340e781be235c7d940e184ea529407040df84ea0d5a065c27524b9014613a8fc500a2032c89b80df001103561f1816e80a3000471d80d5107e002402880df873a04846e8405180a238ea06ac27500ca3f12065c3c31f6d01460288fb6818b3274196405180fa01447e38001018a019403892a9001213bc1528fc101aa10bc5d48090818b09d47e240519c76014410f8fc480a3000410a819700ca01c404892db223200040388091028e002421c84f100a20f6c1dc88a50f8a039c7bd80d50c9a3f02028c147001200ac83c8479090601447e040c381b6257444c824712ba036c0d28177113102de2b787928147144415e861525e6006a045c2750441016e89d83e080a310bc06a80c301cd012604191e2808b18cc1aa4043872a0022020c879003900e600589ae804312a431d84b08003008c0008039004209fc2f285e900860fc400b83a1008e2b4481e838b225e00da01cc02104fe000489585e50bd2170c0dc83f107e6144487f826d052d008600083290046010c10783e70072008471882208043010c0008309004200e402082ab07e2005c045821522c60e848ec803707bd01061f3820f03720fc4000912b27e20aac1f98511072e31c42968041008a022c10a916324824d2c53e81ea808b010c71640418766126424188fd008d00e6000820f07ce00848958043102e012401c839704da447413e81411f9612640ee40398086005c01c8fcd09c612fc308801a8073010c7e684208043000419e8267253600060dc80010082028c9258039004201140dc8001008226141f880a324964fc402880210072016c50280b6808b26141f893f107e645a4724897280830104288820f0089010600080c50146492c50a8021007206e40218017008228148af847104d628ac1d08c371fd21472020c0a30002492c0628a1500a2008401c80cb1892010413540cb857a032a022c0230146492c00080c5142a06e41f893f100a200840228a0500b62794135856b1036032e1408a9c80b7080409f404580020314051924b142a01440108039002e144c4f280450bf6073c02d92c107520984460810b0441031601c80c5080e0af417f92170f821fa40dc83f10146492c9f880210d5a155c32b94070b8619cc3f78588818b00e490b87c10fd21eec3d687910146492c01086ad0002010c00b83e7140e15a441685570b1228341bb851113ee4ba415983a080a30144051c001056a00e2028c1b907e20c6c9f8830f05ee00e4010800100a227dc0518a1480a3014401c80c5242e1ef43fb82f7080e0c3c18d8021002e09e410d9329258250e40b940c580a206e41f8831b27e20c3c17b80390042000405bc977014718cca03405186360bdc01c801704f2086c99492c1008b2a743b3402180020fcc0034001807206e402183f1002e0fcc000822320924fc40108045160e26b445788b1242e1efc3dd87430e96028c0288ab7061e08040c2930d04b2097c0e3829f1531014690b87bd20de0ddc825827302ae152c02840a3a0920fcc15e847b193217ec0e7805b2582223c12c9205156d0116022803905961d9a022c021000241240dc83f305ee267c020d185040219044614021808200e41f98001209222240dc83f127e20f9c01080a305960112051c4c728de1f042b487e915c2155c2c54045804201040dc83f1000241249f880a31036516c2b1875f03ea08f2010c0390e9e005c0008041041e144402283e70042412405b80a18aae2c22022c19b0339010600b80410a2207bc2c3820f021d01060009049049e00840228b0907ce00e4020822308e20d1c10a80230505010610780010086005c1f980a103da008c0208e3281430fc410781b90086005c2dd84b1205e48d41414045849e06e41f8800120924fc401c855707ce4c2444986730ac645048c28aae804311d401c4001807206e40108001008a03c40b886ad07e24fc426387c10fd2028412293728143028423a8e4914c90286584820714cd01160dc80390042000415e913f05960fc49f882d113422c241228e4880030114165804503720fc492593f1004200e406280a10ad6032cac5856b057a0fc49f886ad153a26c455d85fb025a0f9c570809d0002131a065c0a1018a011415e924b004200e40dc80cb153a17ec9fc825f24a9032e1f893f11c91028602282bd03720fc492593f1004200e44c480a114cd031602282bd03720fc492593f1004200e41f9824504d645a4050c2c5242e29243de906f0fee0a0452782fd06ee18cc096884f02ae42a42a98877214901160dc83f124964fc401c80210d5a0f9c26387c10fd205c4022824504d6044c52c85570a22450a022c039004205c41f381b907e2492c9f8804514ce46e452c40458072008435681b907e2492c9f884c70f821fa482e85110225008607a924b008a06040658113072e14a4a5d80a11a6e083c02183f1002e0fcc55182cb00410286925803903720fc41f983a908f611ac1578aa3080e2702022c02301ea492c021801707e6083c0898397008a078423d802101ea0fcc925847b007206e423880bd0bce0c7423583970086005c062808b042a086c1c981b31182267c0508efb154e072453f404581ea044c1cb8023249600e40dc83f1002e0fcc562917701be0114095903b00fa) (q (ReplayFast.packedGroup 6 0x11623a82c68003011402a8001006d015602a80230002000e1cf80c88003009c02a802329ca00540008177158a06540be4001804601140008037073e0114000803701920152000c07900aa011400a91d900021dd48bb81112b12093409892aa8003015413a8045004e529400086c326da470ca72953101c205fc0018571002608d49f74001808a015c022824d00aa0f9452c809b00f2005407286a904ea131401388311312002c440807d044240bc04e81ef00462b14000409da6be0e74210407980f20fbc02a407980aa0114013801502f603b49b691c329ca005c5d88a89131e05fc01a82fd14a656249d08645052201e202ac045004e08e484f80550dfa072a02ac01508ea0a1a022c04513be005415a4045804e427c02a4027802a011405a810d025a009c0fb81a106360ca44eb816b121207fa013c31b016a0434013809d048e0ca4183410d808a0c6c193818c816b0c6c022830f02b5009e18d812d0c6602740d08015008a006c34f824b000e0264123847502f60fa4503856f016a27a401387051041009e00a801b0d3e1d2c01392050bde096424680c2813b0054022801b013a11d40c1409d863601561f78238808b0c6c1358327061e0ca402a8045049a26241838a4f2312063a022c05506520c3c193826b05ee00540e981cf03a2081c0bb82cd26a6068c3b1875d20a61d643fb8045037602748d6817a813b0fa424981c9105a077202ac329061e0c9c00a824104860c1c13d81e1027e1a7c319812d013a06642f7805508d205ea02ac243048209ac1f481b9033e015204ec327048209ec187824303c204b419483070c66005409f869f04d60bdc0cf810d04ce078c0bd83e9092606e4089809d045605bc5c182710919078e00a81bf88ea04fa086c69f02190656234818f87de05ea013c633066a1d2c0138229234106364b98979048e07d20b5ca1513ca091c0b9415b93ee275412381de8187276c0fc401582c20054a9d8238802b008c00a4043840a237200ac015266a056c02186bd19e22c9442440438086179c0b0953b00ce11c4061819b1475056e00a90aa81bb0c8c00340438c5200560b0953b0086081410988dd01ba140c14a82330216139492b94cf0dbe00547b8815b031e1b7c080849b005e21fc0ca902f05ad056e0b080dd0a06010c08590d7299e081446e829524ae085c13b8213040254ec157815b037e0c2c13e830282b70584a9d82af29f20c2a06ec043040a38dc0218213042e085410081fb2a76058426d85db1976419411e819111b6037415780ef002e00d414d81e319b23bea021c043051e09e41a0852902b617d411d821882b7230c3fd85cb0bf608ea021c275065a088411b8043118640240ad404382c20cb411b827504423db4294953b09be176c0b5802f073616fc1348263187640c43408b4100ce38d40218345031908de11b88bb065f064406e432d851a065c045419bab0e060a0a2c32d028a093c0cd432d849a0944578432383ea094c4bc4303a99e0edc18e8e370bea4e5a014c335013200a2061c303052e55aa000c00101850c660008a9e814b0004052427b800209ea18bc001231906c600081b08533000414c429b80020a6a0bdc00102f5061e0008186861300049c1430780020dca02ec00100b90a76000829c860b000460641978002065a181c00109b9062e000818a85e700042eb42eb8002151216dc001170d0b5e0008bcc82ab00040aa42c9800214da163c0012af102c600080b0857700044b442b380022402157c001197d0aae0008b968553000478c42a580023e4214fc00117b90a5e00093c4850f00044b64283800225720ccc00103310a06000881c84e700049a3426d800252c2135c00114c5099e000932c84c30004a8142498002517a11cc001105d08d60008c2e845b00047fb422580024daa10ec0012639083e00092ba8123000404841bf800206fa103c001124507e6000891683ef000448641f5800223e20f5c00112250796000893e83c3000449c41df800224420eec0011259074e00088fa83a3000449a41cf800224920e5c001125d07260008926837300044a241b38002256a0cec001128d066e000895e830b00044a741838002246a0bec001125505de000893282e700044904171800225c20b7c001126d054e00088fe829f0004483414b800224c20a2c00112910506000894c827f00044a8413d800225aa095c00112a504760008918822700044a5410f80020fd2086c5c722f903d602881f3006903c663890ff22d9039e571800101ce1664129893b0179039e1548954806b039c0788dc9006a043402840f181e2355c1e180e681e303c407a8dcd006a01441de8dc9021b52641c88b5f1b9e372c0078dd481eb008c6dc803500a200040388d970122161c259804b000d03c610f8dd2806b03c42c280231b7200046cb80f5101e043c28190ff0736372465a803509be081444a90230b96064408640358c12008c6dc84e51f46168c6ea9469006a002408e8d56821f03d401181e503ee053c778881711ba0c6408784fd27ed043e66c8239047a08540fd812311b60a6a07ac02306a20fb40c0818321fe4e9c638916d047a336409e40f1804636e40788dd501ea001c66c839b21fe3724304843306160b1413e88451b5103d601180c91b72012c0b082751ba600041cd8dc9044a30bc1e18d5681e3) (ReplayFast.packedGroup 6 0x2479a811f002e3662004c21f006600f402580090c9e13b410d8215004210940158035077a014402e8c7b003e126c048805f06e21db412e911b0ed2169439391e9004615ac06c940a803f086c10a80210096087c01e80090066193c02e83bd0056065c00f808d095a427c265844f27fe055422c911d153a008c79c401f804a02440a3815d02ca087403c8f5f01d64c2c00f88a305860a74437405d80e24b6c13091190936059474c905901c60ee426f88a504dd0146787807125b6098488c8147093601e474c8f1103820ee201ac4d504b9002610d805d00a2008c799819700120e7c08f803480bb144410d805d073a008c07a80c480bb144410d8a81043e00cc7a78197001200842128f43223651a401584d30aae1d42025c03d0436011e0cb802e807b00f401085e1051208540cb820f112a011a01ec0210bc2179c13f8289042a086c0cb803d008f0004056403d912a1fec09981910151008610a821b032e0084023803d0016023413f8001002a0a2411b85eb0b5e0cbc92a829d03ad00f60238021042a086c048803d0096011c010800113964022025c02504fe1c7c02e909f0095017601282ae807b0244036820f04c2011c8998021042a086c10f8197001200f402e84af002a021202ec025213e1254aa7886100cd00f601284b10952040c32d810f041e08d401e817b029216cc2be833a80b7009464c4047832e005c013c023218d0086012821f008e00cc10a807d0042002c013805b017a061c2ab8b35021e453463c81ba804f44cc023819728f6009401093bf2266002c10f80470066086c0cb807d017a061c0c980d5001a04840918324804344cc10f821b042a011c02d802109620984257909f24ce01da010c197139e0494899802501fa02f403e820f04c208d461d87c300ee00340dd83350042427c24a830915860acc3538099024604641788089004e2692010c025017a00844db8c790565016e899819728f6011e0128001042a086c0118837008e11cc070404d809a009402d89ad049a053a02dc251049e054a026c02501b9012e072810e808f009405e8001106e0a02019c0171b46008c0938f3e804f04b45594025804600cc023802504ea38b41cd80cb016a03440008015004e222c1c8806f2932116a023c04b0a220754023804b03e60842025c0470066009413a858500960e6c03281fd1ed607b405c805c8097009413a8421019e150a023c03304ea009402585bb0736032c0128033009609d42dd839b26be08241f283ef07221df402388f3102d012e019802504ea01341ce839f019638b404e854303de028a023c615054a205c929801b223a39544d081e9016e036a019c3e50046005c019902f076a01d48a7927f097a00cc81783b500ea453c93f8033205e0e44899804701620fbc0128275180a12b2023c033114249fc064403387de40bc04580df014e005c25e828b006614ac2e5828d051e09e481e9231008d00ce17b83ef0196030c01988190d76205c152804b220a016c0c881150106408c0a640a7802e022c05380df097a0a2c13a8025205e032c876800129ae453c26c8191220a3fea053c0df01160a3414784bd0a56029c56292310b31037e045828d01be00c41ce810d8242003a06fc77d205e009413a8c05051a04341ce82a500b6020c67a408ba05e0094045402d812e0302012c01700460584012802d000215dc053802707de4024065806f081a490414291ce80df036c141824d146100b60cb90c6804b44cc01280df02710096025806f001e0f9479a802504ea3cfc0a380df063205b40188f33281641a40168be31e7601e47a0406f8002029c0378430829b036c14181a51c962262068cf3f1c320f0479c40cf814e0002007c0d1019e36ec1c8839b1b7a370ca4c8b5f1b82003c6e340e5a29a0002067c0cf01a309d46e240cf81a2065c06740d186da05f2067c36d02fa00c41de8dbf019e1094217802d1b81033e1b680cf077a36fc038829d003e034404881471f3200c42779126819f12f40678dc701ca0532067c0cf006a086c0be40cf897a36ec1e1864f1aaa0ef46df8d9500e2024414f955f019e0b220a6cdc31b2a00dc0a6417d8a9622420bdc5790a9105be1c1922c82d70dd4621416381360f3a07ec0fd0bca51b413a812482b700548f58006826b0d3c0fb41319762072a07ac0f51f29044614b819a8093068402440878496021a086c023026903f613a816281cb008c07e401380260a9a070c01504d9030e13a9530816b09d4a5240738a7601ca058c8d10bf901e627691be80ab405c0ba825a808b071c896402784ea2452000c02300020114121824b000e09d4001925d294a091c01394e5002a006c1f283ef140e05ec2b781af0d52131c3dd879127aa0e8c02a848f02d64f740ad808f231217bc0c680c3022a44345fc804b016238b202ac00300020114121824b000e09d401388d3002a000402282430036091c013824b000e53944f485f107ca281c1f7817b035e1aa426387bb0f22472c50687bf0e8615bc0b5808f02b6549412c82a08007000402282430496001c02a8775000501560008045048e009c121824b000e539400a83ef170630540bd4045804e005402a801b00f2427ca72804480f308e400a8055003611d40c7405580aa09ac0c78055002a000412081be80ab00041228027002a427ca728273050d)))) (q (q (ReplayFast.packedGroup 6 0x9401d80e715ea00f42338493018900f600a803c81cf0094069c01501bd009601d801104ea0104069943b0aae00cc236802481a711b402f406988e602f40ce885b15a901060348a0f01a6010423984a11411034e0348a0f0076285400381eb12f20b9407d89f725d22834318816307c6281a064c63102c501a623a804183d6069c0038069141e42443dd87ad01a628542ab80a922a6010427480c913ee562c2b3856505ca25e442e885f23ee17142d38a092712126c5064069800e034c50a81eb019227dc17289790152125c1f18a0d140e464c034879681a703244fb801b03d6001c01d80fd141e0bdc00586ad04ca25e2064c01b0192285418980fc819309d40548062813f027c3cb40bf824203a2059c30d01f9028e2c6809f86ca1fb204bd2170f7a1fdc83787bb0e9618cc17e920502ae42a412c80ef0b860c6c0174095862a02aa031c0dd000d013e02490af22ad011e18a8046805342443dd90750f8e15ac8aa8c79013e426c03182e3023600a2016c04f0059011e1008038801f005c007403f806a150a01dc023093e44cc13a803f093e0ca401d86b7092a011c057831f06320a4c04a8f9b03b23f2a04ac275007e127c194803b0d6e125402380af063e0c644348fcb1c59011ea7a8c3f0c6e19aa01fc023093e132c18f803f226612542518047012a3f6c81c832901fa00bc12f8009002e0c2c00b82b319ea020c0694095a84640f419583870835011e24f803f226612540238fdb28460ca40174047893e0c7c19480fd057e00c600b810d006100fe24f9133093e179401f80470cca0c7c00480e70a8500fe18f8495093e00fca9585e5102d00fe0238665001238b201dc047007e049401d403980120882008c011161204fc03a8039135e02549108a64812b0044584813f00ea00e44d782e525d22ae201cc49b00ea028c09f801116122c040d890910f821fa47228a6501421ab4574803915be02541d183c521022ae4319843300390256580902107064f8201cc075014604fc0088b09160206c484887c10fd2391453287bb0f22028435688b7116a026c2b480b307aa224c2c683a709ea09448408ab90c6600742e285c923ed004601c807501462c0424c8ae9027e210453292e9157202a40518b01027e020c03a81b121221ef409686ad202e03e407987c10dea1e3423c88b7116a02fc65b8049012a025c3648769019215542a7801125620f1a064d0910f7a1e348aa856500220f22051c497135e028c55c8075027e0b9424a8b088147050c32380c926ca028a064c075092a2c240a18647027e4ba4532856b0132488472289af0fca41d411781fb289502b600a905f0001012e3398fa68043003400582b916b611c459d802102020b740564021804200340058b5b034e006c02b846b169a012ca128b2302d64472009c01302123014102820302163bc2010c00d001604f40b880c901d6002ca63812b004230dc080839f21a103ae00594c702560af401040c988e206ca010c00d0016312409e400d80420034075800b01e206a4064817100960f8c59190670de21e44409849716a903c601083e3277e03ac005805d02562b840d390670de21e44409849715f903261f180210192002c23984a103650326005800d019203ac16788650942095a010c3e3094209d407880eb00664efc00580f508e6008207ad3bf001608c2078c00d001605c402b801a801b03ac0db86bd04ea125c1f1801901e2048400640f187c609d425093bf01d6002c07880350066048c0108017086a3662078c6bd092e06dc1f1801904ea03ac006c0350a8605a400640eba77e002c06140e58012418a071c01501c3001c06fc27501bb155c01940db9c6e2122012c02502890366012815a818f009406340d5804a03c2068c025044d033e0128316817b009405e4007804a001a065c0250531032601281bc818b00940c940c3804a0c1205cc0250afd02de01282ea816b009416d4067804a019a058c02504e502a601280e0814f009444440a5804a4d2a051c0250459027601290fe81230094296408d804a0792045c02515b902260128a6c810b009453f4079804a061203bc025135901d60128b0480e7009457f4071804a2be2037c025151501b6012814a80d700945424065804a264202fc02515e101760128b0680a30094546404b804a2d72023c00b0cce19941308fcd0016098402584d9187a011c33386650441011e023865b1f56045a025c00b0cc200fc18084e5075e0f8ca3040478cc200fc0e1865b0c4217a40f3800b008e125426583e304aa0ac40394047804a432c087403f804a0f64a188495021d00f613a8032806b008c00f4021804a02f45898193041a06ca00fd133073a112486340098042002424f80250012086c10f80210bd2273c10a800b046a1f0c048806b041e007c24c80fd004651fc01a84db27ce076c0524035832e00bc035826f006a4764667802a806b00940118197221a108c227839b0149007e0048021042a30ec465942a8013009410a821b043e065c01e80090002005400f80230d8e20dc0708305193a3ebc3278557193200fa00fc03d0436007c023402b804a043a00fc2150012000401e8021032e16fc2274009832e00241ce80268013012c10f8021042a086c0cb800900ba0032004c03d0096087c0198021042a086c0048f5b077a01747b240098046) (ReplayFast.packedGroup 6 0x465c0034021800e0b4c170401d8036002c2398a2a80270c3c009800f84be223c0c482ec800b003c13a80110352001c00590910f7641d401082cf0152457c17b8005140a0aac01c801383f6080484d8018800b00440d4800f028e002c01082cf0152457c00380330052006417b801b05820af413a80050026010a002c007062204dc1058201289e2a6c4fa813b0c5e19f42ab82ad003a14442e180048067004400581a9001e008416780a9004f09d40124021800e42443e3876504ea00442f6945b0ece000415580470551003e13a800b000e02e40888032801703b4194800b002200ec00380fd00360b3c011800f08ea060c4bf81110cda020c0ac876302ea1c2c05f401980920064000804b00424f1c228802700a200d454486ad2b42265437c8321057a0b642358a4d1506041c401900b179e03bc03e809b02ce548453840278002008413a804b00ae03740d38019278e000403586a3007a46b403287bf0f821be419087030dea0af406c906708d605e404480850252548407788e28043012c013800100de015c0d38021150e00ec54786a10aae04141f18a6e8043009c027804b00de015c0008020809f09d4013804f00dd0086ad080211325012e013801902ee4f1c0e581ab004e05dc00c845103a24f1c0e5806d0002562c339940705ee54f2013c0270096000413a80330aae00d401d84750261009e1688026809f000406e404b80ae01b201ac05703a100660008019007609d40198055006a014c00880490aae26541f18a71009e083454782bd0095015601a80190002037c0064035803200ec0088053035a0124000805104ea00d43528033002e0b2c02b834b1b321d8c1e195a68033015400c806a80ab000413a80330aae0154008800100920b2c6248a8880ab002c008804900020b2c02a8c49131d01560088053035a1abc000804905960d2c3b186f7189204c47dd405380220124000806d04ea00cc2ab81d10076072c62482bd059a062c0bb404b8d7a00fc67890ab0921012602489df0076279400080e08093012c0dd80490569012e0fb80070d5a012c4b9800101ee04d402a404b800209d401980070016016a024c04b09360122025c04b08a22794212860903ee06bc00386ad000225cc90b87bd0f1a04d401e958b0aae0f2c029867322a60b9c00e404b800209d401980110096001a024c275000e000402480110066012e025805b8aae2792025c34d01f901260fb81a700922754025845113c9012e0038097298e25ca024c9dd000e1ab40fb81a7000202cc4f291ad0f7a41bca638973025e04d40a8812100790116000839b0a22029414188990ad60264024822f03f600e4025804521d9012e15d8057010d012604c87350dee218a021c011039a0adc8af403f873e00fc00a90c6807f002400a827504fa0394146803f018e010c024403f8e3200fa024c29324ae419418e827501ca09f429480c70476081471b834908c6033a022c31b220501061268253000d00b60338473015100ae01a90ec804b02dc0194019800e00442628025016202a400c40258022001c126801985963122008c011004a006423880bc80330094008807300b611c4575401180e600640228e0700ea009403481af014e004400a8041005646b43e086f5005a015c235900b01822bb402f88a700fa020403080930132155c1e28a5d07460122022c075003200ac0128069035e01cc05384c70f821fa437a87bb0f5a1efc3a18011002a006402080572016030403e809302ea05e404c805d07ee012c57e807114be5094ac58049152a19dc06b82c5008a0a8a02ec2e90021012e8a2847f08fa012c02e4075804a01a40d780730022005400c804100ea017470385f9245a015c1ba8c4307062b8203ac1af235a1f0437a805708d63eec833849b1346269c2fc816e80d301a4039c0af002101868d687bb0f5a18c41df83c308ca45cc00e8061085a0bba034c12b00f2016e0698010804b00640398011002a09d405780dd160500460208019004a004402d84750282216c56d405b80220064020805b0282494c02b846d001e2bbca1282dc80b711d4008c01905e6009402080a9027e015c0088afb16021ab409f91352b421eec8d48cb7179e26bc3d68a6500fa024c0ba809b15be01241d1917322f62c248ed8ab88093160413a9021016a0e642dd403d835e0bd2012c01900ea11d4039401987c60064020802500f2016c02b80278046003a012c019004a00ec02080770092009c01d8025003201dc02480410aae43e43f6803d03720d94089403d8076009400c807700920104455803b004a006403b80490082155c87c87e70fee00f420786310a72171c2508ad480932c240508afb15be1a84051403d8032009401d804107c6012403b8069007a2c2457d813f01922b7a01ec517007a155c87c87ed0eb2022c02b823e811706e4416811280ef010405480c304a2145c0dc94430225012603c807700ba022c03880750106068434f809b105a04bc1d287b10f661edc40086f50f1e1e54386804901760f241e9926303da07c433b864f0c2d006600483e3003101a603b89b11346027c4d44019804a132c35e801504ea006401f402780ba04ac42d8ae0804b0f8c249802500d20042012c017004a124c24b80150bf225bc013406980d2010201ec12b009e2b82012c02500be124c23380bc804b)) (q (ReplayFast.packedGroup 5 0x3fc006400b800a004401182cb0061000600b800b2a76001401b802300261cbc000801f0741004e002800b00460d6418d801306a20d4c00e8015030219fc00f86df08c2006200ed111074244bc39780148033029412882828017002c00282cb0021002e00e8001003a00b40108275004600740048293051a040400c80050152002c64e4021804600c200ec02304ea0024015401b84460112000c2230001000e11180028033115c00c401582160062009c8370031003e64f8018801b221400c400b80220134020824f05f20232003c03f013900160028015000e037c0094005856a003c006800512fe531c002800f001a25fc864800d00160014009800f12fe0d84512801b070a06d40c180070d42089408080b9003a46948e8801900fa46ea00ec0b9020227bc2f8810706660c840c180070d4227fc858801d0a72170c017825905421d143a187e900b2484c2b480191432126c03d401d8be2001c350881110161d0c04792390ad615a40e38019240e2862009c00b0025003e005800f0027003451f807f0009003e00386a10aae00140068225001e555400c82e504ea018c8d28015056a27fa007c0070aae060c1bb81df234a00640008e48801b001484f831b000b00440d4801d002a0034009800d001e001400e80150022001c17d849707c600844fe809f13f1008600e8005001e09d400882f70042001c09b80ab062247d400c80db00720af42b6400d800a0034007c021003a005400881a90016001c00791670ec6009400881a9003a0054007801382be001a007c013003a005400881a90016001c17b8a050402003c01382ff12ea155c16081072766516c35c86770ebe25ec3a18834804f0bdc00e800b140a004c100800f004200140088007153a0b7a009c021003a005400380110d5e002c00c8099004e2814071898501060bc48d98a9d0de241d400940278042006400e8015002206a4005800722ce1d8c3b087e9000e3914012cd471309008600e827500160054012401d8042007400581730022006c16781a9004e00a4155880d0eba1fdc1558173000e02dc5b2824925d20472014c027003a09d4010800b02e6004400d82cf0352011c05b82a923e6032a013c021003a002c0b9801100360b3c0d4800728b61d743fb8027016e226c04a81de804f004416781a9000e516c3ae87f702e60aac0fa81c52872047497481de804300740058001004d0076008801b000a001c33687610fd20084250801d0052391400c402980420014250801d00360044003866d0eba1fdc12981a90aae226c06682f7015611cc4fd402180160044002801b000e008416982d480430044002801b0042) (q (ReplayFast.packedGroup 1 0xc0008359007e09d4048800706360d4400780050302035472b80090035000e0008023007e0274004839b04ea002c13e80d1102e43b40568003005a) (ReplayFast.packedGroup 0 0x46)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34885 : (runProg 6 (evenMask 217) (s34885,get4 s34885 0) p34885).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4173 := (m.poolC true [13, 47] [16] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [31, 42] [16] 0 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 36] [30] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6369 := (m.poolC false [23, 36] [30] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6491 := (m.poolC false [27, 57] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h38 h44 h76 h82 h86 h88 h90 h100 h102 h104 h108 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u84 := (R u90 (R u86 (R u82 Z901 82) 86) 90)
  have u66 := (R u90 (R u86 (R u82 Z907 82) 86) 90)
  have u114 := (R u90 (R u86 (R u82 Z908 82) 86) 90)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have good : Claims4 f s34885 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3860,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1051 86),(R Z5255 u84 84),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2105,Z6126,Z2105,Z2105⟩,⟨(R u127 Z3061 127),Z6890,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u38 Z260 38),Z4428,(R u38 Z260 38),(R u38 Z260 38)⟩,⟨(R u90 Z1324 90),Z5497,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R Z2319 u46 46),(R Z6378 u88 88),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3250 127),(R Z7082 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u90 Z504 90),Z4761,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5748,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2623 113),Z6563,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3420,Z7340,Z3420,Z3420⟩⟩,⟨⟨(R u79 Z743 79),(R Z5070 u84 84),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1791,Z5988,Z1791,Z1791⟩,⟨(R u127 Z2852 127),Z6776,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3663,Z7589,Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3930,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R u86 Z1126 86) u88 88),(R Z5292 u84 84),(R (R u86 Z1126 86) u88 88),(R (R u86 Z1126 86) u88 88)⟩,⟨Z2134,Z6166,Z2134,Z2134⟩,⟨Z3115,(R Z6956 u88 88),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z331 79),Z4512,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1364,Z5632,Z1364,Z1364⟩,⟨(R u110 Z2387 110),Z6420,(R u110 Z2387 110),(R u110 Z2387 110)⟩,⟨(R u63 Z3266 63),Z7105,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u44 (R u12 Z580 12) 44),(R Z4783 u84 84),(R u44 (R u12 Z580 12) 44),(R u44 (R u12 Z580 12) 44)⟩,⟨(R u86 Z1540 86),Z5834,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2672 u36 36),Z6608,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3506,Z7465,Z3506,Z3506⟩⟩,⟨⟨(R u15 Z760 15),Z5136,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6031,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2907 u88 88),(R Z6803 u88 88),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3704,Z7650,Z3704,Z3704⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1187,(R Z5310 u84 84),Z1187,Z1187⟩,⟨Z2170,Z6286,Z2170,Z2170⟩,⟨(R u127 Z3163 127),Z6998,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R Z378 u40 40),Z4636,(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u12 Z1400 12),Z5690,(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6470,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3298 127),Z7127,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4847,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1617,Z5855,Z1617,Z1617⟩,⟨(R u113 Z2739 113),Z6704,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3561,(R Z7511 u88 88),Z3561,Z3561⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5180,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1934 38),Z6059,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨Z2961,Z6823,Z2961,Z2961⟩,⟨Z3761,Z7720,Z3761,Z3761⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4212 u84 84),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u90 Z1264 90),Z5460,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2240 u108 108),Z6344,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u110 Z3215 110),Z7056,(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u65 Z441 65),Z4700,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1452,Z5731,Z1452,Z1452⟩,⟨(R u113 Z2535 113),Z6524,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3351,Z7160,Z3351,Z3351⟩⟩,⟨⟨Z708,Z4892,Z708,Z708⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5922,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2800 u102 102) u114 114),Z6728,(R (R Z2800 u102 102) u114 114),(R (R Z2800 u102 102) u114 114)⟩,⟨Z3617,(R Z7543 u88 88),Z3617,Z3617⟩⟩,⟨⟨Z975,(R Z5219 u84 84),Z975,Z975⟩,⟨Z2029,Z6095,Z2029,Z2029⟩,⟨(R u90 Z3001 90),Z6853,(R u90 Z3001 90),(R u90 Z3001 90)⟩,⟨Z3814,Z7768,Z3814,Z3814⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3868,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 Z1058 86),(R Z5261 u84 84),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2110,Z6132,Z2110,Z2110⟩,⟨Z3071,Z6895,Z3071,Z3071⟩⟩,⟨⟨Z275,Z4456,Z275,Z275⟩,⟨(R u90 (R u82 Z1329 82) 90),Z5505,(R u90 (R u82 Z1329 82) 90),(R u90 (R u82 Z1329 82) 90)⟩,⟨(R u110 Z2329 110),(R Z6398 u88 88),(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3254 127),(R Z7087 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),Z4766,(R u15 (R u12 Z519 12) 15),(R u15 (R u12 Z519 12) 15)⟩,⟨(R u86 Z1528 86),Z5752,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u113 Z2634 113),Z6568,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,Z7374,Z3454,Z3454⟩⟩,⟨⟨(R u79 Z747 79),Z5091,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u100 Z1799 100),Z5995,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2880 u40 40),Z6782,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3670,Z7611,Z3670,Z3670⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4000,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1133,(R Z5296 u84 84),Z1133,Z1133⟩,⟨(R u44 Z2139 44),(R Z6238 u88 88),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨(R Z3121 u108 108),Z6970,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z341 79),Z4532,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1376,Z5643,Z1376,Z1376⟩,⟨(R u110 (R Z2396 u102 102) 110),Z6444,(R u110 (R Z2396 u102 102) 110),(R u110 (R Z2396 u102 102) 110)⟩,⟨(R u63 Z3270 63),Z7109,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u12 Z586 12),Z4806,(R u12 Z586 12),(R u12 Z586 12)⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5840,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u100 Z2681 100),Z6622,(R u100 Z2681 100),(R u100 Z2681 100)⟩,⟨Z3519,(R Z7493 u88 88),Z3519,Z3519⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),Z5143,(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R u38 Z1875 38),Z6042,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u49 Z2921 49),Z6807,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3729,Z7666,Z3729,Z3729⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4168,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1191,Z5432,Z1191,Z1191⟩,⟨(R u110 Z2180 110),Z6292,(R u110 Z2180 110),(R u110 Z2180 110)⟩,⟨Z3175,Z7007,Z3175,Z3175⟩⟩,⟨⟨(R u104 Z392 104),Z4652,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u12 Z1404 12),Z5698,(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u110 (R u104 Z2494 104) 110),Z6484,(R u110 (R u104 Z2494 104) 110),(R u110 (R u104 Z2494 104) 110)⟩,⟨Z3317,Z7134,Z3317,Z3317⟩⟩,⟨⟨Z676,Z4853,Z676,Z676⟩,⟨Z1630,Z5860,Z1630,Z1630⟩,⟨Z2750,Z6711,Z2750,Z2750⟩,⟨Z3587,(R Z7516 u88 88),Z3587,Z3587⟩⟩,⟨⟨Z922,Z5188,Z922,Z922⟩,⟨(R (R (R u38 Z1948 38) u40 40) u46 46),Z6064,(R (R (R u38 Z1948 38) u40 40) u46 46),(R (R (R u38 Z1948 38) u40 40) u46 46)⟩,⟨Z2982,Z6829,Z2982,Z2982⟩,⟨Z3765,Z7733,Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4244 u84 84),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1271 90),Z5481,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u44 Z2248 44),(R Z6354 u88 88),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u110 Z3223 110),Z7067,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u65 Z450 65),Z4711,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1470,Z5736,Z1470,Z1470⟩,⟨(R u49 Z2543 49),Z6532,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3359,Z7171,Z3359,Z3359⟩⟩,⟨⟨(R u110 Z715 110),Z4899,(R u110 Z715 110),(R u110 Z715 110)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5959,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u63 Z2814 63),(R Z6734 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3632,(R Z7556 u88 88),Z3632,Z3632⟩⟩,⟨⟨Z979,(R Z5236 u84 84),Z979,Z979⟩,⟨(R u104 Z2064 104),Z6106,(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨(R u90 Z3010 90),Z6861,(R u90 Z3010 90),(R u90 Z3010 90)⟩,⟨Z3829,Z7807,Z3829,Z3829⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3876,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1075 u81 81),(R Z5265 u84 84),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2116,Z6140,Z2116,Z2116⟩,⟨Z3086,Z6920,Z3086,Z3086⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),Z4472,(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨(R u90 Z1333 90),Z5587,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2347,Z6404,Z2347,Z2347⟩,⟨(R u127 Z3258 127),(R Z7094 u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4772 u84 84),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u90 Z1532 90),Z5821,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2647,Z6580,Z2647,Z2647⟩,⟨Z3462,(R Z7405 u88 88),Z3462,Z3462⟩⟩,⟨⟨(R u79 Z751 79),Z5099,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u104 (R u100 Z1845 100) 104),Z6007,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R Z2885 u40 40),Z6792,(R Z2885 u40 40),(R Z2885 u40 40)⟩,⟨Z3680,Z7633,Z3680,Z3680⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4024,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R Z5301 u84 84),Z1154,Z1154⟩,⟨Z2146,Z6248,Z2146,Z2146⟩,⟨(R u63 Z3127 63),Z6974,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z349,Z4543,Z349,Z349⟩,⟨Z1387,Z5656,Z1387,Z1387⟩,⟨(R u110 (R Z2400 u102 102) 110),Z6454,(R u110 (R Z2400 u102 102) 110),(R u110 (R Z2400 u102 102) 110)⟩,⟨(R u63 Z3274 63),Z7116,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z634 15),Z4810,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5847,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2706 49),Z6663,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3525,(R Z7500 u88 88),Z3525,Z3525⟩⟩,⟨⟨(R u15 Z768 15),Z5147,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1917,(R Z6048 u88 88),Z1917,Z1917⟩,⟨(R u113 Z2943 113),Z6812,(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3737,Z7688,Z3737,Z3737⟩⟩⟩,⟨⟨⟨(R u12 Z149 12),Z4180,(R u12 Z149 12),(R u12 Z149 12)⟩,⟨Z1201,Z5447,Z1201,Z1201⟩,⟨Z2189,Z6302,Z2189,Z2189⟩,⟨(R Z3198 u46 46),Z7015,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨Z406,Z4668,Z406,Z406⟩,⟨(R u12 Z1414 12),Z5706,(R u12 Z1414 12),(R u12 Z1414 12)⟩,⟨(R u49 Z2514 49),Z6491,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3323,Z7139,Z3323,Z3323⟩⟩,⟨⟨(R Z693 u46 46),Z4857,(R Z693 u46 46),(R Z693 u46 46)⟩,⟨(R Z1653 u88 88),Z5864,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u38 Z2761 38),(R Z6717 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3596,(R Z7522 u88 88),Z3596,Z3596⟩⟩,⟨⟨Z961,Z5192,Z961,Z961⟩,⟨(R Z1999 u40 40),Z6070,(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R Z2989 u26 26),Z6836,(R Z2989 u26 26),(R Z2989 u26 26)⟩,⟨Z3774,Z7745,Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4340,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1315 90),Z5487,(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 (R u12 Z2255 12) 44),(R Z6362 u88 88),(R u44 (R u12 Z2255 12) 44),(R u44 (R u12 Z2255 12) 44)⟩,⟨(R u63 Z3235 63),Z7071,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u12 Z460 12),Z4720,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨Z1496,Z5740,Z1496,Z1496⟩,⟨(R u49 Z2549 49),Z6538,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3392,(R Z7310 u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z728 15),Z4903,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1736 u36 36),(R Z5974 u88 88),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u127 Z2834 127),Z6739,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3639,Z7567,Z3639,Z3639⟩⟩,⟨⟨Z989,(R Z5244 u84 84),Z989,Z989⟩,⟨(R u104 (R u100 Z2074 100) 104),(R Z6114 u88 88),(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u63 Z3025 63),Z6873,(R u63 Z3025 63),(R u63 Z3025 63)⟩,⟨Z3842,Z7842,Z3842,Z3842⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3881,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u86 Z1112 86),(R Z5288 u84 84),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2128,Z6160,Z2128,Z2128⟩,⟨Z3099,(R Z6947 u88 88),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z308 15),Z4496,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1343,Z5605,Z1343,Z1343⟩,⟨(R u110 Z2380 110),Z6410,(R u110 Z2380 110),(R u110 Z2380 110)⟩,⟨(R u127 Z3262 127),Z7098,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u44 (R u12 Z569 12) 44),(R Z4779 u84 84),(R u44 (R u12 Z569 12) 44),(R u44 (R u12 Z569 12) 44)⟩,⟨Z1536,Z5826,Z1536,Z1536⟩,⟨(R Z2668 u36 36),Z6596,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3467,Z7413,Z3467,Z3467⟩⟩,⟨⟨(R u79 Z755 79),Z5127,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z6023,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2896,(R Z6796 u88 88),Z2896,Z2896⟩,⟨Z3688,Z7642,Z3688,Z3688⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4040,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1177 u88 88),(R Z5305 u84 84),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2156,Z6260,Z2156,Z2156⟩,⟨(R u127 Z3152 127),Z6986,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z365,Z4548,Z365,Z365⟩,⟨Z1392,Z5661,Z1392,Z1392⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6459,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3294 127),Z7120,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4838,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5851,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2731 113),Z6671,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3547,(R Z7504 u88 88),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z792 79),Z5175,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R Z1922 u102 102),Z6054,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u113 Z2953 113),Z6818,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3756,Z7696,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),(R Z4204 u84 84),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z1235,Z5456,Z1235,Z1235⟩,⟨Z2230,Z6312,Z2230,Z2230⟩,⟨Z3208,Z7034,Z3208,Z3208⟩⟩,⟨⟨(R u1 Z426 1),Z4684,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1427,Z5727,Z1427,Z1427⟩,⟨(R u113 Z2530 113),Z6496,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3327,Z7146,Z3327,Z3327⟩⟩,⟨⟨Z702,Z4887,Z702,Z702⟩,⟨(R Z1657 u88 88),Z5870,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2775 u22 22),Z6721,(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3613,(R Z7529 u88 88),Z3613,Z3613⟩⟩,⟨⟨(R (R Z965 u81 81) u84 84),(R Z5215 u84 84),(R (R Z965 u81 81) u84 84),(R (R Z965 u81 81) u84 84)⟩,⟨(R u104 Z2006 104),Z6090,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨Z2994,Z6842,Z2994,Z2994⟩,⟨Z3797,Z7757,Z3797,Z3797⟩⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4356,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 (R u82 Z1319 82) 90),Z5492,(R u90 (R u82 Z1319 82) 90),(R u90 (R u82 Z1319 82) 90)⟩,⟨Z2295,(R Z6368 u88 88),Z2295,Z2295⟩,⟨(R u63 Z3244 63),Z7076,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z477,(R Z4751 u84 84),Z477,Z477⟩,⟨Z1503,Z5744,Z1503,Z1503⟩,⟨(R u49 Z2606 49),Z6548,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3399,Z7331,Z3399,Z3399⟩⟩,⟨⟨(R u15 Z735 15),(R Z5062 u84 84),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R Z1786 u36 36),Z5982,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u127 Z2846 127),Z6747,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3645,Z7582,Z3645,Z3645⟩⟩,⟨⟨(R Z996 u18 18),(R Z5250 u84 84),(R Z996 u18 18),(R Z996 u18 18)⟩,⟨Z2084,Z6120,Z2084,Z2084⟩,⟨(R u127 Z3050 127),Z6886,(R u127 Z3050 127),(R u127 Z3050 127)⟩,Z3848⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3861,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1052 86),(R Z5256 u84 84),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2107,Z6128,Z2107,Z2107⟩,⟨(R u127 Z3062 127),Z6891,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u38 Z262 38),Z4440,(R u38 Z262 38),(R u38 Z262 38)⟩,⟨(R u90 (R u82 Z1325 82) 90),Z5498,(R u90 (R u82 Z1325 82) 90),(R u90 (R u82 Z1325 82) 90)⟩,⟨(R u110 Z2326 110),(R Z6392 u88 88),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3251 127),(R Z7083 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R (R Z507 u66 66) u76 76),Z4762,(R (R Z507 u66 66) u76 76),(R (R Z507 u66 66) u76 76)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5749,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2624 113),Z6564,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3434,Z7341,Z3434,Z3434⟩⟩,⟨⟨(R u79 Z744 79),(R Z5071 u84 84),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u100 Z1796 100),Z5990,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2855,Z6777,Z2855,Z2855⟩,⟨Z3665,Z7591,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3980,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1129,(R Z5293 u84 84),Z1129,Z1129⟩,⟨Z2135,Z6168,Z2135,Z2135⟩,⟨(R Z3118 u108 108),(R Z6957 u88 88),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z334 79),Z4524,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1366,Z5634,Z1366,Z1366⟩,⟨(R u110 Z2390 110),Z6438,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R u63 Z3267 63),Z7106,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u44 (R u12 Z581 12) 44),Z4801,(R u44 (R u12 Z581 12) 44),(R u44 (R u12 Z581 12) 44)⟩,⟨(R u86 Z1541 86),Z5837,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2673 u36 36),Z6618,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3510,(R Z7489 u88 88),Z3510,Z3510⟩⟩,⟨⟨(R u15 Z761 15),Z5140,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1871,Z6032,Z1871,Z1871⟩,⟨Z2912,(R Z6804 u88 88),Z2912,Z2912⟩,⟨Z3706,Z7651,Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4148,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1188,(R Z5311 u84 84),Z1188,Z1188⟩,⟨Z2171,Z6288,Z2171,Z2171⟩,⟨(R u127 Z3164 127),Z7000,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z379 u40 40),Z4640,(R Z379 u40 40),(R Z379 u40 40)⟩,⟨Z1401,Z5691,Z1401,Z1401⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6471,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3299 127),Z7128,(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4848,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1627,Z5857,Z1627,Z1627⟩,⟨(R u113 Z2743 113),Z6707,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3575,(R Z7512 u88 88),Z3575,Z3575⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5181,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1943 38),Z6060,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨Z2965,Z6826,Z2965,Z2965⟩,⟨Z3762,Z7722,Z3762,Z3762⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4224 u84 84),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u90 Z1265 90),Z5461,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2241,Z6346,Z2241,Z2241⟩,⟨(R u110 Z3217 110),Z7057,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u65 Z446 65),Z4704,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1455,Z5732,Z1455,Z1455⟩,⟨(R u113 Z2537 113),Z6526,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3352,Z7161,Z3352,Z3352⟩⟩,⟨⟨(R u110 Z710 110),Z4893,(R u110 Z710 110),(R u110 Z710 110)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5942,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2806,Z6729,Z2806,Z2806⟩,⟨Z3618,(R Z7544 u88 88),Z3618,Z3618⟩⟩,⟨⟨Z976,(R Z5220 u84 84),Z976,Z976⟩,⟨(R u104 (R u100 Z2061 100) 104),Z6098,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨Z3003,Z6854,Z3003,Z3003⟩,⟨Z3823,Z7774,Z3823,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3873,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 Z1059 86),(R Z5262 u84 84),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2112,Z6135,Z2112,Z2112⟩,⟨Z3075,Z6898,Z3075,Z3075⟩⟩,⟨⟨(R u86 Z276 86),Z4460,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u90 Z1330 90),Z5506,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u110 Z2330 110),(R Z6399 u88 88),(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨(R u127 Z3255 127),(R Z7089 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4767,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1529,Z5817,Z1529,Z1529⟩,⟨(R u113 Z2635 113),Z6571,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,(R Z7399 u88 88),Z3456,Z3456⟩⟩,⟨⟨(R u79 Z748 79),Z5094,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u100 Z1800 100),Z5996,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2882 u40 40),Z6783,(R Z2882 u40 40),(R Z2882 u40 40)⟩,⟨Z3671,Z7620,Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4004,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1136,(R Z5297 u84 84),Z1136,Z1136⟩,⟨(R u44 Z2140 44),Z6242,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R Z3122 u108 108),Z6971,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z343 79),Z4536,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1381,Z5648,Z1381,Z1381⟩,⟨(R u110 Z2397 110),Z6446,(R u110 Z2397 110),(R u110 Z2397 110)⟩,⟨(R u63 Z3271 63),Z7110,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z618,Z4807,Z618,Z618⟩,⟨(R u86 Z1546 86),Z5841,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u100 Z2690 100),Z6623,(R u100 Z2690 100),(R u100 Z2690 100)⟩,⟨Z3521,(R Z7495 u88 88),Z3521,Z3521⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),Z5144,(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨Z1885,Z6043,Z1885,Z1885⟩,⟨(R u49 Z2930 49),Z6808,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3730,Z7677,Z3730,Z3730⟩⟩⟩,⟨⟨⟨Z139,Z4172,Z139,Z139⟩,⟨Z1192,Z5436,Z1192,Z1192⟩,⟨(R u110 Z2181 110),(R Z6294 u88 88),(R u110 Z2181 110),(R u110 Z2181 110)⟩,⟨Z3177,Z7010,Z3177,Z3177⟩⟩,⟨⟨(R u104 Z394 104),Z4656,(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u12 Z1411 12),Z5702,(R u12 Z1411 12),(R u12 Z1411 12)⟩,⟨(R u110 (R u104 Z2495 104) 110),Z6486,(R u110 (R u104 Z2495 104) 110),(R u110 (R u104 Z2495 104) 110)⟩,⟨Z3318,Z7135,Z3318,Z3318⟩⟩,⟨⟨Z682,Z4854,Z682,Z682⟩,⟨Z1631,Z5861,Z1631,Z1631⟩,⟨Z2753,Z6712,Z2753,Z2753⟩,⟨Z3589,(R Z7519 u88 88),Z3589,Z3589⟩⟩,⟨⟨Z940,Z5189,Z940,Z940⟩,⟨(R (R (R u38 Z1950 38) u40 40) u46 46),Z6067,(R (R (R u38 Z1950 38) u40 40) u46 46),(R (R (R u38 Z1950 38) u40 40) u46 46)⟩,⟨Z2986,Z6830,Z2986,Z2986⟩,⟨Z3767,Z7739,Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4248 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1277,Z5484,Z1277,Z1277⟩,⟨(R u44 (R u12 Z2249 12) 44),(R Z6356 u88 88),(R u44 (R u12 Z2249 12) 44),(R u44 (R u12 Z2249 12) 44)⟩,⟨Z3225,(R Z7068 u88 88),Z3225,Z3225⟩⟩,⟨⟨(R u65 Z452 65),Z4712,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1471,Z5737,Z1471,Z1471⟩,⟨(R u49 Z2544 49),Z6534,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3375,Z7172,Z3375,Z3375⟩⟩,⟨⟨(R u110 Z716 110),Z4900,(R u110 Z716 110),(R u110 Z716 110)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5960,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u63 Z2815 63),Z6736,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3633,(R Z7564 u88 88),Z3633,Z3633⟩⟩,⟨⟨Z980,(R Z5239 u84 84),Z980,Z980⟩,⟨(R u104 Z2065 104),Z6108,(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨(R Z3012 u114 114),Z6862,(R Z3012 u114 114),(R Z3012 u114 114)⟩,⟨Z3830,Z7815,Z3830,Z3830⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3878,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z5266 u84 84),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2119,Z6147,Z2119,Z2119⟩,⟨(R u44 Z3087 44),Z6929,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨Z300,Z4484,Z300,Z300⟩,⟨(R u90 (R u82 Z1334 82) 90),Z5601,(R u90 (R u82 Z1334 82) 90),(R u90 (R u82 Z1334 82) 90)⟩,⟨(R u110 Z2375 110),Z6406,(R u110 Z2375 110),(R u110 Z2375 110)⟩,⟨(R u127 Z3259 127),Z7095,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4773 u84 84),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u90 Z1533 90),Z5822,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2652,Z6591,Z2652,Z2652⟩,⟨Z3463,(R Z7408 u88 88),Z3463,Z3463⟩⟩,⟨⟨(R u79 Z752 79),Z5100,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u100 Z1847 100),Z6008,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2886,(R Z6793 u88 88),Z2886,Z2886⟩,⟨Z3682,Z7635,Z3682,Z3682⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4028,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1168,(R Z5302 u84 84),Z1168,Z1168⟩,⟨(R u44 Z2150 44),Z6250,(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3128 63),Z6979,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z353,Z4544,Z353,Z353⟩,⟨Z1388,Z5658,Z1388,Z1388⟩,⟨Z2401,Z6455,Z2401,Z2401⟩,⟨(R u127 Z3291 127),Z7117,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4811,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5848,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2707 49),Z6664,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3536,(R Z7501 u88 88),Z3536,Z3536⟩⟩,⟨⟨(R u79 Z786 79),Z5168,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R Z1918 u102 102),Z6050,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2946 113),Z6815,(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3738,Z7689,Z3738,Z3738⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z4184,(R u12 Z152 12),(R u12 Z152 12)⟩,⟨Z1202,Z5450,Z1202,Z1202⟩,⟨(R u44 Z2191 44),Z6306,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3200 u46 46),Z7024,(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u1 Z414 1),Z4672,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1416 u26 26),Z5707,(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u49 Z2515 49),Z6492,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3324,Z7142,Z3324,Z3324⟩⟩,⟨⟨(R Z694 u46 46),Z4858,(R Z694 u46 46),(R Z694 u46 46)⟩,⟨(R Z1654 u88 88),Z5865,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨Z2764,Z6718,Z2764,Z2764⟩,⟨Z3598,(R Z7523 u88 88),Z3598,Z3598⟩⟩,⟨⟨Z962,(R Z5209 u84 84),Z962,Z962⟩,⟨(R Z2001 u40 40),Z6071,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R Z2990 u26 26),Z6837,(R Z2990 u26 26),(R Z2990 u26 26)⟩,⟨Z3793,Z7746,Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),Z4344,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 (R u82 Z1316 82) 90),Z5488,(R u90 (R u82 Z1316 82) 90),(R u90 (R u82 Z1316 82) 90)⟩,⟨(R u44 (R u12 Z2258 12) 44),(R Z6363 u88 88),(R u44 (R u12 Z2258 12) 44),(R u44 (R u12 Z2258 12) 44)⟩,⟨(R u63 Z3238 63),Z7072,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z466,Z4724,Z466,Z466⟩,⟨Z1497,Z5741,Z1497,Z1497⟩,⟨Z2594,Z6539,Z2594,Z2594⟩,⟨Z3393,(R Z7317 u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u15 Z730 15),(R Z5058 u84 84),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R (R (R Z1763 u66 66) u102 102) u114 114),(R Z5976 u88 88),(R (R (R Z1763 u66 66) u102 102) u114 114),(R (R (R Z1763 u66 66) u102 102) u114 114)⟩,⟨(R u127 Z2837 127),Z6742,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3641,Z7568,Z3641,Z3641⟩⟩,⟨⟨Z990,(R Z5245 u84 84),Z990,Z990⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6115 u88 88),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨(R u63 Z3037 63),Z6881,(R u63 Z3037 63),(R u63 Z3037 63)⟩,⟨Z3843,Z7852,Z3843,Z3843⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u86 (R u82 Z1119 82) 86),(R Z5289 u84 84),(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2130,Z6162,Z2130,Z2130⟩,⟨Z3106,(R Z6948 u88 88),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z309 15),Z4500,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1344,Z5606,Z1344,Z1344⟩,⟨(R u110 Z2381 110),Z6411,(R u110 Z2381 110),(R u110 Z2381 110)⟩,⟨(R u127 Z3263 127),Z7099,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u12 Z573 12),(R Z4780 u84 84),(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5828,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨Z2669,Z6599,Z2669,Z2669⟩,⟨Z3498,Z7422,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z757 79),Z5131,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u104 (R u100 Z1856 100) 104),Z6027,(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u104 Z2897 104),(R Z6797 u88 88),(R u104 Z2897 104),(R u104 Z2897 104)⟩,⟨Z3697,Z7644,Z3697,Z3697⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4044,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1179 u88 88),(R Z5307 u84 84),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u110 Z2167 110),Z6264,(R u110 Z2167 110),(R u110 Z2167 110)⟩,⟨(R u127 Z3153 127),Z6989,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z375 u40 40),Z4552,(R Z375 u40 40),(R Z375 u40 40)⟩,⟨Z1393,Z5662,Z1393,Z1393⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6460,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3295 127),Z7122,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4842,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5852,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2732 113),Z6672,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3553,(R Z7506 u88 88),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z793 79),Z5176,(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1923,Z6055,Z1923,Z1923⟩,⟨(R u113 Z2955 113),Z6819,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3758,Z7697,Z3758,Z3758⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),(R Z4208 u84 84),(R u100 Z174 100),(R u100 Z174 100)⟩,⟨(R Z1259 u26 26),Z5457,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R Z2236 u108 108),Z6316,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u110 Z3209 110),Z7035,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u65 Z434 65),Z4688,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1433 90),Z5728,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R u113 Z2531 113),Z6500,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3328,Z7149,Z3328,Z3328⟩⟩,⟨⟨(R u110 Z704 110),Z4888,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1659,Z5871,Z1659,Z1659⟩,⟨(R u86 Z2783 86),Z6722,(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3614,(R Z7530 u88 88),Z3614,Z3614⟩⟩,⟨⟨(R (R Z966 u81 81) u84 84),(R Z5216 u84 84),(R (R Z966 u81 81) u84 84),(R (R Z966 u81 81) u84 84)⟩,⟨(R u104 Z2007 104),Z6091,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u90 Z2995 90),Z6845,(R u90 Z2995 90),(R u90 Z2995 90)⟩,⟨Z3799,Z7758,Z3799,Z3799⟩⟩⟩,⟨⟨⟨Z244,Z4360,Z244,Z244⟩,⟨(R u90 Z1321 90),Z5493,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R Z2316 u46 46),(R Z6369 u88 88),(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u63 Z3247 63),Z7079,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R Z484 u26 26),Z4753,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨Z1504,Z5745,Z1504,Z1504⟩,⟨(R u49 Z2610 49),Z6559,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3412,Z7332,Z3412,Z3412⟩⟩,⟨⟨(R u15 Z739 15),(R Z5065 u84 84),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R Z1787 u36 36),Z5983,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u127 Z2847 127),(R Z6765 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3647,Z7585,Z3647,Z3647⟩⟩,⟨⟨Z1023,(R Z5251 u84 84),Z1023,Z1023⟩,⟨Z2086,Z6122,Z2086,Z2086⟩,⟨(R u127 Z3051 127),(R Z6887 u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3864,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u86 Z1053 86),(R Z5257 u84 84),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2108,Z6130,Z2108,Z2108⟩,⟨(R u127 Z3063 127),Z6892,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u38 Z265 38),Z4444,(R u38 Z265 38),(R u38 Z265 38)⟩,⟨(R u90 Z1326 90),Z5503,(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u110 Z2327 110),(R Z6394 u88 88),(R u110 Z2327 110),(R u110 Z2327 110)⟩,⟨(R u127 Z3252 127),(R Z7084 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z512,Z4764,Z512,Z512⟩,⟨(R (R Z1526 u22 22) u26 26),Z5750,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2632 113),Z6566,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,Z7359,Z3451,Z3451⟩⟩,⟨⟨(R u79 Z745 79),(R Z5072 u84 84),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u100 Z1797 100),Z5991,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2859,(R Z6779 u88 88),Z2859,Z2859⟩,⟨Z3666,Z7594,Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z3984 u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1130,(R Z5294 u84 84),Z1130,Z1130⟩,⟨Z2136,Z6234,Z2136,Z2136⟩,⟨Z3119,(R Z6958 u88 88),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z335 79),Z4528,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1369,Z5636,Z1369,Z1369⟩,⟨(R u110 Z2393 110),Z6440,(R u110 Z2393 110),(R u110 Z2393 110)⟩,⟨(R u63 Z3268 63),Z7107,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u44 (R u12 Z584 12) 44),Z4802,(R u44 (R u12 Z584 12) 44),(R u44 (R u12 Z584 12) 44)⟩,⟨Z1542,Z5838,Z1542,Z1542⟩,⟨Z2678,Z6619,Z2678,Z2678⟩,⟨Z3514,(R Z7490 u88 88),Z3514,Z3514⟩⟩,⟨⟨(R u15 Z762 15),Z5141,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u38 Z1873 38),Z6038,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u49 Z2917 49),(R Z6805 u88 88),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3725,Z7664,Z3725,Z3725⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4160,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1189,(R Z5312 u84 84),Z1189,Z1189⟩,⟨Z2172,Z6290,Z2172,Z2172⟩,⟨(R u127 Z3165 127),Z7001,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u104 Z383 104),Z4644,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u12 Z1402 12),Z5692,(R u12 Z1402 12),(R u12 Z1402 12)⟩,⟨Z2454,Z6472,Z2454,Z2454⟩,⟨(R u127 Z3300 127),Z7129,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z669,Z4851,Z669,Z669⟩,⟨Z1628,Z5858,Z1628,Z1628⟩,⟨(R u113 Z2744 113),Z6708,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3577,(R Z7513 u88 88),Z3577,Z3577⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5183,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u38 Z1945 38) u40 40) u46 46),Z6062,(R (R (R u38 Z1945 38) u40 40) u46 46),(R (R (R u38 Z1945 38) u40 40) u46 46)⟩,⟨Z2971,Z6827,Z2971,Z2971⟩,⟨Z3763,Z7730,Z3763,Z3763⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4232 u84 84),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u90 Z1267 90),Z5462,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u44 Z2243 44),Z6347,(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u110 Z3220 110),Z7058,(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u65 Z447 65),Z4708,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1464,Z5734,Z1464,Z1464⟩,⟨(R (R u113 (R Z2540 u81 81) 113) u114 114),Z6530,(R (R u113 (R Z2540 u81 81) 113) u114 114),(R (R u113 (R Z2540 u81 81) 113) u114 114)⟩,⟨Z3353,Z7162,Z3353,Z3353⟩⟩,⟨⟨(R u110 Z712 110),Z4894,(R u110 Z712 110),(R u110 Z712 110)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5954,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u63 Z2808 63),Z6730,(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3619,(R Z7545 u88 88),Z3619,Z3619⟩⟩,⟨⟨Z977,(R Z5221 u84 84),Z977,Z977⟩,⟨(R u104 (R u100 Z2062 100) 104),Z6099,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u90 Z3004 90),Z6855,(R u90 Z3004 90),(R u90 Z3004 90)⟩,⟨Z3826,Z7805,Z3826,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3874,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1064,(R Z5263 u84 84),Z1064,Z1064⟩,⟨Z2113,Z6136,Z2113,Z2113⟩,⟨Z3084,Z6899,Z3084,Z3084⟩⟩,⟨⟨(R u86 Z281 86),Z4464,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R u90 (R u82 Z1331 82) 90),Z5507,(R u90 (R u82 Z1331 82) 90),(R u90 (R u82 Z1331 82) 90)⟩,⟨(R u110 Z2331 110),(R Z6400 u88 88),(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨(R u127 Z3256 127),(R Z7092 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4769 u84 84),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1530,Z5819,Z1530,Z1530⟩,⟨(R u113 Z2636 113),Z6572,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z7401 u88 88),Z3458,Z3458⟩⟩,⟨⟨(R u79 Z749 79),Z5095,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u100 Z1801 100),Z5999,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R Z2883 u40 40),Z6790,(R Z2883 u40 40),(R Z2883 u40 40)⟩,⟨Z3672,Z7631,Z3672,Z3672⟩⟩⟩,⟨⟨⟨Z88,Z4008,Z88,Z88⟩,⟨Z1141,(R Z5299 u84 84),Z1141,Z1141⟩,⟨Z2144,Z6244,Z2144,Z2144⟩,⟨(R Z3123 u108 108),Z6972,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z344 79),Z4540,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1382,Z5650,Z1382,Z1382⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6448,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u63 Z3272 63),Z7112,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z621 15),Z4808,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1553,Z5843,Z1553,Z1553⟩,⟨(R (R Z2695 u84 84) u114 114),Z6627,(R (R Z2695 u84 84) u114 114),(R (R Z2695 u84 84) u114 114)⟩,⟨Z3522,(R Z7498 u88 88),Z3522,Z3522⟩⟩,⟨⟨(R u15 Z766 15),Z5145,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1897,(R Z6046 u88 88),Z1897,Z1897⟩,⟨(R u49 Z2932 49),Z6809,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3733,Z7685,Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z141,Z4173,Z141,Z141⟩,⟨Z1199,Z5442,Z1199,Z1199⟩,⟨Z2182,(R Z6295 u88 88),Z2182,Z2182⟩,⟨Z3188,Z7013,Z3188,Z3188⟩⟩,⟨⟨(R u104 Z397 104),Z4660,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1412,Z5703,Z1412,Z1412⟩,⟨(R u49 Z2509 49),Z6487,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3319,Z7136,Z3319,Z3319⟩⟩,⟨⟨Z688,Z4855,Z688,Z688⟩,⟨Z1644,Z5862,Z1644,Z1644⟩,⟨Z2755,Z6713,Z2755,Z2755⟩,⟨Z3591,(R Z7520 u88 88),Z3591,Z3591⟩⟩,⟨⟨Z941,Z5190,Z941,Z941⟩,⟨Z1977,Z6068,Z1977,Z1977⟩,⟨(R Z2987 u26 26),Z6831,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3771,Z7740,Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4320,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1280,Z5485,Z1280,Z1280⟩,⟨(R u44 (R u12 Z2252 12) 44),(R Z6358 u88 88),(R u44 (R u12 Z2252 12) 44),(R u44 (R u12 Z2252 12) 44)⟩,⟨(R u63 Z3232 63),Z7069,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z455,Z4713,Z455,Z455⟩,⟨Z1494,Z5738,Z1494,Z1494⟩,⟨(R u49 Z2546 49),Z6535,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3378,(R Z7308 u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u110 Z717 110),Z4901,(R u110 Z717 110),(R u110 Z717 110)⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨(R u63 Z2820 63),Z6737,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3635,(R Z7565 u88 88),Z3635,Z3635⟩⟩,⟨⟨Z987,(R Z5240 u84 84),Z987,Z987⟩,⟨(R u104 Z2066 104),Z6110,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨Z3018,Z6871,Z3018,Z3018⟩,⟨Z3831,Z7816,Z3831,Z3831⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3879,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z5267 u84 84),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2121,Z6148,Z2121,Z2121⟩,⟨(R u44 Z3091 44),Z6934,(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z302 15),Z4488,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u90 Z1337 90),Z5603,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u110 Z2377 110),Z6408,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨(R u127 Z3260 127),Z7096,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4777 u84 84),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u86 Z1534 86),Z5824,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2654,Z6592,Z2654,Z2654⟩,⟨Z3464,(R Z7409 u88 88),Z3464,Z3464⟩⟩,⟨⟨(R u79 Z753 79),Z5101,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u100 Z1848 100),Z6019,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u104 Z2888 104),(R Z6794 u88 88),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3684,Z7640,Z3684,Z3684⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4032,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1174,(R Z5303 u84 84),Z1174,Z1174⟩,⟨(R u44 Z2151 44),Z6255,(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3140 63),Z6980,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z356,Z4545,Z356,Z356⟩,⟨Z1389,Z5659,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6456,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3292 127),Z7118,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4812,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5849,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2719 49),Z6667,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3542,(R Z7502 u88 88),Z3542,Z3542⟩⟩,⟨⟨(R u79 Z787 79),Z5172,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1919 u102 102),Z6051,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2947 113),Z6816,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3739,Z7691,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R u12 Z155 12),Z4188,(R u12 Z155 12),(R u12 Z155 12)⟩,⟨(R Z1204 u22 22),Z5451,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R u44 Z2193 44),Z6310,(R u44 Z2193 44),(R u44 Z2193 44)⟩,⟨(R Z3201 u46 46),Z7025,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u1 Z415 1),Z4676,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 Z1421 90),Z5725,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u49 Z2518 49),Z6494,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3325,Z7143,Z3325,Z3325⟩⟩,⟨⟨(R Z695 u46 46),Z4883,(R Z695 u46 46),(R Z695 u46 46)⟩,⟨Z1655,Z5868,Z1655,Z1655⟩,⟨(R u38 Z2765 38),Z6719,(R u38 Z2765 38),(R u38 Z2765 38)⟩,⟨Z3602,(R Z7525 u88 88),Z3602,Z3602⟩⟩,⟨⟨Z963,(R Z5210 u84 84),Z963,Z963⟩,⟨(R Z2002 u40 40),Z6079,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R Z2991 u26 26),Z6838,(R Z2991 u26 26),(R Z2991 u26 26)⟩,⟨Z3794,Z7747,Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4348,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1317 90),Z5490,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 (R u12 Z2261 12) 44),(R Z6364 u88 88),(R u44 (R u12 Z2261 12) 44),(R u44 (R u12 Z2261 12) 44)⟩,⟨(R u63 Z3239 63),Z7073,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u12 Z470 12),Z4728,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨Z1499,Z5742,Z1499,Z1499⟩,⟨(R u49 Z2597 49),Z6540,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3395,(R Z7319 u88 88),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z732 15),(R Z5060 u84 84),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1765,Z5978,Z1765,Z1765⟩,⟨(R u127 Z2840 127),Z6745,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3642,Z7577,Z3642,Z3642⟩⟩,⟨⟨(R Z992 u18 18),(R Z5246 u84 84),(R Z992 u18 18),(R Z992 u18 18)⟩,⟨(R u104 (R Z2080 u102 102) 104),Z6118,(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R u127 Z3045 127),Z6882,(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3883,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u86 (R u82 Z1120 82) 86),(R Z5290 u84 84),(R u86 (R u82 Z1120 82) 86),(R u86 (R u82 Z1120 82) 86)⟩,⟨Z2131,Z6163,Z2131,Z2131⟩,⟨Z3108,(R Z6949 u88 88),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z320 15),Z4504,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1345,Z5607,Z1345,Z1345⟩,⟨(R u110 Z2384 110),Z6412,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨Z3264,Z7101,Z3264,Z3264⟩⟩,⟨⟨(R u44 (R u12 Z578 12) 44),(R Z4781 u84 84),(R u44 (R u12 Z578 12) 44),(R u44 (R u12 Z578 12) 44)⟩,⟨(R u90 Z1538 90),Z5832,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R Z2670 u36 36),Z6600,(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3500,Z7445,Z3500,Z3500⟩⟩,⟨⟨Z758,Z5134,Z758,Z758⟩,⟨(R u104 (R u100 Z1857 100) 104),Z6028,(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨(R u104 Z2899 104),(R Z6798 u88 88),(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3699,Z7646,Z3699,Z3699⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4048,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1180 u88 88),(R Z5308 u84 84),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u110 Z2168 110),Z6272,(R u110 Z2168 110),(R u110 Z2168 110)⟩,⟨(R u127 Z3154 127),Z6992,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z376 u40 40),Z4624,(R Z376 u40 40),(R Z376 u40 40)⟩,⟨Z1394,Z5683,Z1394,Z1394⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6463,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3296 127),Z7125,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4843,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5853,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2733 113),Z6702,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3557,(R Z7509 u88 88),Z3557,Z3557⟩⟩,⟨⟨(R u79 Z794 79),Z5177,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u38 Z1930 38),Z6056,(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2956 113),Z6820,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3759,Z7706,Z3759,Z3759⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u76 76) u84 84),(R Z4209 u84 84),(R (R (R Z188 u66 66) u76 76) u84 84),(R (R (R Z188 u66 66) u76 76) u84 84)⟩,⟨(R Z1260 u26 26),Z5458,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2237 u108 108),Z6327,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u110 Z3211 110),Z7036,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u65 Z437 65),Z4692,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5729,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u113 Z2532 113),Z6503,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3335,Z7150,Z3335,Z3335⟩⟩,⟨⟨(R u110 Z706 110),Z4890,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5872,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u86 Z2788 86),Z6723,(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3615,(R Z7537 u88 88),Z3615,Z3615⟩⟩,⟨⟨(R (R Z967 u81 81) u84 84),(R Z5217 u84 84),(R (R Z967 u81 81) u84 84),(R (R Z967 u81 81) u84 84)⟩,⟨(R u104 Z2009 104),Z6092,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨Z2997,Z6846,Z2997,Z2997⟩,⟨Z3810,Z7766,Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z247,Z4368,Z247,Z247⟩,⟨(R u90 (R u82 Z1322 82) 90),Z5495,(R u90 (R u82 Z1322 82) 90),(R u90 (R u82 Z1322 82) 90)⟩,⟨(R Z2317 u46 46),(R Z6370 u88 88),(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3248 127),Z7080,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u90 Z491 90),Z4756,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1510,Z5746,Z1510,Z1510⟩,⟨(R u113 Z2621 113),Z6560,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3417,Z7333,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z741 15),(R Z5066 u84 84),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1788 u36 36),Z5984,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u127 Z2849 127),Z6767,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3649,Z7587,Z3649,Z3649⟩⟩,⟨⟨(R Z1046 u22 22),(R Z5253 u84 84),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2087,Z6123,Z2087,Z2087⟩,⟨(R u127 Z3056 127),Z6888,(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3866,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u86 Z1057 86),(R Z5260 u84 84),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2109,Z6131,Z2109,Z2109⟩,⟨Z3068,Z6893,Z3068,Z3068⟩⟩,⟨⟨(R Z268 u22 22),Z4448,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 (R u82 Z1328 82) 90),Z5504,(R u90 (R u82 Z1328 82) 90),(R u90 (R u82 Z1328 82) 90)⟩,⟨(R u110 Z2328 110),(R Z6396 u88 88),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3253 127),(R Z7085 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),Z4765,(R u15 (R u12 Z518 12) 15),(R u15 (R u12 Z518 12) 15)⟩,⟨(R u90 Z1527 90),Z5751,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u113 Z2633 113),Z6567,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,Z7361,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z746 79),Z5090,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u100 Z1798 100),Z5992,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2872,Z6781,Z2872,Z2872⟩,⟨Z3668,Z7596,Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3992,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1132,(R Z5295 u84 84),Z1132,Z1132⟩,⟨(R u44 Z2138 44),Z6236,(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨(R Z3120 u108 108),Z6968,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z340 79),Z4529,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1375,Z5640,Z1375,Z1375⟩,⟨(R u110 (R Z2395 u102 102) 110),Z6442,(R u110 (R Z2395 u102 102) 110),(R u110 (R Z2395 u102 102) 110)⟩,⟨(R u63 Z3269 63),Z7108,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u44 (R u12 Z585 12) 44),Z4805,(R u44 (R u12 Z585 12) 44),(R u44 (R u12 Z585 12) 44)⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5839,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u100 Z2679 100),Z6620,(R u100 Z2679 100),(R u100 Z2679 100)⟩,⟨Z3517,(R Z7491 u88 88),Z3517,Z3517⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),Z5142,(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R u38 Z1874 38),Z6040,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u49 Z2920 49),Z6806,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3726,Z7665,Z3726,Z3726⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4164,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1190,Z5431,Z1190,Z1190⟩,⟨(R u110 Z2179 110),Z6291,(R u110 Z2179 110),(R u110 Z2179 110)⟩,⟨(R u127 Z3166 127),Z7006,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u104 Z386 104),Z4648,(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1403,Z5695,Z1403,Z1403⟩,⟨(R (R Z2478 u40 40) u46 46),Z6483,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨Z3316,Z7131,Z3316,Z3316⟩⟩,⟨⟨Z671,Z4852,Z671,Z671⟩,⟨Z1629,Z5859,Z1629,Z1629⟩,⟨(R u113 Z2745 113),Z6710,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3578,(R Z7514 u88 88),Z3578,Z3578⟩⟩,⟨⟨Z917,Z5187,Z917,Z917⟩,⟨(R (R (R u38 Z1946 38) u40 40) u46 46),Z6063,(R (R (R u38 Z1946 38) u40 40) u46 46),(R (R (R u38 Z1946 38) u40 40) u46 46)⟩,⟨Z2977,Z6828,Z2977,Z2977⟩,⟨Z3764,Z7731,Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4240 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u90 Z1268 90),Z5463,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u44 (R u12 Z2246 12) 44),(R Z6350 u88 88),(R u44 (R u12 Z2246 12) 44),(R u44 (R u12 Z2246 12) 44)⟩,⟨(R u110 Z3222 110),Z7066,(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u65 Z449 65),Z4709,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1465,Z5735,Z1465,Z1465⟩,⟨(R u49 Z2542 49),Z6531,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3357,Z7170,Z3357,Z3357⟩⟩,⟨⟨(R u110 Z713 110),Z4898,(R u110 Z713 110),(R u110 Z713 110)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5955,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u63 Z2811 63),Z6732,(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3620,(R Z7555 u88 88),Z3620,Z3620⟩⟩,⟨⟨Z978,(R Z5235 u84 84),Z978,Z978⟩,⟨(R u104 (R u100 Z2063 100) 104),Z6100,(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R u90 Z3007 90),Z6860,(R u90 Z3007 90),(R u90 Z3007 90)⟩,⟨Z3827,Z7806,Z3827,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3875,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1065,(R Z5264 u84 84),Z1065,Z1065⟩,⟨Z2115,Z6139,Z2115,Z2115⟩,⟨(R u44 Z3085 44),Z6900,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u86 Z287 86),Z4468,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨(R u90 (R u82 Z1332 82) 90),Z5508,(R u90 (R u82 Z1332 82) 90),(R u90 (R u82 Z1332 82) 90)⟩,⟨Z2339,Z6402,Z2339,Z2339⟩,⟨(R u127 Z3257 127),(R Z7093 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4771 u84 84),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5820,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨Z2645,Z6579,Z2645,Z2645⟩,⟨Z3460,(R Z7403 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z750 79),Z5098,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1817,Z6000,Z1817,Z1817⟩,⟨(R Z2884 u40 40),Z6791,(R Z2884 u40 40),(R Z2884 u40 40)⟩,⟨Z3675,Z7632,Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4020,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,(R Z5300 u84 84),Z1153,Z1153⟩,⟨Z2145,Z6246,Z2145,Z2145⟩,⟨Z3124,Z6973,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z346 79),Z4541,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1383,Z5655,Z1383,Z1383⟩,⟨(R u110 (R Z2399 u102 102) 110),Z6450,(R u110 (R Z2399 u102 102) 110),(R u110 (R Z2399 u102 102) 110)⟩,⟨(R u63 Z3273 63),Z7115,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z622 15),Z4809,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5844,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2700,Z6628,Z2700,Z2700⟩,⟨Z3524,(R Z7499 u88 88),Z3524,Z3524⟩⟩,⟨⟨(R u15 Z767 15),Z5146,(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1911,(R Z6047 u88 88),Z1911,Z1911⟩,⟨(R u113 Z2940 113),Z6810,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3735,Z7687,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z147,Z4176,Z147,Z147⟩,⟨Z1200,Z5443,Z1200,Z1200⟩,⟨(R Z2186 u108 108),Z6298,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3195,Z7014,Z3195,Z3195⟩⟩,⟨⟨(R Z400 u88 88),Z4664,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u12 Z1413 12),Z5704,(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2511 49),Z6490,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3320,Z7137,Z3320,Z3320⟩⟩,⟨⟨Z692,Z4856,Z692,Z692⟩,⟨Z1651,Z5863,Z1651,Z1651⟩,⟨(R u38 Z2756 38),Z6715,(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3595,(R Z7521 u88 88),Z3595,Z3595⟩⟩,⟨⟨Z960,Z5191,Z960,Z960⟩,⟨Z1989,Z6069,Z1989,Z1989⟩,⟨(R Z2988 u26 26),Z6833,(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3773,Z7742,Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4328,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1287 u81 81),Z5486,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨(R u44 Z2254 44),(R Z6359 u88 88),(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u63 Z3234 63),Z7070,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z459,Z4716,Z459,Z459⟩,⟨Z1495,Z5739,Z1495,Z1495⟩,⟨(R u49 Z2547 49),Z6536,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3380,(R Z7309 u88 88),Z3380,Z3380⟩⟩,⟨⟨Z718,Z4902,Z718,Z718⟩,⟨(R u38 Z1729 38),Z5968,(R u38 Z1729 38),(R u38 Z1729 38)⟩,⟨(R u63 Z2826 63),Z6738,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3637,(R Z7566 u88 88),Z3637,Z3637⟩⟩,⟨⟨Z988,(R Z5243 u84 84),Z988,Z988⟩,⟨(R u104 (R u100 Z2073 100) 104),Z6112,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u63 Z3024 63),Z6872,(R u63 Z3024 63),(R u63 Z3024 63)⟩,⟨Z3832,Z7817,Z3832,Z3832⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3880,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u86 (R u82 Z1109 82) 86),(R Z5286 u84 84),(R u86 (R u82 Z1109 82) 86),(R u86 (R u82 Z1109 82) 86)⟩,⟨Z2125,Z6159,Z2125,Z2125⟩,⟨Z3093,(R Z6946 u88 88),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z305 15),Z4492,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1341,Z5604,Z1341,Z1341⟩,⟨(R u110 Z2378 110),Z6409,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨(R u127 Z3261 127),Z7097,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4778 u84 84),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u86 Z1535 86),Z5825,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨Z2665,Z6595,Z2665,Z2665⟩,⟨Z3465,(R Z7410 u88 88),Z3465,Z3465⟩⟩,⟨⟨(R u79 Z754 79),Z5116,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z6020,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨(R u104 Z2891 104),(R Z6795 u88 88),(R u104 Z2891 104),(R u104 Z2891 104)⟩,⟨Z3686,Z7641,Z3686,Z3686⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4036,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z1176 u88 88),(R Z5304 u84 84),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u44 Z2152 44),Z6256,(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u127 Z3151 127),Z6983,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z359,Z4547,Z359,Z359⟩,⟨Z1390,Z5660,Z1390,Z1390⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6458,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3293 127),Z7119,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4827,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5850,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2727 113),Z6668,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3546,(R Z7503 u88 88),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z788 79),Z5174,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1920 u102 102),Z6052,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2952 113),Z6817,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3741,Z7694,Z3741,Z3741⟩⟩⟩,⟨⟨⟨(R u12 Z158 12),(R Z4196 u84 84),(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R Z1205 u22 22),Z5453,(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2229,Z6311,Z2229,Z2229⟩,⟨(R Z3203 u46 46),Z7026,(R Z3203 u46 46),(R Z3203 u46 46)⟩⟩,⟨⟨(R u1 Z424 1),Z4680,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u90 Z1424 90),Z5726,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2524 49),Z6495,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3326,Z7144,Z3326,Z3326⟩⟩,⟨⟨(R Z697 u46 46),Z4886,(R Z697 u46 46),(R Z697 u46 46)⟩,⟨(R Z1656 u88 88),Z5869,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u38 Z2767 38),Z6720,(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3604,(R Z7528 u88 88),Z3604,Z3604⟩⟩,⟨⟨(R (R Z964 u81 81) u84 84),(R Z5211 u84 84),(R (R Z964 u81 81) u84 84),(R (R Z964 u81 81) u84 84)⟩,⟨(R u104 Z2004 104),Z6080,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨Z2992,Z6840,Z2992,Z2992⟩,⟨Z3795,Z7756,Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4352,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u90 Z1318 90),Z5491,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 (R Z2263 u36 36) 44),(R Z6367 u88 88),(R u44 (R Z2263 u36 36) 44),(R u44 (R Z2263 u36 36) 44)⟩,⟨(R u63 Z3241 63),Z7074,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u12 Z472 12),Z4732,(R u12 Z472 12),(R u12 Z472 12)⟩,⟨Z1500,Z5743,Z1500,Z1500⟩,⟨(R u49 Z2598 49),Z6547,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3397,Z7322,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z734 15),(R Z5061 u84 84),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1782,Z5980,Z1782,Z1782⟩,⟨(R u127 Z2841 127),Z6746,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3644,Z7578,Z3644,Z3644⟩⟩,⟨⟨(R Z994 u18 18),(R Z5247 u84 84),(R Z994 u18 18),(R Z994 u18 18)⟩,⟨Z2083,Z6119,Z2083,Z2083⟩,⟨(R u127 Z3049 127),Z6883,(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3847⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u81 81),Z3885,(R (R (R u65 Z34 65) u66 66) u81 81),(R (R (R u65 Z34 65) u66 66) u81 81)⟩,⟨(R u86 (R u82 Z1121 82) 86),(R Z5291 u84 84),(R u86 (R u82 Z1121 82) 86),(R u86 (R u82 Z1121 82) 86)⟩,⟨Z2133,Z6164,Z2133,Z2133⟩,⟨Z3112,(R Z6951 u88 88),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z328 79),Z4508,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1362,Z5628,Z1362,Z1362⟩,⟨(R u110 Z2386 110),Z6416,(R u110 Z2386 110),(R u110 Z2386 110)⟩,⟨(R u63 Z3265 63),Z7104,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u12 Z579 12),(R Z4782 u84 84),(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R u90 Z1539 90),Z5833,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R Z2671 u36 36),Z6607,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3501,Z7450,Z3501,Z3501⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),Z5135,(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨(R u104 (R u100 Z1863 100) 104),Z6030,(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨(R u104 Z2902 104),(R Z6800 u88 88),(R u104 Z2902 104),(R u104 Z2902 104)⟩,⟨Z3703,Z7649,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4124 u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1181,(R Z5309 u84 84),Z1181,Z1181⟩,⟨(R u110 Z2169 110),Z6284,(R u110 Z2169 110),(R u110 Z2169 110)⟩,⟨(R u127 Z3162 127),Z6995,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z377 u40 40),Z4628,(R Z377 u40 40),(R Z377 u40 40)⟩,⟨Z1399,Z5689,Z1399,Z1399⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6464,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3297 127),Z7126,(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4846,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨(R u113 Z2738 113),Z6703,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3560,(R Z7510 u88 88),Z3560,Z3560⟩⟩,⟨⟨(R Z810 u76 76),Z5179,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u38 Z1931 38),Z6058,(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2958 113),Z6821,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3760,Z7711,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z194,(R Z4211 u84 84),Z194,Z194⟩,⟨(R u90 Z1262 90),Z5459,(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R Z2238 u108 108),Z6342,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3214,(R Z7054 u88 88),Z3214,Z3214⟩⟩,⟨⟨(R u65 Z440 65),Z4696,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1447,Z5730,Z1447,Z1447⟩,⟨(R u113 Z2534 113),Z6522,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3341,Z7151,Z3341,Z3341⟩⟩,⟨⟨(R u110 Z707 110),Z4891,(R u110 Z707 110),(R u110 Z707 110)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5891,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u86 Z2794 86),Z6725,(R u86 Z2794 86),(R u86 Z2794 86)⟩,⟨Z3616,(R Z7540 u88 88),Z3616,Z3616⟩⟩,⟨⟨(R Z969 u81 81),(R Z5218 u84 84),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u104 Z2010 104),Z6094,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u90 Z2998 90),Z6847,(R u90 Z2998 90),(R u90 Z2998 90)⟩,⟨Z3813,Z7767,Z3813,Z3813⟩⟩⟩,⟨⟨⟨(R u38 Z251 38),Z4424,(R u38 Z251 38),(R u38 Z251 38)⟩,⟨(R u90 (R u82 Z1323 82) 90),Z5496,(R u90 (R u82 Z1323 82) 90),(R u90 (R u82 Z1323 82) 90)⟩,⟨(R Z2318 u46 46),(R Z6371 u88 88),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3249 127),Z7081,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4757,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨Z1516,Z5747,Z1516,Z1516⟩,⟨(R u113 Z2622 113),Z6562,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3418,Z7335,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z742 79),(R Z5069 u84 84),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1789 u36 36),Z5986,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u127 Z2850 127),Z6768,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3651,Z7588,Z3651,Z3651⟩⟩,⟨⟨(R Z1048 u22 22),(R Z5254 u84 84),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2104,Z6124,Z2104,Z2104⟩,⟨(R u127 Z3057 127),Z6889,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34885 ok34885)
