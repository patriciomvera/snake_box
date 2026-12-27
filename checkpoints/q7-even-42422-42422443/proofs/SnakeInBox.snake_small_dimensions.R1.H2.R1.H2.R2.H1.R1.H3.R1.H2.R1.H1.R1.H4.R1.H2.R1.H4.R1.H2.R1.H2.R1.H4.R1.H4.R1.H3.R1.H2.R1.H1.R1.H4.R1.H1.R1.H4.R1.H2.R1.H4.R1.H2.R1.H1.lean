import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1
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
private def s29982 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 107212853051420) (lf 57349) (lf 57349)) (node (lf 10773348923201055662114) (lf 1080966172666970156) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 7852499027) (lf 115455701016658) (lf 7852499027) (lf 7852499027)) (node (lf 16846315739) (lf 828752495953510436) (lf 16846315739) (lf 16846315739))) (node (node (lf 13624270987) (lf 1080977173353726030) (lf 13624270987) (lf 13624270987)) (node (lf 4094009357) (lf 981902372954128470) (lf 4094009357) (lf 4094009357)) (node (lf 16913244378) (lf 1062950674377408520) (lf 16913244378) (lf 16913244378)) (node (lf 3219847) (lf 909820588183814186) (lf 3219847) (lf 3219847))) (node (node (lf 1220629) (lf 981863890047156240) (lf 1220629) (lf 1220629)) (node (lf 100617327796375) (lf 1098955282677751820) (lf 100617327796375) (lf 100617327796375)) (node (lf 66528037642281) (lf 828739301277106188) (lf 66528037642281) (lf 66528037642281)) (node (lf 3309885) (lf 111057654333500) (lf 3309885) (lf 3309885))) (node (node (lf 51131384569869) (lf 7600896313666168111132) (lf 51131384569869) (lf 51131384569869)) (node (lf 5167947781) (lf 1062947375842844722) (lf 5167947781) (lf 5167947781)) (node (lf 7852679219) (lf 7748434233061047418900) (lf 7852679219) (lf 7852679219)) (lf 3342697))) (node (node (node (lf 1204359) (lf 981891932425502760) (lf 1204359) (lf 1204359)) (node (lf 12282290311) (lf 1135024762163740716) (lf 12282290311) (lf 12282290311)) (node (lf 16577650899) (lf 1099008059235991647) (lf 16577650899) (lf 16577650899)) (node (lf 139105067245805) (lf 90166933356580) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 81000834017453136398098442) (lf 684626311150501904) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 368681) (lf 76972189384712) (lf 368681) (lf 368681)) (node (lf 1585337444088922144) (lf 111057654333448) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 3424531) (lf 97863514751026) (lf 3424531) (lf 3424531))) (node (node (lf 3691192343) (lf 8855193843688383250456) (lf 3691192343) (lf 3691192343)) (node (lf 8120639513) (lf 1004413777510744084) (lf 8120639513) (lf 8120639513)) (node (lf 16040943787) (lf 1098955282677465100) (lf 16040943787) (lf 16040943787)) (node (lf 3211591) (lf 6979895364) (lf 3211591) (lf 3211591))) (node (node (lf 990879889489084556) (lf 1134992876326617116) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 99740291233316286277107722) (lf 6375899196) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8121131109) (lf 909808493555843092) (lf 8121131109) (lf 8121131109)) (lf 3424633))) (node (node (node (lf 2483200005) (lf 131954482479148) (lf 2483200005) (lf 2483200005)) (node (lf 57728185999397) (lf 1080963973644025910) (lf 57728185999397) (lf 57728185999397)) (node (lf 121510733439131) (lf 945837291111350280) (lf 121510733439131) (lf 121510733439131)) (node (lf 1007727) (lf 1098968476817358884) (lf 1007727) (lf 1007727))) (node (node (lf 9731956871) (lf 6862945479326081286160) (lf 9731956871) (lf 9731956871)) (node (lf 12550824083) (lf 120952655151112) (lf 12550824083) (lf 12550824083)) (node (lf 1925315) (lf 666609715228344332) (lf 1925315) (lf 1925315)) (node (lf 3260709) (lf 1098979471933276216) (lf 3260709) (lf 3260709))) (node (node (lf 1253401) (lf 83569326784536) (lf 1253401) (lf 1253401)) (node (lf 11585104750433446281242) (lf 122606552924196) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 139104396091627) (lf 945832894541742092) (lf 139104396091627) (lf 139104396091627)) (node (lf 3195219) (lf 134148204068932) (lf 3195219) (lf 3195219))) (node (node (lf 1269911) (lf 7896044225443127574568) (lf 1269911) (lf 1269911)) (node (lf 59928551661581) (lf 115455096930372) (lf 59928551661581) (lf 59928551661581)) (node (lf 16712130775) (lf 7748542319452104507412) (lf 16712130775) (lf 16712130775)) (lf 13086851107))) (node (node (node (lf 79790579942186610048679940) (lf 927848738104918074) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12550758539) (lf 119853210615884) (lf 12550758539) (lf 12550758539)) (node (lf 6241869901) (lf 91266444738568) (lf 6241869901) (lf 6241869901)) (node (lf 8658067577) (lf 9002956955159259398182) (lf 8658067577) (lf 8658067577))) (node (node (lf 1543675923) (lf 1116971880478507024) (lf 1543675923) (lf 1543675923)) (node (lf 134152768077988) (lf 76972189777932) (lf 134152768077988) (lf 134152768077988)) (node (lf 16443547813) (lf 8707601870102859120652) (lf 16443547813) (lf 16443547813)) (node (lf 3244337) (lf 9003002001051137835064) (lf 3244337) (lf 3244337))) (node (node (lf 6107389979) (lf 756690504405811228) (lf 6107389979) (lf 6107389979)) (node (lf 4094009373) (lf 1099000915765919782) (lf 4094009373) (lf 4094009373)) (node (lf 1974511) (lf 7748380189865518874644) (lf 1974511) (lf 1974511)) (node (lf 3440993) (lf 9003002010946742485066) (lf 3440993) (lf 3440993))) (node (node (lf 6509830161) (lf 1080956277062631464) (lf 6509830161) (lf 6509830161)) (node (lf 16174932113) (lf 6980100166) (lf 16174932113) (lf 16174932113)) (node (lf 16712130805) (lf 747687702660694052) (lf 16712130805) (lf 16712130805)) (lf 1116999919636250640)))) (node (node (node (node (lf 155655) (lf 927848736091652124) (lf 155655) (lf 155655)) (node (lf 11342749829) (lf 119852807847980) (lf 11342749829) (lf 11342749829)) (node (lf 7852417045) (lf 1098993765584724050) (lf 7852417045) (lf 7852417045)) (node (lf 16846119099) (lf 9002839860469435924516) (lf 16846119099) (lf 16846119099))) (node (node (lf 7453250302387237781643) (lf 1080981571400237142) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 59927477723173) (lf 1135024762163822678) (lf 59927477723173) (lf 59927477723173)) (node (lf 138553297944732) (lf 115454224334856) (lf 138553297944732) (lf 138553297944732)) (node (lf 3326211) (lf 1062942977796112426) (lf 3326211) (lf 3326211))) (node (node (lf 10182728842672787832836) (lf 9298239956233342550032) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 828762948696850582) (lf 765693306889125908) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 13282196226605860044840) (lf 7748461250260765179916) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3408193) (lf 115455700910140) (lf 3408193) (lf 3408193))) (node (node (lf 85837127663780156267462668) (lf 9297996768450533867548) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12027736546106338197510) (lf 101161445670968) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846332147) (lf 9002812830075578630164) (lf 16846332147) (lf 16846332147)) (lf 3260781))) (node (node (node (lf 1335435) (lf 100059182366755) (lf 1335435) (lf 1335435)) (node (lf 1384489) (lf 136347495694380) (lf 1384489) (lf 1384489)) (node (lf 2040023) (lf 76969840574472) (lf 2040023) (lf 2040023)) (node (lf 141304224719069) (lf 1062939679261245476) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 86321394720901) (lf 684626314640162832) (lf 86321394720901) (lf 86321394720901)) (node (lf 7583670289) (lf 90166329114632) (lf 7583670289) (lf 7583670289)) (node (lf 942183) (lf 115455700910088) (lf 942183) (lf 942183)) (node (lf 3326229) (lf 1098976173398474802) (lf 3326229) (lf 3326229))) (node (node (lf 5838659591) (lf 83567984345112) (lf 5838659591) (lf 5838659591)) (node (lf 101717107875993) (lf 1004423673115541524) (lf 101717107875993) (lf 101717107875993)) (node (lf 1941613) (lf 990868890010025996) (lf 1941613) (lf 1941613)) (node (lf 3342663) (lf 990902974870536260) (lf 3342663) (lf 3342663))) (node (node (lf 270359) (lf 837761893560320040) (lf 270359) (lf 270359)) (node (lf 981897982089117834) (lf 122609103093820) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16980549875) (lf 1062930883168141332) (lf 16980549875) (lf 16980549875)) (lf 3187075))) (node (node (node (lf 11074117765) (lf 136352529055788) (lf 11074117765) (lf 11074117765)) (node (lf 7046766601) (lf 927843784262795322) (lf 7046766601) (lf 7046766601)) (node (lf 120410684874907) (lf 747687700647411720) (lf 120410684874907) (lf 120410684874907)) (node (lf 2105595) (lf 8707691956389057855526) (lf 2105595) (lf 2105595))) (node (node (lf 13892706443) (lf 8043537100045640073232) (lf 13892706443) (lf 13892706443)) (node (lf 8929061901273685835922) (lf 129749620613128) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7315726437) (lf 666609717644263436) (lf 7315726437) (lf 7315726437)) (node (lf 3211559) (lf 990893079265837112) (lf 3211559) (lf 3211559))) (node (node (lf 10330428900450345598984) (lf 7896134288639582126104) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 138001260044443) (lf 1004418176631062564) (lf 138001260044443) (lf 138001260044443)) (node (lf 131957302051044) (lf 9003001976861882023948) (lf 131957302051044) (lf 131957302051044)) (node (lf 3424597) (lf 990907372917112902) (lf 3424597) (lf 3424597))) (node (node (lf 1826967) (lf 92365419806760) (lf 1826967) (lf 1826967)) (node (lf 12249124504285601103884) (lf 6980100164) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16577781975) (lf 9002920916466635718676) (lf 16577781975) (lf 16577781975)) (lf 878294295977984016))) (node (node (node (lf 9740061028098951421958) (lf 1080971125435793466) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3020251173) (lf 136347495694412) (lf 3020251173) (lf 3020251173)) (node (lf 68725718605853) (lf 93463052107784) (lf 68725718605853) (lf 68725718605853)) (node (lf 8658034785) (lf 828755793951522858) (lf 8658034785) (lf 8658034785))) (node (node (lf 5570453523) (lf 9150404794865009737744) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 76972189859852) (lf 1499191) (lf 1499191)) (node (lf 7986815079) (lf 747674508521160716) (lf 7986815079) (lf 7986815079)) (node (lf 3277107) (lf 4698177596) (lf 3277107) (lf 3277107))) (node (node (lf 14698127515) (lf 819740897712635932) (lf 14698127515) (lf 14698127515)) (node (lf 499769) (lf 909820589593149482) (lf 499769) (lf 499769)) (node (lf 1958095) (lf 765693304540315668) (lf 1958095) (lf 1958095)) (node (lf 3539297) (lf 990907373722501202) (lf 3539297) (lf 3539297))) (node (node (lf 10805780625) (lf 100060658843692) (lf 10805780625) (lf 10805780625)) (node (lf 6107619411) (lf 134155384815686) (lf 6107619411) (lf 6107619411)) (node (lf 141303956283577) (lf 6789167521225479897124) (lf 141303956283577) (lf 141303956283577)) (lf 89620398571544)))) (node (node (node (node (lf 548875) (lf 1135014318951071772) (lf 548875) (lf 548875)) (node (lf 1368103) (lf 138546787221548) (lf 1368103) (lf 1368103)) (node (lf 7852302357) (lf 1062970465587028060) (lf 7852302357) (lf 7852302357)) (node (lf 68727329366109) (lf 990882084149493796) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 24740957921293) (lf 1135026965952036954) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040419495) (lf 1135026961187078234) (lf 16040419495) (lf 16040419495)) (node (lf 778327) (lf 134148203708424) (lf 778327) (lf 778327)) (node (lf 3178761) (lf 1098971775352242218) (lf 3178761) (lf 3178761))) (node (node (lf 86321931657349) (lf 702645111196188696) (lf 86321931657349) (lf 86321931657349)) (node (lf 1107986125593821334) (lf 828743701672427540) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 7315742763) (lf 9002839847275296391180) (lf 7315742763) (lf 7315742763)) (node (lf 3547567) (lf 1062970465587003452) (lf 3547567) (lf 3547567))) (node (node (lf 121506572230797) (lf 1116978477548535836) (lf 121506572230797) (lf 121506572230797)) (node (lf 50033081294923) (lf 1004418177973239864) (lf 50033081294923) (lf 50033081294923)) (node (lf 16577880243) (lf 7453313349478921994260) (lf 16577880243) (lf 16577880243)) (lf 3441009))) (node (node (node (lf 1089541) (lf 107214866432044) (lf 1089541) (lf 1089541)) (node (lf 2751782921) (lf 1135043453861691436) (lf 2751782921) (lf 2751782921)) (node (lf 1794139) (lf 76972793364488) (lf 1794139) (lf 1794139)) (node (lf 1153060609606975724) (lf 8707773020082839044132) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 85771571798154) (lf 702640709660016656) (lf 85771571798154) (lf 85771571798154)) (node (lf 1369155862324903952) (lf 122607894986760) (lf 1369155862324903952) (lf 1369155862324903952)) (node (lf 1925349) (lf 1098999263142838280) (lf 1925349) (lf 1925349)) (node (lf 3490077) (lf 9002956961756329164850) (lf 3490077) (lf 3490077))) (node (node (lf 12282175639) (lf 83569326522392) (lf 12282175639) (lf 12282175639)) (node (lf 16711622809) (lf 1062972117538930708) (lf 16711622809) (lf 16711622809)) (node (lf 62129722466349) (lf 990868890010042380) (lf 62129722466349) (lf 62129722466349)) (node (lf 3391821) (lf 990907372917112900) (lf 3391821) (lf 3391821))) (node (node (lf 221199) (lf 981877083783659560) (lf 221199) (lf 221199)) (node (lf 51132458688581) (lf 14966128700) (lf 51132458688581) (lf 51132458688581)) (node (lf 16980549861) (lf 945837291111743508) (lf 16980549861) (lf 16980549861)) (lf 3441021))) (node (node (node (lf 1006706695) (lf 107214598144054) (lf 1006706695) (lf 1006706695)) (node (lf 101166412513444) (lf 9150666026733141884986) (lf 101166412513444) (lf 101166412513444)) (node (lf 9224371956933029675162) (lf 90164517175304) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056439) (lf 91266444918822) (lf 2056439) (lf 2056439))) (node (node (lf 1187857) (lf 9297915697060171284496) (lf 1187857) (lf 1187857)) (node (lf 12013838485) (lf 666609717040283660) (lf 12013838485) (lf 12013838485)) (node (lf 7852630117) (lf 6272631652368769122316) (lf 7852630117) (lf 7852630117)) (node (lf 3326247) (lf 909828284765225016) (lf 3326247) (lf 3326247))) (node (node (lf 10805780629) (lf 9298140881439586730008) (lf 10805780629) (lf 10805780629)) (node (lf 137451504222362) (lf 122606553202724) (lf 137451504222362) (lf 137451504222362)) (node (lf 1957999) (lf 6272631656766815633428) (lf 1957999) (lf 1957999)) (node (lf 3473751) (lf 129749620686918) (lf 3473751) (lf 3473751))) (node (node (lf 2214830105) (lf 7896134297435675148328) (lf 2214830105) (lf 2214830105)) (node (lf 12322848423038629232654) (lf 134148203995204) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 2039929) (lf 9002956945263654748180) (lf 2039929) (lf 2039929)) (lf 878301992559493136))) (node (node (node (lf 5033271307) (lf 119859854393420) (lf 5033271307) (lf 5033271307)) (node (lf 33538124898341) (lf 1135043453861691468) (lf 33538124898341) (lf 33538124898341)) (node (lf 68725987057741) (lf 909824986230177800) (lf 68725987057741) (lf 68725987057741)) (node (lf 1056865) (lf 93463186473002) (lf 1056865) (lf 1056865))) (node (node (lf 12013707411) (lf 79171280273424) (lf 12013707411) (lf 12013707411)) (node (lf 11437512781245968695318) (lf 945832893937762316) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 6912794663) (lf 765688907030675468) (lf 6912794663) (lf 6912794663)) (node (lf 3424567) (lf 6979878972) (lf 3424567) (lf 3424567))) (node (node (lf 14698111115) (lf 963856087935975452) (lf 14698111115) (lf 14698111115)) (node (lf 1597507) (lf 1098971775352168490) (lf 1597507) (lf 1597507)) (node (lf 8657969257) (lf 7748398204264028389396) (lf 8657969257) (lf 8657969257)) (node (lf 3260771) (lf 9003074072938827055186) (lf 3260771) (lf 3260771))) (node (node (lf 352291) (lf 100062001020972) (lf 352291) (lf 352291)) (node (lf 133605361377491) (lf 1004423676739420234) (lf 133605361377491) (lf 133605361377491)) (node (lf 2056315) (lf 8117333094534983532580) (lf 2056315) (lf 2056315)) (lf 878304192119652376)))) (node (node (node (node (lf 1204357) (lf 878304193193394216) (lf 1204357) (lf 1204357)) (node (lf 11342766215) (lf 1117005965339246636) (lf 11342766215) (lf 11342766215)) (node (lf 1761367) (lf 129749620686943) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672658419804) (lf 90164651655204) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 42334217805837) (lf 1117024662070427760) (lf 42334217805837) (lf 42334217805837)) (node (lf 15973302438) (lf 1117024657037197408) (lf 15973302438) (lf 15973302438)) (node (lf 1827023) (lf 6979878920) (lf 1827023) (lf 1827023)) (node (lf 3326217) (lf 1098976173398392882) (lf 3326217) (lf 3326217))) (node (node (lf 702645114753925252) (lf 6715371531134182948888) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 8120639543) (lf 122605479165972) (lf 8120639543) (lf 8120639543)) (node (lf 16846266603) (lf 945832893065166860) (lf 16846266603) (lf 16846266603)) (node (lf 3260741) (lf 1099008059235991612) (lf 3260741) (lf 3260741))) (node (node (lf 121506572181645) (lf 981870487116922908) (lf 121506572181645) (lf 121506572181645)) (node (lf 58829174300683) (lf 122607895380024) (lf 58829174300683) (lf 58829174300683)) (node (lf 9224480056519836713138) (lf 8707691946493453205524) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3195253))) (node (node (node (lf 4630585349) (lf 119859854393388) (lf 4630585349) (lf 4630585349)) (node (lf 3825541157) (lf 927841585239539766) (lf 3825541157) (lf 3825541157)) (node (lf 104576584825608357357961242) (lf 828743699054886920) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153060609204256988) (lf 990882084955062308) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 5301739535) (lf 702640713149677584) (lf 5301739535) (lf 5301739535)) (node (lf 11289920815357025861650) (lf 111057050353672) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1925351) (lf 6272559594774731063308) (lf 1925351) (lf 1925351)) (node (lf 3522847) (lf 101159633649720) (lf 3522847) (lf 3522847))) (node (node (lf 12282159239) (lf 8855256894083166552088) (lf 12282159239) (lf 12282159239)) (node (lf 33539064487979) (lf 122606552842276) (lf 33539064487979) (lf 33539064487979)) (node (lf 110016382146554406048989228) (lf 909804097522712588) (lf 110016382146554406048989228) (lf 110016382146554406048989228)) (node (lf 3440975) (lf 120953259130948) (lf 3440975) (lf 3440975))) (node (node (lf 1319067) (lf 1134999473395957800) (lf 1319067) (lf 1319067)) (node (lf 51132458688525) (lf 6375915588) (lf 51132458688525) (lf 51132458688525)) (node (lf 8121147447) (lf 1098959680724041748) (lf 8121147447) (lf 8121147447)) (lf 3383707))) (node (node (node (lf 11208351879) (lf 107214598307894) (lf 11208351879) (lf 11208351879)) (node (lf 1400875) (lf 981902372551442508) (lf 1400875) (lf 1400875)) (node (lf 6510321755) (lf 1062939679260966920) (lf 6510321755) (lf 6510321755)) (node (lf 2023647) (lf 1062940778772856870) (lf 2023647) (lf 2023647))) (node (node (lf 9731956877) (lf 927820693310373904) (lf 9731956877) (lf 9731956877)) (node (lf 16443187365) (lf 765688908842614796) (lf 16443187365) (lf 16443187365)) (node (lf 7852564517) (lf 7453223273088327909388) (lf 7852564517) (lf 7852564517)) (node (lf 3260715) (lf 8707773031077955321912) (lf 3260715) (lf 3260715))) (node (node (lf 1269787) (lf 9150666008041444212760) (lf 1269787) (lf 1269787)) (node (lf 8389107771) (lf 1099000915631702052) (lf 8389107771) (lf 8389107771)) (node (lf 7449960527) (lf 8117306064141126238228) (lf 7449960527) (lf 7449960527)) (node (lf 3473755) (lf 8707809069770579001418) (lf 3473755) (lf 3473755))) (node (node (lf 2214797329) (lf 963862685677174824) (lf 2214797329) (lf 2214797329)) (node (lf 13893197967) (lf 115455096930374) (lf 13893197967) (lf 13893197967)) (node (lf 13872528070710259515448) (lf 1062930883168501780) (lf 13872528070710259515448) (lf 13872528070710259515448)) (lf 981891930814890000))) (node (node (node (lf 10403029131) (lf 963883583041880142) (lf 10403029131) (lf 10403029131)) (node (lf 59926403964941) (lf 9150548944137946316878) (lf 59926403964941) (lf 59926403964941)) (node (lf 6241755165) (lf 909828284765110280) (lf 6241755165) (lf 6241755165)) (node (lf 141304157634800) (lf 93465468174378) (lf 141304157634800) (lf 141304157634800))) (node (node (lf 12013756563) (lf 7896134284241535614992) (lf 12013756563) (lf 12013756563)) (node (lf 101717107957911) (lf 76972794044428) (lf 101717107957911) (lf 101717107957911)) (node (lf 66528037642343) (lf 9002776796880513089548) (lf 66528037642343) (lf 66528037642343)) (node (lf 3506491) (lf 129749620408380) (lf 3506491) (lf 3506491))) (node (node (lf 33537319477261) (lf 1116978477548273692) (lf 33537319477261) (lf 33537319477261)) (node (lf 680003) (lf 909824987639660594) (lf 680003) (lf 680003)) (node (lf 140753663541484) (lf 9002776801278559600660) (lf 140753663541484) (lf 140753663541484)) (node (lf 3211625) (lf 1099008059235991656) (lf 3211625) (lf 3211625))) (node (node (lf 1400995) (lf 102259682132012) (lf 1400995) (lf 1400995)) (node (lf 1089988771729391762) (lf 1098989367538212938) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16980599027) (lf 7453286336677250744356) (lf 16980599027) (lf 16980599027)) (lf 981891931351760920))))) (node (node (node (node (node (lf 90117) (lf 878301993364799516) (lf 90117) (lf 90117)) (node (lf 88255274378863047984037892) (lf 1116994970222805036) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 6241804309) (lf 122609640210514) (lf 6241804309) (lf 6241804309)) (node (lf 16846315707) (lf 7453313358275015016484) (lf 16846315707) (lf 16846315707))) (node (node (lf 11476885643) (lf 1135020368882270286) (lf 11476885643) (lf 11476885643)) (node (lf 7315365933) (lf 8855419057754612645974) (lf 7315365933) (lf 7315365933)) (node (lf 14832844956) (lf 4563894280) (lf 14832844956) (lf 14832844956)) (node (lf 3227907) (lf 945849385739649066) (lf 3227907) (lf 3227907))) (node (node (lf 15944596496403) (lf 8855419019271705673744) (lf 15944596496403) (lf 15944596496403)) (node (lf 135801968418983) (lf 1099000914021089292) (lf 135801968418983) (lf 135801968418983)) (node (lf 108807751488355205487820840) (lf 828739301813977100) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326269) (lf 1062960569982206012) (lf 3326269) (lf 3326269))) (node (node (lf 85837127537679366701088780) (lf 837755299040804892) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 11953940561512599404548) (lf 1062972119552196658) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255332403) (lf 8117369114535909539860) (lf 8255332403) (lf 8255332403)) (lf 3178861))) (node (node (node (lf 1335431) (lf 107213658783784) (lf 1335431) (lf 1335431)) (node (lf 15503646887) (lf 119853210615852) (lf 15503646887) (lf 15503646887)) (node (lf 14430134423) (lf 1099008066416705644) (lf 14430134423) (lf 14430134423)) (node (lf 139105067245789) (lf 1062939679261229092) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 81000834017453136196747268) (lf 6715299469142098378768) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 7583670313) (lf 122604941836296) (lf 7583670313) (lf 7583670313)) (node (lf 843877) (lf 1062960569982205960) (lf 843877) (lf 843877)) (node (lf 3178773) (lf 1062947375842623538) (lf 3178773) (lf 3178773))) (node (node (lf 5838675991) (lf 9150341748868272947224) (lf 5838675991) (lf 5838675991)) (node (lf 12416639145) (lf 945837291984273428) (lf 12416639145) (lf 12416639145)) (node (lf 16846250187) (lf 76970512121868) (lf 16846250187) (lf 16846250187)) (node (lf 3227975) (lf 129749620408388) (lf 3227975) (lf 3227975))) (node (node (lf 990878240020267148) (lf 9150666010240467468316) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 99740291233317385788735498) (lf 14965833788) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 13724936103172250681444) (lf 945837291111677972) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3449251))) (node (node (node (lf 4630683653) (lf 136347495268387) (lf 4630683653) (lf 4630683653)) (node (lf 57727112224777) (lf 9150666024534118629430) (lf 57727112224777) (lf 57727112224777)) (node (lf 138003542139083) (lf 990873288056143880) (lf 138003542139083) (lf 138003542139083)) (node (lf 974959) (lf 9003074047650059616292) (lf 974959) (lf 974959))) (node (node (lf 1187983) (lf 756683907336044560) (lf 1187983) (lf 1187983)) (node (lf 16308986035) (lf 122610311200776) (lf 16308986035) (lf 16308986035)) (node (lf 1990851) (lf 7453151215494289850380) (lf 1990851) (lf 1990851)) (node (lf 3309861) (lf 101159767932984) (lf 3309861) (lf 3309861))) (node (node (lf 31337759285257) (lf 1080947480969445400) (lf 31337759285257) (lf 31337759285257)) (node (lf 11585104750433446215706) (lf 909817291058266148) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 139104396091621) (lf 9002956940865608237068) (lf 139104396091621) (lf 139104396091621)) (node (lf 3277139) (lf 1099008059235991620) (lf 3277139) (lf 3277139))) (node (node (lf 1269903) (lf 9297996775047603634216) (lf 1269903) (lf 1269903)) (node (lf 59929625468941) (lf 122609640030276) (lf 59929625468941) (lf 59929625468941)) (node (lf 16712130743) (lf 8117477200926966628372) (lf 16712130743) (lf 16712130743)) (lf 138551552344099))) (node (node (node (lf 9739988966106397196292) (lf 963877535123947578) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15772115115) (lf 1080983764853276748) (lf 15772115115) (lf 15772115115)) (node (lf 8389369947) (lf 1062940778772611080) (lf 8389369947) (lf 8389369947)) (node (lf 8658067553) (lf 9003074048749571244070) (lf 8658067553) (lf 8658067553))) (node (node (lf 1812111379) (lf 1134986279256424464) (lf 1812111379) (lf 1812111379)) (node (lf 134152768077972) (lf 122604942229516) (lf 134152768077972) (lf 134152768077972)) (node (lf 134156258156708) (lf 9002749775282748817420) (lf 134156258156708) (lf 134156258156708)) (node (lf 3162419) (lf 1062950674377801784) (lf 3162419) (lf 3162419))) (node (node (lf 10537361555) (lf 7895963154052764991516) (lf 10537361555) (lf 10537361555)) (node (lf 8389107757) (lf 122606955495466) (lf 8389107757) (lf 8389107757)) (node (lf 16040943823) (lf 8707610881700160389140) (lf 16040943823) (lf 16040943823)) (node (lf 3473761) (lf 1062960569982451786) (lf 3473761) (lf 3473761))) (node (node (lf 794657) (lf 9150666016837537234984) (lf 794657) (lf 794657)) (node (lf 1974417) (lf 129749620613190) (lf 1974417) (lf 1974417)) (node (lf 136905775554745) (lf 7453232293481722200100) (lf 136905775554745) (lf 136905775554745)) (lf 1135014318145765392)))) (node (node (node (node (lf 286727) (lf 981891931620196380) (lf 286727) (lf 286727)) (node (lf 15369314469) (lf 6443073580) (lf 15369314469) (lf 15369314469)) (node (lf 7852499013) (lf 1099000918718709842) (lf 7852499013) (lf 7852499013)) (node (lf 9298289549712696230074) (lf 90164517371940) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1155085) (lf 1135024766928781398) (lf 1155085) (lf 1155085)) (node (lf 59926403915789) (lf 9150666042126304673878) (lf 59926403915789) (lf 59926403915789)) (node (lf 16913244316) (lf 120952453562376) (lf 16913244316) (lf 16913244316)) (node (lf 3350935) (lf 1098971775351947306) (lf 3350935) (lf 3350935))) (node (node (lf 86321931657363) (lf 6198808653873847435288) (lf 86321931657363) (lf 86321931657363)) (node (lf 1107986675685277862) (lf 1004396185324437524) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 13282196226605860028456) (lf 8117396131735627300876) (lf 13282196226605860028456) (lf 13282196226605860028456)) (node (lf 3440961) (lf 1062964968028782652) (lf 3440961) (lf 3440961))) (node (node (lf 85837127663781805736230924) (lf 963856087936237596) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 12027736550504384708614) (lf 122607895101496) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 16443662547) (lf 828743699323617300) (lf 16443662547) (lf 16443662547)) (lf 3309933))) (node (node (node (lf 1597579) (lf 100066497314860) (lf 1597579) (lf 1597579)) (node (lf 2751782949) (lf 138546787385388) (lf 2751782949) (lf 2751782949)) (node (lf 1761433) (lf 76970377445384) (lf 1761433) (lf 1761433)) (node (lf 141304224653533) (lf 7748542328248197529636) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 702640716170477700) (lf 8855121781696298680336) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 335889) (lf 122606552645640) (lf 335889) (lf 335889)) (node (lf 942187) (lf 1098993765584617480) (lf 942187) (lf 942187)) (node (lf 3424537) (lf 8117477217419641045042) (lf 3424537) (lf 3424537))) (node (node (lf 5838921751) (lf 927825091356885016) (lf 5838921751) (lf 5838921751)) (node (lf 136901614297257) (lf 81370840555540) (lf 136901614297257) (lf 136901614297257)) (node (lf 62129722712141) (lf 76972793823244) (lf 62129722712141) (lf 62129722712141)) (node (lf 3162443) (lf 111057654333508) (lf 3162443) (lf 3162443))) (node (node (lf 270351) (lf 92364077367336) (lf 270351) (lf 270351)) (node (lf 1053955576127045770) (lf 122609640030268) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 139104933028069) (lf 1098959680723976212) (lf 139104933028069) (lf 139104933028069)) (lf 3219847))) (node (node (node (lf 11074183301) (lf 138546787147820) (lf 11074183301) (lf 11074183301)) (node (lf 57728185999369) (lf 981886979791339578) (lf 57728185999369) (lf 57728185999369)) (node (lf 138003407790235) (lf 765702099425329160) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105591) (lf 9002839861568947552294) (lf 2105591) (lf 2105591))) (node (node (lf 1171591) (lf 756683908678221840) (lf 1171591) (lf 1171591)) (node (lf 12416606373) (lf 129757338238984) (lf 12416606373) (lf 12416606373)) (node (lf 7852597349) (lf 8707529812508821061644) (lf 7852597349) (lf 7852597349)) (node (lf 3227943) (lf 101162049634360) (lf 3227943) (lf 3227943))) (node (node (lf 10330428900450345582600) (lf 927825092565123096) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 102816283967642) (lf 990882084351082532) (lf 102816283967642) (lf 102816283967642)) (node (lf 138554573168874) (lf 1062926485121990668) (lf 138554573168874) (lf 138554573168874)) (node (lf 3359063) (lf 1098993765584617542) (lf 3359063) (lf 3359063))) (node (node (lf 1826959) (lf 1080956277062467624) (lf 1826959) (lf 1826959)) (node (lf 1695823) (lf 14966128708) (lf 1695823) (lf 1695823)) (node (lf 16577781943) (lf 8117513229723985657876) (lf 16577781943) (lf 16577781943)) (lf 89619861700624))) (node (node (node (lf 9740061028098951421956) (lf 1135014320964337722) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 4094009387) (lf 138546787385420) (lf 4094009387) (lf 4094009387)) (node (lf 6510321741) (lf 990885382684229640) (lf 6510321741) (lf 6510321741)) (node (lf 1056889) (lf 828755794488393770) (lf 1056889) (lf 1056889))) (node (node (lf 82814444134824463330082835) (lf 837748700628860944) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 31339772796951) (lf 122604942311436) (lf 31339772796951) (lf 31339772796951)) (node (lf 7047274567) (lf 8707610877302113878028) (lf 7047274567) (lf 7047274567)) (node (lf 3309875) (lf 111055641018428) (lf 3309875) (lf 3309875))) (node (node (lf 12550627475) (lf 837755296490553372) (lf 12550627475) (lf 12550627475)) (node (lf 499745) (lf 1004413778987139114) (lf 499745) (lf 499745)) (node (lf 1974385) (lf 765693305077186580) (lf 1974385) (lf 1974385)) (node (lf 3162467) (lf 8707854110164899299410) (lf 3162467) (lf 3162467))) (node (node (lf 88521156264080) (lf 927841584031383596) (lf 88521156264080) (lf 88521156264080)) (node (lf 7718232147) (lf 945866978798223434) (lf 7718232147) (lf 7718232147)) (node (lf 16712114361) (lf 765702100633337892) (lf 16712114361) (lf 16712114361)) (lf 83567380365336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 92369915838504) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10847144904496058220550) (lf 981897974504865836) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1531287651155066948) (lf 1062972122370768988) (lf 1531287651155066948) (lf 1531287651155066948)) (node (lf 68727329366077) (lf 90166933291044) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 42333143965709) (lf 131954482479200) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040419471) (lf 9150666044325327929434) (lf 16040419471) (lf 16040419471)) (node (lf 778319) (lf 111055641018376) (lf 778319) (lf 778319)) (node (lf 3211529) (lf 9003074050948594499626) (lf 3211529) (lf 3211529))) (node (node (lf 10537345173) (lf 8855139800492854706200) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 1004403881905946644) (lf 1515577) (lf 1515577)) (node (lf 8255266891) (lf 76970377838604) (lf 8255266891) (lf 8255266891)) (node (lf 3178821) (lf 1098999263142838332) (lf 3178821) (lf 3178821))) (node (node (lf 88521223348365) (lf 1134992876326453276) (lf 88521223348365) (lf 88521223348365)) (node (lf 58829174317131) (lf 990893079467360312) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846315731) (lf 7748461254658811691028) (lf 16846315731) (lf 16846315731)) (lf 3457393))) (node (node (node (lf 872488965) (lf 13086851116) (lf 872488965) (lf 872488965)) (node (lf 7046766631) (lf 8855274924974350483510) (lf 7046766631) (lf 7046766631)) (node (lf 51133398278219) (lf 1062926485121237000) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153060609606975708) (lf 8117513238520078680100) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 85771370446980) (lf 6715317483540607893520) (lf 85771370446980) (lf 85771370446980)) (node (lf 1466419) (lf 6375899144) (lf 1466419) (lf 1466419)) (node (lf 1990885) (lf 129749620686856) (lf 1990885) (lf 1990885)) (node (lf 3522845) (lf 9003001997752602951730) (lf 3522845) (lf 3522845))) (node (node (lf 14429659287) (lf 1080947480969183256) (lf 14429659287) (lf 14429659287)) (node (lf 136901614182553) (lf 1099000914557960212) (lf 136901614182553) (lf 136901614182553)) (node (lf 68726792233005) (lf 1098955282677547020) (lf 68726792233005) (lf 68726792233005)) (node (lf 3457357) (lf 115455700910148) (lf 3457357) (lf 3457357))) (node (node (lf 188431) (lf 92365419544616) (lf 188431) (lf 188431)) (node (lf 59928551710789) (lf 129749620613180) (lf 59928551710789) (lf 59928551710789)) (node (lf 1135043461982863588) (lf 990873288056537108) (lf 1135043461982863588) (lf 1135043461982863588)) (lf 3506557))) (node (node (node (lf 2617319431) (lf 927848737836482614) (lf 2617319431) (lf 2617319431)) (node (lf 11342758052) (lf 9298276008120105762874) (lf 11342758052) (lf 11342758052)) (node (lf 9224371956933029609626) (lf 909817289648668680) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056431) (lf 1062940778772791334) (lf 2056431) (lf 2056431))) (node (node (lf 1140973577) (lf 819734300642869264) (lf 1140973577) (lf 1140973577)) (node (lf 16443138213) (lf 1004384090159480844) (lf 16443138213) (lf 16443138213)) (node (lf 7315693637) (lf 738667308729532428) (lf 7315693637) (lf 7315693637)) (node (lf 3162411) (lf 1062950674377523256) (lf 3162411) (lf 3162411))) (node (node (lf 12416393365) (lf 1080947480969609240) (lf 12416393365) (lf 12416393365)) (node (lf 1126002723126591642) (lf 1062939679261450276) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7584211051) (lf 738671706776043540) (lf 7584211051) (lf 7584211051)) (node (lf 3490135) (lf 1099008059235991622) (lf 3490135) (lf 3490135))) (node (node (lf 2214830097) (lf 927833888658145320) (lf 2214830097) (lf 2214830097)) (node (lf 12322920488879339945998) (lf 134155384815684) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 70926621122665) (lf 990873288862040084) (lf 70926621122665) (lf 70926621122665)) (lf 878304191582781456))) (node (node (node (lf 2885902347) (lf 13087014988) (lf 2885902347) (lf 2885902347)) (node (lf 24741897609229) (lf 8043744299713359953998) (lf 24741897609229) (lf 24741897609229)) (node (lf 53332555702301) (lf 1098976173398310920) (lf 53332555702301) (lf 53332555702301)) (node (lf 17249050873) (lf 909820588183748650) (lf 17249050873) (lf 17249050873))) (node (node (lf 14161191059) (lf 1080943082922934288) (lf 14161191059) (lf 14161191059)) (node (lf 11437512781245968597014) (lf 1004418175020449804) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 16040911015) (lf 8117333081340843999244) (lf 16040911015) (lf 16040911015)) (node (lf 3506487) (lf 129749620391996) (lf 3506487) (lf 3506487))) (node (node (lf 14698373275) (lf 981870486713892892) (lf 14698373275) (lf 14698373275)) (node (lf 565315) (lf 1099000916034355242) (lf 565315) (lf 565315)) (node (lf 13577380161132323242088) (lf 8117333085738890510356) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3309923) (lf 1062970465587101788) (lf 3309923) (lf 3309923))) (node (node (lf 417827) (lf 1080963973643681836) (lf 417827) (lf 417827)) (node (lf 133605361344659) (lf 122609103339594) (lf 133605361344659) (lf 133605361344659)) (node (lf 8389615707) (lf 765702103586127908) (lf 8389615707) (lf 8389615707)) (lf 89620398833688)))) (node (node (node (node (lf 1335429) (lf 107213658619944) (lf 1335429) (lf 1335429)) (node (lf 15503532199) (lf 117654187327532) (lf 15503532199) (lf 15503532199)) (node (lf 12617996332616565440534) (lf 129757338239080) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 114852675792889672658288700) (lf 909817289648930852) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 80999653353768227677749252) (lf 1135039060579942512) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15973302414) (lf 1135039055815114848) (lf 15973302414) (lf 15973302414)) (node (lf 1585337444088922204) (lf 129749620391944) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 3244301) (lf 97861233049650) (lf 3244301) (lf 3244301))) (node (node (lf 1237015) (lf 6862945483724127797272) (lf 1237015) (lf 1237015)) (node (lf 66524279136281) (lf 81370236370964) (lf 66524279136281) (lf 66524279136281)) (node (lf 15906726091) (lf 990868890009960460) (lf 15906726091) (lf 15906726091)) (node (lf 3293509) (lf 111055641034820) (lf 3293509) (lf 3293509))) (node (node (lf 720662262378037388) (lf 9298140883638609985564) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 99740291233317385855918146) (lf 1062950674377728056) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 2007157) (lf 9002839851673342902292) (lf 2007157) (lf 2007157)) (lf 3277173))) (node (node (node (lf 1409392645) (lf 10939531308) (lf 1409392645) (lf 1409392645)) (node (lf 2751766537) (lf 8855401025763917086774) (lf 2751766537) (lf 2751766537)) (node (lf 104576584825608357357895706) (lf 81367887151112) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056887) (lf 8707854084876131860516) (lf 1056887) (lf 1056887))) (node (node (lf 5301723147) (lf 9297861653864642740240) (lf 5301723147) (lf 5301723147)) (node (lf 12550856883) (lf 122609103093768) (lf 12550856883) (lf 12550856883)) (node (lf 1990887) (lf 6567707499954620760076) (lf 1990887) (lf 1990887)) (node (lf 3178789) (lf 945857082320977976) (lf 3178789) (lf 3178789))) (node (node (lf 14429642887) (lf 9150404799263056248856) (lf 14429642887) (lf 14429642887)) (node (lf 33539064487963) (lf 90166329376804) (lf 33539064487963) (lf 33539064487963)) (node (lf 110016824881924623630434348) (lf 8707773006888699510796) (lf 110016824881924623630434348) (lf 110016824881924623630434348)) (node (lf 3457359) (lf 1062970465587003460) (lf 3457359) (lf 3457359))) (node (node (lf 1319063) (lf 7896026211044618059816) (lf 1319063) (lf 1319063)) (node (lf 59928551710733) (lf 14965850180) (lf 59928551710733) (lf 59928551710733)) (node (lf 7986667575) (lf 945837291111759892) (lf 7986667575) (lf 7986667575)) (lf 3408255))) (node (node (node (lf 11208417415) (lf 1080971125167358006) (lf 11208417415) (lf 11208417415)) (node (lf 10994736881380184383522) (lf 117654187327564) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 53332555817037) (lf 1098968476816801800) (lf 53332555817037) (lf 53332555817037)) (node (lf 1958111) (lf 1098969576328691750) (lf 1958111) (lf 1958111))) (node (node (lf 10805715085) (lf 963849490866208784) (lf 10805715085) (lf 10805715085)) (node (lf 16443187349) (lf 801717705861644300) (lf 16443187349) (lf 16443187349)) (node (lf 6778560549) (lf 7748371178268217606156) (lf 6778560549) (lf 6778560549)) (node (lf 3326251) (lf 8117513249515194957880) (lf 3326251) (lf 3326251))) (node (node (lf 3959660571) (lf 9298239960631389061144) (lf 3959660571) (lf 3959660571)) (node (lf 33539064438813) (lf 91265841004582) (lf 33539064438813) (lf 33539064438813)) (node (lf 7449927759) (lf 8707601874500905631764) (lf 7449927759) (lf 7449927759)) (node (lf 3318163) (lf 9002956974950468698186) (lf 3318163) (lf 3318163))) (node (node (lf 270361) (lf 8855401018067335692328) (lf 270361) (lf 270361)) (node (lf 1071978770998050958) (lf 122609640030278) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 13872496543863466164280) (lf 1098959680724336660) (lf 13872496543863466164280) (lf 13872496543863466164280)) (lf 107212048171024))) (node (node (node (lf 11476770955) (lf 981897981551394894) (lf 11476770955) (lf 11476770955)) (node (lf 4094009381) (lf 981897974907617358) (lf 4094009381) (lf 4094009381)) (node (lf 8389369885) (lf 945857082320945160) (lf 8389369885) (lf 8389369885)) (node (lf 3162371) (lf 1062942977796046890) (lf 3162371) (lf 3162371))) (node (node (lf 14161240211) (lf 927820694518611984) (lf 14161240211) (lf 14161240211)) (node (lf 135802102669491) (lf 122604942589964) (lf 135802102669491) (lf 135802102669491)) (node (lf 62129454243881) (lf 801717704049704972) (lf 62129454243881) (lf 62129454243881)) (node (lf 3522875) (lf 134148203790396) (lf 3522875) (lf 3522875))) (node (node (lf 33537050976269) (lf 1134992876326191132) (lf 33537050976269) (lf 33537050976269)) (node (lf 1663171) (lf 1004413779524010034) (lf 1663171) (lf 1663171)) (node (lf 1990771) (lf 801722101559345172) (lf 1990771) (lf 1990771)) (lf 3228009)) (node (node (lf 1466531) (lf 927843783054671916) (lf 1466531) (lf 1466531)) (node (lf 1089990970752647314) (lf 1099000918181838922) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16980599019) (lf 8707664933691781955620) (lf 16980599019) (lf 16980599019)) (lf 1080971123154092056))))) (node (node (node (node (node (lf 155653) (lf 878304192388087836) (lf 155653) (lf 155653)) (node (lf 10773348921001831055364) (lf 1135009369000722476) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7852417093) (lf 1062964968028889170) (lf 7852417093) (lf 7852417093)) (node (lf 16846250203) (lf 828752498369429540) (lf 16846250203) (lf 16846250203))) (node (node (lf 13624369291) (lf 981902379597906006) (lf 13624369291) (lf 13624369291)) (node (lf 7315234829) (lf 9150566962934502342742) (lf 7315234829) (lf 7315234829)) (node (lf 138553297944732) (lf 4698112008) (lf 138553297944732) (lf 138553297944732)) (node (lf 3285391) (lf 990885382684442666) (lf 3285391) (lf 3285391))) (node (node (lf 1677893651) (lf 1080943082923098128) (lf 1677893651) (lf 1677893651)) (node (lf 135801968418967) (lf 738671709124853780) (lf 135801968418967) (lf 135801968418967)) (node (lf 13282160193960349040680) (lf 828739301948194828) (lf 13282160193960349040680) (lf 13282160193960349040680)) (node (lf 3350935) (lf 1098989367538040892) (lf 3350935) (lf 3350935))) (node (node (lf 85837127663781805736280084) (lf 8855274910680699322396) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504854511682) (lf 101161445654584) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 7718199347) (lf 801722104512135188) (lf 7718199347) (lf 7718199347)) (lf 3195245))) (node (node (node (lf 1597575) (lf 1080971124227833896) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 1080983764853276716) (lf 15503515783) (lf 15503515783)) (node (lf 16577650839) (lf 738667307118723080) (lf 16577650839) (lf 16577650839)) (node (lf 139105067180253) (lf 1098968476817063972) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 81000834017453136398098436) (lf 684626313297985552) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 368657) (lf 81370235961352) (lf 368657) (lf 368657)) (node (lf 876645) (lf 1098989367538040840) (lf 876645) (lf 876645)) (node (lf 3277077) (lf 1098976173398458418) (lf 3277077) (lf 3277077))) (node (node (lf 3691175955) (lf 819738698689380376) (lf 3691175955) (lf 3691175955)) (node (lf 12416639129) (lf 1004418175557320724) (lf 12416639129) (lf 12416639129)) (node (lf 16846250155) (lf 909804095509397516) (lf 16846250155) (lf 16846250155)) (node (lf 3260743) (lf 134148203790404) (lf 3260743) (lf 3260743))) (node (node (lf 990879889489035404) (lf 9298275991627431346204) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 129207314800843) (lf 14965850172) (lf 129207314800843) (lf 129207314800843)) (node (lf 139104933028083) (lf 990873288056471572) (lf 139104933028083) (lf 139104933028083)) (lf 3506553))) (node (node (node (lf 4630814725) (lf 136350381572140) (lf 4630814725) (lf 4630814725)) (node (lf 3825541129) (lf 1116994970222952506) (lf 3825541129) (lf 3825541129)) (node (lf 121510733373595) (lf 1062930883167813640) (lf 121510733373595) (lf 121510733373595)) (node (lf 974943) (lf 828753594928267302) (lf 974943) (lf 974943))) (node (node (lf 13892722831) (lf 7600815242275805528080) (lf 13892722831) (lf 13892722831)) (node (lf 102816619585683) (lf 6980100104) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929278100447367282850) (lf 7748299120674179547148) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326245) (lf 909828284765208632) (lf 3326245) (lf 3326245))) (node (node (lf 10330428900450345598996) (lf 1116976278525280280) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 102816351084699) (lf 1004413778584485924) (lf 102816351084699) (lf 102816351084699)) (node (lf 1135039063399416036) (lf 990868890815528972) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3375445) (lf 111057654333510) (lf 3375445) (lf 3375445))) (node (node (lf 1826971) (lf 963862685006004264) (lf 1826971) (lf 1826971)) (node (lf 12249052438445024641036) (lf 120952655151172) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 16577880279) (lf 909808495569223700) (lf 16577880279) (lf 16577880279)) (lf 878285499884830736))) (node (node (node (lf 9740061023700435124228) (lf 981891933633462330) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 15771984011) (lf 1135026961187029068) (lf 15771984011) (lf 15771984011)) (node (lf 6241869853) (lf 1098969576328445960) (lf 6241869853) (lf 6241869853)) (node (lf 1056893) (lf 801734196724121642) (lf 1056893) (lf 1056893))) (node (node (lf 3422724115) (lf 819734302119346192) (lf 3422724115) (lf 3422724115)) (node (lf 134152365310100) (lf 76972189843468) (lf 134152365310100) (lf 134152365310100)) (node (lf 1892455) (lf 6789149493632830849036) (lf 1892455) (lf 1892455)) (node (lf 3195187) (lf 1098979471933636664) (lf 3195187) (lf 3195187))) (node (node (lf 10537361547) (lf 8855193845887406506012) (lf 10537361547) (lf 10537361547)) (node (lf 8389107741) (lf 93464864260138) (lf 8389107741) (lf 8389107741)) (node (lf 1958123) (lf 9002758786880050085908) (lf 1958123) (lf 1958123)) (node (lf 3490145) (lf 1098989367538286666) (lf 3490145) (lf 3490145))) (node (node (lf 10805813401) (lf 9298239969427482083368) (lf 10805813401) (lf 10805813401)) (node (lf 16107815056) (lf 129757338239046) (lf 16107815056) (lf 16107815056)) (node (lf 16712130745) (lf 747687705076613156) (lf 16712130745) (lf 16712130745)) (lf 878294296514854936)))) (node (node (node (node (lf 548871) (lf 107212853477404) (lf 548871) (lf 548871)) (node (lf 15369281669) (lf 131948912148524) (lf 15369281669) (lf 15369281669)) (node (lf 6241689621) (lf 120953259155548) (lf 6241689621) (lf 6241689621)) (node (lf 2072701) (lf 90164651589668) (lf 2072701) (lf 2072701))) (node (node (lf 15944059559947) (lf 119859854442586) (lf 15944059559947) (lf 15944059559947)) (node (lf 59927477723149) (lf 1080983764853325914) (lf 59927477723149) (lf 59927477723149)) (node (lf 794719) (lf 6979813384) (lf 794719) (lf 794719)) (node (lf 3449251) (lf 9002920928561263624234) (lf 3449251) (lf 3449251))) (node (node (lf 10268876947) (lf 702645107706527768) (lf 10268876947) (lf 10268876947)) (node (lf 1107986675685277846) (lf 801722103908155412) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 1925227) (lf 828739304229896204) (lf 1925227) (lf 1925227)) (node (lf 3506497) (lf 1098993765584617532) (lf 3506497) (lf 3506497))) (node (node (lf 86322065875085) (lf 981870486714155036) (lf 86322065875085) (lf 86322065875085)) (node (lf 98531217821735768159698950) (lf 909828286174543928) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16443662515) (lf 828743699860488212) (lf 16443662515) (lf 16443662515)) (lf 3342701))) (node (node (node (lf 1597587) (lf 100060054863916) (lf 1597587) (lf 1597587)) (node (lf 22542605918217) (lf 1117024657037197356) (lf 22542605918217) (lf 22542605918217)) (node (lf 2039961) (lf 909804095508938760) (lf 2039961) (lf 2039961)) (node (lf 139104664527069) (lf 8117477209723059650596) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 702640716170477700) (lf 9150269686876188377104) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 925737) (lf 122607492284424) (lf 925737) (lf 925737)) (node (lf 106994141370981130044981282) (lf 120953259130888) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3490073) (lf 8707773027779420438578) (lf 3490073) (lf 3490073))) (node (node (lf 10268893331) (lf 963853888912719896) (lf 10268893331) (lf 10268893331)) (node (lf 12416524441) (lf 122605479460884) (lf 12416524441) (lf 12416524441)) (node (lf 68727060930637) (lf 1062926485121695756) (lf 68727060930637) (lf 68727060930637)) (node (lf 3244363) (lf 1062960569982206020) (lf 3244363) (lf 3244363))) (node (node (lf 778273) (lf 927833887449907240) (lf 778273) (lf 778273)) (node (lf 1053962173196812426) (lf 120952655151164) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16980582645) (lf 81368558632980) (lf 16980582645) (lf 16980582645)) (lf 3391869))) (node (node (node (lf 90169886736517) (lf 138551552344108) (lf 90169886736517) (lf 90169886736517)) (node (lf 101716168335525) (lf 9298140900131284402234) (lf 101716168335525) (lf 101716168335525)) (node (lf 9224371956933029675210) (lf 828752495148040200) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 2105583) (lf 91264028999718) (lf 2105583) (lf 2105583))) (node (node (lf 13892706439) (lf 8855193839290336739344) (lf 13892706439) (lf 13892706439)) (node (lf 12416606357) (lf 134148203995144) (lf 12416606357) (lf 12416606357)) (node (lf 7047258181) (lf 9002677717688710758412) (lf 7047258181) (lf 7047258181)) (node (lf 3260711) (lf 1062950674377506872) (lf 3260711) (lf 3260711))) (node (node (lf 10268893333) (lf 8043744270026546003992) (lf 10268893333) (lf 10268893333)) (node (lf 137451504287914) (lf 1004423674189283364) (lf 137451504287914) (lf 137451504287914)) (node (lf 138554371817700) (lf 1098955282677825548) (lf 138554371817700) (lf 138554371817700)) (node (lf 3408215) (lf 1062970465587003462) (lf 3408215) (lf 3408215))) (node (node (lf 999887088542466190) (lf 1116985074618302504) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 43435743043599) (lf 129749620613188) (lf 43435743043599) (lf 43435743043599)) (node (lf 16577650871) (lf 945837292588253204) (lf 16577650871) (lf 16577650871)) (lf 79169333854224))) (node (node (node (lf 1138699) (lf 113262784528460) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 1117024657037197388) (lf 3020251149) (lf 3020251149)) (node (lf 8389402717) (lf 1098971775351734280) (lf 8389402717) (lf 8389402717)) (node (lf 8657969249) (lf 8707691958588081111082) (lf 8657969249) (lf 8657969249))) (node (node (lf 10134659219) (lf 9297996761853464100880) (lf 10134659219) (lf 10134659219)) (node (lf 11437233557518980268054) (lf 909804096918732812) (lf 11437233557518980268054) (lf 11437233557518980268054)) (node (lf 7047274535) (lf 6789167508031340363788) (lf 7047274535) (lf 7047274535)) (node (lf 3326259) (lf 115454224400444) (lf 3326259) (lf 3326259))) (node (node (lf 14698111123) (lf 85767007600668) (lf 14698111123) (lf 14698111123)) (node (lf 1056829) (lf 122606955855914) (lf 1056829) (lf 1056829)) (node (lf 7584211049) (lf 765693305211404308) (lf 7584211049) (lf 7584211049)) (node (lf 3195235) (lf 9003002015344788996178) (lf 3195235) (lf 3195235))) (node (node (lf 303139) (lf 963870381587218476) (lf 303139) (lf 303139)) (node (lf 63227757748243) (lf 1004418179181199434) (lf 63227757748243) (lf 63227757748243)) (node (lf 17249018041) (lf 765702101170208804) (lf 17249018041) (lf 17249018041)) (lf 107212584615960)))) (node (node (node (node (lf 1106053) (lf 107213658357800) (lf 1106053) (lf 1106053)) (node (lf 88859811120682653817520134) (lf 113256140750892) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1531287651155066900) (lf 1098999263142862940) (lf 1531287651155066900) (lf 1531287651155066900)) (node (lf 68727329235005) (lf 1062939679261163556) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 42334217707533) (lf 136352529055840) (lf 42334217707533) (lf 42334217707533)) (node (lf 16040386703) (lf 9298239996915272777818) (lf 16040386703) (lf 16040386703)) (node (lf 1827035) (lf 115454224400392) (lf 1827035) (lf 1827035)) (node (lf 3227913) (lf 9002839868166017318962) (lf 3227913) (lf 3227913))) (node (node (lf 10268876933) (lf 9297861658262689251352) (lf 10268876933) (lf 10268876933)) (node (lf 3825655849) (lf 122605479100436) (lf 3825655849) (lf 3825655849)) (node (lf 7181262891) (lf 76970512056332) (lf 7181262891) (lf 7181262891)) (node (lf 3195205) (lf 129749620686908) (lf 3195205) (lf 3195205))) (node (node (lf 121506840682645) (lf 7896134290838605381660) (lf 121506840682645) (lf 121506840682645)) (node (lf 43435877294091) (lf 1004423675531460664) (lf 43435877294091) (lf 43435877294091)) (node (lf 16846315699) (lf 8117396136133673811988) (lf 16846315699) (lf 16846315699)) (lf 3482023))) (node (node (node (lf 1409359877) (lf 113262784528428) (lf 1409359877) (lf 1409359877)) (node (lf 31338833174537) (lf 100062001201206) (lf 31338833174537) (lf 31338833174537)) (node (lf 67626072694859) (lf 1098955282677071880) (lf 67626072694859) (lf 67626072694859)) (node (lf 1153060609606910172) (lf 8707809048879858073636) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 85771571798148) (lf 6862891436130552741904) (lf 85771571798148) (lf 85771571798148)) (node (lf 63225878437907) (lf 14965833736) (lf 63225878437907) (lf 63225878437907)) (node (lf 1876163) (lf 1099008059235991560) (lf 1876163) (lf 1876163)) (node (lf 3359007) (lf 1098976173398753330) (lf 3359007) (lf 3359007))) (node (node (lf 12282159251) (lf 1116976278525018136) (lf 12282159251) (lf 12282159251)) (node (lf 1116994424628641944) (lf 1004400584444756004) (lf 1116994424628641944) (lf 1116994424628641944)) (node (lf 110016824881924623630630988) (lf 7748542315054057996300) (lf 110016824881924623630630988) (lf 110016824881924623630630988)) (node (lf 3490125) (lf 1062964968028782660) (lf 3490125) (lf 3490125))) (node (node (lf 778263) (lf 1080956277062205480) (lf 778263) (lf 778263)) (node (lf 42336231399437) (lf 129757338239036) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023543) (lf 81370840334356) (lf 2023543) (lf 2023543)) (lf 3539325))) (node (node (node (lf 4764803079) (lf 963877534855512118) (lf 4764803079) (lf 4764803079)) (node (lf 12349415590) (lf 963883575726948428) (lf 12349415590) (lf 12349415590)) (node (lf 9224371956382669815962) (lf 990882084149297160) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2056415) (lf 909818389160558630) (lf 2056415) (lf 2056415))) (node (node (lf 1140957193) (lf 837748699420786704) (lf 1140957193) (lf 1140957193)) (node (lf 16443138197) (lf 738667311078342668) (lf 16443138197) (lf 16443138197)) (node (lf 7315693605) (lf 738667309266403340) (lf 7315693605) (lf 7315693605)) (node (lf 3195179) (lf 8117477220718175928376) (lf 3195179) (lf 3195179))) (node (node (lf 12416458905) (lf 1116976278525444120) (lf 12416458905) (lf 12416458905)) (node (lf 4094124077) (lf 1062972118612672548) (lf 4094124077) (lf 4094124077)) (node (lf 7584211047) (lf 738671707312914452) (lf 7584211047) (lf 7584211047)) (node (lf 3359067) (lf 8117513259410799607882) (lf 3359067) (lf 3359067))) (node (node (lf 270365) (lf 8855364989270316662824) (lf 270365) (lf 270365)) (node (lf 12322920488879339913230) (lf 111057050353734) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 66528306077753) (lf 8707854076080038838292) (lf 66528306077753) (lf 66528306077753)) (lf 107212048007184))) (node (node (node (lf 5033517067) (lf 131954482479180) (lf 5033517067) (lf 5033517067)) (node (lf 33538124898317) (lf 963883576398102606) (lf 33538124898317) (lf 33538124898317)) (node (lf 68725987057693) (lf 101159096745992) (lf 68725987057693) (lf 68725987057693)) (node (lf 17249050865) (lf 945849385739583530) (lf 17249050865) (lf 17249050865))) (node (node (lf 12013723795) (lf 1116971880478769168) (lf 12013723795) (lf 12013723795)) (node (lf 11437512780695877238806) (lf 990868890211549196) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 16577781927) (lf 765688909446594572) (lf 16577781927) (lf 16577781927)) (node (lf 3522871) (lf 134148203774012) (lf 3522871) (lf 3522871))) (node (node (lf 8043618171440365453450) (lf 85768349777948) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 581699) (lf 97862910771250) (lf 581699) (lf 581699)) (node (lf 16175194349) (lf 765693307493105684) (lf 16175194349) (lf 16175194349)) (node (lf 3342691) (lf 1098999263142936668) (lf 3342691) (lf 3342691))) (node (node (lf 1351843) (lf 1116992771199516716) (lf 1351843) (lf 1351843)) (node (lf 1089990970954113218) (lf 1062960569982378058) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389615675) (lf 8707628904894762926116) (lf 8389615675) (lf 8389615675)) (lf 107212584878104)))) (node (node (node (node (lf 1597573) (lf 927848736896958504) (lf 1597573) (lf 1597573)) (node (lf 100616656707719) (lf 1080981565829988396) (lf 100616656707719) (lf 100616656707719)) (node (lf 12618104422856248672278) (lf 134148204068959) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 114852675792889672121417788) (lf 945846087204765732) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 81000833945388945089052676) (lf 5756068777307456864272) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15973269646) (lf 1135043453861691488) (lf 15973269646) (lf 15973269646)) (node (lf 12987084341976450695200) (lf 134148203773960) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3293453) (lf 945853783786160178) (lf 3293453) (lf 3293453))) (node (node (lf 1677910035) (lf 756688305382555672) (lf 1677910035) (lf 1677910035)) (node (lf 3825541145) (lf 122605479182356) (lf 3825541145) (lf 3825541145)) (node (lf 15906726059) (lf 76972793757708) (lf 15906726059) (lf 15906726059)) (node (lf 3342661) (lf 115454224416836) (lf 3342661) (lf 3342661))) (node (node (lf 8117288054694580748428) (lf 1080949679992864796) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 99739700883462732043010058) (lf 1062972119954849848) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121131123) (lf 81368424349716) (lf 8121131123) (lf 8121131123)) (lf 3252619))) (node (node (node (lf 2483134469) (lf 13087014956) (lf 2483134469) (lf 2483134469)) (node (lf 7046766629) (lf 981884780768084022) (lf 7046766629) (lf 7046766629)) (node (lf 121510733439179) (lf 81368424022024) (lf 121510733439179) (lf 121510733439179)) (node (lf 1056863) (lf 9003001990056021557284) (lf 1056863) (lf 1056863))) (node (node (lf 5301723143) (lf 756683905188560912) (lf 5301723143) (lf 5301723143)) (node (lf 12282388627) (lf 115455096930312) (lf 12282388627) (lf 12282388627)) (node (lf 1892547) (lf 6789068428839538032652) (lf 1892547) (lf 1892547)) (node (lf 3195173) (lf 101162049568824) (lf 3195173) (lf 3195173))) (node (node (lf 14429905047) (lf 9297996766251510611992) (lf 14429905047) (lf 14429905047)) (node (lf 67624059232307) (lf 122606552907812) (lf 67624059232307) (lf 67624059232307)) (node (lf 110016824868412175078228012) (lf 9002920912068589207564) (lf 110016824868412175078228012) (lf 110016824868412175078228012)) (node (lf 3490127) (lf 1098999263142838340) (lf 3490127) (lf 3490127))) (node (node (lf 1319055) (lf 8855256902879259574312) (lf 1319055) (lf 1319055)) (node (lf 59929625468997) (lf 111057050353732) (lf 59929625468997) (lf 59929625468997)) (node (lf 16712130803) (lf 1062930883168223252) (lf 16712130803) (lf 16712130803)) (lf 3441023))) (node (node (node (lf 91269532598407) (lf 1135014320695902262) (lf 91269532598407) (lf 91269532598407)) (node (lf 10994736873683535806474) (lf 1080981565829988428) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 68725987057755) (lf 828753594659684360) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058960071049438) (lf 1098969576328708134) (lf 1153058960071049438) (lf 1153058960071049438))) (node (node (lf 87970662170764) (lf 79171280011280) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443023509) (lf 828739303625916428) (lf 16443023509) (lf 16443023509)) (node (lf 16443613413) (lf 8117306059743079727116) (lf 16443613413) (lf 16443613413)) (node (lf 3178801) (lf 9002956965054864048184) (lf 3178801) (lf 3178801))) (node (node (lf 6107144219) (lf 756690502258327580) (lf 6107144219) (lf 6107144219)) (node (lf 68723570860077) (lf 122606687125542) (lf 68723570860077) (lf 68723570860077)) (node (lf 16175194347) (lf 9002749779680795328532) (lf 16175194347) (lf 16175194347)) (node (lf 3375457) (lf 990902975675990090) (lf 3375457) (lf 3375457))) (node (node (lf 6509830169) (lf 9150548923247225389096) (lf 6509830169) (lf 6509830169)) (node (lf 1974479) (lf 120952655151174) (lf 1974479) (lf 1974479)) (node (lf 13872528070710259417144) (lf 9003074038853966594068) (lf 13872528070710259417144) (lf 13872528070710259417144)) (lf 1080953530431176720))) (node (node (node (lf 13624254603) (lf 113256140750883) (lf 13624254603) (lf 13624254603)) (node (lf 3020201997) (lf 1117005965339394126) (lf 3020201997) (lf 3020201997)) (node (lf 68725718491165) (lf 990893079265738760) (lf 68725718491165) (lf 68725718491165)) (node (lf 3187075) (lf 1098971775351881770) (lf 3187075) (lf 3187075))) (node (node (lf 14161436819) (lf 8043744265628499492880) (lf 14161436819) (lf 14161436819)) (node (lf 101717107859607) (lf 1062926485121916940) (lf 101717107859607) (lf 101717107859607)) (node (lf 66527500754985) (lf 7453286323483111211020) (lf 66527500754985) (lf 66527500754985)) (node (lf 3178813) (lf 945866977925742652) (lf 3178813) (lf 3178813))) (node (node (lf 51129237020685) (lf 8855256896282189807644) (lf 51129237020685) (lf 51129237020685)) (node (lf 1728707) (lf 990889780932476978) (lf 1728707) (lf 1728707)) (node (lf 8255348851) (lf 801722102096216084) (lf 8255348851) (lf 8255348851)) (lf 3260777)) (node (node (lf 1351717) (lf 981886979388424236) (lf 1351717) (lf 1351717)) (node (lf 8929206034056095482002) (lf 990907373118521426) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16980599003) (lf 9002812838871671652388) (lf 16980599003) (lf 16980599003)) (lf 1135014318682636312))))) (node (node (node (node (node (lf 90119) (lf 107212853313564) (lf 90119) (lf 90119)) (node (lf 10773348923200854310916) (lf 117653516156972) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 5570600981) (lf 1062972121699680338) (lf 5570600981) (lf 5570600981)) (node (lf 16846250171) (lf 8707691955289546227748) (lf 16846250171) (lf 16846250171))) (node (node (lf 13624500363) (lf 117660831187030) (lf 13624500363) (lf 13624500363)) (node (lf 33538124849165) (lf 1080981565830070358) (lf 33538124849165) (lf 33538124849165)) (node (lf 138553297944732) (lf 111055640952840) (lf 138553297944732) (lf 138553297944732)) (node (lf 3293443) (lf 93465468239914) (lf 3293443) (lf 3293443))) (node (node (lf 1946361877) (lf 9150666003643397701648) (lf 1946361877) (lf 1946361877)) (node (lf 135801968320663) (lf 1004392886789505044) (lf 135801968320663) (lf 135801968320663)) (node (lf 13282196222757368004648) (lf 7453313345080875483148) (lf 13282196222757368004648) (lf 13282196222757368004648)) (node (lf 3375425) (lf 990907372917112892) (lf 3375425) (lf 3375425))) (node (node (lf 85837127663781805736280076) (lf 9150422815860589019164) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 12027664488512300269574) (lf 122607895085112) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16577896691) (lf 8707664924895688933396) (lf 16577896691) (lf 16577896691)) (lf 3244397))) (node (node (node (lf 1204363) (lf 1135014319756378152) (lf 1204363) (lf 1204363)) (node (lf 8486322021408760414342) (lf 131948912312364) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1108007568553951382) (lf 828739301008310280) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 141304224719085) (lf 909817289648947236) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 86321394720907) (lf 7895891089861657165840) (lf 86321394720907) (lf 86321394720907)) (node (lf 925741) (lf 122605478772744) (lf 925741) (lf 925741)) (node (lf 876647) (lf 990907372917112840) (lf 876647) (lf 876647)) (node (lf 3293461) (lf 909824986230341682) (lf 3293461) (lf 3293461))) (node (node (lf 5838659603) (lf 837753097467297816) (lf 5838659603) (lf 5838659603)) (node (lf 16711622839) (lf 990873288258060308) (lf 16711622839) (lf 16711622839)) (node (lf 15772246187) (lf 945832893065232396) (lf 15772246187) (lf 15772246187)) (node (lf 3293511) (lf 945866977925742660) (lf 3293511) (lf 3293511))) (node (node (lf 270363) (lf 819747494782402600) (lf 270363) (lf 270363)) (node (lf 1053962173398212802) (lf 111057050353724) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16712114419) (lf 81370840268820) (lf 16712114419) (lf 16712114419)) (lf 3539321))) (node (node (node (lf 10000375941) (lf 136347495456812) (lf 10000375941) (lf 10000375941)) (node (lf 7046897705) (lf 1135009369000869946) (lf 7046897705) (lf 7046897705)) (node (lf 138003407855819) (lf 1098959680723648520) (lf 138003407855819) (lf 138003407855819)) (node (lf 14093889000144529899614) (lf 828753597881057318) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1171595) (lf 7895963147455695224848) (lf 1171595) (lf 1171595)) (node (lf 133603213598867) (lf 14966128648) (lf 133603213598867) (lf 133603213598867)) (node (lf 1876069) (lf 8117234002149041668108) (lf 1876069) (lf 1876069)) (node (lf 3162407) (lf 945857082321043512) (lf 3162407) (lf 3162407))) (node (node (lf 10330428896601853558792) (lf 1134990677303197720) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 138001260109995) (lf 945846088077295652) (lf 138001260109995) (lf 138001260109995)) (node (lf 1135039063399416036) (lf 8707854071681992327180) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3391829) (lf 1098989367538040902) (lf 3391829) (lf 3391829))) (node (node (lf 1237135) (lf 981877083783921704) (lf 1237135) (lf 1237135)) (node (lf 12249124504285601153036) (lf 122610311200836) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16577880247) (lf 8707773011286746021908) (lf 16577880247) (lf 16577880247)) (lf 878287698908119056))) (node (node (node (lf 9740061028098481635332) (lf 107214866743354) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1053944578863022218) (lf 131948912312396) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 51133398229021) (lf 93462515236872) (lf 51133398229021) (lf 51133398229021)) (node (lf 8658034801) (lf 9002812842170206535722) (lf 8658034801) (lf 8658034801))) (node (node (lf 5570207763) (lf 8855256889685120040976) (lf 5570207763) (lf 5570207763)) (node (lf 134152767963284) (lf 122604942295052) (lf 134152767963284) (lf 134152767963284)) (node (lf 7449944167) (lf 747674507984289804) (lf 7449944167) (lf 7449944167)) (node (lf 3227955) (lf 9003074058645175894072) (lf 3227955) (lf 3227955))) (node (node (lf 12550643867) (lf 9297915703657241051164) (lf 12550643867) (lf 12550643867)) (node (lf 11658900734477227884572) (lf 122606955561002) (lf 11658900734477227884572) (lf 11658900734477227884572)) (node (lf 1958119) (lf 6567806583544469602324) (lf 1958119) (lf 1958119)) (node (lf 3514795) (lf 9003074068540780544074) (lf 3514795) (lf 3514795))) (node (node (lf 10805813393) (lf 837769590141796396) (lf 10805813393) (lf 10805813393)) (node (lf 1728595) (lf 134148203995206) (lf 1728595) (lf 1728595)) (node (lf 17249018101) (lf 8707610890496253411364) (lf 17249018101) (lf 17249018101)) (lf 83565836787736)))) (node (node (node (node (lf 155659) (lf 1080971123422527516) (lf 155659) (lf 155659)) (node (lf 1026913085091496068) (lf 136347495530540) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 7852498965) (lf 122610311299164) (lf 7852498965) (lf 7852498965)) (node (lf 68727732084797) (lf 909817289648865316) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 42333143932939) (lf 1080983770423492698) (lf 42333143932939) (lf 42333143932939)) (node (lf 11476983951) (lf 1117012562409160794) (lf 11476983951) (lf 11476983951)) (node (lf 778331) (lf 129749620326408) (lf 778331) (lf 778331)) (node (lf 3383707) (lf 1062942977796407338) (lf 3383707) (lf 3383707))) (node (node (lf 10537312403) (lf 8043483061248158040088) (lf 10537312403) (lf 10537312403)) (node (lf 1107986675685179542) (lf 1004400583371014164) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 7315742795) (lf 8707691942095406694412) (lf 7315742795) (lf 7315742795)) (node (lf 3522881) (lf 120953259130940) (lf 3522881) (lf 3522881))) (node (node (lf 121506572230805) (lf 85768350040092) (lf 121506572230805) (lf 121506572230805)) (node (lf 1663051) (lf 1004413779926663224) (lf 1663051) (lf 1663051)) (node (lf 16577880275) (lf 828743699994705940) (lf 16577880275) (lf 16577880275)) (lf 3285391))) (node (node (node (lf 7158066364012550996100) (lf 107214597963820) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3825541159) (lf 1135039055815114796) (lf 3825541159) (lf 3825541159)) (node (lf 16644751512) (lf 990868890009567240) (lf 16644751512) (lf 16644751512)) (node (lf 9445872513900345131228) (lf 909817291662245924) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 79174300680324) (lf 6198808649475800924176) (lf 79174300680324) (lf 79174300680324)) (node (lf 925713) (lf 101161445556232) (lf 925713) (lf 925713)) (node (lf 1892581) (lf 1062970465587003400) (lf 1892581) (lf 1892581)) (node (lf 3391773) (lf 9002920932959310135346) (lf 3391773) (lf 3391773))) (node (node (lf 10268893319) (lf 981868287690637336) (lf 10268893319) (lf 10268893319)) (node (lf 16711622825) (lf 1062930883168428052) (lf 16711622825) (lf 16711622825)) (node (lf 68727060930605) (lf 1098955282677530636) (lf 68727060930605) (lf 68727060930605)) (node (lf 3342667) (lf 1098989367538040900) (lf 3342667) (lf 3342667))) (node (node (lf 221207) (lf 963862685005742120) (lf 221207) (lf 221207)) (node (lf 8634058124478159274122) (lf 122610311200828) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712114405) (lf 909808493555908628) (lf 16712114405) (lf 16712114405)) (lf 3416479))) (node (node (node (lf 1105927) (lf 878304194132918326) (lf 1105927) (lf 1105927)) (node (lf 101166412513444) (lf 1135009369001033786) (lf 101166412513444) (lf 101166412513444)) (node (lf 8191345281055680184474) (lf 90163980304392) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 2105567) (lf 91264163217446) (lf 2105567) (lf 2105567))) (node (node (lf 1695887) (lf 9150341744470226436112) (lf 1695887) (lf 1695887)) (node (lf 16443187379) (lf 134155384815624) (lf 16443187379) (lf 16443187379)) (node (lf 7047258149) (lf 6125057699778824273932) (lf 7047258149) (lf 7047258149)) (node (lf 3309863) (lf 1098979471933341752) (lf 3309863) (lf 3309863))) (node (node (lf 12416393367) (lf 981868288093667352) (lf 12416393367) (lf 12416393367)) (node (lf 137451504287898) (lf 90166933577764) (lf 137451504287898) (lf 137451504287898)) (node (lf 138554573168868) (lf 9003074034455920082956) (lf 138554573168868) (lf 138554573168868)) (node (lf 3424599) (lf 1098999263142838342) (lf 3424599) (lf 3424599))) (node (node (lf 1318945) (lf 1134999473396219944) (lf 1318945) (lf 1318945)) (node (lf 12322920488879339946054) (lf 129757338239044) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 9150697582724241866934) (lf 8707809040083765051412) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 107212047745040))) (node (node (node (lf 2885787659) (lf 117660831105100) (lf 2885787659) (lf 2885787659)) (node (lf 7315234859) (lf 1135039055815114828) (lf 7315234859) (lf 7315234859)) (node (lf 6510321693) (lf 97861098684424) (lf 6510321693) (lf 6510321693)) (node (lf 1056881) (lf 93463052255274) (lf 1056881) (lf 1056881))) (node (node (lf 10403094675) (lf 963849490866470928) (lf 10403094675) (lf 10403094675)) (node (lf 11437512781245968695334) (lf 1004413776973873164) (lf 11437512781245968695334) (lf 11437512781245968695334)) (node (lf 7449927751) (lf 765688906493804556) (lf 7449927751) (lf 7449927751)) (node (lf 3359031) (lf 120952453627964) (lf 3359031) (lf 3359031))) (node (node (lf 12550627467) (lf 927827290380140572) (lf 12550627467) (lf 12550627467)) (node (lf 1441222253529727008) (lf 1062942977796333610) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 7584194665) (lf 7453250299084138692628) (lf 7584194665) (lf 7584194665)) (node (lf 3228003) (lf 1098993765584797778) (lf 3228003) (lf 3228003))) (node (node (lf 319523) (lf 981884780365135916) (lf 319523) (lf 319523)) (node (lf 102158438020456222074355730) (lf 990902975072010314) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 1153058410315284664) (lf 765702101304426532) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 878301993096364056)))) (node (node (node (node (lf 1138821) (lf 878301994170105896) (lf 1138821) (lf 1138821)) (node (lf 12282306727) (lf 1080977167783411756) (lf 12282306727) (lf 12282306727)) (node (lf 1531287651154952212) (lf 1099000919389798492) (lf 1531287651154952212) (lf 1531287651154952212)) (node (lf 68726792364093) (lf 1098968476816998436) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 42333143932933) (lf 138551552344160) (lf 42333143932933) (lf 42333143932933)) (node (lf 11409866894) (lf 9298276025712291807322) (lf 11409866894) (lf 11409866894)) (node (lf 1827031) (lf 120952453627912) (lf 1827031) (lf 1827031)) (node (lf 3293449) (lf 97861098766386) (lf 3293449) (lf 3293449))) (node (node (lf 10537312389) (lf 756688303235072024) (lf 10537312389) (lf 10537312389)) (node (lf 3825655833) (lf 81370236354580) (lf 3825655833) (lf 3825655833)) (node (lf 16040960235) (lf 909804095509331980) (lf 16040960235) (lf 16040960235)) (node (lf 3227973) (lf 134148204068924) (lf 3227973) (lf 3227973))) (node (node (lf 121506840682637) (lf 927827291588378652) (lf 121506840682637) (lf 121506840682637)) (node (lf 58829979623499) (lf 101162049855544) (lf 58829979623499) (lf 58829979623499)) (node (lf 16309182643) (lf 828743702276407316) (lf 16309182643) (lf 16309182643)) (lf 3178869))) (node (node (node (lf 2483101701) (lf 117660831105068) (lf 2483101701) (lf 2483101701)) (node (lf 57727112241161) (lf 1080963973643862070) (lf 57727112241161) (lf 57727112241161)) (node (lf 50033349713947) (lf 765693303332175880) (lf 50033349713947) (lf 50033349713947)) (node (lf 1139548161054703836) (lf 9002956954059747770404) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1171471) (lf 702640711807500304) (lf 1171471) (lf 1171471)) (node (lf 11289920813158002606098) (lf 14965850120) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1876131) (lf 6051198665889813790732) (lf 1876131) (lf 1876131)) (node (lf 3440927) (lf 9003074055346641010738) (lf 3440927) (lf 3440927))) (node (node (lf 14429642899) (lf 1134990677302935576) (lf 14429642899) (lf 14429642899)) (node (lf 1531963) (lf 1004403882979688484) (lf 1531963) (lf 1531963)) (node (lf 110016824881924623630630956) (lf 8117477196528920117260) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3359055) (lf 1098993765584617540) (lf 3359055) (lf 3359055))) (node (node (lf 10551960966120767406094) (lf 1116985074618040360) (lf 10551960966120767406094) (lf 10551960966120767406094)) (node (lf 59929625469003) (lf 134155384815676) (lf 59929625469003) (lf 59929625469003)) (node (lf 8121147479) (lf 1062930883168206868) (lf 8121147479) (lf 8121147479)) (lf 3359103))) (node (node (node (lf 4765048839) (lf 981891933365026870) (lf 4765048839) (lf 4765048839)) (node (lf 12349415588) (lf 113256140750924) (lf 12349415588) (lf 12349415588)) (node (lf 1810525) (lf 90166933094408) (lf 1810525) (lf 1810525)) (node (lf 2023663) (lf 945847186716393510) (lf 2023663) (lf 2023663))) (node (node (lf 2214731785) (lf 79169937834000) (lf 2214731785) (lf 2214731785)) (node (lf 12416491669) (lf 1004392886252634124) (lf 12416491669) (lf 12416491669)) (node (lf 7852564549) (lf 738667309400621068) (lf 7852564549) (lf 7852564549)) (node (lf 3244331) (lf 909828286778523704) (lf 3244331) (lf 3244331))) (node (node (lf 828750302635278484) (lf 1134990677303361560) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 4094124061) (lf 1098968476817285156) (lf 4094124061) (lf 4094124061)) (node (lf 7584211023) (lf 7748371182666264117268) (lf 7584211023) (lf 7584211023)) (node (lf 3391835) (lf 945866979402203210) (lf 3391835) (lf 3391835))) (node (node (lf 6509830173) (lf 8043744278822639026216) (lf 6509830173) (lf 6509830173)) (node (lf 16040714443) (lf 122609103093830) (lf 16040714443) (lf 16040714443)) (node (lf 13872528070710259515496) (lf 9003001981259928535060) (lf 13872528070710259515496) (lf 13872528070710259515496)) (lf 963877532305375248))) (node (node (node (lf 9597722763) (lf 138551552344140) (lf 9597722763) (lf 9597722763)) (node (lf 59927477723179) (lf 8855401038958056620110) (lf 59927477723179) (lf 59927477723179)) (node (lf 8389369933) (lf 101159633616904) (lf 8389369933) (lf 8389369933)) (node (lf 17249018097) (lf 990885382684377130) (lf 17249018097) (lf 17249018097))) (node (node (lf 14161207443) (lf 1134986279256686608) (lf 14161207443) (lf 14161207443)) (node (lf 101717107957927) (lf 1004423672578670604) (lf 101717107957927) (lf 101717107957927)) (node (lf 135255904018598) (lf 8707628891700623392780) (lf 135255904018598) (lf 135255904018598)) (node (lf 3359035) (lf 120952453644348) (lf 3359035) (lf 3359035))) (node (node (lf 1286173) (lf 1080949679992438812) (lf 1286173) (lf 1286173)) (node (lf 614467) (lf 122607492431922) (lf 614467) (lf 614467)) (node (lf 17248952557) (lf 8707628896098669903892) (lf 17248952557) (lf 17248952557)) (node (lf 3178857) (lf 9003074078436385194076) (lf 3178857) (lf 3178857))) (node (node (lf 1368227) (lf 1135007169977434156) (lf 1368227) (lf 1368227)) (node (lf 981902380672499858) (lf 1062972121162809418) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8255135803) (lf 9002776810074652622884) (lf 8255135803) (lf 8255135803)) (lf 927848735823216664)))) (node (node (node (node (lf 1138823) (lf 963877533915988008) (lf 1138823) (lf 1138823)) (node (lf 127005875314855) (lf 1117010363385823276) (lf 127005875314855) (lf 127005875314855)) (node (lf 12618104422856248573974) (lf 134155384815720) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 114852675792886373586534460) (lf 990882084149559332) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 81000834017446539126980612) (lf 6198790635077291409424) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130853293572238) (lf 9298276037806919712880) (lf 130853293572238) (lf 130853293572238)) (node (lf 12987084341976450695200) (lf 990902974870536200) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 3326221) (lf 990889780730953778) (lf 3326221) (lf 3326221))) (node (node (lf 1677910023) (lf 7895963151853741735960) (lf 1677910023) (lf 1677910023)) (node (lf 8120639529) (lf 909808494965243924) (lf 8120639529) (lf 8120639529)) (node (lf 16040943819) (lf 1062926485121630220) (lf 16040943819) (lf 16040943819)) (node (lf 3162439) (lf 120952453644356) (lf 3162439) (lf 3162439))) (node (node (lf 990879889489084564) (lf 1116978477548699676) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 99740291179273090748661770) (lf 1099000916973879352) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8389599349) (lf 81368558567444) (lf 8389599349) (lf 8389599349)) (lf 3375481))) (node (node (node (lf 4630618117) (lf 131952334995500) (lf 4630618117) (lf 4630618117)) (node (lf 31338833158153) (lf 8855419040162426601526) (lf 31338833158153) (lf 31338833158153)) (node (lf 138003542139091) (lf 909808493555515400) (lf 138003542139091) (lf 138003542139091)) (node (lf 1007735) (lf 1062939679261524004) (lf 1007735) (lf 1007735))) (node (node (lf 9731956875) (lf 6715371526736136437776) (lf 9731956875) (lf 9731956875)) (node (lf 16308953267) (lf 122609640030216) (lf 16308953267) (lf 16308953267)) (node (lf 1990891) (lf 666609714691473420) (lf 1990891) (lf 1990891)) (node (lf 3227941) (lf 1062950674377441336) (lf 3227941) (lf 3227941))) (node (node (lf 7896026202252887867526) (lf 963853888912982040) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 11584825526706189451290) (lf 90166329393188) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 110016824881924623227781164) (lf 8117513225325939146764) (lf 110016824881924623227781164) (lf 110016824881924623227781164)) (node (lf 3162451) (lf 129749620686916) (lf 3162451) (lf 3162451))) (node (node (lf 1826977) (lf 9150404808059149271080) (lf 1826977) (lf 1826977)) (node (lf 51132458639373) (lf 122609103093828) (lf 51132458639373) (lf 51132458639373)) (node (lf 16712130791) (lf 1098959680724058132) (lf 16712130791) (lf 16712130791)) (lf 3506559))) (node (node (node (lf 13745036271623) (lf 107214866579514) (lf 13745036271623) (lf 13745036271623)) (node (lf 90068884532266470469812234) (lf 1117010363385823308) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 53332555816989) (lf 91263491948552) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105473) (lf 909818391173873702) (lf 2105473) (lf 2105473))) (node (node (lf 1204243) (lf 1080943082922672144) (lf 1204243) (lf 1204243)) (node (lf 101167016476820) (lf 1004403881369075724) (lf 101167016476820) (lf 101167016476820)) (node (lf 15906676901) (lf 738667311682322444) (lf 15906676901) (lf 15906676901)) (node (lf 3211569) (lf 8707854095871248138296) (lf 3211569) (lf 3211569))) (node (node (lf 3959644179) (lf 6862945485923151052828) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860061) (lf 122606687141926) (lf 68723570860061) (lf 68723570860061)) (node (lf 16175194343) (lf 747678906567671828) (lf 16175194343) (lf 16175194343)) (node (lf 3408225) (lf 8707854105766852788298) (lf 3408225) (lf 3408225))) (node (node (lf 270353) (lf 8855419032465845207080) (lf 270353) (lf 270353)) (node (lf 1695889) (lf 122610311200838) (lf 1695889) (lf 1695889)) (node (lf 13872528070710125199416) (lf 747687702123823140) (lf 13872528070710125199416) (lf 13872528070710125199416)) (lf 1080971122617221136))) (node (node (node (lf 11476787339) (lf 113262784675918) (lf 11476787339) (lf 11476787339)) (node (lf 7315234853) (lf 9298276019115222040654) (lf 7315234853) (lf 7315234853)) (node (lf 139103053766813) (lf 101162049536008) (lf 139103053766813) (lf 139103053766813)) (node (lf 3195139) (lf 93463186538538) (lf 3195139) (lf 3195139))) (node (node (lf 7748434236364146507923) (lf 8855401004873196158992) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669479) (lf 1062972117002059788) (lf 135802102669479) (lf 135802102669479)) (node (lf 66528037642341) (lf 9002812825677532119052) (lf 66528037642341) (lf 66528037642341)) (node (lf 3277117) (lf 990902974870536252) (lf 3277117) (lf 3277117))) (node (node (lf 51131384569877) (lf 837755297698627612) (lf 51131384569877) (lf 51131384569877)) (node (lf 6778626117) (lf 1004423675128807474) (lf 6778626117) (lf 6778626117)) (node (lf 7852679251) (lf 7453286327881157722132) (lf 7852679251) (lf 7852679251)) (lf 3309929)) (node (node (lf 10773096719422698307588) (lf 102261024309292) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 6241804357) (lf 1004423677276291154) (lf 6241804357) (lf 6241804357)) (node (lf 16980598971) (lf 828752495416639524) (lf 16980598971) (lf 16980598971)) (lf 89620667007004))))))
set_option maxRecDepth 524288 in
private def p29982 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1ae40db46a18d6e06da344c6b5036d03ae35080ea80271a2400946878d0e004a341c683002519fe33f80128cf719ec0094439891e10e220ec4910839106e248841a883f124420f43d189260f421e7c493079d0f5624983d4873b0ddc1ce43a186ee0e821cdc377073541ce246849c8937123424d5063892a418a838c1e320ad3eae24a8faaa05f0df4817506f83c2127a804c51520113fc61bd8ff09fe70dec7f94ffd8b2e3ff27f1c37b1fc53efe26a8fbe9fcb0dec7f24fd986ea3f627c8c47f1f210f6e24c83da889b125422643af86f60eba1d4c37b07510e9e1bd83a687eb0df41fa422783ee089a133c1f904cd0ff61be83fc87ef0df41fb4427892e109a164c1fb05910eae1bd83aa875b0dec1d643fb86fa0fea22ac49508a9114624a8450889f12542274453892a114a7c4c37b1f1140a626f8ff49f6f0df48144cf783f233da357c48d093a1d7c3d786af02b63edc0c380b701160372836c14520d71d84355c7a30d5513ce11384f305351d4e3b387528de31e8c37850698ac215e272dc1670335357e6af8e5aa0cf13d42f750658a82150c262506382e23eaa830c65d052a073282fc1fb0bfe17e4164505d8196031c017505b803a12d405a505982620c3282bc48d0ce2127282ac67108de041c81d8feb20a135862fe847f0c650fe61be83f89abf357c6b084111cad357e20484051abd414e0618faea0a307541ab815b0309413e2048f30a09b10442048f32a09705c405f81cc8e9b19a4248904707d21d543ab87b90f5e1d743a6849d03521072824c1d70ed20614359c7110d65411e0b085f707d210e2822c1e902ad410e2ff834c9ab3356470e8d550806387a250c48d094141062af855d098940fe0988308a07b1d843d0c7a30f4140ee24681d708de127248cc31f06420c6448c4e6187660f0469e49bf9bae3cf42038f6c87f3165c1fc4923937e248a4c3d035130e0d544bc4e5b9aca39842038e5a9e1b2ccc605840717a5267e6d58f0d080e3bd21fcc0fd07f1264681d899f08d6264281dc46f08f229a281cc6751fba409c26250379a3232fc2038d12a06b0d841ab8a02a06706e40e081568db71c1436d49bf863a0c5c4df493b837e07240ab492392760c544915031a04a07940e0819ea05f03cc1fd502d892e10ba815c2c9005e09840b78350a053125424b83f4a04f13d4279865c856f07cc15b502583ca055a811c37d01e60fe2810c5ff069d35668108d5707fe3562810c40d080e38ca7eec6751fb9407e1be83f8a03b13ac02a850700ce406e3bf86978eb61a5a80cc81d063a1fda80bc31d0fe940562ff8350a027059c0d04cf78a4e021c1334cef99ee33bc1378d1e99ef0a0c1358cf69f1b0a047c65011899a141a807c299201b159c2b284c49a8f07c4037825e94df29bc8068d290766351a806ca6f201a0ec4696500d876e29be69d8d37077a3492531ca6314de11745334c6398c608cc659500b87720ed479d500983e201d412f471b8eb61c6a353c75b0d4d1aa638286a8a00f329c6588405192d4016332836e893f1234336849e9fa3134401b8fd0a0071344309853ca0033f9c339865c9fff01d412e46e38f521b8a347c68f0a5e14c4535468f941614b4515468d891a1d2c3a7868f0d1a1d7439c849f03560f527fec0fd07f93fee01c838300c63fe634987149fef00e41c14ff5809202d27f9c07d07513fc60b4816507513fbe24b8137005e058c0e64fed891a127c0c18feb8ebe3fa63d786ae9fcf17ec2fc84c4841f117c50440b583ea083a058c0b1002e02d27f2c07d07553f8e03e83ac9fc31c343b2c7670ec93f7e0238f9b005d3f762ae865c834b1254304865c8347068c0dc81a49f8312b47e0853c9fb7133c1024fd989e2015c1c54fd784063f560328fd38d7a1a4e3d586929fa307b414482069f9f01540a080669f9b07b435d82049f9717fc32e462f8cea18ba7e4c24304053f1e33e87129f8b08f413482029f8712b47e0c7830f521daa7dfc1ed007a0a2c10340ab815606340c981cc9f7b0e0c29e8fb98e2e1e1e3ce87868da73ee43694fbb8b9a04f41864fb98f521c4a7dbc1d7036e127435a87b90eb91a96360878f0d493ed635687670f493ece0de81bb053a195c1874fb18a3a131401582669f5f158414e4fad824216e417985dd0dde1ee43cf4fab8bfa114229fc07b015514ee1bd8faa894b14fc252853a9f57149c04383aa9f5336ac16c8d8a9f47181c1a64f9b81de03b40e646c79f461b1a31cc4990ad20f6a31bc6370c9218e2368c131064a055a345c68b0da11c9e3ad87268e573e6c369471f8f521caa33ec67d0e3d3e9e09881cc9f4b1c7c7d1c7a90eed1cce3ca87329f431ea43694f9f826607323a1c5110a1e3a02342c6850e851de627583888d031a043bc46e98d0a1ba2390c6810e413e763958f9b8f521e0a364c7ab0d913e6626f8f3e9f2f1ea43634f958dce1b5e3ce86d68a9f13b42834137826e04ec017454b8a9e12c42a54135827204d40174f93825e04b40174f918bfa05a42284f8f84fe09f41348cf69f1b0a141368e7a9f1706ec0e081a09dab3e2c76483b51da93e2e1dc83bf1d893e260b2816907593b667c48ed907823b127c4c3bb076a3b327c3c3c11dd53e160de81c30341080e0f682029f0721c41f4886e9f0319247bfc167069d3df6327805900b607327bdc1e306dd) (ReplayFast.packedGroup 6 0x15328c7c68120211d4639d8750a31b13742d984bf0a89462e07882c8a3133ed40a251878ad614128c2c51b1fc9460e26e862d0b65460621e83f4a2f301148bc8204a2ff0154033517d8082050c11f912ea2f7162c81151798d7a1a048a0517780aa050c0335175a2d61cf28b9c27f040545c61e5875aa2df1b0c8b6c71b070545ae27586bd0d0245a62b78504a2cf00dc39e5165a14a14128b1c5110d7141d683a86f2a14f133c853873ca2c33f4c033515f8e4219fa451c3191145457628d8fe2a2b71b0c34e80a2a2b313ac1c25157887a3f8a8aac0710145454e37986ad028945462c585b2a29f03f42cb82c8a29b146c2a2514b8f0e14da8a4c31713e9451e2b785388f6f134c3db5145867214446a3514389d601541c5514189d6404289fc58b205d3f6e20684071fb641c289ec6ef0e0d44ee8488202a27307e40fb82988b2b19dc2bc45918b2a164230ec5f50c3944de04981d3030d44d681e85dea267192c32b8578a26316dc091841ea1bf078405c90df094144be0338fd3040944b60ee906ba0d60512895c1730c1211427e2c6631f8902fe05f80c1005d44a60ad85f506813df63268f7d0539449e2dd812b05e5449623a8186a247048c2db841ca2430acc2cd82e4a23f447c124823b1c09447e63f823d189944763b087630f421e4c2ee86430ae5446e25091130deb1bd43b45119826a00bc15e830c9fbf01ec0fc8fdea22301ec059468fa2221a3c513511783ae057422f8feaa1ff0c6c87f511593e6444e18d81210b720bca888c68f153614cc533510f8ec21bc4176510d8b6e440c3d287650ea612840d4841ca21733dc0fc8455010605b413384c1005d442609e8426a0d741ac250510788ba2452882c5f31f99440e2db85d8a203048409189eca1ff048487850fd82c6066a7afca6f0f363ca41e08f5ea1f703ec07b81cca1f314c42968a30a1ef11c4239845b133543d649b852d1265404e809853112b5404e299852f128505960d0901302ca099a879c3df0a7543c6334909783ba425a877c015003e02ca876c167039943ae0b38350a1a704ac86950e982ce4082873c0cb04420a7286bc56921ad43961f290e39fda033c2b48cf707b5248e0eb8922a1c3052435686f28df31be40c250df87a6437639d87629f8b41cc7e2861a9f9b198c7e650dba0ba0a7286cc37d06f6113a86bc0cf053943560b3819ea1a716ec17850d18c96193486646f98d621be2359c6b30c35433e340876aa197085c14c82970cae432a866c217053a432e0e3830e9fdb033c7f650c9813e431e34f871ca18b1a0438a50c384220952860cfc520e542b60eb8107215a40ea85fc107030542f63ab875ea1771d2c3ae84a0858b0884162802ea173030c06e50b7814e42d60548fee8687056c1a150b382c60594017434386be0d0a858c167202942be25090ada0d6052a855c0a30a7a1e3634f878c8b8b171432e50a98c060d3c2c8c5910cb9429e28390a58d021af2851c60706a142860ad8357030d427e3298350868717d41a1509d83c619c42504f9f892e3e7a84dc111021600ba84cc217061e071c7d75097894241ac0a450958d021e12849c297053a159413350918d8a1c72847c1e9210642360e38156a11717dc1c8843aa11304d418750878c121152842c48b08a5420e0f480dc8f6b011c05642c78c0605ac16383528d671acc3da508182d2114a83fc1b120fb155c1e9507b82e61824229507983ae41ca83bc70d20eb1d94250504b81860a6a823c0c31fed40e67f090729ff719c47fd502b80fa02ca7f5c1871fd641ca805c5fd08a53ffe2a690689ff70c747bd4ff78ac20a6a7f6c56905353f762f984389fb71d843a7841c9f9b41cc30e8fc58f1e1d7a7dec76520e13ec636d86b69f5b1dbc3ae49238cc611d483949198df2198c23a876520e51efe2b082988df71bec3b446af83ae1aba3dec1f720711eee0fd902a8f73135c7e640ab808e02aa3dbc3731f7913ce0fb84f28e9b16dc3a647af83ae3fb23d6c3731ff51276334849c8f5707e47d847a986363eb23d1c49520951e7624790468f370eec80545fb8bf63f723cac91912451de61b98ff68ecf14547ff475b86ea1de239ec1ed1fb51c462678fc483ff07b40ff425b83e2096a12fc1f104bd09760f8825c87470ddc1d1438586ea0e121c5c375071508560f78214842707bc109439f86ee0e7a102c1ed040908060f68200840f07b410342b983e60ae21c1c37307050e1e1ba838687130dd41c4438d86ea0e321f7c37907dd10ee247843a87a7124c1e941b78e2206da387c7110e1d1bee38886fa8deb1c4437a46b18ece1ac239ac7670e691c163b3873c8d5b1d9c35640138e0a004a381c7050e051b1638286c48d3f1c1434f46998e0a1a62376c7050dd91a1e3ad86868d3b1d6c34e47938f2a1e4a39dc7950e7503ae3d180ea8e931e8c3a4474f8f461d3a3c7c7af0f591d5e3d787568e8f1ebc3a347318f5e1cc23b7c7b90edd1a263dc86888eab1ee43aa474b8f721d2a39bc7b90e6d1bde3dc86f68ddf1ee437747758f1e1e6a37fc78f0dfd1cb63ce872c8dc31e74370469b8f3a1a6a36fc7ab0dbd1ae63d486b88cf71ea433d473f8f521cfa323c7bb0c8d1dce3df86468ee31ef4323476f8f6e191a256c77109591db63b784ac8ed71db425646b98ed612b235bc77509591ad63b984ac836f)) (q (ReplayFast.packedGroup 6 0x1b0c35f869d0f0e028c29e81772157183424244fb89f61ae25d5c4ed17553f2624a849909060f940bb80d10149240e48183e911fd307e1da8bce9837133c7e44c0f80aa2f92605c5b90edd300e28e8266968313ac5a04bf3967a2d642028b4895f70ed41c1499b933628265048afb16662ca42058b1897af13ac58e4bcb82a640b25ccc4eb17ad2bee57d8a09173245045e5840b18152f2e57d8a0907fe2e625d8c2d7171d2eae029823704252e668a08bd308022f0a5b6c4eb17752d468a08bfe95f7282460b914117fe10145e34a8383da07cc5a682d116fd29e62758bde94130a2c53c8a8315f62f1c1da8a08965b1c7c3898382941347f45ff8b2d092e125450483e9140d2cb616e8b4d050e2eba57dca8300e247f41dc8afb099a00fc1ff83830e3a1a7c53980a305ba2d241438baa94e712542328a7295f70ee48fe808b037e071424a8bc30866298423781a113192b1e01f80a30d3e1c741c14a858a3a151a541d1fd17da2fc41ff8bbe94f347f45948b2507fe2c62539c46f14c1265626d91bc91fb125424c8ff291f3067c058428b91fa125c1458141085e17ac47c48fd979623f460f498ba07a1772145c98b18060a2c539498b8516303c5e59141081a2cb24a8c4b104cd23f6208840513162cb2145cbcb092a120c1458afb03322654596428b892a120c24089511796134c1458bf30a1e14a4038803f11fa0a345d84a778caa193c24a863109012956257919092a32954601914123fa25445964a5594ee295460f4a7798362974539cc0f07fe2f2a52ec62d14bd29562028bca9337022c487c1bf038a1254900428b8516300c453c497092a12641d483a7004e12fc1fe428b892a12641458ff315f50a2e0df81c501160a2c0d091f318360a2c607890f114e12545d8861703020fa44cd490fa3e6243c145ca55165a47cc1458a5f0caa193c16e8630851729645b6806f23e6306c288849516a21354145803d14ba29cc24188fd8c1a306c0bb88fd215529ce60d828b14ba297e24a848094bb2ec460d808b0caa193c0df81c5181e18d40d08617030225ea52cc4950932021c29383ae94ab101c5e5498ba282300a4abc60d090123f660d8bcb11fa0ecc5f94951983e10445e54949892e12548fc490f8caa193c31a4469921e11a44a7847512a111a622f846912ad24fe2d6842e914f229c47ccb9906d22ec2453c94907c6125c24a8499114e29d45408a5b07222fcc47e8bca914f229c47c84990626125c24a81e113162954539845b02a62cb424b8499085a415c5e5893f14f1262e453831314ba054c24a849714b223e40f08b2d085a2f2c52f84591315297647c81e10626125c24a8153085a2cb45e588fd17e60e441d88a851317415c49fc4110cd244d247ec49509323fcc8f98afb0782306a47cc499092e125447788f9127e23f24a4c49907ca229c4a48313092e12544c58a59150219b40a9842d165a2f2c542846b0822177c81e849a9317125c24a8499131629d449f8a5a9317262c5968bcb132b10442038c1f23fa300a4c5c9490cda297422c8499092a3fcc5f989950722022c0808497181e066453b898a932b022c08084970932295422d8c0f0332265453bc15d0f5d29760e581bf01b9253634d86949293125c24a849914ee2974541893f87222fcc7f991f315f6306c1e08bca914f24fc57d88a7158d24fe24c8497129212544a68ff3127e0e445f948a78116072c24b81bf01ba035445351ef897e15328a0c497092a47fa579caf300722a8a581c5ef20592bce57d91fb23de2bec266864f0cb2480c5698af3205a17442f7914105ba1e0456b86c504092bce9018ad3092e12548fa8ad705ba043458183f7080a2bca901c411080e2c0c57991fd8b163eda8fac2050d861a5c8fa51efa3f6133424b81bf038a12548fe8ad7040a1b0c35e871b0d020e0c8a085d123e610bc8f7815315ee48060cd8482a3ff03cc1fb51fd85ae0b645698411160547ee1248aa2a3f30df47fe51f7855201928fac141154645fc57551f3892a12648f8c51b074d45068a08aeaa3df0ec41df8aeea3db2844505845d141147ae331861ea3d318240b983508b07160c2fa82b8a3cf07dc0fa8250a20f1234236859f093a40f42ec490f921e441c4884fcb8cea3f2a8f2c329061d478e8628504a3c343ec80f5169849245a28efc0570425456e26c828722b6081a8eec5fd0899476e28e8548a3b3146c1d551d78a4e0eb28eac141085d474e0aa814f0399474624081690915473e240848b239b05a422a439f80e2143c1cf51cb89d601541c44d478a2209e46a351c985ee089a8e3c5ff0c61471627585068d931b2433f439f87760e7a8e1c3c1070547062d88630a37f02140438350a213173488451bd808a081a8ddc03d006e30aa8d8c0e9057246c410346cb84260ac437086caa373009c05951b78d921af28dac027015d46ce15b91b18dc61aea526c3b30a1e14f2007c00f05711e9e38787a68ddb2934527845f13111ade15c86ed0d6d46be37186fca35b0d9450251ab896212fc2d951a98bde17544c351a7803e02ba8d2c019004e02b2897c053045a44ba8d1c5110a7a0d7c80451a180ca406c282519f8eee14128cec4eb0a09425628290950a71466e2c5901ea3330c5c469516fa2de08128cbc199015946562cd82e29f6314547d89008a32710ac80f51918972) (ReplayFast.packedGroup 6 0x47f45ed439789d60e5c30a914113fa2f6c2028be8952f1c5c3c385348a0f0664241439789d60e5c4a48507152e0e5c16a8614953b291431a4a9789d60e5c4a48be916da10145ed4a958c9e19642f78497020224ec2174a83848208121cbc39717ae24ec3278659205a17bc27591fd0a0f2f6c2038b6c872f072432c830d09da13ac5c584a309ca040434a8b4104820e5c0a08ab7006e0814361869716be019c0278257044d0e5e2758b8b02021a545a08241007a2bac53f8507072e2a0c0228b6c9507128c10286c30e362db4251849509320e0c1d98ff3173129fe32784970cb229e62f7842e94ef090c8b34a718426298e7cb869094a712fc259854c948b18541ae91410a0e2d2452e8b3d07fe2d32509c2d5166927f62f58bca8f331a64394450785161e644fe85d1099e2db411e85070f021b141008a0984f62e8a4fec7990ba200f4145849515e6457411e8045099e081436186bd0e361a041c18507173229741d88a788f331e643768bbb05162ad401b84cf040a1b0c34b902d1f9e2ad23ccc6ed0516133c30a9141007a12540228af3040a457436186970e360e0c52e879907fe2f7c816814122fe2b0a3cccbff07622fb2376c23d051518561ae803d05162b4c583861516621e642678b19008a27f438a86810e3a1b1426e86ed0e222c2a4fec49522ba2c841c183b114ba2ca23ccc35d16322ccc24a8497080a2c941be8ffd05c91bb62678bd70a3a08f48c385488d6b125424c807d075d18561ae8b07007a2b4c1458b19092a126430a8ff316411856267804507660e0c38e86c5047a45ca1aec69505160d7430a86ed0f322cc458c84cd23fa2c945eb849509323fcc590850f07660de41698b0f03e6161435a871b0ef22a9a3cccb19099a47f4592837909c22f5c814862d05a608a42a5854d161e15ac28681f30b0a433c28246ed8d2a18543768799166240a4196832f20591e662948a7706b91bb614586950c2a0d7432786590bde2ccc58985d5092a12647f98b210dda2cc459986550c9e125424c8b150c62184c53f8a97072229c2376cb331626175424a902904520b8c4a48b250afe12042658bd70c1a168c3cc918f16311a561ae86150c2f066424a84828c2b00f456982d715be0da4571443383e213248b1435d8caa193c1ae863508660d7434a82dd0c2a308c60b8617176d185637686110c2a2ed2376cc130c262eba34ac43306ba196c32785790516196416e82d70bde1a542b78c23173a17541538a308d2b1bb424a8a950d2a2a6a376cc13182e2e542b785d5153d1a5622d8a6288672ca41ae8b31007a2b4c145865b0caa193c24a84991fe62c841db86350af215bc531435d807a19540df81c5092a0d745698b2900924574590869505a62c3c1a7819f162a02cc8fe807b164a2c2c219833904d627f234ac03d06ba2ccc5698049165219540df81c5033e2c54059807b16160d4450486ed161d0d7616e835c8a072bcc573435d8c9e1954319835d0a06137c24a86950a9a47b428e840b176e09ac5b9435d8a060a2c32a864f038a19645d782dd05a20b5c3198c17069e17bc5ca85d5148a283c1ae8a708a07137c14586550c9e284c1bb8a5315ee29e4541902905ba0b4416b82290c66305c5bf8b950a96153426585810baa15ac28690cf0a05294e16e86550c9e18cc50983b10d2b137c2a6851d0d29284e8f9828b0caa193c32c849517e22ea416e82d70c662fec2f78b8f0c2a175454e845b152d2826599828b0caa193c0df81c50cb20b2c0cf8b1506a246a458946ed8caa193c0df81c5092a185419c819f0c661bb24cdc0e90b0a1ada34ac1c50caa0d44145864f0cb22d9c5e38ba305ba0b4416b8bd30bde18cc5bb8b870c2a0ce42ea8a52807b1a5401e4903a18a404234aca590cb6072c14d439789d62f9201ec28b092a28244cd8695007a0e5c13e87ab0d861a744818bf7090601c40bb8c1f0145240e14584cf007a09f43d586bd0d0208f42b7890317321412481c3bb0a1e01c48c8439785161eac361871b007a133c8a0849514ba120c0bb839715f62fb42028bfa872f1eac35d827d007a133c0f6849509322efc5e18b6d17a62e8c1bb80710afe1ae48ad83970726284a3d5c03d099e09f411e82028d2b1a5401f803315691a56504899b12061eac59c8bf700e24504603828b0d2a022c0e58497037e125456580dd0492035446383e911911a5624a82291596035460780650d2a1a6c8de809a96730a045da47ab9f92166c4cd914117621eac1408b388f5719540e286590096137c05a82d1069e16643d5828104da2d8a3d5c65b03961eac10d829c97e703441f24bb193362fcc82883b517612fce4cd8bf320a32cf45d1836905ae2e1a5f9c99b17e62ec65a28ba906d22ec25f9ca0913360a2c7e484cb0b36450422b8a0b03c619c4839875f1fd22fcc504807114be266c22b81c505a240844fc8afb20a2451a7e4c99b1412196c3278fc90af229745ac8bb705ae0da45cf5147a18e028a7e4ca091336240c8a391f51f9229745fd51f585022edc16e8b389f9347d41da8fc8a3eb29745e94fc98516133457d871d0d3e3f228a3cb5505ba308a481c99b14120a2c32d864f0a5215e448183bb0a1e01c42648495050a451c3c5869d23e9240e8a0808b0396125c0df849517da15bc06e8abb01aa240a8fac0a3237b05dc2415191892a))) (q (q (ReplayFast.packedGroup 6 0x37aa8bbc20b18b545d668b83b31a25378e2b784b1141a082c2718de3217716c485d516ba2d6386c1dd8cd4a2d70f041d98cd89bc7382c1e083b319a64514707457198b615c46f184e11c2a09ac6fa91238522094a847c3b51a3d15c662d85711bc537ee03d80ae8ae3082c2cd8e15065e0c8c19685b1059e42ec6fd8571211e3f24129508f84a60c4c10882911bea0ce4501892713ce444c2dc8ffd8dde3ff26f1cc5b0416138a6f0c1b90386037262fcf431ece0ed46a74c5b98be448c2b79169046609248628c5b050609bc6ef82911bd5316e6278c5b096216c48478fb71bc20ecc8b58de298b7194c3268631145e184c62d5169896226d44e59051050609bc7058deb07662c2c8b58e0ea247317c8918c5f1c2a131c8b4826b1bea0a446f384ed1c4631645d591731f2e0aa48cf51738072298e0298bab14c601928b4c6530c9a47048b4516b8ca60f5c8df83aaa2d3317c70a86531372451c1ac89a9069e0b3c62f84e2a2cf079c0cd50c585422832631c9e51369317e329864d09c218c4862856f18be0a0c6314c5fa18a15bc329864d09c218c48b3826f13ca08cc1248c5f0522319a4f2c9cb0a6627928b3c56f136a092450682d71906138425883b30782459c8b48411197d45a68a28c86a2cf3484782914587ae3f92862c6530c9a138431890c5228a441e1539106a2c73bcc894d1291e314316329864d09c218c48a2916318c73edc8628c62a2c74514329864d09c218c48adc2ad0ca626e41ac89a9228e0b2c1a7514793720d644d481672059451677984e11e320b5c894c4111b51449637182b8a247092462c5107854244161b189e4a1bb160407282b8a18b0b2c7e450bb8ca63edc51782cf215f0d3c1b2816712ed42868f18382a11f3edc1678fc8a1171c4c7cb8baaa0a34144141828119c1414666982851c293f3e0618c6583ce03724fec0e513f9318e32984e105960d3c0b3902d046609246318c650ade3f3a816c9b906ca25727fec79f0bb13f3e3098a2e9f93194c148834c9f6f28bc1ac8a00933712cc25782f723920084164437986f2266a7d8c58523613e468fe91e09efb0ddc7d84f7b83ba42ba162c1fb05892ade22c8ab69e1b19848834c23899245a260fc4d322d5306e22e91049827075c8924b3983ae2ce2556c45f1559303e0208204949b134c5264bf184ee45125f2c0cb1ef92e8e0b0908a893b123424e427989b62e8a12ec27904b92f5e01b8c1a94e711e45394bb7826247925dac04523752ec61af91288ecf07c43b34ba98ce23dea34ac1010d292e9624a8f90974701141c14b99899a1de25cacc79076631da5c7c56f13692e2e88f8239048e315a12ec06f0a2209725c1c43d07592dfe22c9070950713340228a8296e716e41784b6d80f601dc14d4b63a0e643741ea4b61804e006406d819701592d7e122911e87a302e41e84b5d83ce03040e64b59881610446e94b5589da084a5a0c1db02892ce622f907292ab078c0ed8954966b2cd41de83b31dfd2cd677783b71dd52cce293808708fe0eb2592c0b90aae0f52587c085088a0eb2585c07b04cd2bee15d834f03820c2256fc1e5211e02a40538f9302ad2ab60ae8aac956f1e7485e9056955b075c0c34aab83aa428254ac2a7055e237252cc6692205284e5fd8a5916e527f62c082b6927719a40ee90bb22451ad635a89fd179e24ec52249fd8d6a284c59e839715f62ad235ac6b513fa2a541208aaa952b284c35a8aeb099a24ec01e8a4515ae2bfc022917493fb1ad454a89fd15bd2aae4fe8a1315ad27f649d803c8d6b2bac35a893b099a0d7430a8a45228227f46038b491722011412091748d6b284c35a8aeb099a24ec30a8a4513fa0b545aa8b9d17060114120858501d208148bc831923651ad635a8a9593fa297649d86148d6b1ad4123824915611ad635a8a1392760d7235acaeb1276185435a8039008a2aaa35ac3ff099a0dd41cb86b514ba19f454a86b903da07cc5094a95872e0fac2c2838b00aa0b545564a5d892a1aec102850716991ad6266850d0a1e1ad48ba8b4492772c2c8fe8a950082133c575849712762f0c55a840304862adc5e386c314ba1a5c2f591d522fd24ee8fe8041099e125c2038abf1276090c55b85eb0d8610bc34b8fce96172a540208aeb072e125c24a8499161e2f4c2048bc307ee3edc06f80270af612fc1d78bbf16162ad2587ca95008204045758397092e125424c84111e1a0fdc7db80df004e15ec25f83af17f62b3c585c4cf03da0dd402a8ab70d7619f433d86b90732472a54acb0f16162a5459e8acb88222d6254ac101092e125454a8b2508223c345658b60964b125c24a8b5d17862b2e12683f71f6e008425d8aca96172c3c57591fd17862d24266804305b224ee5c88101157e24ec5854b0f95d6101c2018409167a2f4c5e382d914bb2c3c2648a5d179d2c3e55a8035020224ec5c38b0ba05a092c0a185d120392bde39386c295e700d48bb4a798c9e125c32c893b14f12bae5798bdb15ee2fa42048aea95f700dc267916904fe1e043628c1a95ef2bdc30a89fd17160da45d24af795e62f6c2038bba95e72bcc8fe8be895e72bcc2088bba95e7450430a4aeb807a2bac30a849522822f6c5dd83ff0a0e2f7a571d18707c92b4e2f5842e872f0e5c5b64acb844e0c94193842e956f090c102439789d60e5c208840717d2) (ReplayFast.packedGroup 6 0x3dc8838533029626d45068239047a069c31a8932834f289c0d38fcf12ed069e33881e308e641cc3b4870f1ff60d940d38a2e97630754538c3652009052e156910701ee26cc857814b236218d60f490b8829742e40f1866f0376079c4ae847320e61d7437b895d0c6a06a40a546358cae0c4c18b91a9061a06a415982bb13722ec44d4418ba27609e207bc0f70a66062c134827f04f6131c73d829100f6394c11582a70166011c6478da92416014c8be418ba20e03dc061853304d209fc13d84b503ce029c0548fe10152079c06180d1096a12cc25886530cb639ec1488b0b1ca643b40b3822b069e03d43dd804f1df2323c278803714e103de29980f7047a08e40c582ad144e078c33881a78ca6193431886350b3616ac22b8a2d226a12720c5c53301ee08ac11c9107055a289c33881e3145e12d40c5897706ca11d481c836e8317030c33881e3145e196c0f380a701523f8486289f308e241cc3b087690de21c3c8938ba9143a3edc09b90ec81ef441c4da81a90ad226b44d9808b0ca615444dc80f712ba40b4491875d0ebe1cdc7f48aad182626c40d8815907a60e3c84240f78ad226b40f180c30cde022c25a84b30962194c32d81e7014e02a48578fe50a5a11c4839875f0e620f1c1c889b102d211540e680f7026e407a0c4c189034e062a7f0c65b026a43b40e6909302c6088401741a98ca619348e0414b92ba451c8168fe11245051e0a581a9028d48760d78184a43709ec13f827d1a3d4866329865b0c9a195c7139060a20f47ec88389b50556237a90bc0010705485618c89bc96ab3e5c5aa52078542391e190892098ff016c1134c5d9c8e31fc1198c5c9c8f09241188e46a2470a848915205a40a481a909c07d015d4846152890699c3388c67083b51c6147ee15391faa41f0fa449d520d82e60d4a905c9e113962ea433881e30e1a1d942359072814b02947188e23076238ea624cc490466315a7fccff900d5389e02d8e26a41314bc29889cea40f37d41368ce0a323031c8c846c789da2eac3638504a40b0a141378cd0a27b19ac0ed913ca40716e478652019f5a27828fdc2a505422332531c03514c529c65388064a3eb36d45ac8dda9f873f0c29b51ed8cd247960ee84a0a33f43b4054919ea1f343e450751e387661de28f0c6cf0e4e3f62713c2fd044d386670c83b31c4d44f6889913d06dd46fe18c8924a377193432b85af0bdd46ce0ed8faca3630ab448b51a9855a269a8cfc1c71f26464603d8296a31f079c4ba5179855e228288ac211042e44528bbc1e31f5941de0e380dca03741c47f0cfe117513eb633890771751394680d80649c130ab44db4e058ad20f9257dc2af11c11c6e2fb8fac8ae30abc47145338a661c6c2b88e050506384c1378283050a193425886530cae13842f78ebd1a3a39e458582911ca208bc153825522460c6457d89bc9c0b14cc38d85711c12381470950bb827a085c1874e0586d238125dbc217176d382632686530cae138431885ef1c1228bc51690bb1d7a0c7c10589b4a177184c1b48ee49c13382410591469c1314b410590ae8ae315c42708e130506382427090bb1c2538262b8917722f213847108e13050616c47048cdea2f315c48bb84e11c260a0c71084b1228a38bc1d985b1142145de8bc9176a30f0abc46b517989c2384c296828304a6194c1b2835912da45e44fc517789c2384c2968283215d15c62b884e2a2d316e42ee40a5814a387c1db8e1a814b0ecc1de8e2c8143029400180a0a2b70b340cd4e4b8072392a8a3c2ad1371441e15782ad117942be15689aa8ae3194c3268631041615c2725c0651ff21de2724d03d094138261e08a108ae30b5c2b882831c1115c616b86530ae2382678b8ef118b710446d34791937214b44d5471b8a663c543c8871b06d23b8a3c8c4e11c7d1c6e299871b041638fa2b9c5730bba1e843c849e581860a5a38dc6530c9a18c42998f15220e1c6a4f1c3f908a91c6e2998f150e3638fa3c9c7630f2615ca38dc6530c9a18c42b8d15b145e3edc16590ae8a6715c462d856f1c120a0c137853309c237fc6f58247052209448b4453398b615c470486530c9a18c432b864d0bde09bc141856f098e278c4f2825504520a446338e7d1cde17542858a9f0efe14cc38d8b9893cb278c137828322ee39a24f1c6570c9a17bc13782830ade279412389e306320c842ea89bd124239f40988291061d279613782830ade39a41488e4504662792704c56f1c1213847248dff1c96094432985b1145e3edc1b2829121d625da725c4e11c92447c4da4e4989c2091c4da82510b5e28b418c821713e538262b7864d0ca6195c31885ef145e28b472483691f6e184c1b28e0912ee082c87589b5052208cc7254e498ade39244da820b1c2e17546ff4e49848e092463a4c5b8ae2316c2708e4898b7316c2b88e490416451a8bbc29104a9451e8a3826b0ca6193431882a7220a091c8bb82911cd9451e32b864d0bde3c6475f85d5048e082c891c2a713c5316e2b88c5b1c9338541b48e0698b7082c32b864d09c217bc329863118b6448c8a39177136a0da41578e491d9a45cc6405179852243aa8bbc233048e39228a3c4e10cae19342f78c5b0ca618c41488351228e091c1248c80a2473edc1568de393720d644d44c5b9e323afc2ea8247136d15c662d85711bc60a0c13791772246)) (q (ReplayFast.packedGroup 6 0x3dc88380c30ad227544e5854b13c2137429484b7096a194c32d864d168207a485c808b1c8e2aac4b24e478ce2078c32d836108e641cc3af87691fd21c3c0c38ba902b23e9c90a4b418542278433881e30ca619345a0920109420d84140875f0c662594398845713bf35841e3839113bd2d0632686570626391c2f7912293c724ac09280f709be13743268657136a289c0f1867113c617bc1898429085a287449981230942425c3b0823b04921aac7208e2108222d024f1c92b0ad2285c5138125136a441c06180f709be137429484b7096a12c4329865b0c9a28b418f911f0a9628348c781e92172022c8a289e312ee2aae05480a70c663e4c0c881cc93c719c40f1865308e641cc3af8fe90e622aac1e38a01072228940b98f9f13c640828c7c9b5145a0c7c329864d12660cd48d98633231e022c85c8de103ce25dc1ab8a01233f0aec810518f88ae078c33884a10ebe1cc43b086ab078e0e445128d6112ee041c5a090b7835e1eba830ce2104763262495c2a7024a0ab4337892b220e03dc26f84dd0c9a195c4d981e3215e41848d890b70bde10a418989af0fd6048c3b086ab0de22d0408082e5064e0acc86989a6a0c315a44f2853b135a030c25b84b50962196c0f490b923222c2c8cf808b0a5212cc329895d016611cc00c90730ebe1cc41e3839120c226c285bc2a7024a382488380f709ba15a415689ad136642bc2a581e31256137c29486530c9a46c419087eb1f5a1d843af86f10e6218cc22b90b712ba079c6b090b91362022c1c883c6a16f0a9c70491b106420ab4329865706ae26a485b82e1069e0cd40e08310a16f0acc15d89a70d2704845b94103820619fe03286930cfd41860b984551f3e407a7f0c2b316e524ae09291070ad203dc26e84af0ca6193432b82911fc217bc189854b054e0ab433790af135a26cc8bb892b0c6642e490c808b032242dc4ae4fe1824a441c148856901ee137429484b7096a194c32d864d0cae0a9c156866f1c1226b44d9854b215e3f848d881e92172022c85b895d0152029c7c986330322418285bc1e30a5211cc839875f1fd21cc455583c713520e448f489b09fc3078c329864d064246cc3f586330ebe115c398892b2172022c1e38391136247a46b08fe0925706e40f3892a9fc325741ab89a8925725741ab835113510e4e229844d02da407a1b6c0a9014e3f821b5c4570c6504962b4812507c90a5615288e6824b03dc26f8257065e24ac09280f709be094c10c8295042e137c129821104ae0c4c1968393206a42dc1b0836b06da268c4ce911b122542de8bb8953227a2a6283ac66912a940d649c8a4112fa0d848d9495583ba446a495c2a702491fae33684a08e0f04840a245738cce15ca1c9c1e721720e4c21741259c0a03dc09284df04ae0cbc513867109be094c10b82910422095c189856909ba14a4516854b0e0e42e4196808b206a24ca092c0f709be094c10b829104ae15a419781248fcf41d48934393896e12d485b41258cde152c26f82530422095c18984dd0a52131c38390b901160cb43378313024a28a449a895513ea128409087610d561bc45a082ed02020acc17241258cde194c3268551231e1f9c3f58925125624c449485b90926078c8bb84a103521d843ae875f09f218cc37887a10ede1cc422b82f305de17642be83c7024a0cf41c986b6a31f194c326903513e2282c2dc812122261bcc37786ad0e6a1e7c5a085d90c66115c20883c8a06b076c329864d09421d843af86330de21cc422b911313d227ac1e3839113de11fc8f4896920aa279a383c1b903d2079c8c78707145225e48bb90152069463e498890d22ee0d5c80a89268e0f079c0dc81cf2442463c4f891130dde1c1c1b78357202a27fa910d17709421d8480a86f1222625a41ab89e6a18b0d944fb4533890618ca07bc4b70a66431407b521f80aa3946728919ca4373e6c09f4793868a0732382c5b9063617720d4c66d0f26128207bc4b701ee14cc0fe82570e0a06a41968932835312dc07b853303fa095c19781a8a1c3449c2148a1c835312dc07b8705144e077429981fd04a60844516821713e6444c3798765035212742368a2e8e0b12dc29981fd01ee095c19784b701ee14cc38281fd04ae43841968930a1c3095c12981e3042e0c4c19681a9126a249490189368e0b12dc29981fd01ee095c19781db096e14cc0fe80f704ae0c4c12982110e0a486c514821721c227c290dc1fd04a6095c0ed866f0626084411484c70aa23dec84b8217094201040d981210246047c3b0820313ea06a43d086bb0ad227dc33e913b0b3e3c341c584e90bbd1c1625b8533006e381406880f70452131c10186c30d2e019402a805103fa094c1088551243628a42b48217142a27c488987050de5486e25b8533006e381406880f70452131c10186c30d2e019402a805103b619bc0fe82530422154410b8569227712843b0875d0de21cdc1ea913b1431482e33890969db33b646878d030766341a8efc17302d60fea8e0c03717ae01547ea514b8d2e01927dac1491f6a1762870d113024243828a3c13d061d44ee88989eaa26b011410248d9855e2362862c26904fe09ec07b81fd04a60a4473d418b808a062a81cd14b0d7d40b627891de8e0b1c141ea4ffb8c6228ba609c2b3069d069e15788d282973d8c6a583b51e7d03de07b85332436) (ReplayFast.packedGroup 6 0x449c108832f04a91f2e17685650ace03dc3268657034e15f43e583130f9b169c2f747cb81ee159c2b2857d03ba1fac3b082af11b6169c2ef457d855e1f2a1e7c42901750bb65128293842e0cac12a40bb81760a4c88080bd03ba19b42468a25045215942b3856901ee15443f5906b0ec21d7437882ed143e27d441e82af22ee16ec869857b22761dbc072833d224a1a42176c0bb03ba1fac3b087a10526440433680bd212e289411485690aa20bb4068913b0d223e5c1e78955175645a21e7c1dd249627b2176c1dd0fd61d843d0866d017a492c1e740bb852602ec05ec321229102ee0ee87eb0ec21bc42a88569144a08a41498419079e18ec06180bb0cda15942b380f70cae02f442489f5107a45dc090906b02020bb44f2824f14c60824161826105c604dc2c5842685db084427f82ed14060acc1ac87cd05c502f60ee87eb0ec21bc43ae85510ad22894114829308320f3c31d80c3017619b42b2856701ee211441789eb098a15f405e89e4879f2bec0d3831b079d20ae5aa8690817715442b48a2504520a4c20c8313079e03440ee866d0fd61d843d080bb1432040c4f540bb8aa215a451282290526106418983cf01ee20ac4f281dd0fd61d7406180d10cda12342b285670ca62364423884313ea20f47d6812120d6425c01a8a6305860d3c0ac81670d1202ec4bc4a63930e2c2c63248d98aa215a451282290526106418983cf01ee20ac4f281dd0fd61d843d086f10eba18ec06180d10cda15942b388d9098a02f4081c12121fe25545319168817b07747d6873701a212343298829105a2c9483590f1006a3f24161834f02b2059c3448969017702f405d81029f93279c585835701ba079c4b44b258aa2195c0d9811b07a6109c1f889ef072227a246cc6530cae0df4015882f084e424c09081c118262dca415c1dd0fd61d8437883130cda15942b38211049a3eb42be89f5107a048417684ff20d60acc501810106b20b943e6c5a9146115f60ee8fad042205042b085650ca61934415911309fe279c1ac89f70a2716a492844ff85863f221e7c1dd0cda123457d88d9034e16e487f81210fd6255483587610eba07bc4f18053006a1e8439b876f164a0f3c03291690bb215f428987cd0d2213fc27c86b88527289410b80f70cae4934865830b03f20a4c927c2bf057640340159092a49b0c8c5125247827a0c44884919583f60df42cb84c4a2770774880909720d600d4032805100aa014c89d4845a18625523f4c7e90fda131241ec8451092131241dc83b107a1312415d195201a20ac4aa87e8a32b1fb44aa882ea0db06440594ffb857e0c32512c561144a15942b480f720da285c4da8a27092610ac2a48a1d1ff610b45164ffb83c619c4329864d0aa216dc18f917709421d843ae87a10ede440c2cd860f1ff541b68368a248bbf16ec09586530cae1d3c37885dea0db0ab42b090af01ee15942a489b3248e19bc0f1846b20e61d843d0842b135e41b421689b6a0db19bc32b906d06260c648d482bf20b141b62db81e30ca619348818f0d0b3618c44dc4fa783ba48647d38760944b1584883863b018603dc8ca8a25249e21044998a27201a493492989f2a0770774083906d2075494e0908671063a077488384a1212e41ac3b082310202041c37885a705da25dc15981e701ba02a405a82e4944b46542b0924f126628b4513866b0642077451289f31f4e1d848388fb788d62832512c5611266289c516832101ee441c31d8841201a10bc2b085650ca6193432b813d2212165c1f8858b0622289422c901b1f923edc928c5490c61493e15691958ac203dc4da89171366491c8ca924f249a46a2927c561136a076c33780f7248e441c06185650ca6193418b81211f5a41ac080810712ba169c0f380dd0152152405a863105ca0b0c6f1524d8c9a195c2d383270bdd492e091893b220610248355195936615844da866f122e076c3f587610de21e84704919501ee1d743aa9247249610ba8cac9170642076c19a89a7024216e48358b730bb204041599194a497195c09e910907ce165c1f8831113623f2422c89a9087317dc0b08438a4930844893463b83f207dc4f245df883a434c1f382b30b31176e2ef863b0bb51f2e3e787cb0989491e4098815201949162b28b8b81ee15225afcb5f171548f6331923ca4870a0c14083c8a4830cb41058256a47f0d642fa859f0c3548f6238849aa47711ac2368a10955b075c82b875f01323fa4556523987ce115291bd01f08a948d60ee846b08224852919c45524630704213522f83ba048490a522d86c645da860d0c10c3948ae19091b2845708f41158c60a453315411e8caca40b0d944ba4de5849208c411d8de49f1f3e3c90252278e160dba912c1070311488e867919ca3770cbc8dd508188fe42028c4d1890bb148861898256a43319a42505215a0da415a07bc56101ed47ae15d8fbaa36304f41885191a18247aa8c7c12b083941268c890929f4f048435587a1029209248b44a6394c641aa5a0d04920e51e6602a91430f320192555c78f23d5278e8f0902c93bf198c236907293ab0a94455492b86420c5c52144b788ea0d9480d4125863245a207bc92b024a15a407b84dd0a52193432b89e3054227544f081e30ce2152c4e584b7224617bc18984a122ee11ac3af836105021cc44ef8964896f278c15081251256)))) (q (q (q (ReplayFast.packedGroup 6 0x481c07b81dd052a030c068908f03ce03747fa890916be4802847c1dd24321d7c39887610f42481c33490350242446c87f8fa722d241ac8b99201139625940bf924286233f2414a83110fb93e361378dea862303dc2b0836b057e02ec329864d06223fd47c6903d8b5218c27c6d22b050609ec8828c59049238fa188c0c30cae03740dd8311052233be7c68cee9eff11cc3d74b7385863dfa484c0bb01ee0a0c13d836b1c0d0a562b080bb1f9248447e48561017627545b98fc91212158405d91fb108a0a52484cfc906261f7405d80f7054a1584916890909ff16a427f4fc9854e02ea5b9c6571ea605243eec561017603dc7e487dd0c76403481e908f16e60a9c18c885a96e73f243ee8b73211f03dc3ee863b201a158480280ba96e740f407b863b201a15842b480bb0ca6154432b82a70ff62204217885b024216e4334837b06fa109c0e0845516e6223c434845911be21d281ec0f70fba18ec0618657042e0c8c927830aa00b0a9c44c498ba43216dc4c547dd8ac202ec07b87dd201a02ec2b090048fbb0a9c15287dca00b0a9c15287de9f93158405d80f71ea618ec8068f97854e0a844124f538ac2441a5b9c5b90cd207749018f5320420acc356cb730de61bbc3b286ad0f3e12740a2840f0bb13d4e153889a96ab18b42a64a95821a055a512c1e10941287e8f48482942f0cb40898ade8f4f07541b290050f4e1cd246fc493174617dc2894573820e076c1b2847b200a1c2c38686ab0d6215ca46cc1210b724622426d1af06cd2126329864d0c65211e7dd842e908b19a4422437983e60de241fc35922ed1d5e0ee8f0c8dbb145c2a3464782ce0aec1a7461f83ee07ec185460fa07a176a27fc6530c9a13fa2b9d21d0289144e3ab864689ff18c41b5c5170a9102ee51280bb0ae603dc1b585610c1e158451386710852078c41f8841201a195c27f884709410dae2b080bb144a08a42b980d105621b7437180f7107e21048068657145a144c50e836b12662edc4f98a270b07078c424436b8ac228b450e8a270ad2158450b8493107e210480686530c9a15440ee86690c3e27cc18d85830af628bc3b085a906d641ca30fc561107e210430f900c8a27158405d8513085624ca289c5610176289407b883f108240342b285670ca6193432b8513144d160e09085b90e6a1e943cf86ad0dde1dbc0a28b73020a160a289ca2d03ba069c4f9831b0b723c342898a2e909319c418c84a10af61d823b8c2c3069d1d4e4bb8365145d1cd6330859f0bb1187e32b81488c1f10b4499457381ee289405d85730ac220fc42088488ae715a42b08a17144e237c05c8551145a078433484a10eba1cdc1ea87610f421bc441f8841201a1594329864d0cae15cc4998bb713e60c642dc8f0d0bb228bc2cd92508ae728b41148141222a10bc20c89e3222627cc09e85732211177e781908f1de515f600e802b0165052619181488af71e842ef859b220515ce2cb831089ff0cac0a4c217109902ee51285650ace03dc05d883b0f9a05221e7c32d04a9052605d8a95144a030c0a489311452195c5db89f10856286c8418a0b02560c642dc808b0cde0cb412a8211224e1bcc37787530e6a1e7c20e81250bb210142b78401079105260a491d485db011c08c4149817628a427f80bb0cae03dc2b38565144a069c4f885b908320c8433782af0ad2285424982290ac215442a48255029208443b89113227a1bbc176879f079d13fe05d8a290176195c07b85670aca289441d81a713e216e420c832103b619bc1578569142a124c11485610aa215240a4870b0ee20dbc17685a905b228ac129835909fe27fa176c6530c9a15443188a2b0d1e183c2b98cb51e863d4c01c8798829316e4090832103b619bc15786ab0f4205140a481250bb200d420887990ade3c8a0d3c217248d02ee51280f70176069c21685650ace1f343f441a988da24da0d3c0bb05da195c2a8864d0ca603dc2b385650ac228940d3857d0352078c3f5875f0f1e1d84378874f0eba030c336848d144a08a42b0856501ee194c2a8865711b224d450f90830b7604ac3b7841d141e0f9c2bd836916aa16642cd85a908d628c487c861e96ab0acc16182f5161608444f2457b8b761d3c095841f083a1bc42bd9177224e434c81680e9067a2c9636686e9057123663d0848d0ca619342a885b906321dbc8bb85d90b36183c2ef9251144106a632b85510c9a194c07b85670aca158451281a70afa078c3f587610f421d74336848d144a15842b280f70aa21f2c4fa89ed0b6e1dbc2a489e911b20da40d489f714c716a450cc6530c9a18c20d4c7eb0ebe1e3c336852d08e206a42ea861e91b3194c32691770bb2166c307863113ed213615f830a8f97085c19182548afb18ec336848d107a1fa42628bb7106e20bc0f183190b761fac8bb85490ec21d743d0876f0bb2166c30786311099069e51285650ace03dc32b8afb22f215f45db81a70b7219b415781e30632236c3f587610f42177c1e7c59b0bb10bb605d8a2501ee195c336842b126a078c3f587610eba1e841768313063242ec49242ed8aca10ac49a848d0ac2194c326855122ee0bb449285b90ede17642cd860f24a224da176c657042e0c8c8a340bb81760bb41e78a2501ee1f2c0ee87eb108f1d84378863b108e212680687cd8c9a195c19787cc908f20dc41783171087) (ReplayFast.packedGroup 6 0x44de602840717991ace3599136a4bf0dec26e925ea4d305b40175267838e109a932c1c308a9498e2fe8454a10f05cc84346018c021814262471b802e1c6a930c6750c610e76249848f0739497e28d84c4965b00fc5969252a4bb124c24780750a2a0e8a92dc4b90a9149660108118a4af3f445d0439d8e4619f43968713073a000c1c152538926123c92952558926123c287839aa2b3124c248915884830904607525380e20e72928c055070d057e3628bd680e73e84039825f02be19ea15bc585056d493e0198064a49b184c2688536a48f170c32e523984220a72919c51d0a99475e04391d6a45b17042f751b5803246d2900c5611f5e1be690082988687056c37c8342a44f37546db83b11b8d48760658226a433007c06382271f5d485629d92070755163e2c9858f0cb938762008e1c9c67101471952119f4a4672906d1d90a76481e063829aa403031c13345898b12161c32e51e5821e045c82e506b8b7e16f426243f38ce20784835406b8cee41942de85a50bdd01a61f98454800301ac00080689edf0ffc2058f6ea3ab07dc14f51bf8262055a352c041040a1a9408451b98b160fd2483c907054a28b28d9d0771e8146be32986490af1468e35a828a9ca301542b784c9049239424afc35912bd1d3622c874ca12f136c84b503d833240f27fdc5c71ff51a4e18d869296e7180c5b950818bfa42028a3c5cd228d451628f91448d6f07cc35b494584ee468a48ec91d063e0c744a2517391120fa4447516f8a3e0e9a7afcf5f12d9456e26d804522dd349e2048d26a0ef3dbc2038dda9aaf355c83b8d5c9aaf10142088d56a293137c05a513b86ae45da892c2bb2085448e884842ea237133c02a8fd4a22f26dc18c89a6a22b245c19089b6a20b048427fc1d7020e13fa87cd1771365418e70583b51c1d379683191d89957102c1ff8caa9893158487c85ad020508ae6f2822b189143e69228a18a17742ec19a4e4189ae39024e6c23b0af5247648e83211399364e6c68d9b080a364a848c995212209e2878c2e701e20b82860c2e721770bdc172509789a6133471f508f899e135426d8f3e9dbb08dc8b94ec79d8e10442038edc9d8f3b3c2048ec6a10b421461e8c41080a311a842d0850822101c6555085993a102464a5077880e38da836c427085d40f60238964a06b00648dc4d559c3a35542048e24a00b19b481d4fd5806e3f541024ff98ef200e47fc40fd8b2e03f27c7cf8f01753f260fa8209005d3e5e05e91bf1269236618d88d89ebf0d5c1b089f8983743ec1fb4985983625dc1aa89849ea7372c2028db29c93082c2a4418b89b6062a3f7c3210fdd2ea62dc82ee81e303c408c49839752260c1aa89749c8f16b42f74c1b86c20d5c5004ba986c20d5c4ff491183c6076c0ea8910953341cc1e387310ebd2a560b69084952747342404a8b8cd2392452c4a6f8a3e0f5c1d341a783c2069a48cc1d712320d0a3cdc59f08da3f1210aca6f1ebe1e6c1e183bf1e59069e04981a680af015c10a48df88c2237a45ac35906ca22d2536c78f0c31262e334898a81fb03f41fd4a51822640924a9c2bb12a60d3a474c10105cd228e4748321114523a6456831711d1062635881889487043c0cd4a418ca6195c91947ef86321fba51fc3b1077e34e251dc4752181285e0b3915b069d278626e8544937b3b8c68683c11d950dbe335836e93231e84092496581e6046249cc52d1eed24261da8db68df714b460d46af89d6308a31dc0371fad160e18c89388af700dc7ea81fe837706ec83b43cf865a095a1b6c07900ee0732081c3cf1ea602ec15382a1020607a41e780f70ac2030c31d91231f2e0374806808b085627844ed89cb0b06391c4de836d12c9159603c906c879f158470281030ac202ec07b8657054e2edc31d83cf11262a64520900d0cd60c642158a87142e26740ea83610af6489a1e7c103018603dc05d8561054e420c31d8657176e07a43298671065a0f3c8028a4314da403450b89910856268c545836102562ab412b86af1526082452880b304c21bea1e7c32d01ee15942a48657176e02ec1538a3b10b60c644848291079d28ee0f18671018612843b0874f017603dc2b290830a920cb412b8209228a022c31d8657176e0a9c0f486530cb6285c21580b300f201ec0e6811b12120c641b4897d1476445c2db841d247228fa484c90922ed298e7c98a95005d28ce0c680b292b70aec810895383820c32490c0470fbb02cc38dc02702311bee161920c8ae70c842b944ff88de4852188c48d0e362ce20d3c4731fd5040e2b08103034e3f244a941a78622069c7e4810301ee18ec2b0889309fe4032188cfc90206158418880ba867f007c065909286230a9448241a79f92040c2b085650ace02ec07b865715322a6c330836305420c840ed89e106de1c2c3d086610b3e1cd488185b9150e069c52042958ac20daa0a4c1d702b61fac37d833e8207158405d80f70fba3f240818959054224842b086530c9a195c1b5814912720c64916903d12b5040e7e487dd0ac202ec07b86570206448c0a4892b0ce247941b587690e1e2ea41b18a63153d040e7e487dd0ac2195c18881491256195c3ee8311029208a47e482950ac202ec329810292130a0c1358e6c82070344081903523662dcc1aa8a328207077490c87610f4219a4081431186220cd405d8fc90ac2)) (q (ReplayFast.packedGroup 6 0x1f1c1528800906722143ea82a5106522163f0866b0ada477422b926302b2130c25a84c1097a07541ab888502022d043b9c7730fb522161ab802b0ada00741be8ba5015a22143ed8feb0f9d22161be8093206d21b61bd837d1e523d542038dc28adb15b44368839110a0a943ec4885866e00ac2608267208d21b62b6886d08b241c43ae875511322e8c1ee8884913311643f0837d0e9a21bc88488510632406c1aa8832910b1f843a692fd0632406c1aa883490db15b41f187db098612d426084bd0ee70a9441d464187d2463a2b6c8950fc20df4320816110e621d443688710faa1d3424684590bee41bc3b9886e82c30584970856c835710ac3fd4161912a05840d5888f055e1f6241ec37d0b6e16e4442464187be15b424988950fc20df4320887310ea21b4438874d03c611642fb886f093a1dce884875d18162142320c3df0ada22540b081ab111e0a9c41c41ab8c82116c0d546418fc24b9c46f41618c82155c449888f03c6058485e456d912a1f8443f888110f612343a684590bee4bf424d85b90ec21d943b987a10ada04923f0c7e107c6130c25a84c1097a2264153883c9a9334a469f84051a911f863f084c1096a130c25e82a510794c1e1bd837d08aa47442264fa59f4a47127b5cf6b1e7610147bb530598924a6a981c37b042a21ca556c361155903161bd80c4967319a459c52eb86fa16dc975530181864a1a97fcde122cd4b9e1be85b70b724b9a3fcc37b06fa1fe297ec37d10a6442443c52fb8b721a4c95485d894b319a41be85d914b24bae2dc92ea910b2214884885694db29b43af52f98ce2199444b40c5818a0f6a97bc80d10ce07940898e5aa5eb071432e513589b644d2979c5c306153e5619c82b91f2a4022978c16706954bbe07386a487df124424783eea02f405c4125197805600748cb52ed9892412a93bc50f076614e28f1c2bb06160c243289276a07f134c8f1486d8aae4b844365017903614b44134fb3a02e206a02bc4f100ad0ca616e81a2849f04c41948217207e3ecc0ab82d1049d4bae42e91091115498e1bd837d24c54ba617f82269fff12d42608ffe8ff31fe484387f0a5cf21648848886a5cb19a424d4895a5ca22543368898a5cb199c3348892a3bb0dec1be91dc94e317d453852e39a92035465852e18ad20dec06783daa5bf20e43e78831106e078455b52dd88060ffc61e50d982d2436296dc47708c2224284cc5c321314b660678638a5af0794089819ea5ab170c15d821706154b4e15d8fd697bf12bc25d8bdea5a3058c087819ea59f164c1fa4709917a26cc4ae89b903be1c2284bd115212d4b0696089c8a2d707948764ce1a2d63382966c2ab11614b2e1ac879a9397272c15389aaa593197422392c2a58f18ac312865ca58b137495b52c38b1e0fea960c961096e273a7f5c15b08e60d6c04c8fea9557075c22f8b408c3b0d6430e4a7188ea075c7e6460b887e182a47fc8c7055e23fa384c47514e20d945558708a57f145c28c865ca57b12dc45752bba20e040c94d48ff93b60aac47f52b9854a26aa95bd00d098a147414d4793919e0a84470430186021e4a95ac5170a3a412a84bc9b312ba12dc4dc508f8b160fea57dd08f212e388c2648e208b5716942d584c4920f241c1538afaa5670f2c29d52b1887a121a957ca95090d4ab65b680aea557010c1c152a98b020ae2953c9ab0556235a952cb6d01654a8e18c88be801f0ce4007825ea543300c03f829ca53f18b48a6529d8c5a278294dc0c305394a6628e8b0a8ea316dc091855701720f4c3a8841ca36317348d8490392062e6294bc43d01f94a5616c82d31f751b7e1e08ea107823a6c5618c6e8dab1b5436f82b0a527138405a4ac380662b0a948c52308860eb2947d1d71fda0ea2946c08107b20ea2222c445031e120a945c3cb23954a262c5843d07f54a1e10b829c9ddf3c4c2088eee8e5709dc29e872b2011470612191c0a50b10f489f4c13897e0fea4accc1312b20a9c49a45c5892e1712609c935054a0f8c45642f598260bd2941c59105911d66319873b89ba15220d5c3910bee05845d1843b0eb206ac39d83d2a503158493fc6750af149f626f8256a4f7079c0cf5279925625620dbc121036d49de0e0834e8e8f41cc20b87470ebd42f622d8391087741cc85e843a846b08d411b85dc8ee3180c3b852758186279414d81cd0ace31fa934c43f07e9364e7638d928feb03f488447f38fea1fcc01742b781d20ada91cc51b0759486e90d81cca18f03f489f82e08143431c05051d589a6133426b8f789c8313347205191898212d42a2516583f247527ebc5c30619305e329834e97ff42cc0cd4bdfa08215e2364c6c90425027e06a809e978f00ec0bd80a2975f0c5c4994b5193d20c6450748a983b6077c4544b4d8a2214f2594c65b039648e2376c6ed169a0d745e38b29080e305c8fe8bfe9587035472846ed978e2d442b58ac309b62ebc14586ed072e45945eb4b5195862f7c26d8045175e12641f280d104763f5a594c411080a2d4459450c9a1921de25efc05517bd2ebe13d8bae9d63198c8c84d819d6236242028d809d6310442038eb0a14b133c1218bd7214a47123cec45916fe42f43ce4feb83ae3faa0b8c17124d149ce169834ea4e30c643d887a10e691e9e18c87a6a4d705cc84383f924d549be245912aa4db05cc935c609069d) (ReplayFast.packedGroup 6 0x345a0dbc1990af9018e1e081ab00c60dec67e8ea71bf2465c0688c7100aa2732031c3c107020dfc0d581610fc20dec07485851f620ae470c8cd91c061bac8cb869701a20c84629805500c506ae0d581a788ae17748ee81a6835705843f0837b06fa06ac84388670cd2126c3af8fe9036e2e94931880502b2075c11983b5217e061c3d787f1080e1044215886306d24432119c37d06f6421c0b08ba5100a075c93181590bfa1f84334849b0ebe1cc47f4837d06f6421c4028025003a20c4885857d013233c41e48277030d06de3f0816106fa0dec0d5908710ce19a424d875f0f1e0314983886b0be21924329859f0c3214a42bc41ab818a0f740db81610fc206ac334849b0ec21d3c119886110f608d42418437090115462dc86e4886f17fc0f281670056007408986470336214c05785b90c82030c7cf8878886b0f8c057423582c2218441a8aad086a2022119c7e10cd2126c3b087a10de206dc0628161072220f4432823510ae08cc21b880b0aa217fc33a86330b361b9618c85d88aa31f8441e87a7112110de0b0843510c908ce42b816110ca1f8441e866906fa120c24090e90566049418c82ef02261764119859b10420cb46c9443582ce4b5a11ac391018a08d41f187d8846b0e440db82ab049e20820dbc0c502c20f740db87f707221fe20dbc7e1018a0f740d58189036e0e4490792fc836f0df48918856835722341c8887e83131f8418d85b9018a15ac0b0837d0cd2126c87f8955245e1d8408286f10f424bec38285d9046a1b94265840908221a048ce8f1c818b05843f0837b06fa06244349087111e123c2308895112606ac8b9910910b616e424d875d0ed21d2c21a843707221dbc4408551018a0f6c21587df016e1fec0f081b68e971f840c4889511260df41bd816110d2421c0d59173111e118424d87610f421e6c3af87310de2442442d874d1e520f14240808b0bfe43a4159869306321fec7628155142d06ae0c4837d0e962224884885b112622543a6837b02c221a4843888f08c21f8424d87610de21e843cd8f31090243a4159869303551e6e1be910910b616e421587fb02420c6c91a85d88e97062444988950e9a0df41bd816110d2421c44784610fc216dc3a5849b127644343b087fb06261d3c3a4841d082a046c08090248e9716dc1be837b210e223c2cf889b0bfe191c42d86410e961d74838474d8312224c0c4837d06f605844349087111e203c230837d06f6421c4478aad1081069e4198477034e2042298ced51a1506263f0818906fa0dec0b085b70b7214c4843883d0c7e1e6c153882f0fc2199c235849b0eba1cdc1be9109055e1f5c1ef92fd03c60e4483f90bc8a630df44319109109d06261bd837d0312421c0b082a7106106263f0866703120584153879b0bba126c3b087a1055a0abc3788531096a1304418854902061f3c40a87b12536120c108821721d220bc159874c8f631ec4788859b06d217623d2c6510c651e6e26184b5098212f4153883a8bbb11ac230888c8a6315bc29887e10cce130c25a84c1097a17742cd85d70f4a1d9424d883a8bbb15bc298852903121f8433384c3096a130425e8637090617742ff883b0936191c3b08991105d17760b0883083131f8433384c3096a0dec1be85b32322062484392db09021e6c44b849b0ec21e843d8856f0bba0da43ed47b186fa3daa3cdc59f1271062626184b50b661f84333816106f6219c43584710b3e14b47b38f431eee062424085f1260d1d5e79c8d2b07723caa3a6c31905dd17de2fb861c8d6718642fbcfbd0f65062623883b314da48f20b0c7e102c217dc23b818909124b9c3308489247e49c442c456d98be398479783bb1a5d06262b686b321b20622359c37d221217dc0b084770fc2167c33087c7091610bc0988489247e221c3d887a122060c4c528418983121f840b08489101917de3f08161091221ca2d0c31b0ead12262fa81e3259505863e388770f8e0df40b0910911161f8424488910e9a225a244c7c7031220440d3837d02c2442444587e106f612548e68169112e1944334849b0ec21e8418887fd03ca04c45db81cd104e030c15587e28623078c33483212495069e22b90d925b505863e388970f8e062440881a70fc24bac24686690b42224422c874d11160c443ae876f0aa2122444180c510ee0f740b0448988b21d34445831109121d722d0c7e10cd212343e3885d031220440d392eb0f860dc486c92e108ae220c24d87610eba1e843b785570ab2156c44d8319024a29642d0859d0ed60f8c34087e305561412244c755174621da188c49d03ba10ac3fe41a786f60df42f885f7239a22420c4c7c7034e17d41af879b034e0d7c2fa87c702ee1acc2448833098612d42d987e10cc20dec1be859f1ec23db479e861b076a101c0c487b2834f1f1c35988330fc24bac43b88910bee225c3348b3906221d742a887551746220c06281a6906711e423d88768d6705dc3e3848b260e17c40d383570f361acc3edc37b166a3c0c77983b11e211ace25a84c107c615120d3c357005600740bb80ad106614a40ad87c70fc21e6c0d388970fb611e4330859f0d65069e0ad866903ae069c51d87e28f371f84439887703ae1e6a419c7c702ee122c3f0837b260608540eb887706be1e6a3e3c7c70ada498c1be8ba5005600740598de08f8f20cc1be856d174a))) (q (q (ReplayFast.packedGroup 6 0x421c86a85ad090108ce0b084c3096a130425e883a82c30a9c00e402da5ba310a012c67720d1007626184b5098212f40b083e30ee600ec012816107c619dc21681ab011a00b400e837b06fa45dc1978fff04ae069c2d686511b2618cc1688119031e40848e692df054a0d543e94161807610b444987fb03ba058442d81ab111204ac2dd808d0ce221d48bb84a1225a11ac3af8fdb0e62490c420402582c208cc01284bd044e416c1154233807610b411942358dea449a119c1ab02c202341bd837d0fca209440b881f10460f8c09084910b7607743e483dd1036207423580b920ae1d843ae874f0de21a2432082f110423eb4843833b1031058601d832704660584412808d20b6447a119c03b0b8612d42608677046a018c10885610bde41a48d182330cb908d60e4803b0cee170c25a84c10ac219742f78579046718842a641618466224c11a808d22ee0d540b08868846b2104119d099007506de2dd8640811b023426184b5098212f411981b707c61fec15387e8846700ec216808d0f8a023415287ec836f10b401d41298cee17ba046c12907c606dc119808d062e216a119c31710b102360db81ab046607740468317109e21741ac85f508da3f34297882e84670774046837d062e213c42a8ab720aa215c5d28802836f00ec18985c3034e0a4c97c831d02520f8c04681411f66405c40c8823104e06c623585f6835710a401d41a78ce6391a094c129011a00ac26082670626432c18b87d1054a20ba094c31d0f920a9440a408d86f60df484383170252215c046803b25c2214c0d3885b0cee41a429487d110b219c4512875f0e62214422c8391078e025441741a7855e1f42046c3170252216418b812906fa0dec843885725c2214c04683e310b6155c0ed87eb0eba1cdc1e9839110a104a601d831d03b60c4c15d92f3042e04a20b0d2d5007504a601d83130576170c4ad837d06f6421c41088270be6208c22e905b102a0b841b1859b1f89023618e8317062600ec970808d0172214c96a881c811b0c5c04687d107c6216c153882e811b05040ed831d25c20c4c01d85c30576256c97982172032209c3e4866507c60df4884803b05764bcc10b881f06f6421c41085c312b6209c41285570be606cc0d8882308ba10ec1f483cd0d1a106a031c5c3061d00ee3f080630642023401d88070252069c87482b300c606ac3f081610252069c2ff803b0c8e21420b0c1dd0cd216e409086ac825300ec0b0885e811b00ec0b0885f005a018c0a0801d02ee04640d581dd0fc219a401d837b06fa421c241810708de372c6d9842f080a442446c885080c700ec0b087e1005a00940158371003a0dec1be885f0f8221cc11987f3210e1164215886f00c616dc0db87d503c212743b0874f0e9208d420e8807090602b409381291e6234fc01f8091011a1a0c33d869b0e263c1c1c18bc709ae10520dbc025003a00ec016802b0fe610ac4378873046611640db82350ec241c211ac03b02c2217c0b381a70fc216dc119874f0c82467c42841b7804a007401d802d00561fcc06887e1085621bc2db806310e608cc22c866906fa0dec0b0885f210e201c2418b391e923cc4653876100aa1eb43d084d7099a175a031c03b00c5069e0d381ab807621ca0d3c37d035644240d382b7064a10ba0d3c235034e17cc11941a78fc208d423692e50ec21e8439a831f0cd2069c2eb875f0f1e1d740db84930076186c30c876f06c613242ab85590ab6425215bc37d221205843f085b50b6e218c15d9059085d06ae3f0823508da4b943b087a1035600ec4284235834e1f841be837b02c221ac843889108b24b943b087a114b20c4c3a792eb098612d42d9831910ba442444583e91eda1074242842f023629420d3c1a70fc108ce01d816106f60df442f908710e106de97081610fc20dec1be888310c221fc843846d25ca21ec3b0875d0e9e1e843aa81ab25fa16dc1f4841d035e3f720d5c5b906321cd2031c0631f05069e2cf803b10ed06262028f48818b16e42d04063807605841bd837d210e217a01dc1a7035605843f084c3096a0dec1be803b0b66018c240848b210e4c1c433886b0be219a42cf86b31eb63cbc73084070332372201dc1ab018a05843f084c3096a130425e837b06fa00ec0318189107620c497290870bfe1d843ae848310721d3c378873721d2191c1ee83e3056620bc41a87cf0b72190418c83d10556278c177418986f60df40c48f271e5e10246d781b71a4a0a04775418986f60df40c48f5b082237040db8d3505023bf20c4c37b080a101c6e481b71a7a0a04782406386f60df47948f55080a3d8201dc1ab02c20dec1be803b1e523d54436837f07020b5416e8eab1c5a3bfc13d8fb08077166c30681ab02c21f841bd837d0c5a018c7938f2d1dd60a0c1198d25046a4b943b08749082e039c0bd803b06ce1bf438086ff0dc61a9c36081091f7e062470d82b705a61b7a11ac62302c21f841bd837d10ce421c241817721d2191c97b82cf0fde3b12119c1ab0fc2130c25a84c1097a022c1e287330ec64b9441d40638c5a06ac1bd837d00c63d641bd837d03560f0469a82330189018e31681ab018a0dec20380631b8e0f0466182338056007421a406387020dfc31681ab02c20dec16a82db05ba018c7818ead1c623ec414381b71a75018e0d5837b0782018c0db8cd90512) (ReplayFast.packedGroup 6 0x2ad20e4c28b03960d7434a8067170e07241ae81430d6a08dc3e780350f8107260e5835d0d2a2ad4033c6b523fa019c2038abe80cf010c0df81c902ae0e5c24b87cf046e10bc2e890110efe1a5c0338143080e2e4232ac771098907be1bb81ef00ea1b220e5c6550396196c3e246558fae195432782d90fa9118e07280e708c60ecc60347d78d2a40a41fe890f0dd91f5631883fd14be1bb23e9cb1916420ecc598422d9fa608b23e8c03d154508b601b8053045a019a3e4cb2923451f16126829c8f87009c133450787fa1bb424a835d0c2a00f42838ad68f8320ac03347598eb2010c01c8aa68eb32c6401a8ab488c7125c24a8b7b23f22fb21fec75907fa115c32a864f037e0714319819f08ae1f0222eca55044d11664e7845d138d0ff61fe849508b229842318a6a8f83040432a864f15391166236845914c91ef6091912c88bf117c4c9845d1319117e22f847514c91d661fe84950f7a1c4623784591319140e25f84b30a910ff63e0850308ae195432784990e220ec43e283e501a22ad45dd805507fa2d9c28e87590a950ff6145824906ee125c24a81f100ea1f4459e835d09be00d42a48065097e1a4433d80df01ce0ff45e147c1a3e61f02388c50309321f0c5df8bf707ca034455d871116d614742a484dd08162fea388c28b1dba1f4435a8b4517f6103c1ae45038cb6193c2bc8503093212543e483a7177e140c24c84950f920e9c1df871115dd1f3e02a8aea8e230a2c2668499092a0e9c1cb856b08ae0f8c3e78b45047a011428287810d8a1c44206840b148a284a3e8c26923822baa281c7d107c6140a3e8c3b1076e2f3a281c3b90a06115c3e7828b072e0ec42b58ab5167a08ec26785050f021b145048bd68f9f06fc0e2869511f11f263e2851d03963fda3e3c015234d15fe2bf8581178625245bb47c58f821f0c5fb83b1179d1f0e1de83b7177d1f0624a84991fe61f045e783c315cd1f061de83bf15fd1ef624a8a73131e11844cc441f8b76434c3dc841f0b0a2c9481647b98b76463a3d9c35920351ebe238901a8f5b16bc2d384c48c37450c1258fa480af0484091805687c319b483c436f82ce49ea198c1e52066066a106c331041a2702198c47f13ae27645bf875d0eaa271422b8ba313a20cc41ef88fe86630f843d742ef8ce6170c2f740cd819a00ba106c9af041a0a9415388c720a6276a106c7b30bfe084410689630c8e43a48758b73044e0bbc16089dd0bee19cc08b902714ba0a2a106c7b3135e17fc1b0820d069e467c80a822705de277433985ad20ce409c19882cd162a041c48f420d8f66070c106912509e508360fb816f0f6605ac01781c5135e17fc106822705de409c33989dc841b070424d89dd068a07dc131822306de0c4c1908ffb123e131408a820d05bd0dbe0e0849b13ba05cc4eb836103aa0dbc386876513ba2ce44ec42ef8f6626bc2ff8211044e26ec13084af097613d418c85b90f5a258c0ea836106de1c2c37882ef056640840e2861b0f711eb63d989af03ee059c87482c1005e045c3d687bb8152459a3d9c9af0bfe08440fb805b0f7627743de89630c8e059c5b989bb0f660c6448f833506fa0a941538283118e276c1128b5d0c822e723dec36104221ecc48f837d044226ea3ddc059003e00543dd81b902ce02cc06e87ae8f7717fc33985ad0c6226bc0fb8771044a19043dc47b3803e00544d787b303ca044c72d80af07c61ee615389da8f6701643d781e90f6343bc06e47af935e1eb615288c68f4f0c641b746d583ca07040cd80a70152175a12ec26d0daa09723cdc5fd0c611dce03c8a328a173f9484345098cae19342f74057a3c2015a251c50b0946142200ec01d256d1dbe00e92c48b5700742d54763803a2f7a3a6c01d21b5180600e860082e300740b8474b803a2ffa3a4c01d21691cce00e90b280d700740354731803a41aa382c01d23c91c0600e90888def00747e446e5803a298a35bc01d15bd02fe00e80be8d67007488c46ad803a426a346c01d1fbd1a0e00e900c858b00741624641803a419230ec01d2081186e00e87bc8bef00743dd45f5803a403a2f9c01d2001177600e8fee8bb300747f34135803a04d22ebc01d1f2504de00e8136805f007401744c5803a13122d0c53b251e45bc903457d8246482a2adc2911f1d15661dd83c11ca9130e0fd81f7064e4bca260c0e50b021ada25ec6650bed10563348414896b199430e449d876a2cb224dc32725a510ee2c99268886f1584943441b89b63902120c4cf048105b60f188a880d305b40344417803a0bac82e441586363e9a1e8c0450f710f362c58f90879307c47be43c78486446a1e2c16314850df618b913c824b19ac09243418dbe33ea187d1ed06360c3c3b042eb83ee07e44f2837d078a0f920adc5f503c612340ad892308ea1d7480d86f70d120bac1a043c583ee07e43df437d819e15a48b2437b9f1a38521b8ccd304da37aa19dc66922d10c3e2dc81210d561bc43d081450d261764080912085e317842f3865c8573066403e87b4856f129c54b42338aea15dc2c441ab881a101c76d41618b7e13da046c1bd0386067a01dc46508f611bc548402b88aa113c2fe848a803b0234119801d055e19bc0b0803b085a06ac26184b50056130425e837b06fa20dc3f487cf024640ec40081e7225a0ab405d8101102a412c19782671d8e)) (q (ReplayFast.packedGroup 6 0x816405880f070a147413d8831104a414c7d780b11bf6070c0de8031008e067c41782051c9a3bc46418ef51b3a2eac8db87ec840b14747d781c3037a067c102882f89ba2d52102c27b106220cc2b584db040a1af4340919d0a0a13b4727482585d6202c28e8385101e20d413d8831104a3bc477a856b07c637ec023882f1b3920d626e87f70a9920be26787ed0d7a1a048ce8ee8904b202c40783850aee4a642b0851d05d620942a687f70a0e17fc31984f5098a126422f90e902e6120a412c27b1016203c26e882f1bf62094023883398b63c5a417c3e30709209626e83850a8612cc257880b04f6203c4188577253215842b580b11bf6059c00a83dd2532461402284db105e0d1c11f8303044e095c19782050b9e1af42108681210e2092417c04509b60d3c30482050d7a1a04412c481233a209240ed2b911851fde2a18675007a18843fb480f84f609f468e84cf047a0e142b5827d04f630a44078d14870b0e14061880b0a3a207440fcb8b053920764058291070a030c068851d04f620bc94c8833042e086412b854b01b61524376850309ba20747788c83078e3ba240ec81d068a073419687ef084a108c40f481da04243a40b991df090620744cf4833901620bc94c8385018614742a580db0a9212bc26e8833038231fc1809020906701ec24b81cd01660d1402382e4906308f411d8c8c905f09f413d8d1d070a034413e827b18520f1c68a482b8e620d72413c5d70cb1206e3138588870b206c40592990a3a09ec2a58549220e0a840588dfb21d2131c07b84dd04ae094c1668031051e0cbc19682050d761af433e8681070a3bc46418ee9233a0aa41e3438590460f9421783cb083220941c284eb16b23c5a412cef708163bea411cb3310430f6c1f2481f933e193c40ec4110f89206e13e827b1a2609ec13e8d1d047a202c28e854909ba34846148d1507a2206633e91cb102f0f2c1f24815a56a1522405c27b04d239e411e880b0ad6319c7388811899e203e8ce8781101b1b1453b480b90124ad45c5904a90133fb41f2480784d60a0c6fa4805899a42821b8c37104d60a0466848039c1609ac6f648018492133436347fd80a613b48d047fb86da02ba3fcc6770bfe150c398823f0abe01aa3fbc39709891fce39981cc8fe3234c18c88e08fdf03d409f45839256160c93c47ed89b2303a3b5c50d0ed51cae288872a8fd31804229416f82de1f960b5802e8fc7050c1228ff88fc3082c2a641c983ce030c0e480dc8fbf06f484647db826207323ecc10d022a105a1d2c3a50c0a49941ed47d7864a29423eac26102de427c14d47c99d7e0b7478c8ef3081610147888f0b01e63be401c85d50996092c275901d0c36240c3e484191a3e0fdc1da843d1e051f4e20c91431df11d6e02d8059039904b66d48c8f04960c4c77c80550fa21a4434c867d0f021d6c8a184191de60f2c2758101099a40448ce8411080e17442b58f191e16162c21783e5203e04b482247d184962bca2a7c4cb0a9d1f3e1a281cc8f9305040a18da9080a102c785903d1e211f163e287c91ba2102c6d847c987fe10046dc47c59ea6375a3e0c5ff0c651d6604181cc8ddb036c24a46c982e60d441a7853b232a421a119c4d5040100f601e823285e300f4178468d807a4afa32ec03d2591196e01e92c28cb300f48b5464f807a4b1a180c03d0601185e01e921a8c2b00f48e945fb807a4a0a2f9c03d24e9164601e8c1a86db00f41b6458f807a163a2c4c03d0b1115fe01e92468a0f00f47e54499807a164224bc03d21d9125601e868c88c700f487d445f807a42a2055c03d01550ff601e85fa872f00f4813435d807a17ca145c03d1f3508fe01e865c839b00f40e6422d86262d7a0e4c03d0152029c2eb81e5018607348b58733043241220e2cc9f19260efc61641bf8cea16b40d386510b7e01ac3184067a1ee117a01ec03d037e07240338239007a2ad43e481c922b60ed41ae88a7157506fe24b8aa2807b00f403381c9047e00dc18981bf226a1b0c34b81c514fe05048bf8be8838b019c0e4823f007a0c4c3278659080a10440e281411605071689a86c30d2e00dc8bf8bdb22822c720dfc49507fa1bb4240860d007a019c0e4823f006e2f4c2bf84d9040a1b043ba85a30baa0a2a01ec1c9037e040430b828b007a126457341bf87fa1bb48fe8067039208fc0df81c5092a08b426d915b0902120c3168177033623f43e9814308c61a92116c1c900ce2c640a1822c83930724364850680cf072430a8b3d072e072430a8ad700ce196c2f58acb0079196e0e4861500ce2f2c3648b068c2b0e5c03383fd0dda185432d8bcb121d18561cb83fd0dda1854080890e8c2b1f441cbc397092f2ad430b8aa70822101c56791fd157d0e5e0e4806705160e5c24b87c10c2e1d6430a87c5048610bc2e890a68f8b2cf424b842f0bd62b2a30bc3fd0c2e1bb23e0c28b0f9e019c0e4814102a61d6430a86c90486458453b46c9967a101c5a491fd1595126626d87cf04863f5406884db09320e5c1218a770d7a1a0457146958d7a1a048ce415d82ba2aaa033c695170e0404145806714f11a560e48b371562125c589865b085e05045c38695045a2e7a35ac037225d08b614591a3045a29da34ad141080a2e4232dc5d1006e0a2c1cb8243214d072e18f88ac83931a540e481cb14f10d765678abf080a) (ReplayFast.packedGroup 6 0x158410c821b0412082c1758802903f15dc2b0821904360814104820b049a0bac22f8803851e1474401801d0a9a20d43ea858f0bb218cc8858482902b0bac281801d019e0f92401c8030ded203e1148d1d1a3e30a4689856f007220142758d148cab195414182811a1d201e10282dd01e6201c1368d211a36100468c48079cee39f42008e7488bf117c135828119d9200e60187e382d609ea180c1c9040a01241808ff50f9303dc9564799991e1f2478a42a7854e27522c1c5830552228a376c49906061a342624301840a072402482eb06024ab232acd01050a3afa2eec5df0a170a148ba45059852050c65f445f9a0209b4734439188460dea096c12d1e290e2663381431ad10dee015848283930dec10281c907c60f7c1518cef0a760e2410282a307220a1468e8d131a2e30a412483b313950e466478f151de6347c7818249076a272a1c4c20506f607241ef83e3054633bc29d80c301a2093410b9083040a0e141428d1d1a26340468b856f0766250c18b8a36870b323c78a8ebf1de6347c78187c9076a13343f18da886f708141f182a305020a0c0e4837b05ae332c69682d90822353a1bdc3691a1d0c1e2d686730c61072617580db039201240618ff5095e12c407b8b6d209602cc133826900b6125a0e4c0db0092030c1ef82eb049a085c10c830116da412c01780b3070a058c0e485dd033e07343f783071616149417182f1085d0c1e17580490166086401780c308c6098c162850b09010c0607b81030f9a1a0a151c4df102909ee131826f85d6082c32a4269844e1ccc09a81cc841b194432485ee840b0834134826f0ac22db41519053015e00c43df856b040a08ac1808388841b0a8c10286ed04de0bac10285610546435c8298faf037a09a48c287bf253208ac1298577016246d40e1845f16da02bc023819f04f6190428390810b92196c10682a5118a232446183e9072238aa13dc26f0546414c152827a85470a8c1bd828f060d0f360cb819103990a86150850486f70814403837a860f09a4137856116da0f8c0578047101e02c401883dd15f615ac1028ff70a760c1c1418e2318b238fc1248e2909d6467440287770822029433e8e43080e065c8a18e3508320f32183cc4f1c2609241c442a384d209bc2b08b6d0ad6081415180af0062011c1838c4f1c16384c6a984cd049238348ce87770efe19f434b914315e645fc20884191bfe05045698e16860f09bc134856116da0a8c0578047006215ac102826b060e0a3c4018c4b1be637bc6a884cd049246743bb877f0cfa1a5c8a18af322fe104420c8de902822b4c6fb430784d209bc1ee91850aee0a8c2b08b6d015e011c00a820505d63fdc28e9299106a02c40b3845f236a1e640cb81cd060e08fc405c34705c90c1e21284f5060e04fc21685ce834b141c0d284808f3341ec1fd8d5885470f8c137c26f040a0a8c376cc4f1c16377c13e8e12854709bc151820506030a0c7118c591bce09f471f42a384de0a8c12991068547030c95a881e84df202c068820506020a8c6278e151c1609bc6f586ed07be14ec70783b3207e299c38e87150d321a047098249094648ac00046ed840a15bc70942a38602202c06882050506316415182831c4600e457d8e3f0492487c714438581b61bb2151c20506020a0c62c826904d637d440580c301a21e640f380a9070a0a8c4074799840a0c041418c5904d209ac6fa807b1016030c06880b3008e203c06d82a38546388c71f80391c521e6420c8411080e390c1e68e348603202c0618269040a4ad4922854b0a922db414d84dd25320c047058e17040a09a417580db058a02cc02384111aa50c06134880b0186491414d9299256a152426e84af0a962db417580db058a02cc81a90ef054e011c17283450602073463f9241042240840e68301027e0d844be8429133a244c83a89a2858b030c054816721d2125c162875b026e175c3f7480b84d2202c0238dfb1011202e152880a87132bec6278e151c16384c70684eb00aa46744028777076619f470792b30711202e405880f04d202c41028809051e37ec0188825050631647118e3f049238a43cc8419081a10442038e3b1c8638d40cb83cc904b313c70a8e131ca23832407c2051ab60a0c6a9480b84d202c4175854b248a140c8838b6d0436085c057804710120a3c94c801d02ce095c920832f120e208c0cf81cf054a19ac153890511ce0c3c45540ab80f602ac3da4801854e23ca326c6570c9a03dc08185170dba16ac2f747d38f5a1cf629282f08a0b0d841b1896686e30b04017426984d20a04102905106e20bac66f8c2505023354140850504fa333a282c4cd04920a0428e829119ae14142b58577106a467467187d30b1e101466d450589d600e426682490a92140c26e8ce30fa61414154873d0f311f4e3bb867d22861cf62088419080a32dc8118cda84ff23d42cf88f684f70d8c4684269840a0dc46698e0b189e035470982491c1a1334019805500ca392c34890630cfa4a2c29d4205840a09fc13d82691ca63c547798c8f04fb20041548edc84d309a413f827b040a323c13e8f148ddb011c1c2c6ed0ee61d6a13ec0d1078e3be2134c27f04f6081413e8d1f04d239ec779828f1e2a08f46478f15016202ac6d49129006e1cf435d840d080e19f47888f0b032e1f4c1e640ab80f602ac0c9805b0929))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20e64128773808e1dca3a4c0a70e9120de1b680b2827f007c09f48338b1e407a413c1e70339209606d80d903991b460de87d90da1207e285823e90370c9c3d685ee902b0a6414d80590f9109a60548268901f43cc76c48078b860c9c0d3457f8ce615fa401c2eb047e0a7428584f5044d200619290588fc70a0419a47c9872e089a3cac2ff047d1dc620687c48e971f1420889be84d70cb413545c98b8a172426246558baa186a303c6070989193602492a48bf313ac91145e9809237ea2f1c4070822350a2eec58f0b97118c80f45c7998233342028cc48b3324246e345839982332c1d98cc28acf159c206840f1d9d159e76484111dc114fe2058d948a17172c2e384c48a0b099c25f82c888d3148c11f445f89622c2a22ec5e30bd208fa229c411081e3cea1c4c2eb051e09844134385a5420a62152c51d098904fe013813e850317942f6823e84fb0924402426b837a071c3ec8156840b07940cd41c98072133490f412d8a9a17e426241038e6217ba07bc14d02a20732034c0690206081409680f723f61efc7d7807f03860bac13584df2292300c28e804b0ee213140e482cb05761f7c2a687f90f2a09f414082a51d7a391463a8edd1d7109f66138ce51a1a09f468140f785d6030c14e80f70d0602d400b90931bc21dc2096c103040a01247fa806901ee0a7406187c8820701a412a8069065e040c0968298850b1a34327854c850713dc2ec412d865e040c10282d7041204b4034828305d60a743a681bd21f90a0e94d8dfa84d701a4141838904d60e141428f1504fa3bca137c3510c0e09ba1c4cc8f050a30a21c2cd1d04fa344a141c283050230cc6a58ceb04fa34b2151c3e3054504b6034812d04a90c061838651034d056e2ff8306825b04b4102822906460cbc16b82d90596040c18083e325020f740588cef0a7615e432480691f5e0e1405b81c3069e177415288eb11ca22dc478815b11ed0c061978103040a0b6416b812d041208a4034830121ae0a6429f83850a7617741528800870b0a0c1408d4b1a9e33ac6198ccb09962eac02980350d8e1b3c154914a86030cbc0818069253509ae67382851ca504b6034812d0f7e01a409682050a3a082417585610e9a4804160826a857f02148ec42a1a0863e8c3f0426b84120bac3df8faf0e9a4a840e187e30393408452a412d840a082403482eb025a072414e874d03860a6413592a1058240820e4c5670c9904b60348205065e0b2c081829d0532070c950902104d501a6180838919de0a8403481c9040a114c32a91fb20d20f7433b853b08ba19541028331123a0da415f850b025a0e1222ec11305a2211c3ca445386020e2410282d705b2114c401828522c5114e14182811a5a353c2088cca8713081415080690602072426f914904da005400b80190096068c22991fb1fee0e2440d8c030ca2191c22e4453a292005426f8799220e0e262b08ff70c9e48ca153c5090b290a8615382a1060233bc1488595040a08641048217049a195403481c905d6114c3a581e50711114e18082a1040a093432a80690392044c1c4c2a511450a9e102820904320c0412682a10caa01a40e482eb07121d2c0f282a708a614141428da90286323a229c2830502332c0a18c3287130c041508cef040a086c147821908d233dc03482eb04121ccc1058217049a19540e482dd02260b4408785830dee10a413286170e6213140ca85ef0c92166422983f68543081426f824d00d20c04175821b04da00741508ff7097e15841c486750bb220ac24c85c521d2300c013842f0226206a1c4c30100d2081410d82eb09be09b48f7801c85430bac10284df04da140c00e426d85d6070c0de8705033509ae26f8a8480d301a418081c905d647ec135826d19de195431c83dd054214ec40782bf9a3a347c123881484db09ac03481c923f61584102830105d6137c8a480150032012c40d82a108ba088c40f826d054a0afc171854d097e14743b7845f071239e43ef8247113d0afe17582bf0606201c262481f89be344c65f84071a32207c94a919a903f0bac17185770dd9206e2b082eb0a8219d441a82e30932131427a82230a0e17ea135c069039247ec180826b19de41a433a83dd054214ec4078d1d1a3e30a412488158a162072407c285054a3bcc6478f151e0609241da88c284d7081416b8069039247ec2b0830109be452400a801705b21e64135880304da201c2a68507180639f473784111ad1201e2bb868c9007344c65f84111a4109ae8fd826b05020a842838c03197233e42088cf08f3313d497446398cea15e407b81030c3a1694284412d850a03546474069860201a4677820504360864147846919ee093432a863910060a143cc812c90070c0468f850b101d18e6180820500d209341b486548a6718e41f244698faa1f8c37b40698432086c10282090416093418081c905d6207c40a856107ba15dc401920d0536117c0de80c7082e1b9403487e10a322a54957846904da319c7398e7701aa0ee403388f088d311a4614406985d619042ec881b00d214ca234c2050fc2146454a92af1a3611a40a18807197d2056102820b1029207e10d82050412082c126830103920bac1358281102a15841ee920d103e200c14d8cf50386105c4128641037e206c80a89870baa33e2412c7e10a320d4454a92af1306019c67948038aee) (ReplayFast.packedGroup 6 0x31022d7c4210cb90fce06a8c9680af095403487810cee0f8c17580bb20d21d2c3df90d7070a071c06382630ff2018c2af8c5d134e26cc48b88bd137210a4090866307e620742a68a5300ae04042d784df101622ba531c3d90399297e486831712d1284e8cc88a0915f02c48da8a1321d6285c2fd804905c602bc0c988ae942717a45098dfa947728ec498491586c6245252cd26d090128ee18b89f0915f04fc1b64895a28e10ba3c0c25511ee1e0444a83dd18ba09541f18069117a26cc4db8917135619a43df80578a3a14ec298882f115e340c6728d051a22015c208912c915f035463b83b518f122563df82550f0240a41f1851d1bf64a6405880471f5e059c0de819f105e0b9a3d9c8cb11a21ecc4604811919622bc468889511811e0652c878114761efa3c0ca5907c61e042f487be8f030f7462e80690f7e2bec2b5853b0f022e544088ecb1c023b0c0afc15f233929760cc87b490230ecc76b8ed11022380a52ccc5d04aa0f8c40e456791964af4468453f8ace363429f8d9a90bf217c58548df91be309a12ec0d504b9294623885c4948b3ee41c14089838e0222521c8e10642228224cc4990b120b8a512ca2514860efc1e08ede9487343c1de8d0a94773b641ee853a946f1084549480585c603d437b47cf8fde1f3a3c0ced31dc632044088e06856f0e0c15b880482bf057c3c04a3386da02b2512cecd1d920f0c68141cb863a072a50bc2e123160b9a509c04705cd28262b08606940740e410149ff8c5a152a4f2c04b229121ce43991168f231e444da49e3833202c24eed19f1351276e2cf89b893b34a8c46749d7913e0c84467493d86c60d5449e430b8a160c2a4eac3cb17e527462708ff4939b13342698ee2928700e40218c388a5f14bc4a149cb83860a7a4e4c28b05d9251e81482e68a5f14bc4a349c7a412318a3f2c34d069e09843f2488b839a118c44549c5a0be18ca4e1cd571aa917de07a85f683030604694817f198106060c0817b1b65207e3138621103d216e42d81cc9383146c58749bf82e211524d1c0bb2535267632b829a8feb1fd4217498981760a6a4bfc0f5005d1f161f1854a8ee30f8c4ad854a8e973ebc88345998e961f1420787708a633b5429889890762341a2c1c58301f316641dd83c11b5d03d607c80f5039911a623483ac847301a411c479b8f36122a11cc2390315247633985ee8a3f47d44bf891c88d3147c23445238a3e148c14043f7887a0fda4c8c2eb06b914868ed85f488bb1494290845c931b170c34649899daa340a2acc55919d125fe8fa8b59081a3dd2081c673020525f6339863292c749b48eb495f8176412a4adcc490c9d255623f81a2911711041fd461f8b86187a2afc88b0abd252629d904a901714944058266927317842f3868d13c124ae96c83e49247300c825491f8d060a7248ecf41081e3ce241dc4dd0c4e20ea489d1b1085d243e257925a921301a4482d0af141923ae11e90a68edf1dbc4758e1f07723352475c3b1076a33723b7ccd91c360efc716401d85d600723a6c2eb0edd154633585508dab0bac36a4607a2721d322fac2eb0be90ac603482b08c07180c47545638cce181a1d2c56307491f5606387d48faf04c43eb49038a86150417584c491ff00e486446cb8cce4472039c1f100e51b1e03486ca86870d7c1a146b3846e1b1a30fc61f0d6523f60d889b891f301a495348f780d221be4379114906320c462782491c251dc620187711e6d23d681184548e03187c38048eb85860d32473c2eb017d237e63b83c11901232646f88c891cb378481048df86ca0d5c4e148c992be259a462c2c1069522de1dc81c4915b18dc3cdc79b090522ae4558c2d076630ca455c3c1076a328a3a5c9bf0e96413c3e2476388d61d8a454c23b1959229e09b805c9147118c32d476388da11bc4c94641847638e22e2c66314da41ca1fec5430cea19042ec85c4854f479c15388a304a90a9e8f3867522661d8c15383fd0b55228e33a85430a821fdc081489b871e085210fc67503ee087a2e4c5c9047d226683a89f690f721ec1be4893912624c244bca3106b2280a44ac35f14e1224e49b84b7121922264988881111122462c582e4911f029c054802e90db223c91d886c911f406c436488d887e120205dc0690175222e18e8315124922260d4901a910f25e41b28a30910b0d5c8d64883a2020512440c93706b2249a43fd205145521ee1ac89fe90f3043c08b802e8ccb19ac3328a3090ef24dc1b2890c90eb0454086802e90e70c7c18a89f490e31734217486f863e0c7449a455f922e0c5c4d341b1936626ac4d48663036115762ae855f0f5a1422436ca2b126228a42b9897490d7104478b428799ba09d46f84271850e09c467940898382022409a46178e66185a434c35506c225fa22cc459139109ce73b8d1b04e63842433c609246d21961728e5b0591200615d880088cb1c445308465131d1c4623587108b6716242d9486388ea3ac23fec2370ff921461b0885090c309dc678485f8a4a08fa42ec5251615215e42b917490b7020c0174859868e0a0242bc3bb1f0d215609e87cf1f75214e0f486e5208921461aa83631311087e10f8846909f162424c82e4908f15042a185d9103d210605f8c64907b04848a991128cc3020c13346078cd2198454d435386a6180c30346e5822a1b9241dc68d0a91)) (q (ReplayFast.packedGroup 6 0xe5c3a580cb07e50f1617283f90cea48344278903078a16643128483102a0e5c84392a08e13150c2a0867522920b2c16b801500320b640f583350856190641983f30c4a16621f9c7c907e6200a0f5c5430a820bac0e2c6c90a16088c27b40678cea0b94427890309ea0e5c0f5905f004213ca01dc54b0f7e0f742bb85751336483429482eb0076068c7c281531f5e0cd41108117021e00bc3ea88f900d223f40e2864080770c4c294806720f600ec034870913b626da033c52900ce20c440881c511f119060348640807701a401d499b92c22954529848b04da3ebc00e8e27031e0b94860899b0cb20cd24b0c4dd0b651efe2a59149002a137c2bb854d0a3a2a5c3df493986e60dd478d46bd8ede2ed410186bd0d02128c2b88a6c8d2b1a5410148c9891a12442498a74916b0a9414c403b890e00ea418c8b510612046914823b0492035466f46c7917e232c46888cf13b211662dc81e31e19019e24589611022232422c403b8c8200ec03381c5131d1906320876f047a29b222cc459191513b602984ed0d8d116606a8d1a850f0bac14389cb08b1247e12687be91eb1cc409448ed80b6181a2b4cc3b1b4e090c6a94459831215a42b88458914f1c6c4b28fab2471211e5328d9c906b24e48c641898312299a2b8c46b08c211dc548418991da29e48528f1f03123d3a261c4c30ae109ee2a0827a8c3f0c9c30f481b85d6247a2c9c5190b250a960fc82a4883f04ac20f426983ce09a23fbc60111e91bb600a88a6872307dc41a42c5814e0b120e0c1c107211b2633a88468ae3170c40d427b83ee1fda137c27b04dd15560fd86ec8aa7182436441bf85d606fa13ec03904f9106e16187e486e3154c2aa86b8850f106c259902284e715c4517404d85ca01341b8427184e20a1c13940898a1602224e7c3c7191521a614e83f3870a070c810411587e634a2067c8a111a620f447040c9a20e033c19682eb07ca273c08a810d019221a412b49cf865a0b9c3ef886989be2a74724430d90d23d7a044c0890619270e0348f96912b461c506482392ee17de15788b088cf119c4ba4569939e299a067d10707ca033c26f91db1fd9033e1f280cf04ae0b3454f926d21c5033e0679106861f46d405890b1059107ae22a823e839f02ec14c40cf819e140c55a880904a60b9406783230a06152c1f281cf016207ac026828f0432438c2ff85f6839f0f9428e80cf0646152c294889501162c2c147856925b22a7c411838f1ac2435432f81cf00d2241c4aa8a9912520c3c4f4495591ba0abc513489592aa2a7a067d10705ce0b8c44a820909be152428d836b03d60f944e180cf01e9270e17580c9104122562a582e709be476c85885490a360dac1718503112a0b248da819b10411ad64e186b521092ad626f824d0a412a761b5851b1041225610b8894953311ac54c427184e209ca53fc9f5126a48bc5144a73882e1a0c14d4a1f89be2a724c8ca9f07c923b6539900691771f5416448b5916a23b41ab88ba916f0bec34647e9a1d6287a20dd1ff02d21fa2163ca7f083638942658e2082c305844c84061806e018214bc5f5058e0a5a0e2cab5038a22dc1d88c2a956b08ec3b74297882e0a5a320c6411343092411e8c548c8319044d04ab183ba0c3a556c21120e92aae63580d519e5185e08b861683df13b40f74aa7849208f46284aa3a10a03542e34a9f9fda475c96c49cf939e08f42004711a00e03546a444658e2211923f4d02323fe12ec3f44a9d803a066e0e181bd03352a6e20b829a90cb02fc8414081810247622b1c07111fd0f161e28864819b158c331866d153d032606480cc952f1e6434647a58c961e9254acde523e1298e5878a62840b122c8e881530409182e75783b519fd063e0ca818f0399164e31285930c1526864d08c568d6b1ad46af42838ca2194c1414a938bfa4b3a53fc41b09b2133c7a0444fa462113a533ca7f14ce2a4a4e7d00714fe090c53c49678b1e408a200cf6f080125864b0847b08f2273a4b0c96708ee2582549ce1d1c49100679984011e8129fe71e8e331c3d29e67ba8f39080a3da2539ccab192a100464e49d78c96275a1a5d1e901fa0d341a5859323bd29c67778da494db3ce46a283b51eb91196232846108f226624e5c169089d244e48983348c070bac301834b0d06272a365c5010d9529ae00a925894cf102c1ff8e3694cb32fc1da8da093af194432b85c8912303f444883fa9343424464c4915876a0f047b147c38d5a40923acc0b1022e064c3fd4539948a14e2292d1b3209a37342028db488ab14941a387c30bf50176300845480af015c21680570eb20174088810b14111d6602b805d206209543ac45c78b8e178e2f18d271a5d1d663ac80570bae01723acc05700ba06643ef875890ff108411f4867803e300a3c0c17324da0b04433405d84aa1e042ba805707c60bac3a581bd038e01743ef4781a502095402b83e30f0221fc368874a8f0309543c08c5d25820f7424585310a761efa43fc06910e51ed63da887e915f2374049897490b734e41d98d2a8fb323c4048898e8f6b0d8c1b089a08f03015c3c083e30fb21ed240ed14f0c1203f23fcca29063227c23ecc151029a0db23c0c0570fbe3eba3acc3e30e95175e0898330853f175c812407f80fe1d6202ec7d9021a045402e885b053d19761b089148397072c4eb402d805a) (ReplayFast.packedGroup 6 0x6a40ff81e913062614005800d00aa01442ce86bb06e22d8a1b0c36110d9109605d8a9a878f013406c80db05160b5c175804700ce094c3b9875b005e223c38d43458a060b220e0c06900ce053e4bc8969121a41d44ba404d829e0f1c62483230382094c1f183df241a140c17282eb00ce030c10c904b089622ec164804d068a036c41287cf084a1dc483d88910b31112e01382c118050f1e3e281c086db06a47ea8ce086ab019c1f1901300ce0f8c29741c186aa053c17280db01b203d405d8323029e094c0fb80670432412c4478505104a1fbc82584230b320f7c29d81c086c3224c44387b520ea43144b44355829e0cbc191825304520f7c034821106aa14ec2ad904a86ab019c06880ab035215b42c18ce1089a104402a8d231e360eec79141e98b260d841aa898082af11cc1f9414f849a268a097c4230b95046e1ba80550cfd04463278483084200aa085c06707c624cc513922b145902968748a5880f3239c0c74067885a01e408981e900ce01e436a815680cf054c1b680d900f210ac1ef810b03d20f8c0a786150cb20f340b48ff10fae0444052854b0a06019c22782e4814b1644034811b0b9e029411e823b195a4b74654411180f2029c7fa84b104ce257a085c32d00f2479c12b86b70096042c08883c7025e223a088c0790216044441c83c789b211da1b6d2ff00f106a645581a881ff46e407f434994da28fc3ab4085810a112c97a433b952618c208dc9b3135e26a43ce89b080f310b431a80d90d66046c02481e9016601e403d87db0be5046e19d86b30c6a07a45af8069136e204c21589b3135e43bc84e85b70ec21bc405d89a316da08443728853237e046c4d3887305e50cee359863506763fd419284af21de089c4d1433b87c61acc31a80d9029e054c18981e901a210ac877836d104a20dc018806913461e6419284f3044e0a441a484b90976243c32f867904ce172c57d860d066e05cc24184650bbe0f1c6ac82070d821bfc1b381d506762684454433b936e26d44d9856f06751ace31a832d04ae190602480b300f6257a302ca0b061a406a1a4d2f50692217a2fdcebb1d82101475c45df9dee3c3c4e78e10878f32bc71d8f4d078e3dca0d5cec9035636522e7c2ad141908063b182011415112e22583ac8b2725bc1ab89fa872717f41c9457185d617644be4505810603d41a2850489ef4754272c4e51e82134479f44e58992132c7a144d983ea219222ac45510b6131e48a83bb1e5511de12981f710c9119e42b85de87870f0c6958d4b077a35121e1c3c31e7e0efc7b943c387860f0479c44559f3224546a54363910e0d8c1b089a4889f19640cf8163064a0b22226c4d90c75100611d8e2e87e7288c2338a0a878b44ac67b82670c0a113219dc4a113161d844dd87a106750e9e2b0823e86bb2184696434d9d1201bc696430f86ea17e217ecaa720c10a0e1de83b31b8506a664d8c93077630aa0d2c0b1032e1fea033c90f0b9e20ea01dc1a90506019c0d2803b0b52188431384dd05d60bf428e880885fb13141cb8252850700ec033832f019106a6033854a834b00ec19782d90191033e0d4893080cf019c197803a81971a342a640ab85fa24a2033c03b00ce0bac19680ab04a61584062c42f04360ff2055c03b00ce082412682cb05d6150c1418575053a032c1a640678aee00ec18782d702a60c4c19182db058e0f742ba8253241a0844217810114a601a406280670402069405584250eb21c440b680ce834b0314100842f020240bc211907b0eb222240d281ea840348ec23b8a2a834b076453f92e3107a167c4fb40ab80d215ac1148a67084e113c10081c70ae21afc7fb86e101561c441584067885e15d422b8067034a29fc11f88890b2607ac33581d9084e20f408d835c861f00ec19683230aea0c3c4b083dd0aea483421783a70b32108411f881d05c90e9e2ba83a700cf194403343a780d21a3411f81a50b2607ac2138aa3038e2c2c7fb430f8aea294c52a830f00750d7689689f0861f137c12688b485fb283c4f4907514150a1e21f887e80cf28dc245403b807617ac01d842d00cd08964dc87af13650626465846d11a1058627284c480cf441c1ee8575007610a414382eb0a82150c3988677064e17441ae864f047e058425d84e50bfa0fd41d3822505fa019c03488f903123fdc055876f176a23ac2008a6c83130bac38284650311019e172806708aa0c3c0de83c485fb0b5c16582fd22910a1e01d832707ba10a433b85d10bca294c52a85750ad60c4c11f868d0a9a131c26f9219241a0a64133880b034a0bac3c0828704560a740e387050eb24b0403486bc850f089c5358069050d0a667fb921d05310d363f2838485fb006432040c59252282c50889e9018a283a0f5c8d511ba238c24488e082ab132c359403ba20e00ec2ba85770f8e46d4058902905d607ac215815502a60d342a0854305fa1884167881f07e50bf681482c710660504192884f05ca0bf482f83970d690d365298a5512c20bf619282e50b9e17ec0d290d483d740a4175833505fa07ac2a085430d92207c28590c109ed07ae17e833514a629540f584dd059e153415285190d1a0d3417f838485fb0cd4166875905fa244a0f5c3352052430417288b70576480201dd10700760f742ba87090a86150433a81eb066a10ac0aa8153078a0b3c31085a91206))) (q (q (ReplayFast.packedGroup 6 0x10347578e671b023acc22dc43d23ad0d7e75a8ea51d6e31cc124804905ae362401a827d07663abc03e80af07c6003422a427d8ade1324034827d094e14e2051c06f0dae1a6c3c38d4701460d7c5a6445580d22e3a1a9c675220d05264d1806913520524189895f0a3a2c2c1478c65017244ec4d9414980ce01a44d4895f04b21474585828f0376319405c89b306ae05248bb82b30abe3f5c4374299817615e41f180690162204c01d83dd00ae26b48c2845b097212c428e84550532059c2aa835288b702ec2bc83e320522db405780470076015c1c882e688ab26cc4d58529135206c484e89b90eba42043aa89b108b62e8a21fcbf106721b6437f8366886f010c01f8ccc886b11a4013865a883b086c12a418f831e18da20dca1924fd0fa696c928107c90d1e30791ec866713545014283a44e0a0c6d983b71b5d0cae6bf83b31af90c4609781cc81db03b441242c384ae441a14bc03b0c6d0a5623e847314550a4e17182e500760034814422589be089414a8384844b089402584df05d60a4c02b82970c060b8c54285a90d0621a214bc2250526015c02584df052e0b4c16185f5150a0d1c4be80c8852f0a5c1618520852f180c171862d15090a4e26f82cb06da180a112c4df052e147411285610a91089626f82970a3a4524303816b089640843f041c189be0bac8148049044a070494c851d00f617fc1499305015d0a4e10c821b08361312112c04909be08945b684350a9508962b086dc8383012426f92ed236a0a5454d414f887e228a05cc975062202e4486806711620784149897b13be1d7c3c787610e9e07044bb896912f602e44868067116207840a789790632480a0a7c0b9121a019c112896912f6198c05d85950a520cac2e0897112da11c425e814f12d50cae05c890d066619dc4bd80bb047e04a42f8859b04021862188c0b9121a019c45881c112ee0aac4ae86d1086d0a4e149895d0172243403392cc852707044bb909d0ec21bc433a80bb0ffe11544bc85790a82150c149831113ae142c4b8896921a6449c159821110d10c4633a823f0a0e176410d920085270c643e58968838302e448680670bed053e3dc81b707ce49bc4b940b9817225dc2fb81c10622050405d929b0422085c0a741c1862205041498a5f062202e44bb81c112f625d44b6854b08e214b4197848b1dbd0c4605c8977055a25720aac211253504962e190cc817304944bc846507c622c405c82ab12b902e60e0812512f20f8c05d87ff017225b4058859514a629540aa832b062225a20aac25709be1314245851b0a6102e6092897912ea07044bd81dd0cee0c4c05c85b50c7e190c2f7859b0402171429483e3116225d40e0897b0cc60f744b680b1091625bc44d90de81730f740918975038225ec33181dd09421d843a7841d07ce04944bc875d0cee0f8c458848d017625bc05c83e912e61a240ac802b241a41a2092c9750ba20f8c458856b038225ec33181dd02821284155876112ba1e843e58969029e049487f81550aa1119e49d8a8b08121ef2188c975213a1d8437888428383070445882ab12ba208c188897908ab0cbc153431192ea42743b087a101761ffc1888971250215042a183fd13ae086c22a41c187c625dc05d82ad12ba119c94d8211042e0702233c14108ce201c52f446792ea07741f189770cda1284156895d0ec21bc405d929b052608444b4912708cb10a44b844558a0e4802227c6690cc628c2226c51b0e750d6e485891b06b6245a12fc51104bd0f1e0f181db12810dc603383e3175e27ca15dc4d10dce1ba43718787095a1e5c29a81cb89f2168a0c4c3e303120dc446741898ba20f8c46591330396062418989d920b20aec4608489078d06260e583e30ba244cc94081890d8e20043d941cb87c6174446181cb07c6232c23585d1235e41a433a87b30ace191c363437187c60dc421488c686e30f8c1b883c7a50223421b8c3e3004a15842bc8371113e44cc8d783e3119642743b086f1119e18344618471078e2764400848911810f1e2b387b302ce233c32388bf13b20d3c0958fe086e30f8c0ed81410ad6197c33b88cb119e072c84e87bd13162a2c2be8761006a132c3a7921f22610db626f91db06c30f8c01d42cd938a0b920d0cde3034108960348224858f0cd442c82c8844b4b344ae41ff8cd22ac20f4c1d30126060a0d0c225135501e64e3879080a301e497f82eb00f2079c05480d9014e014409a8825092e1ccc060c221209101e6034807918920144060800d03420b2c0f48c4907c6412c6f0902119ee173c23382ad130907a603389b7122e25744d9922b06ae23944d441a19892430494d40c1a5364a9402490c080f30034033833507c619e406082eb07be19044af853b00d24aec03c822300ce0f8c84b85cf042a06a4243824908aa1802060c00d00ce0cd486089a2815703043d8407981761e5495d4051801a019c19a404d89ca3d0c7968db71d463a241bb851506721302006c32f0017013417583c70016043c08b88408017002c02682cd078e019c1f1871b0a9631246f090211245002e02683c71bc206ec00581e70342043c08b80788017013416b825304220f1c0348de1059a0c8c08082290626019c1ef80ab0176070423c8a7f06c218dc8108483058e002c4a4802a80170f8c3358067122203444b2843d0062119c1b68ce10ada) (ReplayFast.packedGroup 6 0x50c0828ecb0bd610bc0a6c4191e42015433d8395070d00be05b83b3023203b40a6802f1b69016e287848b090618342188537074615ac40b402f8b3607f401780b101a2136417e80690546041c05c402fa09a166c0fe8191032e0bac7788289067e036426c80a7104a118c29a805b005d0cfe8268dfb0ab63a1c2cb83d31d4105360a68119816e0ecc1db8f3881db02dc1d983b71e7202dc1dd83b31c4234ac024833f1b6a066418480ed023103f623f80fc867f02dc1d983bb1a563bc41c5833f05b23bc42f48e8704ee3d041e982cb1d410f4e07285811f290e2e1d983bb1a56036406d8ef1009207d42b280bb104a037c053838b1e821024799846311da00ba1c5c2d9067f0da476540df8176193205bc0b71a7214a426340b7816e050479583bd1eba159c6e28043067e05dc78083d31c5e0a244ca86c30d4e10440848f65080e037c1c543d39e56159c6e2857f1eca1384215842d080e3d5c8dc908122a10cfe79583bd1eba02dc03385671b8a469419f840707173d5c2c59192816f3cac1de8f5d0a5215f405b83e909150cfe2088f64816f3cac1de8f5d1e02065c0bb857d0ace371402184d30a5216447b28ca1080e0cfc7ab858b0b2638bc14489950d761b0c33e86a7016e10bc80f85eb01be3b5c0a18108816f3d9465085931c5e02dc78084191e8a01548be8ed70bd60e2c1c38fd909de0f2c1e98e5f07ca1ce414790690f420d2c33a85db112d164e78082d906d23b5a2c8cf2b077a3d742bfc567082237122becf2b077a3d742b38dc501b6036419fc411080e3d947ab858b067e222a2b3c047029b06640a687dc81db03bc07691a4829b0664023814c825f065c09783cc8ab702bc0d28077025d0d561aa806707c643d2011c01f004507e60fc86828aab134c93b4539899a467229ac9a30e9505ae0b588c48a5f0ddc49c40ab87c602aa290c80505cd107e20f91268a2f044c30b44c98ca228da134c1f704d10ade26482b6897316bc419447383ce1d22011c0230dd9112e1758a7286370c6c41e42c78cba21da162c42123010a8e48b806711790576336815c82af0cbc1804149807615e2078cc310476337a055c06901e202e405d854b0a2e019c15182c70156007c8738c030bfe1f8c2af8b5f122e26cc4d589a708e623a491740ab8a960a8c163890f0156378406180bb053a01a4113815716be26d48cf814882af243c05d806901e20c4c3cc91c90c9e408467b900b02ae18141a489a1029226d2055c0c301760a742a580f10a2e036c055890f05890b1e28b84d8858b070426c80c30522089c94c85ff0afe036c033842f09722152078c0670a9603c416286251892193c2bf887081e3152c28b80f1058d0b16061854b03ce145c28e81f902ca212494c82c505390b1e7e781e703f24a641628849253503c628b91db09be1364033854b23b6137c28185171f9e4a6405485652042112c0788c49058d145e26e91da88cb01a444a42b1a2ae10f425f928d07f62d84231415f988e36fc6ed82b11bba36e40af836d807215bc72889d50a290ac6232836d1aba01a40af8c4704ae0ac4068910688cb0db46ae806902be119488380d10562311a1b6c1c1188e333406a815f0a2e0c4c034854b05963ea41b68225208635e419c895f11a9145e6ed8c471b36091426f80691b72057c0e08ccd01aa145c003c4cd000d145e1da85490a363722158cddb238236fa0afcc4702be37741588ccd1bb62b0c6df44ed878209f2003ce4b000e23fa158c2b11b92057c6ee8c471bb636e421bc3b304f90ac60af8ddd056235741f185e91af214440f8807d1bb6132462382490ad636e41b9827d077a375c6df919d0a2a13ac3bb83cb0d7219f41d49143087a0fac6e842b19bb601a421b8c4682bf057c62382491bb5057e6ed8069188e15ac158815f1ab90ac615881c119990ac662383e30562357403480d5117a13b41268d9b06d236aa276cddb188e15ac2768d648563311c6ed856b01aa0ac43d5423d808a133c034823d0d29145626682492422472a21bc56b02bf057c6df40a3886e0f0405143f38a3610f45c18a6f004e0fec32d84b30c5615dc8a643db80aa457c8a1420f948247341ed865124cd055e05c83f302ae083a285c1a301710cfe2c5812e86130cfc058413982720c22212c93d11010cfe1758193031a1c1408782d1008e0cfc24a8424867f1d6c19f8c170c0d04fe09f80ae8a0b066431b427d807209f208cc067023113ce02482e689cb3cd47a184091b6d136600682568973019c71388392175129e7cb8530890f075c431447d8c2610fa03fc13f00fd0546316882f14a6295428b812d230503c617382e1008e278c0cc806701e104b626e82f10a3204b20a6c06702a2053451942b18d7e1b84158435fa38a46748e591430ea245fa112c47d044a0d7c67f42259d6a08942b78eb708fa15ac0688809253202c4874854a844b08946fe8eb500d23aa40af8c7288fb08946fe8eb500d231cc8e08ea888ef0154927415f899e090c0af40a38706028c38b4225844a3a541b48e9886bf035463942259d6a3a6416b8d8906be08948148cff02f63a94266836d1cce09d403780b908ee034401d447783463a9467f8c73007623fc8b389c10c1508961af800d049a0892232c00d00750d7e75282d71b123a641af8cff02f63adc14684d30dbe3624563807100de)) (q (ReplayFast.packedGroup 6 0xb6411280fb0c26134403482490ade128c3be877b0eea1e1c2d184ab2499046600182cb05b20416208822481f70b2c16c82250006104474b40f985b20b2c112800301f2104474f40f985960b64112840f000503b62088ea081c3213486e40d7851a143c03890030f1a2f1a05ac24908a9027613b833900ea097a02fcac31dd1004e354869f0212004c02f809c8147134c05140879e4639fc23e8d2280b7058c2248c131f11000e01b82d905ae057c00182cb00b60cbc6db840b1baa10142f285ed1b9e02d40438dc70a46455a043cdd902be102c6ea80691b52361c043879b1fea01ec0528950816b3764622824900d236dc66580d5000e03e404fc43d14de10d2043cd770672057c2658581079213ac6de405b85ae000c01b8c451b6e00e416c805100b601240af8dd90996484c04f8323065a09346b1908b080a0e0c6e78087084604fa04fc05b006e0b6416b800300a201249098c451bb202d42578069049226dc04f8d631c4e021c4d5409f82be09240348db70072132c84584050b3e0e0c6e789b9010e108c1a9833a810f0694141405b85b20b5c0af8003006e37642658c45199600cc12480d500a236f402a8477243e1a442b5867d22e20f9201bc03b000b02ac4af400385b20b5c0af84d100d200dc309809f000a0f0401f8003148a1292001c09f05b20b5c0af80370c26016c0028405007e0f04001838f00d213443db83830a1a1444389871d0e321c5433e86990eea1a042d180871ada35d461b850106be001a043c2d905ae021c2b7852517062d62002c2d70596001465d809f00060b640af80370c2601a406b8cb90a22038419c800f077a171c37e8cc706ce038e21e91bc81af0b5c002809f00060b640af91d70b8e102c21e8cc6813f027c16b80051981027e16b8db5187a2b0c6d6405b85b20b5c0af82cb0b0235f4255806905b20b5c0af84d1006e184c16580050b0232ec36f853d0f1600fc8b6400385ae14a4002858305b2057c01b86130006115c20581a30c6e06044c9400385ae14a40028583000636bc6e2827d187d000e16b8529000a160c16c815f006e184c03484d10a1e14f43c5869d00063304038805b1879000e16c82d702be00dc3098529000a160c034850f000600fc3db400385b20b5c0af84d1006e184c034850f0a7a1e0c38f9255000a0b2c65d80031991016e019809e800b016c02482d905ae057c01b861300d21344165800500020cac0f9858101ae01ec2f480b701660f8c00684b102ee2c2c19b90e906ce26e44258a2f0dfa14ac27d40d78b02184c26880d71b5e35ac3a18339001e0f243c187970396493206bc3b31ade1444007878300c315bc926400580c2115c02d82d905ae057c01b861300d21344165800501ae038c5a680e10f063e843b38d7e81c72c246b38d6f000635aa002c04905960b6405b8565142212c48108b0a80070dcc2c081f30c2613442878a4d05763f043c1878909ce13a438f87750b4610142e984fd09f20adc001800507424aa419e85130871038630984d10a222d343c1800f9f421b8c00740d79b0a37146ba83390e55003e2c0800e80c30b6402d82d7006e01a403040b78bd200347fa40618a5218dc0af86130506284202dc2d705b201a401b82cb00c6016c030815f016e101406b82b11ae1035e16c82d702be02dc202837300fa01a401b82cb00c6016c030858103e601240fa851101ae455c21e84bf251a46041fd813716c203ec0e640d785b20b5c0af80370c2601a42688dbb0a4a13ac2b78fc2816f0b5c16c8069006e0b2c031805b00c2057c2688d6b0a220ce41588dad1b620de4275852480c3057c30985290c6e16641a580611b6635ac19c8a4708d6293a030c40b1ae60ce4502405b85b20b5c1658d7d02be360420582b11b0500de16c82d702be0b2c01b805b1b42369c0308d9c80c7149c4b18b0a80c330ec6bd858103e6018428685111fc635a49368b0a80c30dcc26882490ade367c27590cf0a71016e16b8c3b1b4e10dc6ce403785ae367416b8cbf006e35a40378c3b05b2057c03484d10782035447f403785ae32fc61d8d9d07820b6416b815f00d2134406a80370ac6368201bc40b1b4a149c0438b83080a368a018cc8304ee31a2015cc45196a104464d4009864e018a000c0b707660eec69580ed03fa02dc1d9802f008e36d400080690012019c05484d905fa02e40838916801300bc01880ed09aa02dc1d98069040e1afc3c380011e82143c778924d0ad624aa000c0ed016e0ecc01b80b7076603b40fe82fd016e0ecc0048f3301da046401780471b6a326401884d5040e143c35f87870d761c7c00080610916016c241860d0b6216a403a802b06663a1c0e181f90ad62082030c6bb03da05dc08292ee801302dc1d980ed005e011c6da8c99003200c426a820700121aec33e81ed06ee05348cd40098012039475082cf22fa3b2a000c0b7076601a4076802f008e36d40fe82fd04661b0c34b80a90172034464c8107000100de1448ef0805f01a401780ed09aa02dc1d98c99006e081c35f87870d861a5c35d871f0232018464c803703fa034417e806500aa3c82030c0ad00da016a017c0ed09aa02dc1d98c99006e081c0178119076e06646da8c9902ee08ec36186970d7600dc7a08bc903da041435292ef00120384071841300c21d1406b80d30d11041633e83770282) (ReplayFast.packedGroup 6 0x39fc29787430bf101463098277027d01360018013081200ac0188035082200bc16582d905ae02cc2f480fb016e0f8c00681e721d22dcc257807921aa030c11b83cd025e389c72b4035806a017c0098031005e03b4001804d21ba1b9c36b861300d203840bb80b31d0e144412d404d805e017c0768337067203ec74340318026000c2088030806b004c2088002806300dc16c84f7005e03b4009858103e6000c16b8f3f0062437437586e908a61394026803500fa2e0c791850d09d60dd42564035800600ac01a80ed01ca07cc01b8f2d06ee1a1c02a8f22809b0b5c16c803709ca004c001845301da00c486e86eb0e4e00ac0088f2309d6472c260850d0732455c796403180be03b401b8337067203ec744402f806e00bc00180ed0056017c00982d908220b2c16b8f230062104422984e500a23cfc01a80e503e60dd41ed8419009901461a6807108b63cb2026c4e508a63c8c79f817b006a10ec0268051085e0504102810924c22064351404d9e7e3c8c275805506ea17442f685e50502027c796804d052201c472c86870efe0412018c4111a5900be02f80130c260b64076800305ae00bc018817b051a10fc0298411209a147c743845b1e5500c62088d2a805f017c0098613006e0b6427b80ed0056000c16b802f00621044678835d00b60ce4692840f0b8e03840718d2880b733c41ae83d28063184c01a80e502f60a34204843f0822103c7418e8500623a04029c3bb01ad00c62c081f3087a021c018841907ee0fd401384bf075900c6275837507b6450c03687210ed60eb2017c05f0026184c0768003005e05ec14680e1066e33dc01b802f00be004c0018411051a00ac0298031049a15bc06a8249031226d2029c03705b213dc02f80130c2600bc1468053175600aa029c0030026017c076817b01c20cdc2c0802b006a039416b86cf0d9a1a9c34e87750dd204242d189fd028217441748335049a02e40cd909300da035404d40318ab2035c72a402f80be004c01b82d909ee03b42c0800303e60b5c20784110b8e34a422d8d2506ee143c017876d0f0e01a4030402f89d6348a009c05f000600ac07680e503e600dc16c802f0062014c7bc8d4f02f63d0c009840d080e3ddc7b8843d0905014e017803705b200c416b81a31e86000c02f8d4f02f600ac07680e503e60b2c7bc84071ee2014c009845b00b63a4c9789167067209d446a40139e860dcc6a780351ece15b403880130e3a2e62029c2d9006e00bc015803101aa353a018c2d9005e00dc01880630bd23a4c06f8049000600ac01a80ed01ca484c0578f6700ee01ec114824d1cc63de402981ee80f73d0c7fa84b3080e10347b8812f1eed00c606f802f006e0b647a1804900060cbc203840d1ee23ddc0cb8ff5096600c42ad406385b200dc16b8050805f027403d8003005600d401b82d905ae13dc050802f00c609242b78e510ffa028c1268e5c8147062446640639e8200041de81191ee900be04e80a112be012401582cb05b2018c2f4802f001a0f8c05a40a1813a01a416c80a10bd200341f18904814301ec4af806911ad027603d805f005600dc00182d909ee01a401a809d02f6028c1e080a10ef1028e7a08ac31e4902766a68e511a6501ee02f802b01da00dc16c80d5013a34bc2698d4d0ade09f42b68d3300f614549598cf8813b03442f4802b00be03b416c82d701463d04748809d1eca147c08cc2b120ed027681f86d30139028e015803705b203442f4804900be000c07680a31d1609f41d992131d19028e27b807b1e4a09f41de83b31e9e3d1c15884071e9501ee28883390ade0924034919d0eee3e8412d405f80be0b6401b8f191dea0b5c03d83c1077a0ecc6908f131e0a0ac44cf407b80be0b6478b8ef5006e3c6413e802a80bf000c2088ef1000600ac03d80a30822017a082c2370a9d028e01b80a280f700dc03d80a380061044779407b89a203b42c08003082201ec2888ef1005603b40f982490ade0c3c774407b80060b6416b840f081229c46898e6f1dda02dc2f480b3096600c6061812e805700dc01882d905ae00aa018c2d9006232440018411190500c607680370006046403d8613082200c4615817b051a10fc2078c69192e116c0d480d7192500c6001807b01da104408c80a302ee05fc64b80b318d200c41e982b11925028e03d8613023203b40018411014604146348031027f0ce4070410580920b2c2f480fb016615941a781971f02030c329814e8147000c2078c9680f7046400182cb05b20b5c05181050092327402184d3027e05dc0bf8cb100f602cc636851102864aac3db87130e2e18347d08787128a4ac465241438766329403e843d07520f7c05640b38092444203dc277016601ec636413f993a134c2068cb1027e01a4955871d0e0627e41b3926d12ad04fe1d982b11949028e61a817b051a32740518c6d09a60f042068ac7196201c422d8ca482330b6416b9084820b03b416c8337067231b407dc2d908be02da07cc05509e208c410940ed85960b6401b800301da041475140ed85960b64112800301da0b2c16c8225000603e42088c6e81f30b2c16c822501f6184c26880f9006e000c16b8119027e174402881430ade102474e814d19f60d0406a88f3250209fa0a6c56f049217a415887430a6e1e14340919d1d35050e13b828d1cca17a467d413f8596)))) (q (q (q (ReplayFast.packedGroup 6 0x63c0bf8567162e03c415884091781063e0bf856702fe063c0788405039610441588b22839703c426b813f082206a65528b2f163e04b41d9839c831f03c42088b1a808700e40218aa482ff04bc572812f02fe2bc420280f082ff04bc0c7817f15d9063e0978ae1091e123421e845b252e2b641a58adb0672292a0bfc12f027e2bf428783b302121c7c3c1812f027e2bf40788ae100d2400a0a6c491091a296a097c13f025e2f345dc8bc915862aca097c17f029a03c426b849d027e04bc5fa841108162cbc60880f3087a0fdc94684810906108c0c7412f89ae127401f83c1025e1c4c33e915917aa06a42058bdc8353123c246843d14c105fe01f813f17c23064562812f1f8e04b20a6c0f1007e101409f8c05025e1c4c33e8bd922b2300209fc0f1029a06a426b813f02fe12740d8840517d6146c2a48c0109be2d1c5ec8abd22b2090c33e83d082ff1014578413f81e205340d4813f09ae12440bf803b15ba2be45748655154105561c983f4827f03c40d4814d09ae124c247848d02aa146c0d8854909be102c09f80ab07be29ec50a843d04e104fe248803b027e10f46068bdd158219545c941b1892612341f1814307ba295c04a88fa82ab055407881a909ae12742058bef01e206a42818411163e408c21484210ee203220d4c0f1092612442468bc917722acc2658655170a00ec00683df0006274c1218b3a8317163c4b38287205d062605d8069092212342a4854d0aee0bac0c485fd0b92286a0c4c48f091a288a0c0c5750aee12e20a6c14d02ff124c24683df00d228520b1c40b08222c9a0aac0690285053e055814d807607040348143058503c65668be7183a03c45ab9159101a1ca2078c06901e2050e249848d07ba2852078c0f11842137c8ed8b710a92146c5fc806924ba1cbc36d8766827f123c2468a2312020aa45464119876649547ce855481e32f9c566811916ae124c2488055070e1c8c33e872d0e2604fc580804917a2134c01c810907062fe41de8c1501e240aa09fc493092201541c3867d0e2600cc5e8812f89a6470a096c4930922494208ccbd1159a13540228be682130ecc92a41058926123c28783b307361c7c3898278808b01a40228493092208ec02a820315ee0e1a07dc56f047903c60cc815f0562101c60440ed83ce08a40768fcf0152029c11681f51fea04d425880d9104a125c330895e81db019c11480e580d2157a071c46b08c2288a070cfe903d1037e2398c6481af035c0538c6481af079c43c800d0a4102de0f388790f7625fc01540b5842a00c2057c3c1006101b610d806c8147075405c40a18142015c1f187c70a522d7c0518a55044e01a414c89b90c9619244a981b081472d7c33a829881430014883407b82ce49ca03cd01b136501b637c881a80b7214402d406389be00ec12b406185560ab447183e3145d016e44280b880a70744383403180da01a40298a0f00c2016c4f480bb125200c4232815506f9014e03d805280c30f8c02980610cea00ec834406180d20f8c50588d703be014c5088061141e00ec012406180d2014c189805b240627a202dc07900a702ec0298063024a014c861806305d602ec0308053004a0a9c52a809d0b6a01a402d892907c6235c0ec8a1113d20484505866309421d84378831705e50276096812880c301a402d892913d204840308a0d017219bc18b903b1415018e0348053013a018c4f4409d80d2283c02d892900a6211450540878d261544159859b005501ee197805280f30c8c029406d80b60cb402940318062014c23289a312be086c006807900d20bac05c830d06ca098c50885a90b621312018c06908ca0184068830d017200c41b28a110bfe0c1c036406188ca016c0308079878e079c061805305d601a450689291416268c4f4866d0422086418b90b908e61f9c503406180a6085c030406d80d202ec49489e91416283c556929a80c7085c12a406184aa014a02fc1e50fe5016e029805b0ac20bac03482550422085c10d842d16a227a45078a0b00be284431c83fd140e449c37a909c80bf01a403388d703be480c505405b80ce1192029c90907c623e2028c2fd00a20ed4078405188023282026c0510456014c630822f0099014e1158247009901461158245009b000c62e402b80560b92017cd9d187600bc02680511aa636a46d384ed197e09f41d98da10092484a028c0691b4e07f42b4802f1b522f5c60f8d9e809b034461d8d9d1b4e00e40178da91ca2367a017cd9d006e00bc6c582391aa601a40e08cbf1876091406a80071b4d00c6034800511ad00be175802f1b3a00dc6d38c3b1b3e00c40a88da5076236848c2803587ba1132018c4cd1b16057c2ea861b08320a4c20283f91b4500be423851b1876369c1248cbf01aa01a41758d9d006e0efc6c58da5105e057c01785d51aa6137c2a488f507c62382017cd9d0316211c20283f31b4500ae00182e280271584702401180de0f6a007c4dd0c3a0bc2001c0ed0026017c0018031006a00ac30984d10b0209dc19c851121ba003c37387830f2e1b5c29b85a304be13e400884c0805701340018013081200ac02f803508223a0c1a58051020e05dc01782d90162019c006824906b501460268003002603b402f80310822103c0288e85009a000c0098409005603b42c08031006a104474184d1005e07cc2b782490562) (ReplayFast.packedGroup 6 0x2dd40738493092203c459d8133027e010410386bb0cfa1cfc1f784a9156601541c6413f899e2f22099c01f17420bac1448151179903c6169801e815b00a4056813f0e821c840968ab2815b007c16a8b7480530ffc20383e703de00440148039025a0154394867d0d321b143bb80f102662c3459381fb015a0124582824317ae47dc29c40ad825a19f43898b99099a0044249848d015a44240b0817b0286053451c417b803e166c24781ad0c7a123451e842b0852253c46c8a8e82c304b433e84eb0eee007c245862d18462cba0a1c3a5032e083c531807d026d02b6008801f091e124424688c915020f741ef89ff150e2cbc0d4852d00fa2a245d280ac8267004400f856705aa2df2078c0111656159c606402980222a942b38ac08023123c246818f002226642498a7b00520f7c0ec8a608023063c0148493091a004452b83df0fb2282a008c0290266026407883c102c200440da8143165e05ec5d941438286007a0dac02901e20ed40088b1f02f62e9a099c02901e212340c7898f07820584008801f036a04cc4ff843d03d906d60c7848d09260f744cb4161831e00a40b083e307ba124c246899714ae024c47d4161892612340b08a57091a06d40b08029031e0f7c3ec4161803e058422681e8836b06d403383df031e00440788029092612344cb8a5712960efc0838b26836b063c014848d036322bc505418f8022068c0c7801f03f2063c00880f10052007c2478491091a0f740d88a8114c20f040998b2f07ae12043118629047e108489b41b1831e0f740d88133006106c623f818f07ba123421e868f002207b20c7c01101e200a4249848f091a29ec0d88a570782063c21e847f036a07b689b8b2e836b00a4101801e831f124c246848f14f605a40088029104e063a0d8c48d092603c4014801f14ae0ed41e0816117ea06c44ff401181e200a400f8493091a00440f683b5078205845fa82d509ba18b45bc848b014a2e9c0da8a4924660ce45b441f98c5a0f742a541ed8926123452b81b580224b620b0c0f100520ed41df8bee826703c4014801f076a0f041df8bf513fe2fba01ad1ab07550046008803503d2124c246813314ad053600f859b092606b431e848d085610a44a588d914f904ce008803503d205340f6801f091e12341eb83d90266058489f9109147905860a68101003e166c32281ad036a18f42468a3522123eec223844905e203dc1898a6923122502099c3d907ae004401a81e9003e04cc89f84470892040400f859b035a18f424682f101ee29a446c89408267004401a81e9029a040400f859b035a18f42468133084e170453488d908562502099c011006a07a42468101029a007c2cd81ad0c7a04cc4a088d9085229a201ac01f0a3607cc26e80350b16408c89f844705d6172430e836a806b007c008803502c107ce26e86270aee15120b0c51b09ba2a542a64011888a00441ec83d703f2040401480f7040a05840f94205803e166c24781ad0c7a12345308941146a110c46c82f114d107ce00f928503da03c40f980288023007c94281ed005203c401f837309261244246853b10fa295c1e0816117c630145c08b6f18322b2407480108407146c0d889e083f3007c94281f9221223220fcc01f250a44240f680f10052124424683dd14b627fc0f9c3c117c630145c081ef827e1d04390803c83db0b5400f41e981e200a41e083bf182107660498900831f06c41f24163812a02e2078c0f10051050e26e8143253d03c65dc8bc922b21c8c39680f1177a19f43bb84eb156605846118bcc82c3007c26e851b03621522078c01f0926494c92e839f07722d945e68bc509ba18b4919403da2b204b4562402995ca2be400f8031007a2bf41de8af515d22a8409687250d0a03c4568802915e20b5456d813f8b0a03a41f7403d8062007c26e80f115a20e0409f883515f215d42bb803d05d6258416e85d10bc22b54475868d02c104fe00f84dd01e22b4431686210c4e2bd417583b107fe2bb4578851b22f603cc2e4818106d504be1d8803081e303c457a840d15c903c6572840715e22be4014c01f0b162ba48ac87230e5a008c57e810915da4a2421e9181004e1204210862908d1008e2c5862d106a460c446857505e1007e097813f01e2007c011802902c62b945e68bc5081e2c5c1848b3b031e1aec92b418f8e3e063c5de83b724a9063e023921282c700a4011801f025e04fc078840b02c6304457a83091696063c35d867d025a2f720c7cfd1175905fe5958309169d008e00f817f031e04bc5728069162e036406d828b027e2f340788bc50c22019c24882eb1392063444786370eb6008c510418f80ce04bc09f80f10922063c205840502c62bd45fe804701b60364175896508c60634447863700d22eb43ad80230c2628820e5c3bd0061063e09f80f1081630420bfc01f01e205fc2078bc482ff03c408081628053007c09f8ab300622b041de8ac8803f03c409f818f179a007c5d0861300d2123c2468a2308fe28aa00fc18f02fe159c58b80f1027e2f34268801f00922acc59d848b0c1a00a435f878708122f041588bbd0a1e01a429b856f179100a6078823b0fd9007e241848b0bfa05fc0e581d9003e00a44df80b10922123406d87a3084601a450d41d98906063c0bf8567162e03c405680db01b210245e0844106220fc41ef88c88397)) (q (ReplayFast.packedGroup 6 0x106c6b0842f0a82150c8a490c713ae01447c5906c80a31584327404f808e002401082eb0346441c33a81bf083610bc2a085430c4a275c1d34047807a00b620d8021007500260109107001200b400c80470056417c02482e7004200ec930402d804200b401e803b083500f60109106805b0024010802d06120664087850505c2417c4be86330cea0322016c02105ce40a450c85e905360b9c81486370042071c0d2400985d600b4004803d009e00ac15e8416809f01dc0cc88790f4a0164380403d805a0bac3828327064a00b40de81c30056067c23f87f4801300b40e381bd0386011c02487d7005643040cf82e705f603f4004906c805b00f4016804709e500b6175802d007a1ccc0278051027a017c0cc802b085e0c140d3405f827a1e940d3842e80a30f340e686370326251a027c13100bd00f6010803d0076141201ec02100560be41e68296805b1f1c010c051004200f493d81691f9e0bac0f392d1111e013c03380d100d200c407180790b5a423c0d580ed10de3e5c016821d05a604e203cc0050c6d0146010803d24f605a47e782eb03ce4b44447804f01a2000c0288229001a423c0348031005b356401680e300f2101c2bd8c9680f33cc4653837f0c7500b62bd802c80a300840f392d1007a01441b78fcf05d6223c06c806701820cd2028c0030ce616b419382cc807b3f3c17581e700424b44447818d0eb6268a010cfcf014e02a417580d9079a04d40cc819107c6014405b802b007a008482f80ab0fd20d12028c13700ce24fa01ecfcf0332029c05482eb01b20f3409a81370322019c05b802b0042417c183842e801702ec88383530291001e18980bb00d2001c005803d11ba13fc09188db0b9a415425b88d511c6141c1919106807b0f8c005810703a205040038177062601a41918327005213fc2379057035e1d7c7f48185007a425c1568752807b002c18983e3000e0c8c01484ff035e0744237810702820c9c82b875f1fd206144d1822305fe0bdc4af80ab02ee01e431b802b0e3600f2014c069005226ca01ec4570c1a0f8c003806900160504193895f0006041c0e88177062613fc82b81af0ec21d7c3558fe9028e060c019808b1bc2467c4c3898519ee099c01e850d049208ec3658e2100a21eda03cc2eb020e05dc18980bb0b360b6c2d485b1098a1764131823f130e26144c18629068e11bc2b78dd48017001c034800b008b019c03483e3126602ec15693010545002e19288a0800f0c4c05d8069000e010c005804500f2441c25b80610cea052203cc06907c6019c032c2ad1265002e0348313000e010c00588dd07c600a61568a26801701a427f812111a60f8c15689f2800f002c032846f00d20c4c27f812111a60f8c4f9866d03a2041c82b87610d56051c006859b0e8e06bc3af8fe903060504114832f005227d4003834680cb041c0e880bb00d223744f8832f00ca28a2005c0690016011646e80671261002e034832d124a11bc03488a107c624cc1f087610f4201a419789350aa2166c005402980d20c4c02181d5005201144988959124a0f843b0800b0f42166c2a8404580d202ec0838045145227c4032d29b04220c6a022c107062619b427f8023215a48bc08f811d011e025c41688290cfd010e15189b3220a269a01ec177062601a41918327212e0a8c4d989a300f20d5c083802305ee26a404588e480530c4c03488dd114222f427f81210646234a011c66d216e13fa00fc2eb003e008c2d2800f8c42003a011c01f09ba19dc2f080ca803f0f8c3e38677007617bc10685c30382095c3e48056802300a45dc8029003e008c00882db16350046014840717b200442068bdc802300a400f858b004617ac01e8b3f0022460c1588be3020a2f52011c03d00522cfc5f08011003e2e240218bdd0ace2c6c203824117b21aec01182b10e3e0112021c029015a007c032801122f6108c021875880cb00a41ff8bd8808b2f540848be2807b00a45dc8065007a02fc00f802900222c6c2038bd90562008c5ea804517c502fe0148bdd005200f4056c40d163501960148be0808b01a42b78118808703cc023806712ca0bac0c68193111e02fc09d81cc807b0b7400f4029805200f45e08043168e136c0228abc808700a401e804317d601946028abd025a19f43bb86af1801019600f84e10a360622021c1f5005200f45e0801f00863014018815107622ff2021c4930922134c1d98109073a1c7c1c38713242d00f601e8ab3025a1ca434587230e5a010c5e6867d0eee1abc5e44043803e162c008814f16ca03e492e8b5b177a07dc8ae851b24be111c0f98396807b010c00f80ad007a2b1439486990d8a019489a8b9705b22d3a056c043003e2b140568b9705b208ec5a740ad848a2b12032c055007200440328af3226a03440bf40438086456439486c5003e039c0568aa905b62a0c55740e780864564391872d0e521b1400f801114ee039c582840d16960ac40118b4302122d4a073d1590e521b1453b80430062007c008856701e62d2c1de83b116a62d0c0c0844c808745643948699099a007c24882d905ba010c05680e71622186c125832122fd039e8ac87230e5a1ca434c801f00221f442068b930562008c5c68109173502b68ac87230e5a007c0088aa5081a2b04158802315720424564404185d60542014c029015a2c5c2018bc503de) (ReplayFast.packedGroup 6 0x11c0118d99008632f401a8031076a364428d929d006a008c6cc83f31b25011e0218cbd187215ac06a82490392363a021c043008b095c0054043804607046cc4023928630e46cb80230e2a1a043578d8e807b0efc0184035806a32f46ca8031077e363201acd951b1a00d46c68d95007a0f748c2812f1b2100f66c68d950a96002401880b107620f7c8c28d90806b072c6cc4029809e152a011c4d30706008c0af8d8d07820ecc1de8cbd1b22365403e9291228a0bc46c78c391b2e14a42b7836d0a2a49fc1e580348047166c6c68d930a7e0f041d98cbd05623642005c06905d6002c1f189a312be0014108828f008a008c014803d136a0c740218a01008e415405c404787c601a4004883f145d010e0ee83e300d2098402180b90012079c63280a9092e28bc09a813713be27cc11a8a1c80870f8c03484b702b628ba01ec66f008a076c156800b07c600a401189a30422019c05d8069085226bc09187eb008600c43b0875f01162db423586f11fd200f405c80a900be157c89389a6807b00f481d4043855a002c1f18029004601144d1895f051e019c068806918ca06ec05c90551352126c2af8042807b0da49124023801601a4022803d008e042c011806907c606e40f38753233e2612023c045007a002c034806710de0ab487c80230372079c05c909706ae2772022c00b00ce0f8c0348065122d00f600583e30052268c1088069007a011483a91a8808b01a4704403d80d226d44f984151459008e01e800b07c602ec03390b916da022c014806910de268c4af828f01a2439c022822304d202e40598b5f136a041c2378022807b002c05d806721722db44d1895f051e0344034833521ce088c13480070171002e01e8353220e0bac05d85790a82150c0e2803d220e0d4c05d8579001602ec01e91070a820f7490a804d00d221cc2a1803100b20d4c00480570a6218943278397008e154c241404d807a0d4c88382eb017615e401d800e807b01a401e867103c612843b086f1009a01ac047910700c219dc05d80690af200ec216842900ae157c92489ae80d7441c030867705d602ec2e1832700d615e2026c06100d219c40f184a105561d84378804d00f608440478315224e10a446d407b8176441c33b804d0af2088c4c684c280c301a403089b900f6245c01e8069136e167c45e81df220e12244ef89a90ec21e842a889a710021f5c05c8365090e14a4899407b80d201844db89b90b3e22f40ef910702820c84046803d034200c49018f0d134e18fc3238a510a5246ba030c069055601ec030809d014e16dc46d86650b3e228405085730172441c05d81eb0c8e47ac3248148814f01a415588a103b60c7c786803c814301a415588a103b601ec18f9107066a023c02b81210b7208447da82490f51027603d831f00c201a404e808f08b200f204ec069007a01ec18f82ab00c201a40f181eb1e1a16d4400408f80d2269c15588d2811b01a4155909680c301a4030407b85561e4a00fc01f13861f2c03d401f80120094529801f004a002452a401f804a0c4c046801f00f6287c12b408d862601ec01282eb011a04a42df85bd04ae137c382801c811b0c4c03d80250cee0bac16e82510ac2086c2c487050e9901ee47b867720d223dc33b82eb062601ec2ae808d131a1a3428c851d21d6011a046c8f70626023409485c301c902361c8807b8626015a03cc92f036e24b2035ca550139003e03585410a8612ec007810280ef02ac825406d803e009202fc2210c3d01661f1804f801202c2010c92901262282009c2eb0d050026010801300b20024027803b0141002600485b10b52013c009802105d6017c08981a30c52188c005811303ca396c0cd90fd05be0b24341823f060614d202fc0090b5a004c02c862d0c4e18840d18f8505b60b54874842f1f7602ec29a8047047d01660098021017649fc883404f8026002416e82d913a24a4c2d682d306620ca40cd8015085e18a43118fbb0f9214d2009c009002618b402782dd0382068a027c0590012004c3168021009e071c3ac808c809f0164027805e80b30024009862d1f0a016402fc99d0012004c3108627017608fa02cc009002618b40d182d50026002426e86210c4e0bac8748059047e16a434140598a3a137432b858700da0a92027c0090026137494c90e90b1a0a9410d8252802300443504013817649fc009802121c9004e00485ff21d201ec16782568013004c02780090c6d013e02781e500260bac0b390b104c21f040cf8be50d59002602c800900262122016c1e520660672004c04f005a00241758385053608640e380c70f85016602781e50026147494c8164809f004c4248013009e01648d7862e80b3004c016804f0cea1f0400482a705d603141c2404f805a004c01086370f4a247406440138042004c02c802d001201dc02f826d053a086c02785330cea106c24c8902809f0024010807704160bac009805f04da0a7410d85d9042e086414d847f032a21e428b8265009e172203bc02d04ae002202fc049236a07042f4841714320a6a02cc47f16663fb42d0404f8cea2642016c02d009e008402c805f019218da02fc47f153d016601083e480a302ec956404f804200ec33991c70ce6008483490e4808f13d41138867102900f646e82ab1365002602380090bae011c00482eb009e045c01e8675037e))) (q (q (ReplayFast.packedGroup 6 0x7c18480690096284c0238d131a2e25941d891cf1a35006e001801921960c5c01a4017811223d47cb40158016019c19780150036005c43c8153000e0c4c05d80690096094c108806b0292009433a886c80d7002c033832f0646001c483806b0069009603480b900160cbc19183130176052433a83630f6a009425b89f680d701a400d8017002a040443a88790032028c18d406780960112032c03700d2019449a8a2900c20c4c05d927f1462019c3d7803080cf01a4189800b017649fc51884b70172113c834800711c2078444b8f8105660c8c00189f5024200c412984710422443c839406580c2002c191806900ca3ebc1088067004a27c2033c00700d2002c191806100ca3ebc108821b01760a6c0a4867500060c4c175807700ce01ac13184b701722dcc7c084c5059e002c03184e280ef002c1088061064601a4012892480cb018405d800b000e052433a864906460c4c0348065038608441478351111201ae033806b10f627c2035d07513ce0d649154067913228aa030c00700160184197890680c3001c006800b065a0c8c001801903fe00d6034806111a500660349179126500360348954800f00340348019001202e40688006801b02ec0059301001a019c03480191f2e0024825807704ae00c4059880e801b02ec825800b2536086c175801900ee0c04006845d0b55006601a801900d6002c05d929b043208449808069017a01e4006859b00f601fc2dc91130cd63ff203fc069017228c425b8a2880f7030c03382eb01be10ba03cc0bb00164c0400c8069006a02f4825807707be00c429d807901b63b6203cc0bb2096002c94d83df0a76086406182eb217201e400580b304ad01e624a84730152223c399846300f500d600c806900ce24dc03c808b00d624d42dc83e30176002c94d82190422030c98082eb1f2e01fc239892d224e1bcc3b2893103c600d203fc93701720b1c0ea8bb10e161c3437886b105e606bc23d818680f3030c05d800b2602019c0348c651f2e02e425b89308033002c00c806b01764a6c10c8211018601dc175807900ce01a449b803106aa24c423680df058e122c788407980ce01a449b803106aa24c423683e31266078c24f875f0f1e12d449387610de21d3c4968079025616ec0b9860905e9006600580bb25360864061930105d601fc00c81e701be145a00cc07f00ce248405d800b0186412c94d821900fe02340dc832f043601dc047801901e6095c16e826f041a33dc88584850169023e033871b00160cbc37b8256811b125406e407f80d6048400580bb260201dc03f8069040202e408383e30916375434786711ba640ec2b7837080ff002c05d81e701864a6c10c82eb18ca223c23180a90e66037c82583df0a7601ee93d8481239e49ac42e406b801602ec980806700d201ec51d80bb00164c04034806b13ea01dc0ab806900fe02e405d800b260201ec1b48067124a0c4c1f189f303b6412c12c89f708ea0234080815d068627bc4f38173011d023603480bb00164c044fb807b062602340dc808f84ae01a405d800b260227dc03f80b92096096494d821b04de24644f3408d80d201fc05c80bb00164c0403589f500f60c4c82582592536086c17590b91232279c13187ad01660b9a03fc0bb00164c04034807b06d2019c49281db07c627cc94d82192096030c175800903ce037c63289f700fe223c01880f508c61bec296847113de12f41e280a513cd01ee03480bb00164c0403589f500ee055c17580bb00164c0494d904b043601a403589f50fa601a405d800b260227dc175929b018608644f884b701ae02e2035c0690176002c9808067124a0c841f189f30cce4a6c10c80c305d602344f680df017201ec035408d80d202ec005930113e2019c49281db06420f8c4f9866708cd01ee0338107124901ae03480bb00164c044f880690176002c98083e313e620a40688229225a06cc0d7811d07be27ac8f685571ef61d7439b907d07aa00c47bf8395012e046a032c00b0006094a012c5b90ac20f8c0a4867500d20cb41898025126228ac88986ef0f3e1cd2012c32d0ac20f8c0a4867506c201a483a8025126d018615789f280bf01a413940598202115c0be850a809b179c3149150808f024c0b14021801218b401080471a22340c02684051a11013602380211a06010c315862d009a0014064404d9a2214240c584110045011e0218503016240d4023901f07f611042118824808f18b40588067206a0bb46c940218c5a010c3158021245a002406485030906011c6c983f3088202ec0884047815618943f4848300ce0bac315862d14d61c6c624895b07be062c2e691d9142e012c4df40218012011c31685090c5601340c585fb0c5a011c026810105de010c22b8005085a016405c81b102f2415c3b086ab1106008202cc0590062025445c88b3245e227202cc091013223bc47988a511e2048c802404d8c5a00ac1fc8d92808f010c31680c900ce10ba021c54305d6010c30e89030c9e13d402b4043817612ec004854105d618ac1fe858f07ba48341bd8483038649ac3308ff6806b03342504025804a1f2c034803500623e5c3d78930806b00d40ef836920d2197c0128959250215843e58069058e109449289311f020acc16080cf20e61d843788ba904220a745048253009209b201ac06907c62282011cd8d1b2e) (ReplayFast.packedGroup 6 0x1a400a8f968003000400f800580da005a000c03100d20f7400f800f000a352c1e180011a5614ec61880390056247c66f402b803e003c6a583dd0a7633d428882290ad60ccc3068481087a350420284071a9a0b6c664400587ba003c002853b00c5001600283c1045215ac64c825d1d0d00160078e8f000a01bc0bb8229001e32cc7a880d50066026c4a68476800b00c4002800f00c500161ee853b01763fdc90a802b0386428c02d8004803f00b401485d7005a00c4007801f137900b600a80410062003c03483c3137a015c02c8009091500a601d8256804331dc010801119010086014802d00d631340108289005e31f41de9090805f00a4016804d009631e2016c029004600c41d983bd18f231f420382b118f500a629488df0061002600485ad0ce600444564019802a0062012d0d10051005e032801580160cb400580bb002a003c94083dd04ae09ac01d829b0a76009405a4015801602ec00a826b05350056005826b04aa086400a825704124904215842d017601a400b800903ca01cc1c4867900ba2db42ee85b31545005e005903304ae095410d8069003610b43e580b9002e010c01a80070fd61da4387826f055e1e9c1ab802c803b1cf40274015802a044c07b808301de011c0388174802f075c0e9803e8023003c034801b055e01a400e803d002202e4083800f006e005c0178369004500760058037083a003c281800f001600dc93e801d002e1f7a008c0090021003633b8028800f001c0064035800e00d202fc00700bd01ce175829e80e30bac0b7406b800e0c22033c00702d9017600381ea80ab001c509404f85d61eb2026c007057101261758600808f0bac0b84043800e241a020c007016100fe00388dc807b001c450402d800e2352012c5d709150086641802d005e00842088c90804300b40178069007a313c270802118520094645803f000a13340208407191e32241e0858b009a4aac38e869f008e321c038915502ee010a023c2c5013d010e28787130e2e1c7c3c383a1149a10c4855402d804230a4016800f002f001c00b4041801e10442068c9113fe322a01ec1fd004230a401883c1191e00dc0224021800a00f46278021191e320c07d8c84807b00f40188041190e0ecc64140418092001c909403d8382323a016c0af191d00ae33a8029801e41a2013cee700863b92002c0051d7a00dc78a802b00523472002c031000a3bc41e080271a39001678a8ef1005a00bc002804110d50016007854b000a00f4787402d805a011c78a8007061200ac68e4047800e00b41848d1d0016003c7788031076a3c0428d8e48807b347401e8ef0805b4884005402b815e3bc2014c0271de10016002804e804f001c0188027077a3c3c000807d14ba00bc15884071e11009e78a8021801e001c01440118a96003e1ee83e30ad600dc29485750aee002c114825724fa00ec034803100420144013802d069202e400792330a9a0a5428680a300222374471802b06ca3ac421685d511c100ae521898d142500462978069022a011c55584cd1a6230bc69b81f100ea0154275853901a600e43bb877f1f4219f435c867b00e61a5c8049143056a0fb4093801115e603aa007c069006e095c01d8051005a02e42bb857500ae0f8c175800f043e09ec23c80691f2e1fc421587110b1e0552010c03100d200dc12b803b24fa015c1f182eb08ae0a1402084f50056003c10f80090042240c90687f1090602e43fc80a30b1e011c02e90570bc60564070875e805700dc02b927d050a13d4328804105d6294c2a6851b091613248e88481239e1fdc1fc802a804f146c15f91f123b215347d58027097100b6016801e80c700040a54059842e3e5a016c1130059014e7358ced078239b2028ca250a62146c00580bb24fa15241ee920c802746ec009404b876600c2021c56f00d2006e513804b085a010c0058fb70096006c05d8933062e04944f9401b8626006a025ca2d0016010c19083191266093c4f940439f6e006e80d800b00a2018400d89f3042e478a00dd01b20e21d843d0806100a20cdc378874f0036078c0298933085a28b42a8859b00b228740259203145e17fc0214059a1a61ee4074841e80a741c43b080610de2002c4228a2d04aa08448704051930a28040048359145d012e33c8a2d085624cc838901b0ec2002435586f10f4202e44c291eb13e6014c0808086808718c4010863280770f8c02480508033001c00c40258116016200dc2290015005e2a580170012005405d80251536469400581cf042e3fb44c4801b00d200c4040803b21e216b431684a6804b002c28e80630a91006e1e7800a802f02ec00a84df002e04348ed8a9a802f137c8ed80bb13ca137c00182dd00960c2400b801b1312073c54d826d043603cc0b58043004215c4064401b8036005c18480bb13ca0b4400182dd009600c4150802505362a6c13680f30087016c2fd4025808614c200dc0170176279426f800305ba012c175851b0036153428d8009008619d43d28085114d006e28d80bb1312073c2a38fed1536070c063821b004217641d780f308a1005e05d806913ca137c168800305ba0bac00b851b0036073c2a390cb043620ac7cb401b8a3602ec03484df05d623d47cb830b043e153200bc30900d2279426f82d100060b7402582eb0036007c00b85410a323e8c02d87cb0062)) (q (ReplayFast.packedGroup 3 0x954005400784220404005800700ce00643e5801702420c6c0068009001e277c3b086ab062e0512010c2550422085c0068019000e41d400b40138f9a004a00fc0231d9a104477340018002009a00dc0010035001e00080068033000400c4017800200d2007c00100bd00360008042800b0184000c00b000200a40028001802e000c0068025003e0084114800f0ad600c476c83dd0a76014c0008ecd04ba340a000c00f00623b6402883dd0b4210f429d805300420004114856b06e627340158d051a1e3424275919d0eee19f421983eb228500ae01c800f139a0004114856b09da035490f8ed2802f095c0068016803f) (ReplayFast.packedGroup 2 0x16005400280070042000c12b820904160954008842900020b4c2d3821b00260074178829b089601240e181c701fd000601180690036000400f84110ade3b2a003c0690f96015403482af0035000e00180050089000e00a8003000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29982 : (runProg 6 (evenMask 217) (s29982,get4 s29982 0) p29982).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z746 := (m.upC 14 1 [15, 46] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z753 := (m.upC 14 1 [10, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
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
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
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
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2366 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2395 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3938 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4305 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4307 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4311 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6419 := (m.poolC false [24, 36] [46] 0 0 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [20, 29, 36] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [20, 29, 40] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h32 h42 h86 h87 h88 h90 h94 h96 h100 h102 h104 h106 h108 h112
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u23 := (R u87 Z1129 87)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u108 (R u104 (R u100 Z1849 100) 104) 108)
  have u98 := (R u108 (R u104 (R u100 Z1855 100) 104) 108)
  have u116 := (R u108 (R u104 (R u100 Z1861 100) 104) 108)
  have u68 := (R u108 (R u104 (R u100 Z1862 100) 104) 108)
  have u40 := (R u104 Z2030 104)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have u95 := (R u127 (R u87 (R u79 Z1599 79) 87) 127)
  have good : Claims4 f s29982 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z4128 u86 86),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z886 u26 26),(R Z5360 u86 86),(R Z886 u26 26),(R Z886 u26 26)⟩,⟨(R u42 Z2142 42),(R Z6663 u116 116),(R u42 Z2142 42),(R u42 Z2142 42)⟩,⟨(R u127 Z3162 127),(R Z7228 u98 98),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u65 Z233 65),Z4640,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u24 Z1090 24),(R Z5853 u112 112),(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨(R (R (R Z2395 u102 102) u106 106) u112 112),(R Z6827 u68 68),(R (R (R Z2395 u102 102) u106 106) u112 112),(R (R (R Z2395 u102 102) u106 106) u112 112)⟩,⟨Z3320,(R Z7445 u98 98),Z3320,Z3320⟩⟩,⟨⟨Z459,(R Z4894 u112 112),Z459,Z459⟩,⟨Z1381,Z6099,Z1381,Z1381⟩,⟨Z2665,(R Z6971 u94 94),Z2665,Z2665⟩,⟨Z3603,(R (R Z7709 u94 94) u116 116),Z3603,Z3603⟩⟩,⟨⟨Z691,Z5130,Z691,Z691⟩,⟨(R u42 Z1730 42),Z6443,(R u42 Z1730 42),(R u42 Z1730 42)⟩,⟨(R u49 Z2921 49),Z7101,(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3800⟩⟩,⟨⟨⟨(R u65 Z25 65),Z4236,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u87 Z960 87),(R Z5407 u86 86),(R u87 Z960 87),(R u87 Z960 87)⟩,⟨(R u108 Z2218 108),Z6711,(R u108 Z2218 108),(R u108 Z2218 108)⟩,⟨Z3208,(R (R Z7254 u98 98) u116 116),Z3208,Z3208⟩⟩,⟨⟨Z271,(R Z4735 u86 86),Z271,Z271⟩,⟨(R u32 (R u24 Z1193 24) 32),(R Z5955 u68 68),(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6860 u68 68) u116 116),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨Z3405,(R (R Z7594 u98 98) u116 116),Z3405,Z3405⟩⟩,⟨⟨(R u15 Z518 15),Z4934,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R u32 Z1413 32),Z6140,(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u113 Z2739 113),(R Z6991 u94 94),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3644,(R (R (R Z7738 u98 98) u99 99) u116 116),Z3644,Z3644⟩⟩,⟨⟨(R Z721 u94 94),(R Z5189 u112 112),(R Z721 u94 94),(R Z721 u94 94)⟩,⟨Z1896,(R (R Z6495 u94 94) u98 98),Z1896,Z1896⟩,⟨(R u42 Z2979 42),(R Z7120 u94 94),(R u42 Z2979 42),(R u42 Z2979 42)⟩,Z3860⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4304 u86 86),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z5647 u112 112),Z985,Z985⟩,⟨Z2328,(R Z6742 u68 68),Z2328,Z2328⟩,⟨(R u63 Z3238 63),(R Z7291 u116 116),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z331 79),Z4772,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨(R u90 Z1267 90),(R Z6015 u68 68),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R u113 Z2535 113),(R Z6891 u98 98),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3493,(R Z7642 u94 94),Z3493,Z3493⟩⟩,⟨⟨Z565,(R (R Z5025 u102 102) u112 112),Z565,Z565⟩,⟨(R Z1470 u31 31),(R Z6200 u99 99),(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨Z2781,(R Z7024 u116 116),Z2781,Z2781⟩,⟨Z3699,(R (R Z7767 u98 98) u116 116),Z3699,Z3699⟩⟩,⟨⟨(R u79 Z747 79),Z5252,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1943,(R Z6547 u98 98),Z1943,Z1943⟩,⟨(R u127 Z3050 127),Z7146,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z3938 u102 102)⟩⟩,⟨⟨⟨Z162,Z4484,Z162,Z162⟩,⟨(R u87 Z1063 87),(R (R Z5807 u102 102) u112 112),(R u87 Z1063 87),(R u87 Z1063 87)⟩,⟨(R u42 Z2353 42),(R (R Z6776 u68 68) u116 116),(R u42 Z2353 42),(R u42 Z2353 42)⟩,⟨(R u63 Z3265 63),Z7387,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4797 u86 86),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u90 Z1336 90) u94 94),(R Z6059 u94 94),(R (R u90 Z1336 90) u94 94),(R (R u90 Z1336 90) u94 94)⟩,⟨(R u113 Z2576 113),Z6915,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3547,Z7684,Z3547,Z3547⟩⟩,⟨⟨(R u15 Z634 15),(R Z5064 u102 102),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u32 Z1514 32),Z6292,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨(R u127 (R u87 Z2841 87) 127),Z7062,(R u127 (R u87 Z2841 87) 127),(R u127 (R u87 Z2841 87) 127)⟩,⟨Z3760,Z7814,Z3760,Z3760⟩⟩,⟨⟨(R u15 Z767 15),(R Z5307 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u104 Z2066 104),(R (R Z6591 u99 99) u116 116),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u108 Z3100 108),(R Z7178 u98 98),(R u108 Z3100 108),(R u108 Z3100 108)⟩,Z4044⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4160,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u90 Z904 90),(R (R Z5385 u86 86) u102 102),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨(R u42 Z2146 42),Z6671,(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u127 Z3166 127),Z7237,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z244,Z4684,Z244,Z244⟩,⟨Z1094,(R Z5859 u112 112),Z1094,Z1094⟩,⟨(R (R Z2399 u102 102) u106 106),(R (R Z6833 u68 68) u94 94),(R (R Z2399 u102 102) u106 106),(R (R Z2399 u102 102) u106 106)⟩,⟨Z3327,(R Z7451 u98 98),Z3327,Z3327⟩⟩,⟨⟨(R Z480 u26 26),Z4902,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R Z1388 u95 95),Z6111,(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨(R Z2672 u36 36),Z6976,(R Z2672 u36 36),(R Z2672 u36 36)⟩,⟨Z3615,(R (R Z7720 u94 94) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z696,Z5137,Z696,Z696⟩,⟨(R Z1788 u36 36),(R Z6459 u99 99),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2943 113),Z7106,(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3814⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z4261 u86 86),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z970,(R (R Z5413 u86 86) u112 112),Z970,Z970⟩,⟨(R u108 (R u100 Z2276 100) 108),(R (R Z6720 u68 68) u94 94),(R u108 (R u100 Z2276 100) 108),(R u108 (R u100 Z2276 100) 108)⟩,⟨Z3215,(R Z7263 u99 99),Z3215,Z3215⟩⟩,⟨⟨Z284,(R Z4747 u112 112),Z284,Z284⟩,⟨(R u24 Z1198 24),(R Z5963 u68 68),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨(R u49 Z2515 49),(R (R Z6871 u68 68) u116 116),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3420,(R Z7604 u99 99),Z3420,Z3420⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4943 u86 86) u102 102),(R u15 Z530 15),(R u15 Z530 15)⟩,⟨Z1428,Z6156,Z1428,Z1428⟩,⟨Z2753,(R Z6997 u98 98),Z2753,Z2753⟩,⟨Z3651,(R Z7744 u98 98),Z3651,Z3651⟩⟩,⟨⟨(R u15 Z727 15),(R Z5196 u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨(R Z1919 u102 102),(R Z6504 u94 94),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u90 Z2998 90),(R Z7126 u94 94),(R u90 Z2998 90),(R u90 Z2998 90)⟩,Z3866⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4308 u86 86),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u24 Z989 24),(R Z5683 u112 112),(R u24 Z989 24),(R u24 Z989 24)⟩,⟨Z2339,(R Z6748 u68 68),Z2339,Z2339⟩,⟨(R u127 Z3248 127),Z7341,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z341 79),Z4779,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1287,(R Z6023 u68 68),Z1287,Z1287⟩,⟨(R u49 Z2542 49),(R Z6898 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3500,(R Z7648 u98 98),Z3500,Z3500⟩⟩,⟨⟨(R Z590 u44 44),Z5030,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1493,Z6212,Z1493,Z1493⟩,⟨(R (R Z2802 u86 86) u102 102),Z7033,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩,⟨Z3710,(R Z7783 u99 99),Z3710,Z3710⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5281 u102 102) u112 112),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1950 u40 40),(R (R Z6559 u98 98) u116 116),(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u127 Z3061 127),Z7151,(R u127 Z3061 127),(R u127 Z3061 127)⟩,Z3984⟩⟩,⟨⟨⟨(R Z166 u36 36),Z4504,(R Z166 u36 36),(R Z166 u36 36)⟩,⟨(R u24 Z1077 24),(R (R Z5812 u102 102) u112 112),(R u24 Z1077 24),(R u24 Z1077 24)⟩,⟨Z2358,(R (R Z6783 u68 68) u98 98),Z2358,Z2358⟩,⟨(R u63 Z3270 63),(R Z7423 u94 94),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u1 Z426 1),Z4836,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z6067 u99 99),Z1341,Z1341⟩,⟨(R u49 Z2596 49),(R Z6922 u98 98),(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3559,(R (R (R Z7688 u94 94) u98 98) u99 99),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z648 79),(R Z5075 u86 86),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u32 (R u24 Z1617 24) 32),Z6319,(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u127 (R u87 Z2852 87) 127),(R Z7071 u94 94),(R u127 (R u87 Z2852 87) 127),(R u127 (R u87 Z2852 87) 127)⟩,⟨Z3764,(R Z7837 u116 116),Z3764,Z3764⟩⟩,⟨⟨(R u79 Z789 79),(R (R Z5343 u86 86) u102 102),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R u42 Z2084 42),(R Z6600 u99 99),(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨Z3110,Z7190,Z3110,Z3110⟩,(R Z4058 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4188,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z917,(R (R Z5389 u86 86) u102 102),Z917,Z917⟩,⟨(R u42 Z2156 42),Z6695,(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨Z3194,(R Z7244 u94 94),Z3194,Z3194⟩⟩,⟨⟨Z261,Z4708,Z261,Z261⟩,⟨(R u87 Z1168 87),(R Z5865 u112 112),(R u87 Z1168 87),(R u87 Z1168 87)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R Z6838 u68 68) u94 94),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3351,(R Z7487 u116 116),Z3351,Z3351⟩⟩,⟨⟨Z496,(R Z4917 u112 112),Z496,Z496⟩,⟨(R Z1393 u95 95),Z6123,(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨(R u49 Z2707 49),Z6981,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3620,(R Z7728 u94 94),Z3620,Z3620⟩⟩,⟨⟨Z706,(R Z5163 u102 102),Z706,Z706⟩,⟨Z1873,Z6472,Z1873,Z1873⟩,⟨(R u113 Z2953 113),Z7110,(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3828⟩⟩,⟨⟨⟨Z35,(R Z4268 u86 86),Z35,Z35⟩,⟨(R u24 Z976 24),(R Z5417 u86 86),(R u24 Z976 24),(R u24 Z976 24)⟩,⟨Z2295,(R (R Z6728 u68 68) u116 116),Z2295,Z2295⟩,⟨(R Z3225 u94 94),Z7270,(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R (R Z297 u86 86) u102 102),(R Z4752 u86 86),(R (R Z297 u86 86) u102 102),(R (R Z297 u86 86) u102 102)⟩,⟨(R u24 (R Z1205 u23 23) 24),(R Z5984 u68 68),(R u24 (R Z1205 u23 23) 24),(R u24 (R Z1205 u23 23) 24)⟩,⟨(R u113 Z2526 113),(R Z6880 u68 68),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3456,Z7622,Z3456,Z3456⟩⟩,⟨⟨(R u79 Z544 79),(R (R Z4948 u86 86) u112 112),(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1436 90),Z6164,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨Z2769,(R Z7005 u99 99),Z2769,Z2769⟩,⟨Z3672,(R Z7755 u98 98),Z3672,Z3672⟩⟩,⟨⟨(R u15 Z732 15),(R Z5203 u86 86),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1929,(R (R Z6524 u94 94) u116 116),Z1929,Z1929⟩,⟨(R u90 Z3009 90),(R Z7131 u98 98),(R u90 Z3009 90),(R u90 Z3009 90)⟩,Z3876⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4436 u102 102),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1018 u88 88) u116 116),Z5705,(R (R Z1018 u88 88) u116 116),(R (R Z1018 u88 88) u116 116)⟩,⟨Z2344,(R (R Z6754 u68 68) u98 98),Z2344,Z2344⟩,⟨(R u127 Z3253 127),(R (R Z7350 u94 94) u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z353,Z4783,Z353,Z353⟩,⟨(R u90 Z1322 90),Z6031,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨(R u49 Z2546 49),Z6902,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3506,(R Z7652 u99 99),Z3506,Z3506⟩⟩,⟨⟨(R u108 Z604 108),Z5050,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R (R Z1497 u94 94) u95 95),(R Z6224 u116 116),(R (R Z1497 u94 94) u95 95),(R (R Z1497 u94 94) u95 95)⟩,⟨Z2806,Z7038,Z2806,Z2806⟩,⟨Z3721,(R (R Z7794 u99 99) u116 116),Z3721,Z3721⟩⟩,⟨⟨(R u15 Z759 15),Z5286,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1999 u40 40),(R Z6567 u98 98),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨Z3071,Z7162,Z3071,Z3071⟩,Z4000⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4604 u102 102),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1081,(R Z5816 u102 102),Z1081,Z1081⟩,⟨Z2362,(R Z6810 u68 68),Z2362,Z2362⟩,⟨(R u63 (R u32 Z3274 32) 63),(R (R Z7435 u94 94) u99 99),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4872 u102 102) u112 112),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1364 u31 31),Z6079,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R u49 Z2610 49),(R Z6936 u98 98),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3575,(R (R (R Z7694 u94 94) u98 98) u116 116),Z3575,Z3575⟩⟩,⟨⟨(R u79 Z659 79),(R Z5082 u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1659,Z6347,Z1659,Z1659⟩,⟨(R u24 Z2877 24),Z7076,(R u24 Z2877 24),(R u24 Z2877 24)⟩,⟨Z3771,Z7842,Z3771,Z3771⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R (R Z5348 u86 86) u112 112),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2121,Z6616,Z2121,Z2121⟩,⟨Z3124,Z7198,Z3124,Z3124⟩,Z4076⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z949 87),(R Z5395 u86 86),(R u87 Z949 87),(R u87 Z949 87)⟩,⟨Z2189,(R Z6703 u116 116),Z2189,Z2189⟩,⟨Z3198,(R (R Z7248 u98 98) u99 99),Z3198,Z3198⟩⟩,⟨⟨Z267,Z4724,Z267,Z267⟩,⟨(R (R (R u87 Z1177 87) u88 88) u95 95),(R Z5869 u112 112),(R (R (R u87 Z1177 87) u88 88) u95 95),(R (R (R u87 Z1177 87) u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R (R Z6845 u68 68) u98 98) u116 116),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3359,(R Z7587 u94 94),Z3359,Z3359⟩⟩,⟨⟨(R Z507 u106 106),Z4924,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨(R u32 Z1401 32),(R Z6132 u98 98),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨(R u113 Z2731 113),(R Z6986 u94 94),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3637,(R Z7732 u94 94),Z3637,Z3637⟩⟩,⟨⟨Z715,(R Z5183 u112 112),Z715,Z715⟩,⟨Z1887,(R Z6484 u116 116),Z1887,Z1887⟩,⟨Z2961,Z7116,Z2961,Z2961⟩,Z3843⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4296 u86 86),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z981 24),(R Z5628 u112 112),(R u24 Z981 24),(R u24 Z981 24)⟩,⟨Z2318,(R Z6736 u68 68),Z2318,Z2318⟩,⟨(R Z3229 u94 94),(R Z7287 u116 116),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4764 u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1260 u26 26),(R Z5999 u68 68),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R u113 Z2530 113),Z6886,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3467,(R (R Z7633 u94 94) u98 98),Z3467,Z3467⟩⟩,⟨⟨(R u79 Z555 79),Z4988,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1452,(R Z6192 u94 94),Z1452,Z1452⟩,⟨Z2776,(R Z7013 u116 116),Z2776,Z2776⟩,⟨Z3683,(R (R Z7763 u98 98) u116 116),Z3683,Z3683⟩⟩,⟨⟨(R u79 Z742 79),(R Z5207 u86 86),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1933,(R (R Z6535 u98 98) u99 99),Z1933,Z1933⟩,⟨(R u63 Z3025 63),(R Z7136 u98 98),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3881⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4456 u112 112),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1023,(R Z5802 u102 102),Z1023,Z1023⟩,⟨(R u42 Z2349 42),(R Z6762 u68 68),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3258 127),(R Z7360 u98 98),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u104 Z383 104),(R Z4791 u86 86),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1329 90),Z6043,(R u90 Z1329 90),(R u90 Z1329 90)⟩,⟨(R u49 Z2550 49),Z6909,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3522,Z7665,Z3522,Z3522⟩⟩,⟨⟨Z618,Z5054,Z618,Z618⟩,⟨(R u32 Z1504 32),Z6232,(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨(R u63 Z2820 63),Z7049,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3738,Z7806,Z3738,Z3738⟩⟩,⟨⟨(R u15 Z763 15),(R Z5299 u112 112),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u104 Z2007 104),(R Z6579 u99 99),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R Z3094 u44 44),(R Z7170 u116 116),(R Z3094 u44 44),(R Z3094 u44 44)⟩,Z4032⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4628,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1086,Z5826,Z1086,Z1086⟩,⟨(R u42 Z2366 42),(R Z6821 u68 68),(R u42 Z2366 42),(R u42 Z2366 42)⟩,⟨(R (R Z3316 u96 96) u112 112),(R (R Z7441 u94 94) u116 116),(R (R Z3316 u96 96) u112 112),(R (R Z3316 u96 96) u112 112)⟩⟩,⟨⟨(R u65 Z449 65),Z4877,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1370,(R Z6091 u116 116),Z1370,Z1370⟩,⟨Z2652,Z6945,Z2652,Z2652⟩,⟨Z3595,(R (R Z7703 u94 94) u99 99),Z3595,Z3595⟩⟩,⟨⟨Z685,(R Z5086 u86 86),Z685,Z685⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6419,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2907 u88 88) u116 116),Z7081,(R (R Z2907 u88 88) u116 116),(R (R Z2907 u88 88) u116 116)⟩,⟨Z3794,(R Z7852 u116 116),Z3794,Z3794⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R (R Z5354 u86 86) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z2133 u106 106),Z6627,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3151 127),Z7219,(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4104⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4140,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z887,(R Z5361 u86 86),Z887,Z887⟩,⟨(R u42 Z2143 42),(R Z6664 u116 116),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u127 Z3163 127),Z7230,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u65 Z237 65),Z4648,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u24 Z1091 24),Z5854,(R u24 Z1091 24),(R u24 Z1091 24)⟩,⟨(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z6829 u68 68) u94 94) u98 98),(R (R (R Z2396 u102 102) u106 106) u112 112),(R (R (R Z2396 u102 102) u106 106) u112 112)⟩,⟨Z3321,(R Z7447 u98 98),Z3321,Z3321⟩⟩,⟨⟨Z460,Z4895,Z460,Z460⟩,⟨Z1382,Z6100,Z1382,Z1382⟩,⟨Z2669,(R Z6972 u98 98),Z2669,Z2669⟩,⟨Z3604,(R Z7710 u94 94),Z3604,Z3604⟩⟩,⟨⟨Z693,(R Z5134 u112 112),Z693,Z693⟩,⟨(R Z1735 u36 36),Z6444,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2930 49),Z7103,(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3810⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z4240 u112 112),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u87 Z961 87),(R (R Z5408 u86 86) u112 112),(R u87 Z961 87),(R u87 Z961 87)⟩,⟨(R u108 Z2219 108),Z6712,(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3209,(R Z7255 u98 98),Z3209,Z3209⟩⟩,⟨⟨Z272,Z4738,Z272,Z272⟩,⟨(R u24 Z1195 24),(R Z5956 u68 68),(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨(R u49 Z2509 49),(R Z6861 u68 68),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3412,(R Z7595 u98 98),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z519 15),Z4935,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R u90 Z1422 90),Z6147,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u113 Z2743 113),(R (R Z6992 u98 98) u99 99),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3645,(R (R Z7739 u98 98) u99 99),Z3645,Z3645⟩⟩,⟨⟨(R Z722 u94 94),Z5190,(R Z722 u94 94),(R Z722 u94 94)⟩,⟨Z1897,(R (R Z6496 u94 94) u98 98),Z1897,Z1897⟩,⟨(R Z2987 u26 26),(R Z7122 u94 94),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3861⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4305 u86 86),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z986,Z5650,Z986,Z986⟩,⟨Z2329,(R Z6744 u68 68),Z2329,Z2329⟩,⟨(R u63 Z3241 63),Z7292,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4775 u102 102),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,⟨(R u90 Z1268 90),(R Z6016 u68 68),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R u113 Z2537 113),Z6893,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3495,(R (R Z7643 u98 98) u99 99),Z3495,Z3495⟩⟩,⟨⟨Z579,(R Z5026 u102 102),Z579,Z579⟩,⟨(R Z1471 u31 31),Z6203,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨Z2790,Z7026,Z2790,Z2790⟩,⟨Z3703,(R Z7768 u98 98),Z3703,Z3703⟩⟩,⟨⟨(R u79 Z748 79),Z5257,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1944,(R Z6548 u98 98),Z1944,Z1944⟩,⟨(R u127 Z3051 127),Z7148,(R u127 Z3051 127),(R u127 Z3051 127)⟩,Z3970⟩⟩,⟨⟨⟨(R Z163 u36 36),Z4492,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u87 Z1064 87),(R Z5808 u102 102),(R u87 Z1064 87),(R u87 Z1064 87)⟩,⟨(R u42 Z2354 42),(R Z6777 u68 68),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u63 Z3267 63),Z7397,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4798 u86 86),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R u90 Z1337 90) u94 94),(R Z6060 u94 94),(R (R u90 Z1337 90) u94 94),(R (R u90 Z1337 90) u94 94)⟩,⟨(R (R Z2593 u98 98) u116 116),Z6916,(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3553,(R Z7685 u116 116),Z3553,Z3553⟩⟩,⟨⟨(R u79 Z645 79),Z5067,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u32 Z1515 32),(R Z6308 u94 94),(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨(R u127 Z2846 127),Z7066,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3761,(R Z7815 u116 116),Z3761,Z3761⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z5310,(R u32 (R u15 Z768 15) 32),(R u32 (R u15 Z768 15) 32)⟩,⟨(R u104 (R u100 Z2075 100) 104),(R Z6595 u99 99),(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z3101,Z7180,Z3101,Z3101⟩,Z4048⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4172,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u90 Z905 90),(R (R (R Z5386 u86 86) u102 102) u112 112),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u42 Z2153 42),Z6672,(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3175,(R (R Z7238 u94 94) u98 98),Z3175,Z3175⟩⟩,⟨⟨Z247,Z4692,Z247,Z247⟩,⟨Z1095,Z5860,Z1095,Z1095⟩,⟨(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R Z6835 u68 68) u94 94),(R (R (R Z2400 u102 102) u106 106) u112 112),(R (R (R Z2400 u102 102) u106 106) u112 112)⟩,⟨Z3328,(R Z7452 u98 98),Z3328,Z3328⟩⟩,⟨⟨Z486,Z4904,Z486,Z486⟩,⟨(R Z1389 u95 95),Z6112,(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨(R Z2673 u36 36),Z6978,(R Z2673 u36 36),(R Z2673 u36 36)⟩,⟨Z3616,(R Z7721 u94 94),Z3616,Z3616⟩⟩,⟨⟨Z697,(R Z5159 u102 102),Z697,Z697⟩,⟨(R Z1789 u36 36),(R Z6460 u99 99),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2946 113),(R Z7107 u94 94),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z4262 u86 86),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u24 Z971 24),(R (R Z5414 u86 86) u112 112),(R u24 Z971 24),(R u24 Z971 24)⟩,⟨(R u108 (R u100 Z2277 100) 108),(R (R Z6721 u68 68) u98 98),(R u108 (R u100 Z2277 100) 108),(R u108 (R u100 Z2277 100) 108)⟩,⟨Z3217,Z7266,Z3217,Z3217⟩⟩,⟨⟨(R Z294 u86 86),Z4748,(R Z294 u86 86),(R Z294 u86 86)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R Z5964 u68 68),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨(R u49 Z2518 49),(R Z6873 u68 68),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3434,Z7608,Z3434,Z3434⟩⟩,⟨⟨(R u15 Z531 15),(R Z4944 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1429,(R Z6159 u116 116),Z1429,Z1429⟩,⟨Z2756,(R (R Z6998 u98 98) u116 116),Z2756,Z2756⟩,⟨Z3661,(R (R Z7745 u98 98) u116 116),Z3661,Z3661⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5199 u86 86) u102 102),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1920 u102 102),(R Z6512 u94 94),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z3002,(R Z7127 u94 94),Z3002,Z3002⟩,Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4311 u86 86),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z990,(R Z5698 u112 112),Z990,Z990⟩,⟨Z2341,(R Z6749 u68 68),Z2341,Z2341⟩,⟨(R u127 Z3249 127),Z7342,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u87 (R u79 Z343 79) 87),(R Z4780 u112 112),(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,⟨(R u90 Z1316 90),(R Z6024 u68 68),(R u90 Z1316 90),(R u90 Z1316 90)⟩,⟨(R u49 Z2543 49),Z6899,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3501,(R (R Z7649 u98 98) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z591 u44 44),(R Z5032 u112 112),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨(R (R Z1494 u94 94) u95 95),Z6219,(R (R Z1494 u94 94) u95 95),(R (R Z1494 u94 94) u95 95)⟩,⟨(R (R Z2803 u86 86) u102 102),(R Z7034 u116 116),(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩,⟨Z3716,(R Z7786 u99 99),Z3716,Z3716⟩⟩,⟨⟨(R u79 Z755 79),(R Z5282 u102 102),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1977,(R (R Z6560 u98 98) u116 116),Z1977,Z1977⟩,⟨(R u127 Z3062 127),Z7159,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R Z3986 u86 86)⟩⟩,⟨⟨⟨(R Z167 u36 36),Z4512,(R Z167 u36 36),(R Z167 u36 36)⟩,⟨(R u24 Z1078 24),(R (R Z5813 u102 102) u112 112),(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨(R u42 Z2359 42),(R Z6789 u68 68),(R u42 Z2359 42),(R u42 Z2359 42)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z7424 u98 98),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨Z429,(R Z4840 u102 102),Z429,Z429⟩,⟨Z1344,(R Z6068 u99 99),Z1344,Z1344⟩,⟨(R u49 Z2597 49),Z6930,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3560,(R (R Z7689 u94 94) u98 98),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z656 79),(R Z5076 u86 86),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u32 (R u24 Z1620 24) 32),Z6320,(R u32 (R u24 Z1620 24) 32),(R u32 (R u24 Z1620 24) 32)⟩,⟨Z2859,(R Z7072 u98 98),Z2859,Z2859⟩,⟨Z3765,Z7838,Z3765,Z3765⟩⟩,⟨⟨(R (R Z810 u96 96) u112 112),(R Z5344 u86 86),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨(R u42 Z2086 42),Z6607,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R u108 Z3113 108),(R Z7191 u94 94),(R u108 Z3113 108),(R u108 Z3113 108)⟩,(R Z4059 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4190 u86 86),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z940 u23 23),(R Z5392 u86 86),(R Z940 u23 23),(R Z940 u23 23)⟩,⟨(R (R u42 Z2157 42) u44 44),Z6696,(R (R u42 Z2157 42) u44 44),(R (R u42 Z2157 42) u44 44)⟩,⟨Z3195,(R (R Z7245 u94 94) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z262,(R Z4712 u112 112),Z262,Z262⟩,⟨(R u87 Z1171 87),Z5866,(R u87 Z1171 87),(R u87 Z1171 87)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6840 u68 68) u98 98),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3352,Z7488,Z3352,Z3352⟩⟩,⟨⟨(R u90 Z497 90),Z4918,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1394,Z6124,Z1394,Z1394⟩,⟨(R u49 Z2717 49),(R (R Z6982 u94 94) u98 98),(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3632,(R Z7729 u94 94),Z3632,Z3632⟩⟩,⟨⟨Z708,(R Z5164 u102 102),Z708,Z708⟩,⟨Z1874,Z6479,Z1874,Z1874⟩,⟨(R u113 Z2955 113),Z7112,(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3829⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4280 u86 86) u102 102),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u24 Z977 24),Z5595,(R u24 Z977 24),(R u24 Z977 24)⟩,⟨Z2300,(R Z6729 u68 68),Z2300,Z2300⟩,⟨(R Z3226 u94 94),Z7279,(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨(R (R Z298 u86 86) u102 102),Z4755,(R (R Z298 u86 86) u102 102),(R (R Z298 u86 86) u102 102)⟩,⟨Z1235,(R (R Z5991 u68 68) u98 98),Z1235,Z1235⟩,⟨(R u113 Z2527 113),(R (R Z6881 u68 68) u116 116),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3458,Z7629,Z3458,Z3458⟩⟩,⟨⟨(R u79 Z545 79),(R Z4949 u86 86),(R u79 Z545 79),(R u79 Z545 79)⟩,⟨Z1440,Z6168,Z1440,Z1440⟩,⟨Z2773,(R Z7008 u99 99),Z2773,Z2773⟩,⟨Z3675,(R (R Z7756 u98 98) u116 116),Z3675,Z3675⟩⟩,⟨⟨(R u15 Z735 15),(R (R Z5204 u86 86) u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1930,(R Z6527 u94 94),Z1930,Z1930⟩,⟨(R Z3012 u106 106),(R Z7133 u98 98),(R Z3012 u106 106),(R Z3012 u106 106)⟩,Z3878⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4440,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R (R Z1019 u68 68) u88 88) u116 116),Z5707,(R (R (R Z1019 u68 68) u88 88) u116 116),(R (R (R Z1019 u68 68) u88 88) u116 116)⟩,⟨Z2345,(R Z6756 u68 68),Z2345,Z2345⟩,⟨(R u127 Z3254 127),(R Z7351 u94 94),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4786 u86 86),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1323 90),Z6032,(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u49 Z2547 49),(R Z6906 u94 94),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3517,(R Z7658 u99 99),Z3517,Z3517⟩⟩,⟨⟨(R u108 Z607 108),(R Z5051 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1499 u95 95),Z6227,(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u63 Z2808 63),(R Z7042 u94 94),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3722,(R Z7796 u99 99),Z3722,Z3722⟩⟩,⟨⟨(R u15 Z760 15),(R Z5288 u112 112),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2001 u40 40),(R Z6568 u98 98),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨Z3082,(R Z7167 u116 116),Z3082,Z3082⟩,Z4004⟩⟩,⟨⟨⟨(R u1 Z211 1),(R (R Z4608 u102 102) u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1082,Z5823,Z1082,Z1082⟩,⟨Z2363,(R Z6817 u68 68),Z2363,Z2363⟩,⟨(R u127 Z3291 127),(R Z7436 u94 94),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4873 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1366 u31 31),Z6080,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R u113 Z2633 113),Z6942,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3578,(R (R Z7695 u94 94) u98 98),Z3578,Z3578⟩⟩,⟨⟨(R u79 Z660 79),(R Z5083 u86 86),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6348,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2880 u40 40),Z7078,(R Z2880 u40 40),(R Z2880 u40 40)⟩,⟨Z3773,(R Z7849 u116 116),Z3773,Z3773⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5349 u86 86),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2128,(R Z6620 u116 116),Z2128,Z2128⟩,⟨(R u63 Z3127 63),(R Z7199 u116 116),(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4086 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4220 u102 102),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z950 87),(R (R Z5404 u86 86) u112 112),(R u87 Z950 87),(R u87 Z950 87)⟩,⟨(R Z2211 u44 44),(R Z6704 u116 116),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨Z3200,(R Z7249 u98 98),Z3200,Z3200⟩⟩,⟨⟨Z268,Z4728,Z268,Z268⟩,⟨(R (R (R u87 Z1179 87) u88 88) u95 95),(R Z5870 u112 112),(R (R (R u87 Z1179 87) u88 88) u95 95),(R (R (R u87 Z1179 87) u88 88) u95 95)⟩,⟨(R (R Z2475 u40 40) u44 44),(R (R Z6846 u68 68) u98 98),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3375,(R (R Z7588 u98 98) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z512,Z4925,Z512,Z512⟩,⟨Z1404,(R Z6135 u99 99),Z1404,Z1404⟩,⟨(R u113 Z2732 113),(R Z6988 u94 94),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3639,(R (R Z7733 u98 98) u99 99),Z3639,Z3639⟩⟩,⟨⟨(R Z718 u94 94),Z5186,(R Z718 u94 94),(R Z718 u94 94)⟩,⟨Z1892,Z6487,Z1892,Z1892⟩,⟨Z2965,Z7117,Z2965,Z2965⟩,Z3847⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4298 u86 86) u112 112),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u24 Z982 24),Z5640,(R u24 Z982 24),(R u24 Z982 24)⟩,⟨Z2319,(R (R Z6737 u68 68) u94 94),Z2319,Z2319⟩,⟨(R u63 Z3233 63),Z7288,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z315 15),Z4767,(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1262 90),(R Z6000 u68 68),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨(R u113 Z2531 113),Z6888,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3488,(R Z7637 u94 94),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z556 79),Z4989,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1453,(R Z6195 u98 98),Z1453,Z1453⟩,⟨Z2777,Z7014,Z2777,Z2777⟩,⟨Z3684,(R Z7764 u98 98),Z3684,Z3684⟩⟩,⟨⟨(R u79 Z743 79),Z5241,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1934,(R (R Z6536 u98 98) u99 99),Z1934,Z1934⟩,⟨(R u63 Z3037 63),(R Z7139 u99 99),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z3882⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4460,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1045 u23 23),(R (R Z5803 u102 102) u112 112),(R Z1045 u23 23),(R Z1045 u23 23)⟩,⟨Z2350,(R Z6763 u68 68),Z2350,Z2350⟩,⟨(R u127 Z3260 127),(R Z7361 u98 98),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u104 Z394 104),(R Z4793 u86 86),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨(R u90 Z1330 90),Z6051,(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u49 Z2551 49),Z6911,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3525,Z7674,Z3525,Z3525⟩⟩,⟨⟨(R u15 Z621 15),Z5055,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1508,(R Z6255 u98 98),Z1508,Z1508⟩,⟨(R u63 Z2823 63),Z7051,(R u63 Z2823 63),(R u63 Z2823 63)⟩,⟨Z3756,Z7807,Z3756,Z3756⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),Z5300,(R u32 (R u15 Z764 15) 32),(R u32 (R u15 Z764 15) 32)⟩,⟨(R Z2029 u99 99),(R Z6580 u99 99),(R Z2029 u99 99),(R Z2029 u99 99)⟩,⟨(R Z3095 u44 44),(R Z7171 u116 116),(R Z3095 u44 44),(R Z3095 u44 44)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4632,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u24 Z1087 24),(R Z5828 u112 112),(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨(R u42 Z2367 42),(R Z6823 u68 68),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨Z3317,(R Z7442 u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u65 Z450 65),(R Z4879 u112 112),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1371,(R Z6092 u116 116),Z1371,Z1371⟩,⟨Z2654,(R Z6961 u98 98),Z2654,Z2654⟩,⟨Z3596,(R (R Z7704 u94 94) u99 99),Z3596,Z3596⟩⟩,⟨⟨Z688,(R Z5087 u86 86),Z688,Z688⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6420,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2912,(R Z7096 u94 94),Z2912,Z2912⟩,Z3795⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5355 u86 86),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z2134 u106 106),Z6628,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3152 127),Z7225,(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4144,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z888 u26 26),(R Z5362 u86 86),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u42 Z2144 42),Z6667,(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨(R u127 Z3164 127),(R Z7235 u116 116),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u65 Z238 65),Z4676,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u24 Z1092 24),Z5855,(R u24 Z1092 24),(R u24 Z1092 24)⟩,⟨(R (R Z2397 u106 106) u112 112),(R (R (R Z6830 u68 68) u94 94) u99 99),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨Z3324,(R Z7449 u98 98),Z3324,Z3324⟩⟩,⟨⟨(R u42 Z463 42),(R Z4898 u112 112),(R u42 Z463 42),(R u42 Z463 42)⟩,⟨Z1383,Z6103,Z1383,Z1383⟩,⟨(R Z2670 u36 36),(R Z6973 u99 99),(R Z2670 u36 36),(R Z2670 u36 36)⟩,⟨Z3613,(R Z7711 u94 94),Z3613,Z3613⟩⟩,⟨⟨Z694,Z5135,Z694,Z694⟩,⟨(R Z1786 u36 36),(R Z6455 u98 98),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2932 49),(R Z7104 u116 116),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3811⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4244,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u87 Z962 87),(R Z5409 u86 86),(R u87 Z962 87),(R u87 Z962 87)⟩,⟨(R u108 Z2225 108),(R Z6714 u68 68),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3211,(R Z7256 u98 98),Z3211,Z3211⟩⟩,⟨⟨Z273,(R Z4742 u102 102),Z273,Z273⟩,⟨(R u32 (R u24 Z1196 24) 32),(R Z5959 u68 68),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨(R u49 Z2510 49),(R Z6862 u68 68),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3417,(R Z7596 u98 98),Z3417,Z3417⟩⟩,⟨⟨(R u15 Z524 15),(R Z4939 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R u90 Z1423 90),Z6148,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u113 Z2744 113),(R Z6993 u98 98),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3647,(R (R Z7740 u98 98) u99 99),Z3647,Z3647⟩⟩,⟨⟨(R Z723 u94 94),Z5192,(R Z723 u94 94),(R Z723 u94 94)⟩,⟨Z1911,(R (R Z6500 u94 94) u99 99),Z1911,Z1911⟩,⟨Z2992,(R Z7124 u94 94),Z2992,Z2992⟩,Z3863⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4306 u86 86),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u24 Z987 24),(R Z5678 u102 102),(R u24 Z987 24),(R u24 Z987 24)⟩,⟨Z2330,(R Z6746 u68 68),Z2330,Z2330⟩,⟨(R u63 Z3242 63),(R Z7332 u94 94),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z335 79),Z4776,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1273,(R (R Z6019 u68 68) u116 116),Z1273,Z1273⟩,⟨(R u113 Z2540 113),Z6895,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3496,(R Z7644 u98 98),Z3496,Z3496⟩⟩,⟨⟨(R Z588 u44 44),(R Z5027 u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1490,Z6204,Z1490,Z1490⟩,⟨(R Z2800 u102 102),(R Z7031 u116 116),(R Z2800 u102 102),(R Z2800 u102 102)⟩,⟨Z3707,(R (R Z7773 u99 99) u116 116),Z3707,Z3707⟩⟩,⟨⟨(R u79 Z750 79),(R Z5279 u102 102),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1946 u40 40),(R Z6555 u98 98),(R Z1946 u40 40),(R Z1946 u40 40)⟩,⟨(R u127 Z3056 127),(R Z7149 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩,Z3976⟩⟩,⟨⟨⟨(R Z164 u36 36),Z4496,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨(R u87 Z1065 87),(R Z5810 u102 102),(R u87 Z1065 87),(R u87 Z1065 87)⟩,⟨(R u42 Z2355 42),(R Z6778 u68 68),(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R Z7413 u98 98),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4829 u102 102),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u90 Z1339 90) u94 94),(R Z6063 u98 98),(R (R u90 Z1339 90) u94 94),(R (R u90 Z1339 90) u94 94)⟩,⟨Z2594,Z6920,Z2594,Z2594⟩,⟨Z3555,(R Z7686 u116 116),Z3555,Z3555⟩⟩,⟨⟨(R u79 Z646 79),Z5070,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u32 Z1516 32),(R Z6311 u98 98),(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨(R u127 (R u87 Z2847 87) 127),Z7067,(R u127 (R u87 Z2847 87) 127),(R u127 (R u87 Z2847 87) 127)⟩,⟨Z3762,(R Z7816 u116 116),Z3762,Z3762⟩⟩,⟨⟨(R u79 Z785 79),Z5311,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R (R u104 (R Z2080 u102 102) 104) u112 112),(R Z6596 u99 99),(R (R u104 (R Z2080 u102 102) 104) u112 112),(R (R u104 (R Z2080 u102 102) 104) u112 112)⟩,⟨(R u108 Z3107 108),(R Z7185 u116 116),(R u108 Z3107 108),(R u108 Z3107 108)⟩,Z4056⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4176 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u90 Z910 90),(R (R Z5387 u86 86) u102 102),(R u90 Z910 90),(R u90 Z910 90)⟩,⟨(R u42 Z2154 42),(R Z6691 u116 116),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨Z3177,(R (R Z7239 u94 94) u99 99),Z3177,Z3177⟩⟩,⟨⟨Z249,(R Z4696 u112 112),Z249,Z249⟩,⟨Z1096,(R Z5863 u112 112),Z1096,Z1096⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R (R Z6836 u68 68) u94 94) u116 116),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3333,Z7467,Z3333,Z3333⟩⟩,⟨⟨(R u90 Z488 90),(R Z4905 u86 86),(R u90 Z488 90),(R u90 Z488 90)⟩,⟨(R Z1390 u95 95),Z6119,(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2700,(R Z6979 u116 116),Z2700,Z2700⟩,⟨Z3618,(R Z7722 u94 94),Z3618,Z3618⟩⟩,⟨⟨Z702,(R Z5160 u102 102),Z702,Z702⟩,⟨Z1791,Z6463,Z1791,Z1791⟩,⟨(R u113 Z2947 113),(R Z7108 u98 98),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3817⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4263 u86 86),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z973,(R Z5415 u86 86),Z973,Z973⟩,⟨(R u108 (R u100 Z2288 100) 108),(R Z6723 u68 68),(R u108 (R u100 Z2288 100) 108),(R u108 (R u100 Z2288 100) 108)⟩,⟨Z3220,Z7268,Z3220,Z3220⟩⟩,⟨⟨(R Z295 u102 102),Z4749,(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R Z5980 u68 68),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨(R u49 Z2524 49),(R (R Z6878 u68 68) u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3437,Z7610,Z3437,Z3437⟩⟩,⟨⟨(R u79 Z539 79),(R Z4946 u86 86),(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1434 90),(R Z6160 u116 116),(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨Z2767,(R Z6999 u98 98),Z2767,Z2767⟩,⟨Z3665,(R Z7746 u98 98),Z3665,Z3665⟩⟩,⟨⟨(R u15 Z730 15),(R Z5200 u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1922 u102 102),(R Z6519 u94 94),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u90 Z3004 90),(R (R Z7128 u98 98) u99 99),(R u90 Z3004 90),(R u90 Z3004 90)⟩,Z3874⟩⟩,⟨⟨⟨(R (R Z87 u68 68) u98 98),(R Z4312 u86 86),(R (R Z87 u68 68) u98 98),(R (R Z87 u68 68) u98 98)⟩,⟨Z998,Z5701,Z998,Z998⟩,⟨Z2342,(R Z6752 u68 68),Z2342,Z2342⟩,⟨(R u127 Z3250 127),(R (R Z7343 u94 94) u98 98),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z344 79),Z4781,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u90 Z1317 90),(R Z6027 u68 68),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u49 Z2544 49),Z6900,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3503,(R Z7650 u98 98),Z3503,Z3503⟩⟩,⟨⟨(R u108 Z595 108),Z5042,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R (R Z1495 u94 94) u95 95),Z6220,(R (R Z1495 u94 94) u95 95),(R (R Z1495 u94 94) u95 95)⟩,⟨(R (R Z2804 u86 86) u102 102),(R Z7035 u116 116),(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩,⟨Z3718,(R Z7792 u99 99),Z3718,Z3718⟩⟩,⟨⟨(R (R u79 Z757 79) u95 95),(R Z5283 u102 102),(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1990,(R Z6563 u98 98),Z1990,Z1990⟩,⟨(R u127 Z3063 127),(R Z7160 u116 116),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R Z3987 u86 86)⟩⟩,⟨⟨⟨Z194,(R Z4592 u102 102),Z194,Z194⟩,⟨(R u24 Z1079 24),(R Z5814 u102 102),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨(R u42 Z2360 42),(R Z6792 u68 68),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u63 Z3272 63),Z7432,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u65 Z434 65),Z4848,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1362 u31 31),Z6071,(R Z1362 u31 31),(R Z1362 u31 31)⟩,⟨(R u49 Z2598 49),Z6934,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3561,(R (R Z7691 u94 94) u98 98),Z3561,Z3561⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5079 u86 86) u102 102),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u32 (R u24 Z1621 24) 32),(R Z6340 u116 116),(R u32 (R u24 Z1621 24) 32),(R u32 (R u24 Z1621 24) 32)⟩,⟨(R u24 Z2866 24),(R Z7073 u99 99),(R u24 Z2866 24),(R u24 Z2866 24)⟩,⟨Z3767,Z7839,Z3767,Z3767⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z5346 u86 86),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2099,Z6608,Z2099,Z2099⟩,⟨(R u108 Z3116 108),(R Z7192 u98 98),(R u108 Z3116 108),(R u108 Z3116 108)⟩,(R Z4060 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4192 u86 86),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z941,(R (R Z5393 u86 86) u112 112),Z941,Z941⟩,⟨(R (R u42 Z2159 42) u44 44),Z6699,(R (R u42 Z2159 42) u44 44),(R (R u42 Z2159 42) u44 44)⟩,⟨Z3196,(R Z7246 u94 94),Z3196,Z3196⟩⟩,⟨⟨Z263,(R Z4716 u112 112),Z263,Z263⟩,⟨(R u87 Z1174 87),Z5867,(R u87 Z1174 87),(R u87 Z1174 87)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6842 u68 68) u98 98),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3353,Z7577,Z3353,Z3353⟩⟩,⟨⟨(R u90 Z499 90),Z4920,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨(R u32 Z1399 32),(R Z6128 u94 94),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨(R u49 Z2719 49),(R (R Z6983 u94 94) u99 99),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3633,(R (R Z7730 u94 94) u116 116),Z3633,Z3633⟩⟩,⟨⟨Z710,Z5166,Z710,Z710⟩,⟨Z1875,Z6480,Z1875,Z1875⟩,⟨(R u113 Z2956 113),Z7114,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3830⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4284 u86 86),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z978,(R (R Z5621 u102 102) u112 112),Z978,Z978⟩,⟨Z2312,(R Z6730 u68 68),Z2312,Z2312⟩,⟨(R Z3227 u94 94),Z7281,(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R (R Z299 u86 86) u102 102),Z4756,(R (R Z299 u86 86) u102 102),(R (R Z299 u86 86) u102 102)⟩,⟨Z1254,(R (R Z5992 u68 68) u98 98),Z1254,Z1254⟩,⟨(R u113 Z2528 113),(R Z6883 u68 68),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3460,(R Z7631 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u79 Z550 79),(R Z4950 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R Z1445 u96 96),Z6184,(R Z1445 u96 96),(R Z1445 u96 96)⟩,⟨Z2774,Z7010,Z2774,Z2774⟩,⟨Z3677,(R Z7757 u98 98),Z3677,Z3677⟩⟩,⟨⟨(R u15 Z737 15),(R Z5205 u86 86),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1931,(R Z6528 u94 94),Z1931,Z1931⟩,⟨Z3018,(R (R Z7134 u98 98) u116 116),Z3018,Z3018⟩,Z3879⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4448,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1021 u68 68) u88 88) u116 116),(R Z5790 u102 102),(R (R (R Z1021 u68 68) u88 88) u116 116),(R (R (R Z1021 u68 68) u88 88) u116 116)⟩,⟨Z2347,(R Z6760 u68 68),Z2347,Z2347⟩,⟨(R u127 Z3255 127),(R Z7354 u98 98),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4787 u86 86),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨(R u90 Z1324 90),Z6035,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u49 Z2548 49),(R Z6907 u98 98),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3519,Z7663,Z3519,Z3519⟩⟩,⟨⟨(R u108 Z610 108),(R Z5052 u112 112),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u32 Z1502 32),Z6228,(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨(R u63 Z2811 63),(R Z7043 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3733,Z7804,Z3733,Z3733⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z5289,(R u32 (R u15 Z761 15) 32),(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z2002 u40 40),(R Z6571 u99 99),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3086,Z7168,Z3086,Z3086⟩,(R Z4016 u102 102)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4612 u102 102),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1084,(R Z5824 u112 112),Z1084,Z1084⟩,⟨Z2364,(R (R Z6818 u68 68) u94 94),Z2364,Z2364⟩,⟨(R u127 Z3292 127),(R Z7438 u94 94),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4874 u102 102),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1367 u31 31),Z6087,(R Z1367 u31 31),(R Z1367 u31 31)⟩,⟨(R u113 Z2635 113),(R Z6943 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3579,(R (R Z7696 u94 94) u98 98),Z3579,Z3579⟩⟩,⟨⟨Z669,(R (R Z5084 u86 86) u112 112),Z669,Z669⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6411 u98 98),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u104 Z2888 104),(R Z7079 u116 116),(R u104 Z2888 104),(R u104 Z2888 104)⟩,⟨Z3774,(R Z7850 u116 116),Z3774,Z3774⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5350 u86 86),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨(R Z2130 u106 106),Z6623,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u63 Z3128 63),Z7200,(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4088 u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4224,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z951,(R Z5405 u86 86),Z951,Z951⟩,⟨(R Z2212 u44 44),(R Z6707 u116 116),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3201,(R Z7251 u98 98),Z3201,Z3201⟩⟩,⟨⟨Z269,Z4733,Z269,Z269⟩,⟨(R (R (R u87 Z1180 87) u88 88) u95 95),(R Z5871 u112 112),(R (R (R u87 Z1180 87) u88 88) u95 95),(R (R (R u87 Z1180 87) u88 88) u95 95)⟩,⟨(R Z2477 u44 44),(R (R Z6847 u68 68) u98 98),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨Z3378,(R Z7591 u98 98),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z513 15),(R Z4928 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R u32 Z1411 32),(R Z6136 u99 99),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R u113 Z2733 113),(R (R Z6989 u94 94) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3641,(R (R Z7735 u98 98) u99 99),Z3641,Z3641⟩⟩,⟨⟨Z719,(R Z5187 u112 112),Z719,Z719⟩,⟨Z1893,Z6488,Z1893,Z1893⟩,⟨(R u42 Z2968 42),(R (R Z7118 u94 94) u98 98),(R u42 Z2968 42),(R u42 Z2968 42)⟩,Z3854⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4300 u86 86) u112 112),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u24 Z983 24),(R Z5643 u112 112),(R u24 Z983 24),(R u24 Z983 24)⟩,⟨Z2326,(R (R Z6738 u68 68) u98 98),Z2326,Z2326⟩,⟨(R u63 Z3235 63),Z7289,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u15 Z318 15),(R Z4768 u86 86),(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1264 90),(R Z6007 u68 68),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u113 Z2532 113),Z6889,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3489,(R (R Z7640 u94 94) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 Z557 79),Z5001,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1454,(R Z6196 u98 98),Z1454,Z1454⟩,⟨Z2778,Z7015,Z2778,Z2778⟩,⟨Z3686,(R Z7765 u98 98),Z3686,Z3686⟩⟩,⟨⟨(R u79 Z744 79),Z5244,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1941,(R Z6539 u98 98),Z1941,Z1941⟩,⟨(R u127 Z3045 127),(R Z7143 u99 99),(R u127 Z3045 127),(R u127 Z3045 127)⟩,Z3883⟩⟩,⟨⟨⟨(R (R Z139 u68 68) u99 99),Z4468,(R (R Z139 u68 68) u99 99),(R (R Z139 u68 68) u99 99)⟩,⟨(R Z1046 u23 23),(R Z5804 u102 102),(R Z1046 u23 23),(R Z1046 u23 23)⟩,⟨Z2351,(R Z6767 u68 68),Z2351,Z2351⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7369 u99 99),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩,⟨⟨(R (R Z400 u68 68) u88 88),(R (R Z4795 u86 86) u112 112),(R (R Z400 u68 68) u88 88),(R (R Z400 u68 68) u88 88)⟩,⟨(R u90 Z1334 90),Z6055,(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u113 Z2572 113),Z6913,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3545,Z7677,Z3545,Z3545⟩⟩,⟨⟨(R u15 Z622 15),(R Z5057 u86 86),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1509,(R Z6256 u98 98),Z1509,Z1509⟩,⟨(R u127 Z2834 127),Z7052,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3758,(R Z7812 u116 116),Z3758,Z3758⟩⟩,⟨⟨(R u15 Z765 15),Z5301,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u104 (R u100 Z2062 100) 104),(R Z6587 u99 99),(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R Z3096 u44 44),Z7172,(R Z3096 u44 44),(R Z3096 u44 44)⟩,Z4038⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4633 u112 112),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u24 Z1088 24),(R Z5833 u112 112),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2368,(R Z6825 u68 68),Z2368,Z2368⟩,⟨Z3318,(R Z7443 u94 94),Z3318,Z3318⟩⟩,⟨⟨(R u65 Z452 65),Z4889,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1375,Z6095,Z1375,Z1375⟩,⟨Z2656,Z6963,Z2656,Z2656⟩,⟨Z3598,(R Z7706 u94 94),Z3598,Z3598⟩⟩,⟨⟨Z689,Z5124,Z689,Z689⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6435,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2917 49),(R Z7097 u98 98),(R u49 Z2917 49),(R u49 Z2917 49)⟩,Z3797⟩,⟨⟨Z864,(R Z5358 u86 86),Z864,Z864⟩,⟨Z2135,Z6659,Z2135,Z2135⟩,⟨(R u127 Z3153 127),Z7226,(R u127 Z3153 127),(R u127 Z3153 127)⟩,Z4120⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4156 u102 102),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z889 u26 26),(R (R Z5384 u86 86) u102 102),(R Z889 u26 26),(R Z889 u26 26)⟩,⟨(R u42 Z2145 42),Z6668,(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u127 Z3165 127),Z7236,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4680 u112 112),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1093,(R Z5857 u112 112),Z1093,Z1093⟩,⟨(R (R Z2398 u102 102) u112 112),(R (R Z6831 u68 68) u94 94),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3325,(R (R Z7450 u98 98) u116 116),Z3325,Z3325⟩⟩,⟨⟨(R u42 Z472 42),Z4901,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1387,Z6104,Z1387,Z1387⟩,⟨(R Z2671 u36 36),Z6974,(R Z2671 u36 36),(R Z2671 u36 36)⟩,⟨Z3614,(R Z7719 u94 94),Z3614,Z3614⟩⟩,⟨⟨Z695,Z5136,Z695,Z695⟩,⟨(R Z1787 u36 36),(R Z6456 u98 98),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2940 113),Z7105,(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4252,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z967,(R (R Z5412 u86 86) u112 112),Z967,Z967⟩,⟨(R Z2241 u99 99),(R Z6719 u68 68),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3214,(R Z7257 u99 99),Z3214,Z3214⟩⟩,⟨⟨Z275,Z4745,Z275,Z275⟩,⟨(R u32 (R u24 Z1197 24) 32),(R Z5960 u68 68),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨(R u49 Z2514 49),(R Z6870 u68 68),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3418,(R Z7597 u99 99),Z3418,Z3418⟩⟩,⟨⟨(R u15 Z525 15),(R Z4940 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨(R u90 Z1424 90),Z6155,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u113 Z2745 113),(R Z6995 u98 98),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3649,(R Z7742 u98 98),Z3649,Z3649⟩⟩,⟨⟨(R u15 Z726 15),(R Z5195 u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1918 u102 102),(R Z6503 u94 94),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u90 Z2995 90),(R (R Z7125 u94 94) u116 116),(R u90 Z2995 90),(R u90 Z2995 90)⟩,Z3864⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4307 u86 86),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u24 Z988 24),(R Z5679 u102 102),(R u24 Z988 24),(R u24 Z988 24)⟩,⟨Z2338,(R Z6747 u68 68),Z2338,Z2338⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z7340 u116 116),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4778,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,⟨Z1280,(R (R Z6020 u68 68) u116 116),Z1280,Z1280⟩,⟨Z2541,Z6897,Z2541,Z2541⟩,⟨Z3498,(R Z7646 u98 98),Z3498,Z3498⟩⟩,⟨⟨(R Z589 u44 44),(R Z5028 u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1491,Z6211,Z1491,Z1491⟩,⟨(R Z2801 u86 86),Z7032,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3708,(R Z7775 u99 99),Z3708,Z3708⟩⟩,⟨⟨(R u79 Z751 79),(R Z5280 u102 102),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1948 u40 40),(R Z6556 u98 98),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u127 Z3057 127),Z7150,(R u127 Z3057 127),(R u127 Z3057 127)⟩,Z3980⟩⟩,⟨⟨⟨(R Z165 u36 36),(R Z4500 u112 112),(R Z165 u36 36),(R Z165 u36 36)⟩,⟨(R Z1074 u86 86),(R (R Z5811 u102 102) u112 112),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2357,(R (R Z6782 u68 68) u94 94),Z2357,Z2357⟩,⟨(R u63 Z3269 63),Z7422,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u1 Z415 1),Z4835,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R (R u90 Z1340 90) u94 94),(R Z6064 u98 98),(R (R u90 Z1340 90) u94 94),(R (R u90 Z1340 90) u94 94)⟩,⟨(R u49 Z2595 49),(R Z6921 u94 94),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3557,Z7687,Z3557,Z3557⟩⟩,⟨⟨(R u79 Z647 79),Z5072,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R Z1525 u26 26),(R Z6312 u98 98),(R Z1525 u26 26),(R Z1525 u26 26)⟩,⟨(R u127 (R u87 Z2850 87) 127),Z7069,(R u127 (R u87 Z2850 87) 127),(R u127 (R u87 Z2850 87) 127)⟩,⟨Z3763,Z7817,Z3763,Z3763⟩⟩,⟨⟨(R u79 Z786 79),(R Z5340 u86 86),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2083,(R Z6599 u99 99),Z2083,Z2083⟩,⟨(R u108 Z3109 108),Z7186,(R u108 Z3109 108),(R u108 Z3109 108)⟩,(R Z4057 u86 86)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z4180,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z913 u86 86),(R (R Z5388 u86 86) u102 102),(R Z913 u86 86),(R Z913 u86 86)⟩,⟨(R u42 Z2155 42),(R Z6692 u116 116),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3184,(R Z7240 u94 94),Z3184,Z3184⟩⟩,⟨⟨Z256,Z4700,Z256,Z256⟩,⟨(R u87 Z1167 87),(R Z5864 u112 112),(R u87 Z1167 87),(R u87 Z1167 87)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R Z6837 u68 68) u94 94),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3341,(R Z7486 u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u90 Z491 90),Z4916,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R Z1392 u95 95),Z6120,(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨(R u49 Z2706 49),Z6980,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3619,(R (R Z7727 u94 94) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z704,(R (R Z5161 u102 102) u112 112),Z704,Z704⟩,⟨Z1871,Z6464,Z1871,Z1871⟩,⟨(R u113 Z2952 113),(R Z7109 u99 99),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3823⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4264 u86 86),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z975 24),(R Z5416 u86 86),(R u24 Z975 24),(R u24 Z975 24)⟩,⟨(R (R u108 (R Z2291 u106 106) 108) u112 112),(R Z6727 u68 68),(R (R u108 (R Z2291 u106 106) 108) u112 112),(R (R u108 (R Z2291 u106 106) 108) u112 112)⟩,⟨Z3224,(R Z7269 u116 116),Z3224,Z3224⟩⟩,⟨⟨(R (R Z296 u86 86) u102 102),Z4751,(R (R Z296 u86 86) u102 102),(R (R Z296 u86 86) u102 102)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R Z5983 u68 68),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨(R u113 Z2525 113),(R Z6879 u68 68),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3452,Z7611,Z3452,Z3452⟩⟩,⟨⟨(R u79 Z543 79),(R Z4947 u86 86),(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1435 90),Z6163,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨Z2768,(R Z7000 u98 98),Z2768,Z2768⟩,⟨Z3670,(R Z7747 u98 98),Z3670,Z3670⟩⟩,⟨⟨(R u15 Z731 15),(R Z5202 u86 86),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1923,(R Z6520 u94 94),Z1923,Z1923⟩,⟨(R u90 Z3006 90),(R Z7129 u98 98),(R u90 Z3006 90),(R u90 Z3006 90)⟩,Z3875⟩⟩,⟨⟨⟨Z88,Z4424,Z88,Z88⟩,⟨(R (R Z1017 u68 68) u88 88),(R Z5704 u112 112),(R (R Z1017 u68 68) u88 88),(R (R Z1017 u68 68) u88 88)⟩,⟨Z2343,(R (R Z6753 u68 68) u94 94),Z2343,Z2343⟩,⟨(R u127 Z3251 127),(R (R Z7344 u94 94) u99 99),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u87 (R u79 Z346 79) 87),Z4782,(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,⟨(R u90 Z1318 90),(R Z6028 u68 68),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u49 Z2545 49),Z6901,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3505,(R Z7651 u98 98),Z3505,Z3505⟩⟩,⟨⟨(R u108 Z601 108),(R Z5047 u112 112),(R u108 Z601 108),(R u108 Z601 108)⟩,⟨(R (R Z1496 u94 94) u95 95),(R Z6223 u116 116),(R (R Z1496 u94 94) u95 95),(R (R Z1496 u94 94) u95 95)⟩,⟨(R (R Z2805 u86 86) u102 102),Z7036,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩,⟨Z3719,(R Z7793 u99 99),Z3719,Z3719⟩⟩,⟨⟨Z758,(R Z5284 u102 102),Z758,Z758⟩,⟨(R Z1998 u40 40),(R Z6564 u98 98),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z3068,Z7161,Z3068,Z3068⟩,(R Z3988 u86 86)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4600 u102 102),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u24 Z1080 24),(R Z5815 u102 102),(R u24 Z1080 24),(R u24 Z1080 24)⟩,⟨(R u42 Z2361 42),(R (R Z6808 u68 68) u98 98),(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R (R Z7434 u94 94) u98 98),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4870 u102 102),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1363 u31 31),Z6072,(R Z1363 u31 31),(R Z1363 u31 31)⟩,⟨(R u49 Z2606 49),(R Z6935 u94 94),(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3572,(R (R Z7693 u94 94) u98 98),Z3572,Z3572⟩⟩,⟨⟨(R u79 Z658 79),(R Z5080 u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z6343,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u24 Z2872 24),Z7074,(R u24 Z2872 24),(R u24 Z2872 24)⟩,⟨Z3769,(R Z7841 u116 116),Z3769,Z3769⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5347 u86 86),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2109,Z6615,Z2109,Z2109⟩,⟨(R Z3119 u116 116),(R Z7193 u99 99),(R Z3119 u116 116),(R Z3119 u116 116)⟩,Z4072⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4204,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z948 87),(R Z5394 u86 86),(R u87 Z948 87),(R u87 Z948 87)⟩,⟨(R (R u42 Z2162 42) u44 44),Z6700,(R (R u42 Z2162 42) u44 44),(R (R u42 Z2162 42) u44 44)⟩,⟨Z3197,(R Z7247 u94 94),Z3197,Z3197⟩⟩,⟨⟨Z265,(R Z4720 u112 112),Z265,Z265⟩,⟨(R (R (R u87 Z1176 87) u88 88) u95 95),Z5868,(R (R (R u87 Z1176 87) u88 88) u95 95),(R (R (R u87 Z1176 87) u88 88) u95 95)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z6844 u68 68) u98 98),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3357,(R (R Z7578 u94 94) u98 98),Z3357,Z3357⟩⟩,⟨⟨(R u90 Z502 90),(R Z4921 u86 86),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u32 Z1400 32),(R Z6131 u98 98),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R u113 Z2727 113),(R Z6984 u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3635,(R (R Z7731 u94 94) u116 116),Z3635,Z3635⟩⟩,⟨⟨Z712,(R Z5168 u112 112),Z712,Z712⟩,⟨Z1879,(R Z6483 u116 116),Z1879,Z1879⟩,⟨(R u113 Z2958 113),(R Z7115 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3842⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4292 u86 86),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z980,(R Z5622 u102 102),Z980,Z980⟩,⟨Z2313,(R Z6733 u68 68),Z2313,Z2313⟩,⟨(R Z3228 u94 94),Z7282,(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨Z300,(R Z4759 u102 102),Z300,Z300⟩,⟨(R Z1259 u26 26),(R (R Z5996 u68 68) u99 99),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u113 Z2529 113),Z6884,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3463,Z7632,Z3463,Z3463⟩⟩,⟨⟨(R u79 Z551 79),(R Z4951 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1447,Z6188,Z1447,Z1447⟩,⟨Z2775,Z7012,Z2775,Z2775⟩,⟨Z3680,(R Z7758 u98 98),Z3680,Z3680⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z5206 u86 86),(R (R u15 Z741 15) u31 31),(R (R u15 Z741 15) u31 31)⟩,⟨Z1932,(R Z6532 u94 94),Z1932,Z1932⟩,⟨(R u63 Z3024 63),(R Z7135 u98 98),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3880⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4452,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R Z5792 u102 102) u112 112),(R (R (R Z1022 u68 68) u88 88) u116 116),(R (R (R Z1022 u68 68) u88 88) u116 116)⟩,⟨Z2348,(R (R Z6761 u68 68) u116 116),Z2348,Z2348⟩,⟨(R u127 Z3257 127),(R Z7356 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u24 Z370 24),(R (R Z4790 u86 86) u102 102),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨(R u90 Z1328 90),Z6036,(R u90 Z1328 90),(R u90 Z1328 90)⟩,⟨(R u49 Z2549 49),(R Z6908 u99 99),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3521,(R Z7664 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R Z612 u68 68),(R Z5053 u112 112),(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u32 Z1503 32),Z6231,(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨(R u63 Z2814 63),Z7047,(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3735,(R Z7805 u116 116),Z3735,Z3735⟩⟩,⟨⟨(R u15 Z762 15),Z5298,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u104 Z2006 104),(R Z6572 u99 99),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R Z3092 u44 44),Z7169,(R Z3092 u44 44),(R Z3092 u44 44)⟩,Z4028⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4620 u102 102),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1085,Z5825,Z1085,Z1085⟩,⟨(R u42 Z2365 42),(R (R Z6819 u68 68) u98 98),(R u42 Z2365 42),(R u42 Z2365 42)⟩,⟨(R u127 Z3295 127),(R Z7440 u94 94),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4875 u102 102),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1369,Z6088,Z1369,Z1369⟩,⟨(R (R Z2645 u99 99) u116 116),Z6944,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3589,(R (R Z7701 u94 94) u99 99),Z3589,Z3589⟩⟩,⟨⟨Z671,(R Z5085 u86 86),Z671,Z671⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z6412 u98 98),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u104 Z2899 104),Z7080,(R u104 Z2899 104),(R u104 Z2899 104)⟩,⟨Z3793,Z7851,Z3793,Z3793⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5351 u86 86),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z2131 u106 106),Z6624,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3140 63),Z7201,(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4232,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z952,(R Z5406 u86 86),Z952,Z952⟩,⟨(R Z2214 u44 44),(R Z6708 u116 116),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3203,(R Z7253 u98 98),Z3203,Z3203⟩⟩,⟨⟨Z270,Z4734,Z270,Z270⟩,⟨(R (R u87 Z1181 87) u95 95),Z5872,(R (R u87 Z1181 87) u95 95),(R (R u87 Z1181 87) u95 95)⟩,⟨(R Z2478 u40 40),(R Z6859 u68 68),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨Z3380,(R Z7593 u98 98),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z517 15),Z4931,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R u32 Z1412 32),Z6139,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R u113 Z2738 113),(R Z6990 u94 94),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3642,(R (R Z7737 u98 98) u99 99),Z3642,Z3642⟩⟩,⟨⟨(R Z720 u94 94),(R Z5188 u112 112),(R Z720 u94 94),(R Z720 u94 94)⟩,⟨Z1894,Z6492,Z1894,Z1894⟩,⟨(R u42 Z2977 42),(R (R Z7119 u94 94) u99 99),(R u42 Z2977 42),(R u42 Z2977 42)⟩,Z3858⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4302 u86 86),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z984,Z5644,Z984,Z984⟩,⟨Z2327,(R Z6740 u68 68),Z2327,Z2327⟩,⟨(R u63 Z3237 63),(R Z7290 u116 116),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4771,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨(R u90 Z1265 90),(R Z6008 u68 68),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u113 Z2534 113),(R Z6890 u94 94),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3491,(R Z7641 u94 94),Z3491,Z3491⟩⟩,⟨⟨Z562,(R Z5023 u102 102),Z562,Z562⟩,⟨(R Z1468 u31 31),(R Z6199 u99 99),(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨Z2779,Z7023,Z2779,Z2779⟩,⟨Z3697,(R (R Z7766 u98 98) u116 116),Z3697,Z3697⟩⟩,⟨⟨(R u79 Z746 79),Z5245,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1942,(R Z6540 u98 98),Z1942,Z1942⟩,⟨(R u127 Z3049 127),(R Z7144 u99 99),(R u127 Z3049 127),(R u127 Z3049 127)⟩,Z3885⟩⟩,⟨⟨⟨Z146,(R Z4480 u102 102),Z146,Z146⟩,⟨Z1048,(R Z5805 u102 102),Z1048,Z1048⟩,⟨Z2352,(R (R Z6768 u68 68) u94 94),Z2352,Z2352⟩,⟨Z3264,(R Z7374 u116 116),Z3264,Z3264⟩⟩,⟨⟨Z406,(R Z4796 u86 86),Z406,Z406⟩,⟨(R (R u90 Z1335 90) u94 94),Z6056,(R (R u90 Z1335 90) u94 94),(R (R u90 Z1335 90) u94 94)⟩,⟨(R u113 Z2574 113),(R Z6914 u116 116),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3546,Z7683,Z3546,Z3546⟩⟩,⟨⟨(R u15 Z630 15),Z5061,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1510,(R Z6260 u99 99),Z1510,Z1510⟩,⟨(R u127 Z2837 127),(R Z7058 u98 98),(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3759,Z7813,Z3759,Z3759⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z5304,(R u32 (R u15 Z766 15) 32),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u104 (R u100 Z2063 100) 104),(R Z6588 u99 99),(R u104 (R u100 Z2063 100) 104),(R u104 (R u100 Z2063 100) 104)⟩,⟨(R Z3097 u44 44),(R Z7177 u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩,Z4040⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4636 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u24 Z1089 24),Z5837,(R u24 Z1089 24),(R u24 Z1089 24)⟩,⟨Z2384,(R (R Z6826 u68 68) u116 116),Z2384,Z2384⟩,⟨Z3319,(R (R Z7444 u98 98) u99 99),Z3319,Z3319⟩⟩,⟨⟨Z455,Z4891,Z455,Z455⟩,⟨Z1376,Z6096,Z1376,Z1376⟩,⟨Z2658,Z6970,Z2658,Z2658⟩,⟨Z3602,(R Z7708 u94 94),Z3602,Z3602⟩⟩,⟨⟨Z690,(R Z5129 u102 102),Z690,Z690⟩,⟨(R u42 Z1729 42),Z6436,(R u42 Z1729 42),(R u42 Z1729 42)⟩,⟨(R u49 Z2920 49),Z7099,(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3799⟩,⟨⟨(R Z885 u26 26),(R (R Z5359 u86 86) u112 112),(R Z885 u26 26),(R Z885 u26 26)⟩,⟨(R u42 Z2141 42),Z6660,(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨(R u127 Z3154 127),(R Z7227 u94 94),(R u127 Z3154 127),(R u127 Z3154 127)⟩,(R Z4126 u86 86)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29982 ok29982)
