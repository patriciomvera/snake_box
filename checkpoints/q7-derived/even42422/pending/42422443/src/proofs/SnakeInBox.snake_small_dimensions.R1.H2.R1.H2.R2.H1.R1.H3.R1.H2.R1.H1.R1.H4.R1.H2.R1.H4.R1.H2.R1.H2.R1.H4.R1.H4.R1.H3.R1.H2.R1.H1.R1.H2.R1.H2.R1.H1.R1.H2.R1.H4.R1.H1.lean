import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s37006 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408207) (lf 111060607123476) (lf 57349)) (node (lf 1315106069256880132) (lf 783705508321542160) (lf 13556645962) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 8855364992568851546158) (lf 131405532684431) (lf 131405532684431)) (node (lf 16175194319) (lf 1062954527366152242) (lf 16175194319) (lf 16175194319))) (node (node (lf 13745036271621) (lf 3506557) (lf 1062977062656868388) (lf 13745036271621)) (node (lf 1400973) (lf 819747494782369816) (lf 1400973) (lf 1400973)) (node (lf 121510330671253) (lf 136347764326458) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147447) (lf 16376127604) (lf 8121147447) (lf 8121147447))) (node (node (lf 82208726765350394861289480) (lf 116561319460892) (lf 120957688315946) (lf 82208726765350394861289480)) (node (lf 135801968418983) (lf 131949717749784) (lf 135801968418983) (lf 135801968418983)) (node (lf 1827035) (lf 1117010363654537302) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 101164197019656) (lf 2105595) (lf 2105595))) (node (node (lf 1946378259) (lf 1008922875703066708) (lf 8707908135768241799218) (lf 1946378259)) (node (lf 118211393151111) (lf 783718702461075496) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257831) (lf 105013293219860) (lf 15638257831) (lf 15638257831)) (node (lf 3408159) (lf 1062926485121531916) (lf 3408159) (lf 3408159)))) (node (node (node (lf 1204363) (lf 3359067) (lf 882796790993436708) (lf 1204363)) (node (lf 127005875364007) (lf 1116971880478621712) (lf 1044956066809086032) (lf 127005875364007)) (node (lf 6510223433) (lf 1080959576402952238) (lf 6510223433) (lf 6510223433)) (node (lf 111225898279995991999184976) (lf 909834883244310596) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 2885787659) (lf 107212047613968) (lf 7231952430489609371686) (lf 2885787659)) (node (lf 1071961176664260750) (lf 1116988373152940056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 999917328870719638) (lf 1080981565829988424) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 66528440393833) (lf 9002641686692668473352) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 3422724115) (lf 927848737299611694) (lf 990893079265738800) (lf 3422724115)) (node (lf 16711622839) (lf 927837185984806940) (lf 16711622839) (lf 16711622839)) (node (lf 942181) (lf 127556167467103) (lf 942181) (lf 942181)) (node (lf 1056893) (lf 111059801817096) (lf 1056893) (lf 1056893))) (node (node (lf 10478164982626875768844) (lf 79166716444688) (lf 12348686392) (lf 10478164982626875768844)) (node (lf 12101424440460528091144) (lf 1008898681950765096) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 108807751488355205353373736) (lf 108864469516324) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3195179) (lf 891789697402585100) (lf 3195179) (lf 3195179)))) (node (node (node (lf 4630814725) (lf 3342691) (lf 127550328537124) (lf 4630814725)) (node (lf 57727112241161) (lf 927820696397660176) (lf 9003074085033454960744) (lf 57727112241161)) (node (lf 102158438020456222141603906) (lf 9150512902146787754038) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 7852679219) (lf 1044943972181205062) (lf 7852679219) (lf 7852679219))) (node (node (lf 1946296333) (lf 963877532305375248) (lf 11140726822) (lf 1946296333)) (node (lf 11289920815357227327522) (lf 136347495383064) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 9224371956933029675210) (lf 8855401038958056620110) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1121531563521933496) (lf 74770012209160) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 46731190542357) (lf 1116999922186387510) (lf 111056043720752) (lf 46731190542357)) (node (lf 175930450837536) (lf 123151745351708) (lf 175930450837536) (lf 175930450837536)) (node (lf 1925283) (lf 9127583752) (lf 1925283) (lf 1925283)) (node (lf 3285391) (lf 9003056017858387312648) (lf 3285391) (lf 3285391))) (node (node (lf 1269911) (lf 819734300642738192) (lf 8560181070686570725444) (lf 1269911)) (node (lf 1053962173196812426) (lf 981877086065737768) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 7315742763) (lf 882798991828877354) (lf 7315742763) (lf 7315742763)) (node (lf 3522871) (lf 129751768203276) (lf 3522871) (lf 3522871)))) (node (node (node (lf 4765048839) (lf 3309941) (lf 1098986069003108388) (lf 4765048839)) (node (lf 101166412513416) (lf 9150593946049359642640) (lf 101166412513416) (lf 101166412513416)) (node (lf 51132995625029) (lf 116553870278714) (lf 51132995625029) (lf 51132995625029)) (node (lf 68727597867093) (lf 778320) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 13892722831) (lf 13086818328) (lf 1044928579018031146) (lf 13892722831)) (node (lf 2007189) (lf 963886874261880856) (lf 2007189) (lf 2007189)) (node (lf 68725987057693) (lf 8265123246295321624660) (lf 68725987057693) (lf 68725987057693)) (node (lf 14020102025499227619436) (lf 828737101985349640) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838659591) (lf 131948912115779) (lf 15838576688) (lf 5838659591)) (node (lf 125358554259650) (lf 1008926169741606940) (lf 125358554259650) (lf 125358554259650)) (node (lf 16443580645) (lf 122604942393356) (lf 16443580645) (lf 16443580645)) (node (lf 3522833) (lf 76971182948364) (lf 3522833) (lf 3522833))) (node (node (lf 6509830161) (lf 7895963147455695224848) (lf 8560280149878373056580) (lf 6509830161)) (node (lf 6241787917) (lf 954858784151781422) (lf 6241787917) (lf 6241787917)) (node (lf 8389533805) (lf 115455096930352) (lf 8389533805) (lf 8389533805)) (node (lf 3178821) (lf 8707628896098669903892) (lf 3178821) (lf 3178821))))) (node (node (node (node (lf 90119) (lf 3539279) (lf 1044916484390387732) (lf 90119)) (node (lf 56628003266567) (lf 7822239221555506102288) (lf 120959835799626) (lf 56628003266567)) (node (lf 1071978770998018190) (lf 8265096203806836424750) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16040911055) (lf 101161445752888) (lf 16040911055) (lf 16040911055))) (node (node (lf 40134926082057) (lf 3408255) (lf 828753594659766310) (lf 40134926082057)) (node (lf 15839084684) (lf 954855485616750616) (lf 15839084684) (lf 15839084684)) (node (lf 990909030104334484) (lf 1008919572671742024) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 7986667575) (lf 1062977062656868447) (lf 7986667575) (lf 7986667575))) (node (node (lf 82209907429036952849072136) (lf 10939760668) (lf 882803388063301680) (lf 82209907429036952849072136)) (node (lf 9076653869361651826838) (lf 92363808899100) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12987084341976450695248) (lf 9150666044325327929434) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 2056439) (lf 107761266884616) (lf 2056439) (lf 2056439))) (node (node (lf 6107389979) (lf 1008923975214694486) (lf 107764488110136) (lf 6107389979)) (node (lf 1035945575395639430) (lf 8264961092519480180776) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16577781927) (lf 9932890132) (lf 16577781927) (lf 16577781927)) (node (lf 3195173) (lf 7453313345080875483148) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1044926379994693668) (lf 1597587)) (node (lf 8486322021408760414342) (lf 963849490866438160) (lf 1099008059235991632) (lf 8486322021408760414342)) (node (lf 6510223377) (lf 1080963973643714614) (lf 6510223377) (lf 6510223377)) (node (lf 111225898279995991730552880) (lf 13154115652) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9597722763) (lf 878297594512916496) (lf 7453367402570055188518) (lf 9597722763)) (node (lf 26941189333009) (lf 927841584031383576) (lf 26941189333009) (lf 26941189333009)) (node (lf 1794139) (lf 1117012562409111624) (lf 1794139) (lf 1794139)) (node (lf 13872496543863466164280) (lf 6567707497755597504520) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10134659219) (lf 1080959579020197934) (lf 891820483057057840) (lf 10134659219)) (node (lf 32439015923739) (lf 1080959575597105180) (lf 32439015923739) (lf 32439015923739)) (node (lf 106994141370981130044981282) (lf 666607518017028104) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8657969249) (lf 1044909887320621064) (lf 8657969249) (lf 8657969249))) (node (node (lf 778273) (lf 79168729710608) (lf 1098979471933440056) (lf 778273)) (node (lf 7181295691) (lf 7896134297435675148328) (lf 7181295691) (lf 7181295691)) (node (lf 136905372803301) (lf 1564708) (lf 136905372803301) (lf 136905372803301)) (node (lf 3457327) (lf 111060070252556) (lf 3457327) (lf 3457327)))) (node (node (node (lf 10000375941) (lf 3342697) (lf 11945787428) (lf 10000375941)) (node (lf 31338833158153) (lf 8855391997673941401616) (lf 31338833158153) (lf 31338833158153)) (node (lf 102158438020456222074355730) (lf 954863184882860086) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16846332147) (lf 122609103142986) (lf 16846332147) (lf 16846332147))) (node (node (lf 9731940485) (lf 1080971122617221136) (lf 1098969576328790054) (lf 9731940485)) (node (lf 16308953267) (lf 117653516124184) (lf 16308953267) (lf 16308953267)) (node (lf 9224371956382669815962) (lf 8855419053356566134862) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615731) (lf 74772159692808) (lf 8389615731) (lf 8389615731))) (node (node (lf 10182981046450943836164) (lf 113260637044794) (lf 1062960569982206000) (lf 10182981046450943836164)) (node (lf 565315) (lf 963883575726948380) (lf 565315) (lf 565315)) (node (lf 1876069) (lf 1062954524547579912) (lf 1876069) (lf 1876069)) (node (lf 3350935) (lf 7231790286609372577804) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 954842291477118992) (lf 8560199085085080240196) (lf 1564823)) (node (lf 7315529803) (lf 9150666016837537234984) (lf 7315529803) (lf 7315529803)) (node (lf 16846266603) (lf 990896932791222314) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 81367081975828) (lf 3440955) (lf 3440955)))) (node (node (node (lf 11208302727) (lf 3408249) (lf 990902974870536228) (lf 11208302727)) (node (lf 1044936279962468488) (lf 1116971880747565072) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 46734814781461) (lf 8322089018) (lf 46734814781461) (lf 46734814781461)) (node (lf 13724936101522781798484) (lf 14094426194) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 13892706439) (lf 117660831105048) (lf 8560090984400371990570) (lf 13892706439)) (node (lf 31339772796951) (lf 116556554731544) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369885) (lf 9150666041026793046100) (lf 8389369885) (lf 8389369885)) (node (lf 14020102025498824900700) (lf 9127198728) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 12282159239) (lf 10939760712) (lf 1099005860212703280) (lf 12282159239)) (node (lf 1026937276495052932) (lf 123153624596508) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16443547845) (lf 14966423564) (lf 16443547845) (lf 16443547845)) (node (lf 3375385) (lf 747674507178983436) (lf 3375385) (lf 3375385))) (node (node (lf 1335331) (lf 9150341744470226436112) (lf 909835981749305414) (lf 1335331)) (node (lf 7315431437) (lf 1116988373153038382) (lf 7315431437) (lf 7315431437)) (node (lf 131957302051044) (lf 120952655151152) (lf 131957302051044) (lf 131957302051044)) (node (lf 3342661) (lf 1062930883168043028) (lf 3342661) (lf 3342661))))) (node (node (node (node (lf 1138821) (lf 3195219) (lf 120956211920916) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 8855256889685120040976) (lf 8707908148962381332554) (lf 88859811084653856798556166)) (node (lf 7583965263) (lf 8855401021365870575662) (lf 7583965263) (lf 7583965263)) (node (lf 1974385) (lf 990896933730746424) (lf 1974385) (lf 1974385))) (node (node (lf 92918464454791) (lf 3539327) (lf 945847186716229670) (lf 92918464454791)) (node (lf 61026184060971) (lf 92367298560024) (lf 61026184060971) (lf 61026184060971)) (node (lf 1098999269653250196) (lf 963886874261880904) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 16712130743) (lf 630578717038575624) (lf 16712130743) (lf 16712130743))) (node (node (lf 720655664502898824) (lf 107213658587176) (lf 1044932977064558640) (lf 720655664502898824)) (node (lf 3825655833) (lf 981877083783626780) (lf 3825655833) (lf 3825655833)) (node (lf 12987084341976450596896) (lf 1080987064193646688) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 2023615) (lf 9002893888271801679880) (lf 2023615) (lf 2023615))) (node (node (lf 15944730714125) (lf 1008926176385433690) (lf 891813886658396216) (lf 15944730714125)) (node (lf 40136939708425) (lf 92363809046568) (lf 40136939708425) (lf 40136939708425)) (node (lf 66528037642341) (lf 1062954525352886292) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326245) (lf 7453367388276404027404) (lf 3326245) (lf 3326245)))) (node (node (node (lf 1409359877) (lf 3473761) (lf 11408850980) (lf 1409359877)) (node (lf 31338833174565) (lf 1116971880478736400) (lf 134154512400466) (lf 31338833174565)) (node (lf 62127843385361) (lf 981884780365283382) (lf 62127843385361) (lf 62127843385361)) (node (lf 1153054011731837160) (lf 1062957277017636932) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 11476787339) (lf 107212047859728) (lf 8707745999584586399782) (lf 11476787339)) (node (lf 62125695688721) (lf 1080963973643681816) (lf 62125695688721) (lf 62125695688721)) (node (lf 104576584825608357357895706) (lf 123153624596552) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 136905775456441) (lf 7453151213295266594824) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12013723795) (lf 95668451377198) (lf 13153894448) (lf 12013723795)) (node (lf 1414197357163462682) (lf 954863182198259740) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 1876163) (lf 860285394489851912) (lf 1876163) (lf 1876163)) (node (lf 17249018081) (lf 9002956938666584981512) (lf 17249018081) (lf 17249018081))) (node (node (lf 188431) (lf 963849490866044944) (lf 129754720993336) (lf 188431)) (node (lf 58829979607051) (lf 8855392010868080934952) (lf 58829979607051) (lf 58829979607051)) (node (lf 1117024664621465828) (lf 127556167467044) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3162419) (lf 9395896332) (lf 3162419) (lf 3162419)))) (node (node (node (lf 1105927) (lf 3375473) (lf 1044936275599491108) (lf 1105927)) (node (lf 57728186064937) (lf 8855401004873196158992) (lf 57728186064937) (lf 57728186064937)) (node (lf 133605361361107) (lf 8265123229802647207990) (lf 133605361361107) (lf 133605361361107)) (node (lf 16577880243) (lf 13556768842) (lf 16577880243) (lf 16577880243))) (node (node (lf 1140973575) (lf 89619862355984) (lf 129753513033766) (lf 1140973575)) (node (lf 12416606357) (lf 136347495497752) (lf 12416606357) (lf 12416606357)) (node (lf 8389369947) (lf 9150593980134220103758) (lf 8389369947) (lf 8389369947)) (node (lf 8255266875) (lf 1098953083654012936) (lf 8255266875) (lf 8255266875))) (node (node (lf 116558232961156) (lf 113262784528456) (lf 127550328799280) (lf 116558232961156)) (node (lf 1614019) (lf 1117005965339246620) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 860280996711710732) (lf 7047258149) (lf 7047258149)) (node (lf 3490055) (lf 81373255860236) (lf 3490055) (lf 3490055))) (node (node (lf 2214830105) (lf 1116971880478375952) (lf 990899676335702084) (lf 2214830105)) (node (lf 5033730061) (lf 819750794525327406) (lf 5033730061) (lf 5033730061)) (node (lf 16040943787) (lf 105015708942384) (lf 16040943787) (lf 16040943787)) (node (lf 3350935) (lf 747678905225494548) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11208417415) (lf 3539321) (lf 120952453726244) (lf 11208417415)) (node (lf 58827831894059) (lf 4832067608) (lf 58827831894059) (lf 58827831894059)) (node (lf 64327672045589) (lf 1080980466318344250) (lf 64327672045589) (lf 64327672045589)) (node (lf 136905641205973) (lf 14765514844) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 9346855575561) (lf 10939760664) (lf 9002893906963499352106) (lf 9346855575561)) (node (lf 11437512781245968695318) (lf 1117010363385823256) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 14832845012) (lf 8855419057754612645974) (lf 14832845012) (lf 14832845012)) (node (lf 1056863) (lf 1098953083654111240) (lf 1056863) (lf 1056863))) (node (node (lf 13745439023113) (lf 963883580894396494) (lf 107764085456946) (lf 13745439023113)) (node (lf 43435608825863) (lf 6715398561528040243240) (lf 43435608825863) (lf 43435608825863)) (node (lf 7047274567) (lf 105013292859412) (lf 7047274567) (lf 7047274567)) (node (lf 3522841) (lf 747674509326467084) (lf 3522841) (lf 3522841))) (node (node (lf 417827) (lf 783705504831881232) (lf 990900775847329862) (lf 417827)) (node (lf 12249124504285802430476) (lf 981880382318772270) (lf 12249124504285802430476) (lf 12249124504285802430476)) (node (lf 7584211023) (lf 134153237332016) (lf 7584211023) (lf 7584211023)) (node (lf 3424585) (lf 828743700665794580) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 8707908119275567382548) (lf 1138823)) (node (lf 127005338443943) (lf 927820693310488592) (lf 14764703824) (lf 127005338443943)) (node (lf 44535523123217) (lf 8855446057362144362542) (lf 44535523123217) (lf 44535523123217)) (node (lf 62129722695729) (lf 1062950674377728056) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 92368171745412) (lf 13086818339) (lf 1098969576328527910) (lf 92368171745412)) (node (lf 131403384971431) (lf 927837185984806936) (lf 131403384971431) (lf 131403384971431)) (node (lf 135804116164807) (lf 1117009263874179144) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 630578719991365640) (lf 16577781943) (lf 16577781943))) (node (node (lf 87970662170760) (lf 95668450836526) (lf 909828284765110320) (lf 87970662170760)) (node (lf 8120639529) (lf 92367298560028) (lf 8120639529) (lf 8120639529)) (node (lf 1153045214564941984) (lf 105013293342740) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 8117459179931387346952) (lf 2105473) (lf 2105473))) (node (node (lf 85837127537679366701088780) (lf 123156242071648) (lf 111063023042616) (lf 85837127537679366701088780)) (node (lf 57729796874309) (lf 1116985074618155048) (lf 57729796874309) (lf 57729796874309)) (node (lf 66527500509225) (lf 6375735332) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309863) (lf 8560172032700990390284) (lf 3309863) (lf 3309863)))) (node (node (node (lf 2483134469) (lf 3162467) (lf 111055640854564) (lf 2483134469)) (node (lf 26940786663433) (lf 8043708236831480463376) (lf 129757942218856) (lf 26940786663433)) (node (lf 50033618231379) (lf 100063880216630) (lf 50033618231379) (lf 50033618231379)) (node (lf 140753663541480) (lf 945864786217418822) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13624500363) (lf 927831143100301328) (lf 111061815083046) (lf 13624500363)) (node (lf 11216124826914795094032) (lf 113254932627480) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 138003542139083) (lf 7896161339924160348238) (lf 138003542139083) (lf 138003542139083)) (node (lf 141303956185273) (lf 8707529810309797806088) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 14161436819) (lf 954870335600754742) (lf 1098986069003108400) (lf 14161436819)) (node (lf 3825606689) (lf 113254932742172) (lf 3825606689) (lf 3825606689)) (node (lf 1892547) (lf 891817738707189768) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 134149546344456) (lf 3187075) (lf 3187075))) (node (node (lf 1319067) (lf 1116971880478343184) (lf 7453376426261984362564) (lf 1319067)) (node (lf 129206509461643) (lf 8855401018067335692328) (lf 129206509461643) (lf 129206509461643)) (node (lf 1117024664621465768) (lf 12819152934) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326259) (lf 1098955282677628940) (lf 3326259) (lf 3326259)))) (node (node (node (lf 4764803079) (lf 3506545) (lf 13153894436) (lf 4764803079)) (node (lf 101716168335497) (lf 8855419019271705673744) (lf 101716168335497) (lf 101716168335497)) (node (lf 8929188018558074372242) (lf 1008906380411404342) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 9224480056519836713138) (lf 1062960569982378058) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 5301985295) (lf 95668450738200) (lf 891806189405732906) (lf 5301985295)) (node (lf 16443138197) (lf 1008919572671741976) (lf 16443138197) (lf 16443138197)) (node (lf 68725987057749) (lf 1117005965608026190) (lf 68725987057749) (lf 68725987057749)) (node (lf 138004951548122) (lf 8707610875103090622472) (lf 138004951548122) (lf 138004951548122))) (node (node (lf 3691192343) (lf 123156241842248) (lf 1044950569250865200) (lf 3691192343)) (node (lf 1613893) (lf 1117009263874179100) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 882810539720867852) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 76969035464716) (lf 3293453) (lf 3293453))) (node (node (lf 2214797329) (lf 756683906128085008) (lf 120959433146436) (lf 2214797329)) (node (lf 6241787973) (lf 8855256906177794457646) (lf 6241787973) (lf 6241787973)) (node (lf 9224444023324234301610) (lf 111063492804656) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3473729) (lf 8707610881700160389140) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1122313) (lf 3391869) (lf 15570108452) (lf 1122313)) (node (lf 11745452171) (lf 131948911755288) (lf 11745452171) (lf 11745452171)) (node (lf 121510330785941) (lf 1080987063388209210) (lf 121510330785941) (lf 121510330785941)) (node (lf 1117027414004498644) (lf 15570108511) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 26939175837705) (lf 10939219996) (lf 1044928579018293290) (lf 26939175837705)) (node (lf 135802102669491) (lf 1080987063388209176) (lf 135802102669491) (lf 135802102669491)) (node (lf 778331) (lf 9150593984532266614870) (lf 778331) (lf 778331)) (node (lf 974959) (lf 9002812823478508863496) (lf 974959) (lf 974959))) (node (node (lf 10330428900450345598996) (lf 1080977171206242382) (lf 1044932977064804402) (lf 10330428900450345598996)) (node (lf 98531217821735768226848834) (lf 7895990182247599030312) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 6912794663) (lf 860288693830090772) (lf 6912794663) (lf 6912794663)) (node (lf 3473693) (lf 909804095509233676) (lf 3473693) (lf 3473693))) (node (node (lf 1315073083908046852) (lf 8043564121643404345360) (lf 127556637229126) (lf 1315073083908046852)) (node (lf 100949364644900102929432590) (lf 95665833705518) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7449927727) (lf 12819251250) (lf 7449927727) (lf 7449927727)) (node (lf 3342667) (lf 8117450179329202356244) (lf 3342667) (lf 3342667)))))) (node (node (node (node (node (lf 90117) (lf 3440975) (lf 8707773011286746021908) (lf 90117)) (node (lf 1368103) (lf 819734300911386640) (lf 990902974870585418) (lf 1368103)) (node (lf 1071978770998051014) (lf 9150512897748741242926) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16175194287) (lf 882810542673657912) (lf 16175194287) (lf 16175194287))) (node (node (lf 22541666230281) (lf 3539325) (lf 1099005860212703268) (lf 22541666230281)) (node (lf 1941675) (lf 92362869375000) (lf 1941675) (lf 1941675)) (node (lf 134705007206549) (lf 954876376337989704) (lf 134705007206549) (lf 134705007206549)) (node (lf 7986896951) (lf 16375513183) (lf 7986896951) (lf 7986896951))) (node (node (lf 82209907356971112272592904) (lf 123156241842204) (lf 127554758180906) (lf 82209907356971112272592904)) (node (lf 7010591510958326464662) (lf 136347764326424) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1827031) (lf 8855446081551400173658) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 8560117987306438590472) (lf 2105591) (lf 2105591))) (node (node (lf 1946378251) (lf 1008922877850550356) (lf 7305793459875714990136) (lf 1946378251)) (node (lf 1035945575865442498) (lf 819747495990444072) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911047) (lf 945860935041040404) (lf 16040911047) (lf 16040911047)) (node (lf 3440927) (lf 6789203536828359393292) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1335435) (lf 3391835) (lf 909818389160312868) (lf 1335435)) (node (lf 6715398561535624495238) (lf 79173159174160) (lf 1062970465587003472) (lf 6715398561535624495238)) (node (lf 7583965257) (lf 1116988373421981742) (lf 7583965257) (lf 7583965257)) (node (lf 111225898279995991999184944) (lf 107764957970500) (lf 111225898279995991999184944) (lf 111225898279995991999184944))) (node (node (lf 5033271307) (lf 756694357259911184) (lf 828753596270444582) (lf 5033271307)) (node (lf 1071961176664227982) (lf 95665833492504) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1108007568553951382) (lf 117656066375752) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 66528306077753) (lf 666607514057605128) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 5570207763) (lf 963865988708352046) (lf 1044936275599491120) (lf 5570207763)) (node (lf 136901614297257) (lf 954858784151683100) (lf 136901614297257) (lf 136901614297257)) (node (lf 876647) (lf 129755190755423) (lf 876647) (lf 876647)) (node (lf 8658034801) (lf 945830694042075144) (lf 8658034801) (lf 8658034801))) (node (node (lf 270363) (lf 756683904919994384) (lf 990893079265935416) (lf 270363)) (node (lf 12101532530700077023240) (lf 1080956277062434856) (lf 12101532530700077023240) (lf 12101532530700077023240)) (node (lf 136905372803303) (lf 111063492804644) (lf 136905372803303) (lf 136905372803303)) (node (lf 3309867) (lf 108861046964236) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9463472261) (lf 3178857) (lf 129749620228132) (lf 9463472261)) (node (lf 31339370061861) (lf 7896161305839299887120) (lf 31339370061861) (lf 31339370061861)) (node (lf 102157552558725185994768402) (lf 8265096208204882935862) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 8255332403) (lf 1062958376529264710) (lf 8255332403) (lf 8255332403))) (node (node (lf 1946263557) (lf 981874338628845584) (lf 990883183661285414) (lf 1946263557)) (node (lf 11289920813158002606098) (lf 8321974296) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 8191345281055680184474) (lf 9150548944137946316878) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410315186360) (lf 828737101985251336) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 10182728842672787832836) (lf 100066497888310) (lf 13556596784) (lf 10182728842672787832836)) (node (lf 175930450772000) (lf 131948912115740) (lf 175930450772000) (lf 175930450772000)) (node (lf 1990851) (lf 990896930509520904) (lf 1990851) (lf 1990851)) (node (lf 3293443) (lf 9003074032256896827400) (lf 3293443) (lf 3293443))) (node (node (lf 1269903) (lf 79168729743376) (lf 8707755023276515573828) (lf 1269903)) (node (lf 8634058124478159274122) (lf 8855446054063609479208) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8255266859) (lf 891817740988891178) (lf 8255266859) (lf 8255266859)) (node (lf 3277113) (lf 134149814779916) (lf 3277113) (lf 3277113)))) (node (node (node (lf 79187223900077411688054791) (lf 3342709) (lf 13288128548) (lf 79187223900077411688054791)) (node (lf 127555698237606) (lf 1008885489690476560) (lf 127555698237606) (lf 127555698237606)) (node (lf 64327672045651) (lf 123151745351738) (lf 64327672045651) (lf 64327672045651)) (node (lf 66528306045013) (lf 127556167467088) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 11745222795) (lf 113260637044760) (lf 1062942977795948586) (lf 11745222795)) (node (lf 134152768077972) (lf 1008922871206674456) (lf 134152768077972) (lf 134152768077972)) (node (lf 8389369941) (lf 8855419056655101018196) (lf 8389369941) (lf 8389369941)) (node (lf 14020102025499227619420) (lf 882780298319101960) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 5838921751) (lf 131954482479176) (lf 16375513136) (lf 5838921751)) (node (lf 116561454579844) (lf 119855089664028) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638241477) (lf 945860934504169484) (lf 15638241477) (lf 15638241477)) (node (lf 3178773) (lf 9395535884) (lf 3178773) (lf 3178773))) (node (node (lf 794657) (lf 8043537100045640073232) (lf 8707908145663846449220) (lf 794657)) (node (lf 7315529741) (lf 963865983540740142) (lf 7315529741) (lf 7315529741)) (node (lf 13429788193594314408036) (lf 1564720) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3195205) (lf 81369229557780) (lf 3195205) (lf 3195205))))) (node (node (node (node (lf 155655) (lf 3211601) (lf 1062930883168305172) (lf 155655)) (node (lf 56628540137479) (lf 7896026197850478526480) (lf 127556905664586) (lf 56628540137479)) (node (lf 8781650092016033906830) (lf 8855392014166615818286) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911023) (lf 12819300408) (lf 16040911023) (lf 16040911023))) (node (node (lf 79790579942186610048679940) (lf 3441023) (lf 882796790993518630) (lf 79790579942186610048679940)) (node (lf 1433647) (lf 1008898681950502936) (lf 1433647) (lf 1433647)) (node (lf 1098999269653364884) (lf 1080977167783411784) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16712130803) (lf 1099005865245966440) (lf 16712130803) (lf 16712130803))) (node (node (lf 82209907429036952849055752) (lf 783718705078321192) (lf 97861903990832) (lf 82209907429036952849055752)) (node (lf 9076653868811560468630) (lf 927833887449874460) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600452128) (lf 1080983765658763354) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 2056431) (lf 8117450172732132589576) (lf 2056431) (lf 2056431))) (node (node (lf 14698111123) (lf 1117010368419266646) (lf 8117450199120411656248) (lf 14698111123)) (node (lf 8486466157489704943750) (lf 8855256902879259574312) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15503777959) (lf 990896931314827284) (lf 15503777959) (lf 15503777959)) (node (lf 3227941) (lf 828739302619283468) (lf 3227941) (lf 3227941)))) (node (node (node (lf 7158066364012550996100) (lf 3375457) (lf 1062940778772611108) (lf 7158066364012550996100)) (node (lf 8486322024707295297670) (lf 981863889644355600) (lf 120960372670546) (lf 8486322024707295297670)) (node (lf 7583965201) (lf 927841584031531062) (lf 7583965201) (lf 7583965201)) (node (lf 111225898279994892218925104) (lf 990899676537126980) (lf 111225898279994892218925104) (lf 111225898279994892218925104))) (node (node (lf 10403029131) (lf 819744752043212816) (lf 882796791798988838) (lf 10403029131)) (node (lf 62125695688745) (lf 954863182198259736) (lf 62125695688745) (lf 62125695688745)) (node (lf 51133398278219) (lf 119855089664072) (lf 51133398278219) (lf 51133398278219)) (node (lf 13872528070710259417144) (lf 6789068426640514777096) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 10403094675) (lf 1080971124630487086) (lf 909834881834975280) (lf 10403094675)) (node (lf 67623924949035) (lf 1116988373152940060) (lf 67623924949035) (lf 67623924949035)) (node (lf 1892581) (lf 105012487553032) (lf 1892581) (lf 1892581)) (node (lf 1056881) (lf 1062924286098538504) (lf 1056881) (lf 1056881))) (node (node (lf 221207) (lf 79169669234704) (lf 115461069619256) (lf 221207)) (node (lf 5302214667) (lf 8265069178910537269288) (lf 5302214667) (lf 5302214667)) (node (lf 132506789388457) (lf 778276) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178801) (lf 8117477196528920117260) (lf 3178801) (lf 3178801)))) (node (node (node (lf 13221601413) (lf 3178861) (lf 891813885987192868) (lf 13221601413)) (node (lf 57728185999397) (lf 9150539902853831098384) (lf 57728185999397) (lf 57728185999397)) (node (lf 120410953392339) (lf 8265105215404137693238) (lf 120410953392339) (lf 120410953392339)) (node (lf 16443662547) (lf 945866985240674378) (lf 16443662547) (lf 16443662547))) (node (node (lf 79174300680324) (lf 1116982327450206224) (lf 115459861659686) (lf 79174300680324)) (node (lf 133602945163411) (lf 119852807815192) (lf 133602945163411) (lf 133602945163411)) (node (lf 1810525) (lf 9150566958536455831630) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 9127100424) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182981046451145187332) (lf 117658683621434) (lf 115454224498736) (lf 10182981046451145187332)) (node (lf 581699) (lf 981897974504865820) (lf 581699) (lf 581699)) (node (lf 7315726437) (lf 1098983321566609416) (lf 7315726437) (lf 7315726437)) (node (lf 3416479) (lf 7305577262904345001996) (lf 3416479) (lf 3416479))) (node (node (lf 1564815) (lf 963849490866077712) (lf 8707773037675025088580) (lf 1564815)) (node (lf 5436432397) (lf 1080956277868068904) (lf 5436432397) (lf 5436432397)) (node (lf 15906726091) (lf 990885382885965866) (lf 15906726091) (lf 15906726091)) (node (lf 3473723) (lf 81369229459476) (lf 3473723) (lf 3473723)))) (node (node (node (lf 13355786375) (lf 3424633) (lf 1044946171204288548) (lf 13355786375)) (node (lf 127555698237576) (lf 92361661317144) (lf 127555698237576) (lf 127555698237576)) (node (lf 64327135158293) (lf 1080977167783411770) (lf 64327135158293) (lf 64327135158293)) (node (lf 136905641320661) (lf 14093639762) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 13892968591) (lf 123156241842200) (lf 101166478721066) (lf 13892968591)) (node (lf 65424767508531) (lf 981902372551442456) (lf 65424767508531) (lf 65424767508531)) (node (lf 123709890978005) (lf 1080980467123880020) (lf 123709890978005) (lf 123709890978005)) (node (lf 1056891) (lf 990866690986606600) (lf 1056891) (lf 1056891))) (node (node (lf 14429642887) (lf 8322089027) (lf 1099008059235991600) (lf 14429642887)) (node (lf 1630279) (lf 1117024657037197340) (lf 1630279) (lf 1630279)) (node (lf 1099008067021611204) (lf 1044940126306500620) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3408153) (lf 6789149493632830849036) (lf 3408153) (lf 3408153))) (node (node (lf 303139) (lf 756683910557270032) (lf 111063962566726) (lf 303139)) (node (lf 7315628045) (lf 95665833590830) (lf 7315628045) (lf 7315628045)) (node (lf 1957999) (lf 127556167467056) (lf 1957999) (lf 1957999)) (node (lf 3162439) (lf 801722102901522452) (lf 3162439) (lf 3162439))))) (node (node (node (node (lf 1204357) (lf 3277139) (lf 127553281785876) (lf 1204357)) (node (lf 88859811120682653817520134) (lf 9150404794865009737744) (lf 14093533264) (lf 88859811120682653817520134)) (node (lf 5436465169) (lf 9150548926545760272430) (lf 5436465169) (lf 5436465169)) (node (lf 62129856946281) (lf 990893079467360312) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 92918464454789) (lf 89619861889040) (lf 11140464678) (lf 92918464454789)) (node (lf 11142328842871013457934) (lf 819750793317302296) (lf 11142328842871013457934) (lf 11142328842871013457934)) (node (lf 1761367) (lf 981901273039798344) (lf 1761367) (lf 1761367)) (node (lf 16577880279) (lf 6789032397843495747592) (lf 16577880279) (lf 16577880279))) (node (node (lf 720655664502898824) (lf 1008898686447255592) (lf 1062947375842476080) (lf 720655664502898824)) (node (lf 8120639543) (lf 1008898681950502940) (lf 8120639543) (lf 8120639543)) (node (lf 141302345474209) (lf 1117015861212676192) (lf 141302345474209) (lf 141302345474209)) (node (lf 1958111) (lf 7453376393276635529224) (lf 1958111) (lf 1958111))) (node (node (lf 18143888187405) (lf 1080987066810892384) (lf 108863999754296) (lf 18143888187405)) (node (lf 57729796874311) (lf 954855485616898088) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 1098983322371915796) (lf 66528037642313) (lf 66528037642313)) (node (lf 3162407) (lf 882782498147827724) (lf 3162407) (lf 3162407)))) (node (node (node (lf 2483101701) (lf 3490145) (lf 97859890708516) (lf 2483101701)) (node (lf 22542605918217) (lf 79173159288848) (lf 127558113624156) (lf 22542605918217)) (node (lf 62128917192721) (lf 1008906378532159542) (lf 62128917192721) (lf 62128917192721)) (node (lf 1153054011731837160) (lf 1062957271447494724) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 13624270987) (lf 89619861930000) (lf 7453376409769309945894) (lf 13624270987)) (node (lf 3288670225) (lf 1116992771199516696) (lf 3288670225) (lf 3288670225)) (node (lf 121510733439179) (lf 1117024657037197384) (lf 121510733439179) (lf 121510733439179)) (node (lf 141303956283625) (lf 666607517010395144) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14161207443) (lf 107214061666350) (lf 990899676335603760) (lf 14161207443)) (node (lf 1414197357163397146) (lf 1080963973643681820) (lf 1414197357163397146) (lf 1414197357163397146)) (node (lf 1876131) (lf 860288693024784392) (lf 1876131) (lf 1876131)) (node (lf 17248952545) (lf 120955406614536) (lf 17248952545) (lf 17248952545))) (node (node (lf 778263) (lf 981863889643962384) (lf 134152767569976) (lf 778263)) (node (lf 99740291233317385788735498) (lf 9150539916047970631720) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 9150666052579048063144) (lf 129755190755364) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3195187) (lf 990868890010124300) (lf 3195187) (lf 3195187)))) (node (node (node (lf 1006706695) (lf 3441009) (lf 1062950674377408548) (lf 1006706695)) (node (lf 57727649128457) (lf 9150548910053085855760) (lf 57727649128457) (lf 57727649128457)) (node (lf 120410819158163) (lf 9150566945342316298294) (lf 120410819158163) (lf 120410819158163)) (node (lf 16846315731) (lf 14966931530) (lf 16846315731) (lf 16846315731))) (node (node (lf 3154255887) (lf 79173159247888) (lf 8707908129171172032550) (lf 3154255887)) (node (lf 16443187379) (lf 8322088984) (lf 16443187379) (lf 16443187379)) (node (lf 6241869853) (lf 1008919574550937678) (lf 6241869853) (lf 6241869853)) (node (lf 8255135803) (lf 6789149491433807593480) (lf 8255135803) (lf 8255135803))) (node (node (lf 1237015) (lf 117660831105096) (lf 129749620490288) (lf 1237015)) (node (lf 1630403) (lf 963886874261880860) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 105012756086796) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 8707529812508821061644) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 79173158928400) (lf 1044942872669454404) (lf 2214830097)) (node (lf 7315628107) (lf 7600878309163263246382) (lf 7315628107) (lf 7315628107)) (node (lf 16846250187) (lf 107764957872176) (lf 16846250187) (lf 16846250187)) (node (lf 3375425) (lf 747678907372978196) (lf 3375425) (lf 3375425)))) (node (node (node (lf 13355901063) (lf 3187075) (lf 127550328799268) (lf 13355901063)) (node (lf 10994736881380318601250) (lf 113254932381720) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 64327135043605) (lf 1117009263874179130) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712114405) (lf 14764728412) (lf 16712114405) (lf 16712114405))) (node (node (lf 26939175854093) (lf 92369915805724) (lf 111062083518506) (lf 26939175854093)) (node (lf 11437512781245968597014) (lf 1008926169741606936) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 15034196180) (lf 9150566962934502342742) (lf 15034196180) (lf 15034196180)) (node (lf 1007735) (lf 801715505831755784) (lf 1007735) (lf 1007735))) (node (node (lf 31337759285257) (lf 963883583041880142) (lf 108863597101106) (lf 31337759285257)) (node (lf 56630687899719) (lf 783718698031890472) (lf 56630687899719) (lf 56630687899719)) (node (lf 7047274535) (lf 860280997248581652) (lf 7047274535) (lf 7047274535)) (node (lf 3375389) (lf 8560036924712169029644) (lf 3375389) (lf 3375389))) (node (node (lf 1368227) (lf 7600842263873569800208) (lf 1044943972181082182) (lf 1368227)) (node (lf 1695823) (lf 1008901980485648430) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 882810542271004722) (lf 7584210991) (lf 7584210991)) (node (lf 3457353) (lf 101165002326036) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1204359) (lf 3424599) (lf 9003074038853966594068) (lf 1204359)) (node (lf 100616656707719) (lf 963849490866323472) (lf 15570108496) (lf 100616656707719)) (node (lf 62128917192783) (lf 9150593962542034059310) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186161) (lf 891820491177246788) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 92368641532038) (lf 89619861536784) (lf 801731998506172454) (lf 92368641532038)) (node (lf 131403384938639) (lf 954858784151683096) (lf 131403384938639) (lf 131403384938639)) (node (lf 118211661586583) (lf 116556554731592) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 76974940848136) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662154376) (lf 95668450951214) (lf 101160438923312) (lf 87970662154376)) (node (lf 8120639513) (lf 819750793317302300) (lf 8120639513) (lf 8120639513)) (node (lf 140752589668512) (lf 12818571312) (lf 140752589668512) (lf 140752589668512)) (node (lf 8658067577) (lf 8560181037701221892104) (lf 8658067577) (lf 8658067577))) (node (node (lf 10478164982626875818004) (lf 1117024659922944112) (lf 8117477220718175928376) (lf 10478164982626875818004)) (node (lf 44535120437257) (lf 92367298707496) (lf 44535120437257) (lf 44535120437257)) (node (lf 108807751488355205487820840) (lf 105015306240036) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326247) (lf 8707745985290935238668) (lf 3326247) (lf 3326247)))) (node (node (node (lf 4630618117) (lf 3195235) (lf 5369102372) (lf 4630618117)) (node (lf 57727649128487) (lf 8265069165716397735952) (lf 134155988795496) (lf 57727649128487)) (node (lf 63227757764691) (lf 7896134305132256542774) (lf 63227757764691) (lf 63227757764691)) (node (lf 140753663525096) (lf 13289119814) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 7453250302387237781643) (lf 927848735286345744) (lf 8560199068592405823526) (lf 7453250302387237781643)) (node (lf 1466419) (lf 116553870163992) (lf 1466419) (lf 1466419)) (node (lf 121510733373595) (lf 8855392031758801862734) (lf 121510733373595) (lf 121510733373595)) (node (lf 1153058410315284712) (lf 9002677715489687502856) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 7748434236364146507923) (lf 1008906383028650038) (lf 108857020432432) (lf 7748434236364146507923)) (node (lf 8657510449) (lf 116553870278684) (lf 8657510449) (lf 8657510449)) (node (lf 1892515) (lf 909832137216704520) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 8560280116893024223240) (lf 3219847) (lf 3219847))) (node (node (lf 1319063) (lf 79173158895632) (lf 891820483728162884) (lf 1319063)) (node (lf 1053962173398212802) (lf 963862687556223016) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1117024664621449384) (lf 990883183862710310) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3359031) (lf 115458116829196) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4764852231) (lf 3539313) (lf 990899676335603748) (lf 4764852231)) (node (lf 128105521160359) (lf 9150566924451595370512) (lf 128105521160359) (lf 128105521160359)) (node (lf 8929206032956583854226) (lf 9150666024534118629430) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 2007157) (lf 1062972121162809418) (lf 2007157) (lf 2007157))) (node (node (lf 9731956875) (lf 107214061027352) (lf 93463857463338) (lf 9731956875)) (node (lf 1515669) (lf 1080977167783411736) (lf 1515669) (lf 1515669)) (node (lf 53332555767837) (lf 8265105231896812109908) (lf 53332555767837) (lf 53332555767837)) (node (lf 70926889558125) (lf 93467615510536) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 5838675991) (lf 123158389325896) (lf 1062964968028782640) (lf 5838675991)) (node (lf 5704851525) (lf 116556554731548) (lf 5704851525) (lf 5704851525)) (node (lf 7852564517) (lf 891817738975625228) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 828739301008506892) (lf 3375377) (lf 3375377))) (node (node (lf 270361) (lf 756683907067609104) (lf 127556503011396) (lf 270361)) (node (lf 7315529797) (lf 9150404811357684154414) (lf 7315529797) (lf 7315529797)) (node (lf 1941613) (lf 12818448432) (lf 1941613) (lf 1941613)) (node (lf 3506497) (lf 765693303735009300) (lf 3506497) (lf 3506497)))) (node (node (node (lf 13745036271623) (lf 3416479) (lf 15838576676) (lf 13745036271623)) (node (lf 15772016811) (lf 136347495137304) (lf 15772016811) (lf 15772016811)) (node (lf 134704470319301) (lf 1117015860944044090) (lf 134704470319301) (lf 134704470319301)) (node (lf 2023543) (lf 15839256684) (lf 2023543) (lf 2023543))) (node (node (lf 44531361882121) (lf 10939334684) (lf 1062942977796210730) (lf 44531361882121)) (node (lf 101717107859607) (lf 1117015860944044056) (lf 101717107859607) (lf 101717107859607)) (node (lf 778327) (lf 1008923972597448790) (lf 778327) (lf 778327)) (node (lf 974943) (lf 7231952413996934955016) (lf 974943) (lf 974943))) (node (node (lf 10330428900450345598984) (lf 1117005970372755534) (lf 1062947375842721842) (lf 10330428900450345598984)) (node (lf 98531217785703672605851654) (lf 8264925063722461151272) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040927463) (lf 882810540257738772) (lf 16040927463) (lf 16040927463)) (node (lf 3490077) (lf 76971183046668) (lf 3490077) (lf 3490077))) (node (node (lf 1315106069458231330) (lf 8264925050528321617936) (lf 129755660517446) (lf 1315106069458231330)) (node (lf 131405532717255) (lf 7822347324439237607470) (lf 131405532717255) (lf 131405532717255)) (node (lf 7449731119) (lf 990896933328093234) (lf 7449731119) (lf 7449731119)) (node (lf 3391821) (lf 8560172037099036901396) (lf 3391821) (lf 3391821)))))) (node (node (node (node (node (lf 155653) (lf 3457359) (lf 9932767252) (lf 155653)) (node (lf 30239724216359) (lf 819734301850910736) (lf 1062960569982255178) (lf 30239724216359)) (node (lf 999912930287337614) (lf 927837189072076846) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16040943823) (lf 891817741928415288) (lf 16040943823) (lf 16040943823))) (node (node (lf 40133852274697) (lf 3359103) (lf 1099008059235991588) (lf 40133852274697)) (node (lf 15906201741) (lf 92363808899096) (lf 15906201741) (lf 15906201741)) (node (lf 134704470204565) (lf 963883575726948424) (lf 134704470204565) (lf 134704470204565)) (node (lf 7986798679) (lf 1062970471157170268) (lf 7986798679) (lf 7986798679))) (node (node (lf 82209907429028706310520840) (lf 123158389325852) (lf 129753781469226) (lf 82209907429028706310520840)) (node (lf 9076653869361651925158) (lf 783718697226534940) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1827023) (lf 9150593986731289870426) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 7305793433487435923464) (lf 2105583) (lf 2105583))) (node (node (lf 3959660571) (lf 1080980469741125716) (lf 7453367412465659838520) (lf 3959660571)) (node (lf 963883583311200390) (lf 7600878305864728363048) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16040911015) (lf 945837291984273428) (lf 16040911015) (lf 16040911015)) (node (lf 3490079) (lf 97865930522636) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1597579) (lf 3490139) (lf 91264834125860) (lf 1597579)) (node (lf 8486322024707362447522) (lf 927820693310603280) (lf 1098999263142838352) (lf 8486322024707362447522)) (node (lf 5436416017) (lf 100060390441014) (lf 5436416017) (lf 5436416017)) (node (lf 111225344864161882050265136) (lf 122608700489796) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 5033287691) (lf 756683906732064784) (lf 101166210285606) (lf 5033287691)) (node (lf 8781505959233624260750) (lf 100059450884120) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1108007568553853078) (lf 1008926169741606984) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955258445950943288) (lf 6272559592575707807752) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 5570256915) (lf 963877534318641198) (lf 1062950674377408560) (lf 5570256915)) (node (lf 16711622825) (lf 963865983540641820) (lf 16711622825) (lf 16711622825)) (node (lf 942183) (lf 860264503768612872) (lf 942183) (lf 942183)) (node (lf 8658034785) (lf 9127460872) (lf 8658034785) (lf 8658034785))) (node (node (lf 270359) (lf 783705503086870544) (lf 1044936275599687736) (lf 270359)) (node (lf 1663051) (lf 1116985074618269736) (lf 1663051) (lf 1663051)) (node (lf 132506789404841) (lf 115461539381284) (lf 132506789404841) (lf 132506789404841)) (node (lf 3326251) (lf 9002902897670079692812) (lf 3326251) (lf 3326251)))) (node (node (node (lf 10000343173) (lf 3211625) (lf 134148203610148) (lf 10000343173)) (node (lf 26940786647049) (lf 8043735258429244735504) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438002440724053245970) (lf 8855392018564662329398) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 7718199347) (lf 1098987173548294214) (lf 7718199347) (lf 7718199347))) (node (node (lf 9887580933094851559428) (lf 1008895936393117712) (lf 1044926379995037734) (lf 9887580933094851559428)) (node (lf 11289920815357025861650) (lf 113254932742168) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 9224371956933029675162) (lf 963883578277150798) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1153058410180968632) (lf 882780298319003656) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 10182981046451145187346) (lf 10939334714) (lf 990902974870536240) (lf 10182981046451145187346)) (node (lf 1441222253261226016) (lf 136347495497756) (lf 1441222253261226016) (lf 1441222253261226016)) (node (lf 1990819) (lf 1044940126038065160) (lf 1990819) (lf 1990819)) (node (lf 3318163) (lf 666609713080860684) (lf 3318163) (lf 3318163))) (node (node (lf 1564827) (lf 79169669267472) (lf 909834882237677636) (lf 1564827)) (node (lf 5436432453) (lf 9150593959243499175976) (lf 5436432453) (lf 5436432453)) (node (lf 7181262891) (lf 909832139498405930) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 8707854071681992327180) (lf 3359035) (lf 3359035)))) (node (node (node (lf 9597689991) (lf 3252619) (lf 111056043720740) (lf 9597689991)) (node (lf 127554691580040) (lf 9150666003643397701648) (lf 127554691580040) (lf 127554691580040)) (node (lf 51132995624981) (lf 131948912115770) (lf 51132995624981) (lf 51132995624981)) (node (lf 112434676557187077582389332) (lf 129757338239056) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 13892706443) (lf 116553870237720) (lf 801734197529428010) (lf 13892706443)) (node (lf 1499191) (lf 1080980466318344216) (lf 1499191) (lf 1499191)) (node (lf 6241820701) (lf 8855446078252865290324) (lf 6241820701) (lf 6241820701)) (node (lf 14020102025499227553884) (lf 909801896485978120) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 12282159251) (lf 136350381572168) (lf 1062970465587003440) (lf 12282159251)) (node (lf 125357547602052) (lf 1080987063388209180) (lf 125357547602052) (lf 125357547602052)) (node (lf 16443613413) (lf 12818939916) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 1044912086343516172) (lf 3277077) (lf 3277077))) (node (node (lf 15100813457) (lf 8264898028930557345808) (lf 9003056050843736145988) (lf 15100813457)) (node (lf 7315628101) (lf 1008901980485533742) (lf 7315628101) (lf 7315628101)) (node (lf 16175177963) (lf 778288) (lf 16175177963) (lf 16175177963)) (node (lf 3260741) (lf 9932505108) (lf 3260741) (lf 3260741))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3244369) (lf 1098959680724140052) (lf 77978150488493595035746308)) (node (lf 88858040197222780681601030) (lf 8043600150440423374864) (lf 129755928952906) (lf 88858040197222780681601030)) (node (lf 5436465225) (lf 9150539919346505515054) (lf 5436465225) (lf 5436465225)) (node (lf 16040714415) (lf 12348809272) (lf 16040714415) (lf 16040714415))) (node (node (lf 79791760605864921497911300) (lf 3473791) (lf 891803990382477350) (lf 79791760605864921497911300)) (node (lf 26941189349415) (lf 1080956277062172696) (lf 26941189349415) (lf 26941189349415)) (node (lf 1098995421161226388) (lf 1117005965339246664) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16712130791) (lf 1099008064269221996) (lf 16712130791) (lf 16712130791))) (node (node (lf 79724190736521) (lf 92369915953192) (lf 945853783786012720) (lf 79724190736521)) (node (lf 1515577) (lf 954855485616750620) (lf 1515577) (lf 1515577)) (node (lf 12987084341976450695200) (lf 1117012562677792858) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 8560172030501967134728) (lf 2056383) (lf 2056383))) (node (node (lf 14698111115) (lf 117658683932758) (lf 8560172056890246201400) (lf 14698111115)) (node (lf 44535120453701) (lf 9150404808059149271080) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 990873288258060308) (lf 1908841) (lf 1908841)) (node (lf 3260709) (lf 101164465455116) (lf 3260709) (lf 3260709)))) (node (node (node (lf 1089541) (lf 3408225) (lf 909820588183601188) (lf 1089541)) (node (lf 1384489) (lf 1008885487811231760) (lf 127557442535506) (lf 1384489)) (node (lf 62128917192777) (lf 954863182198407222) (lf 62128917192777) (lf 62128917192777)) (node (lf 132507192107241) (lf 1044942878508122180) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 11476770955) (lf 878301992559493136) (lf 107763280150566) (lf 11476770955)) (node (lf 3288719377) (lf 981884780365135896) (lf 3288719377) (lf 3288719377)) (node (lf 104575551798932480008470554) (lf 1080987063388209224) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 13872528070710125199416) (lf 7231790284410349322248) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 12013707411) (lf 1116988376039227438) (lf 107757508788272) (lf 12013707411)) (node (lf 1414162721943142426) (lf 95665833492508) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 1925349) (lf 860280996443275272) (lf 1925349) (lf 1925349)) (node (lf 1056865) (lf 1098953083654373384) (lf 1056865) (lf 1056865))) (node (node (lf 221199) (lf 927820693310210064) (lf 120958627840056) (lf 221199)) (node (lf 7181393995) (lf 8855364989270316662824) (lf 7181393995) (lf 7181393995)) (node (lf 136904835899561) (lf 120959097602084) (lf 136904835899561) (lf 136904835899561)) (node (lf 3211569) (lf 8707773006888699510796) (lf 3211569) (lf 3211569)))) (node (node (node (lf 13221666949) (lf 3244397) (lf 101160438923300) (lf 13221666949)) (node (lf 57727112224777) (lf 8043744265628499492880) (lf 57727112224777) (lf 57727112224777)) (node (lf 133605092925651) (lf 8855401025763917086774) (lf 133605092925651) (lf 133605092925651)) (node (lf 16443662515) (lf 945866978798223434) (lf 16443662515) (lf 16443662515))) (node (node (lf 1171471) (lf 1116999919636250640) (lf 120957419880486) (lf 1171471)) (node (lf 1089971177395601554) (lf 123151745351704) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6510321755) (lf 981897976786665550) (lf 6510321755) (lf 6510321755)) (node (lf 8389615707) (lf 1044909887320260616) (lf 8389615707) (lf 8389615707))) (node (node (lf 14295408787) (lf 131952334995514) (lf 655408) (lf 14295408787)) (node (lf 614467) (lf 1008919572671741980) (lf 614467) (lf 614467)) (node (lf 7852597349) (lf 860268902083624972) (lf 7852597349) (lf 7852597349)) (node (lf 3383707) (lf 7453151215494289850380) (lf 3383707) (lf 3383707))) (node (node (lf 8191210140627507527822) (lf 1008885487810871312) (lf 945863679390908484) (lf 8191210140627507527822)) (node (lf 6241738821) (lf 1116985074887098408) (lf 6241738821) (lf 6241738821)) (node (lf 15906726059) (lf 1062954526829281322) (lf 15906726059) (lf 15906726059)) (node (lf 3506491) (lf 9932406804) (lf 3506491) (lf 3506491)))) (node (node (node (lf 11208351879) (lf 3449251) (lf 1062960569982205988) (lf 11208351879)) (node (lf 1400875) (lf 95660598853656) (lf 1400875) (lf 1400875)) (node (lf 64327672045637) (lf 113258019799098) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114419) (lf 1044950575089516626) (lf 16712114419) (lf 16712114419))) (node (node (lf 7600842263877932630150) (lf 136350381572120) (lf 7748515309948968140842) (lf 7600842263877932630150)) (node (lf 30239992635415) (lf 1008923970718318616) (lf 30239992635415) (lf 30239992635415)) (node (lf 123160135155924) (lf 1117009264142909524) (lf 123160135155924) (lf 123160135155924)) (node (lf 1056887) (lf 1044909887320358920) (lf 1056887) (lf 1056887))) (node (node (lf 14429905047) (lf 13087244360) (lf 101167015591986) (lf 14429905047)) (node (lf 47834058006599) (lf 131949717749788) (lf 47834058006599) (lf 47834058006599)) (node (lf 1892455) (lf 1062954524816015372) (lf 1892455) (lf 1892455)) (node (lf 3424537) (lf 7231871351402665394188) (lf 3424537) (lf 3424537))) (node (node (lf 319523) (lf 6715398548333900709904) (lf 8707773038774536716358) (lf 319523)) (node (lf 12249124504285802479684) (lf 954858784151896110) (lf 12249124504285802479684) (lf 12249124504285802479684)) (node (lf 7584211051) (lf 129755190755376) (lf 7584211051) (lf 7584211051)) (node (lf 3211591) (lf 97866467393556) (lf 3211591) (lf 3211591))))) (node (node (node (node (lf 1335429) (lf 3293523) (lf 129752305074196) (lf 1335429)) (node (lf 100617059377319) (lf 819734305340571664) (lf 1044950569250865232) (lf 100617059377319)) (node (lf 53331750412361) (lf 8265123225404600696878) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946225) (lf 1044940129259290680) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 79174032212100) (lf 95668450910254) (lf 1044926379994775590) (lf 79174032212100)) (node (lf 11142328842871013425166) (lf 95661404307480) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 12618104422856248672278) (lf 1008922871206674504) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16577880247) (lf 7231754255613330292744) (lf 16577880247) (lf 16577880247))) (node (node (lf 79724123619464) (lf 92369916493864) (lf 882806686598234160) (lf 79724123619464)) (node (lf 66524279136281) (lf 1080956277062172700) (lf 66524279136281) (lf 66524279136281)) (node (lf 140752589668572) (lf 1117024657305698416) (lf 140752589668572) (lf 140752589668572)) (node (lf 1958079) (lf 891787498379329544) (lf 1958079) (lf 1958079))) (node (node (lf 51129237020685) (lf 1117015863829921888) (lf 8560181064089500958776) (lf 51129237020685)) (node (lf 44535120453641) (lf 1008898681950650408) (lf 44535120453641) (lf 44535120453641)) (node (lf 66528037642281) (lf 105014769303588) (lf 66528037642281) (lf 66528037642281)) (node (lf 3211559) (lf 107761535320076) (lf 3211559) (lf 3211559)))) (node (node (node (lf 4630585349) (lf 3514795) (lf 101158828245028) (lf 4630585349)) (node (lf 57727112241189) (lf 7822347307946563190800) (lf 129757136912476) (lf 57727112241189)) (node (lf 101553901350691461298454544) (lf 1080963973643829302) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 132507124990184) (lf 1098986074036666436) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 11476885643) (lf 79169669586960) (lf 108862791794726) (lf 11476885643)) (node (lf 7583703081) (lf 100063880069144) (lf 7583703081) (lf 7583703081)) (node (lf 138003542139091) (lf 131949717749832) (lf 138003542139091) (lf 138003542139091)) (node (lf 141303956283577) (lf 81372987424776) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12013756563) (lf 100066497347638) (lf 1044942872669356080) (lf 12013756563)) (node (lf 1564855) (lf 1116992771199516700) (lf 1564855) (lf 1564855)) (node (lf 1925351) (lf 882810539452432392) (lf 1925351) (lf 1925351)) (node (lf 141303889133792) (lf 127552476479496) (lf 141303889133792) (lf 141303889133792))) (node (node (lf 778255) (lf 1008885487810838544) (lf 8707854095871248138296) (lf 778255)) (node (lf 129207314800843) (lf 954855488301465640) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080992019110461608) (lf 134153237332004) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3277107) (lf 1044912086343876620) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1543577607) (lf 3457393) (lf 909834881834975268) (lf 1543577607)) (node (lf 57728185999369) (lf 963849493416689680) (lf 57728185999369) (lf 57728185999369)) (node (lf 133605361377491) (lf 8855446061760190873654) (lf 133605361377491) (lf 133605361377491)) (node (lf 16846315699) (lf 990902975072010314) (lf 16846315699) (lf 16846315699))) (node (node (lf 5301739535) (lf 107212048400400) (lf 9003074048749571244070) (lf 5301739535)) (node (lf 1466517) (lf 963883575726948376) (lf 1466517) (lf 1466517)) (node (lf 68725718605853) (lf 9150666037728258162766) (lf 68725718605853) (lf 68725718605853)) (node (lf 16846315739) (lf 91268592222216) (lf 16846315739) (lf 16846315739))) (node (node (lf 1677910035) (lf 119857706909768) (lf 134148203872304) (lf 1677910035)) (node (lf 1663171) (lf 1008922871206674460) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 860285394758287372) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 9002677717688710758412) (lf 3211529) (lf 3211529))) (node (node (lf 270365) (lf 6420223621556246741008) (lf 1062957271447371844) (lf 270365)) (node (lf 6241738765) (lf 7822239238048180518958) (lf 6241738765) (lf 6241738765)) (node (lf 16846250155) (lf 107758515421232) (lf 16846250155) (lf 16846250155)) (node (lf 3408193) (lf 91269397528596) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13356032135) (lf 3219847) (lf 129749620490276) (lf 13356032135)) (node (lf 10994736874783047434250) (lf 116553869918232) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 121510330785989) (lf 1008923970718318650) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712114389) (lf 14967079004) (lf 16712114389) (lf 16712114389))) (node (node (lf 26939175854089) (lf 95668450738204) (lf 11409162282) (lf 26939175854089)) (node (lf 101717107957927) (lf 1080983764853276696) (lf 101717107957927) (lf 101717107957927)) (node (lf 1826911) (lf 981902374833176662) (lf 1826911) (lf 1826911)) (node (lf 1007727) (lf 7748434226463977652232) (lf 1007727) (lf 1007727))) (node (node (lf 84626873552489231146975240) (lf 1008919577168183374) (lf 945853783786258482) (lf 84626873552489231146975240)) (node (lf 47833655336967) (lf 783718698971414568) (lf 47833655336967) (lf 47833655336967)) (node (lf 7449927719) (lf 105013292957716) (lf 7449927719) (lf 7449927719)) (node (lf 3391773) (lf 828739301008605196) (lf 3391773) (lf 3391773))) (node (node (lf 1400995) (lf 7822203192758487072784) (lf 1062958370958999622) (lf 1400995)) (node (lf 44535523139655) (lf 1080959575597318190) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449960527) (lf 891817741525762098) (lf 7449960527) (lf 7449960527)) (node (lf 3260747) (lf 882786896194338836) (lf 3260747) (lf 3260747))))) (node (node (node (node (lf 1335431) (lf 3473751) (lf 91262686642212) (lf 1335431)) (node (lf 127005875314855) (lf 1008885487811117072) (lf 15838576720) (lf 127005875314855)) (node (lf 53331750412305) (lf 1008901982364893230) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722499121) (lf 891820484734795844) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 92368641532036) (lf 107212047581200) (lf 97867675353126) (lf 92368641532036)) (node (lf 855780147877691534) (lf 1008901980485435416) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 135804116066455) (lf 981902372551442504) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 8117197971152999383048) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 107214061240366) (lf 945857082320945200) (lf 1204243)) (node (lf 11511308765289750265880) (lf 95661404307484) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 843877) (lf 107764958093380) (lf 843877) (lf 843877)) (node (lf 8658067569) (lf 8707754990291166740488) (lf 8658067569) (lf 8658067569))) (node (node (lf 10478164982626875817996) (lf 131952335093872) (lf 8560199078488010473528) (lf 10478164982626875817996)) (node (lf 57729259970569) (lf 927833887450136616) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807456308923179341512744) (lf 105015708942372) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3424553) (lf 9002893890470824935436) (lf 3424553) (lf 3424553)))) (node (node (node (lf 2483200005) (lf 3260771) (lf 393252) (lf 2483200005)) (node (lf 31338833174537) (lf 8855364976076177129488) (lf 134156257230956) (lf 31338833174537)) (node (lf 47834460741651) (lf 8265069186607118663734) (lf 47834460741651) (lf 47834460741651)) (node (lf 1990771) (lf 13288333382) (lf 1990771) (lf 1990771))) (node (node (lf 1155085) (lf 954852740864573456) (lf 8707773021182350671910) (lf 1155085)) (node (lf 32439284424723) (lf 123151745237016) (lf 32439284424723) (lf 32439284424723)) (node (lf 138003407855819) (lf 954876379022393422) (lf 138003407855819) (lf 138003407855819)) (node (lf 9445854497302812360888) (lf 747672307484622856) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 1220629) (lf 1080963977066709046) (lf 13288128560) (lf 1220629)) (node (lf 175925618933792) (lf 117653516124188) (lf 175925618933792) (lf 175925618933792)) (node (lf 1990891) (lf 945860934235734024) (lf 1990891) (lf 1990891)) (node (lf 3252619) (lf 9003001974662858768392) (lf 3252619) (lf 3252619))) (node (node (lf 1319055) (lf 756683904920027152) (lf 108864805060676) (lf 1319055)) (node (lf 981897982089117834) (lf 8855419032465845207080) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1925227) (lf 105014769352746) (lf 1925227) (lf 1925227)) (node (lf 3424567) (lf 120955675049996) (lf 3424567) (lf 3424567)))) (node (node (node (lf 2617434119) (lf 3178869) (lf 1044942872669356068) (lf 2617434119)) (node (lf 128104447402121) (lf 981863891926204432) (lf 128104447402121) (lf 128104447402121)) (node (lf 8929206034056095482002) (lf 1080963974449463350) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 68727597867123) (lf 115461539381328) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 9731956871) (lf 100066497314840) (lf 945849385739485226) (lf 9731956871)) (node (lf 2007225) (lf 1117005965339246616) (lf 2007225) (lf 2007225)) (node (lf 8389402717) (lf 8855401042256591503444) (lf 8389402717) (lf 8389402717)) (node (lf 68727329366109) (lf 8707628889501600137224) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 5838659603) (lf 131948912115747) (lf 14764703792) (lf 5838659603)) (node (lf 97926681115941660810297348) (lf 1008923970718318620) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6778560549) (lf 909832137485139980) (lf 6778560549) (lf 6778560549)) (node (lf 3457297) (lf 882782497342259212) (lf 3457297) (lf 3457297))) (node (node (lf 6509830169) (lf 7600815242275805528080) (lf 129755526299716) (lf 6509830169)) (node (lf 5436383245) (lf 819750798014988334) (lf 5436383245) (lf 5436383245)) (node (lf 7584194667) (lf 6375997488) (lf 7584194667) (lf 7584194667)) (node (lf 3522881) (lf 7231889370199221420052) (lf 3522881) (lf 3522881)))) (node (node (node (lf 22541129293831) (lf 3441021) (lf 16375513124) (lf 22541129293831)) (node (lf 15771984011) (lf 8321728536) (lf 15771984011) (lf 15771984011)) (node (lf 117112149942421) (lf 1117024657037197370) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121147495) (lf 15838576735) (lf 8121147495) (lf 8121147495))) (node (node (lf 44533509398541) (lf 13086818332) (lf 1098971775352045610) (lf 44533509398541)) (node (lf 135802102669479) (lf 123153624596504) (lf 135802102669479) (lf 135802102669479)) (node (lf 778319) (lf 9150666042126304673878) (lf 778319) (lf 778319)) (node (lf 909407) (lf 7305739390291907379208) (lf 909407) (lf 909407))) (node (node (lf 10330428900450345582600) (lf 113260637421646) (lf 129754318340146) (lf 10330428900450345582600)) (node (lf 98531217821732469624815622) (lf 8855220874082240544808) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16577798375) (lf 891817739512496148) (lf 16577798375) (lf 16577798375)) (node (lf 3522845) (lf 9395634188) (lf 3522845) (lf 3522845))) (node (node (lf 10773348921001831055364) (lf 8855220860888101011472) (lf 134153707094086) (lf 10773348921001831055364)) (node (lf 113813078204559) (lf 7896134300734210031662) (lf 113813078204559) (lf 113813078204559)) (node (lf 16175194347) (lf 990889780932476978) (lf 16175194347) (lf 16175194347)) (node (lf 3490125) (lf 108861583835156) (lf 3490125) (lf 3490125)))))) (node (node (node (node (node (lf 286725) (lf 3490127) (lf 990873288056635412) (lf 286725)) (node (lf 56628540203047) (lf 7600878292670588829712) (lf 115462277578826) (lf 56628540203047)) (node (lf 1071978770998050958) (lf 7896161322331974303790) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16040943791) (lf 105015709139000) (lf 16040943791) (lf 16040943791))) (node (node (lf 40134926016521) (lf 3383707) (lf 801731996492890150) (lf 40134926016521)) (node (lf 1941645) (lf 927833887449874456) (lf 1941645) (lf 1941645)) (node (lf 1098999269653364932) (lf 981897974504865864) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986798647) (lf 1062970465587028060) (lf 7986798647) (lf 7986798647))) (node (node (lf 82209907429036952849072140) (lf 131952334995484) (lf 9003074050948594499626) (lf 82209907429036952849072140)) (node (lf 9076653869361651925142) (lf 819747494782369820) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843297) (lf 1008926171620704346) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 882780299124572168) (lf 2105535) (lf 2105535))) (node (node (lf 6107144219) (lf 116561319788628) (lf 882806687403638840) (lf 6107144219)) (node (lf 1035941177349128326) (lf 7822239234749645635624) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781959) (lf 12819005460) (lf 16577781959) (lf 16577781959)) (node (lf 3178789) (lf 7231952416195958210572) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1335443) (lf 3539291) (lf 11140382756) (lf 1335443)) (node (lf 8486285992611741450374) (lf 954842291477479440) (lf 1062977062656868432) (lf 8486285992611741450374)) (node (lf 7584096337) (lf 954863182198292534) (lf 7584096337) (lf 7584096337)) (node (lf 111225898279995991998988336) (lf 13154902084) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 5033517067) (lf 783715955024183312) (lf 8560118003799113007142) (lf 5033517067)) (node (lf 3288719401) (lf 100060390408216) (lf 3288719401) (lf 3288719401)) (node (lf 9076798001593970114710) (lf 1080983764853276744) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872528070710259515448) (lf 666607514862911496) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 5570453523) (lf 1008901984982138926) (lf 1098979471933243440) (lf 5570453523)) (node (lf 136351858475176) (lf 1008901980485435420) (lf 136351858475176) (lf 136351858475176)) (node (lf 942187) (lf 860268901815189512) (lf 942187) (lf 942187)) (node (lf 1056889) (lf 990866690986868744) (lf 1056889) (lf 1056889))) (node (node (lf 270351) (lf 819734300642705424) (lf 1062950674377605176) (lf 270351)) (node (lf 6107553867) (lf 92367298822184) (lf 6107553867) (lf 6107553867)) (node (lf 136904835915945) (lf 115455096930340) (lf 136904835915945) (lf 136904835915945)) (node (lf 3359023) (lf 909804095912099852) (lf 3359023) (lf 3359023)))) (node (node (node (lf 13221568645) (lf 3309929) (lf 97861903990820) (lf 13221568645)) (node (lf 57727649128485) (lf 8265096187314162008080) (lf 57727649128485) (lf 57727649128485)) (node (lf 102158438020455122562727954) (lf 9150539923744552026166) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16577896691) (lf 111063492853834) (lf 16577896691) (lf 16577896691))) (node (node (lf 9731940491) (lf 1080953530431176720) (lf 1062940778772955174) (lf 9731940491)) (node (lf 12282388627) (lf 116553870278680) (lf 12282388627) (lf 12282388627)) (node (lf 9224371956933029609626) (lf 8265123242996786741326) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2056315) (lf 909801896485879816) (lf 2056315) (lf 2056315))) (node (node (lf 10182981044251920580612) (lf 13086818362) (lf 1044946171204288560) (lf 10182981044251920580612)) (node (lf 1597507) (lf 8322088988) (lf 1597507) (lf 1597507)) (node (lf 8929278100447367282850) (lf 1044909887320743944) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3326211) (lf 6567707499954620760076) (lf 3326211) (lf 3326211))) (node (node (lf 1237135) (lf 927820693310242832) (lf 111063828348996) (lf 1237135)) (node (lf 6241787979) (lf 1008898683830009896) (lf 6241787979) (lf 6241787979)) (node (lf 16040960235) (lf 12819185706) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 747678904554389524) (lf 3391803) (lf 3391803)))) (node (node (node (lf 10134560903) (lf 3375481) (lf 13556596772) (lf 10134560903)) (node (lf 1044936279962468488) (lf 1080943083728535568) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 64327135158341) (lf 136347495497786) (lf 64327135158341) (lf 64327135158341)) (node (lf 13724918087124272316500) (lf 134153237332048) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11745222791) (lf 117658683621400) (lf 97867943788586) (lf 11745222791)) (node (lf 31339772796967) (lf 1117009263874179096) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718556701) (lf 1008922873085821012) (lf 68725718556701) (lf 68725718556701)) (node (lf 14020088513050675347548) (lf 74772159791112) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 14429642899) (lf 136352529055816) (lf 1062977062656868400) (lf 14429642899)) (node (lf 1026937276495052932) (lf 1117015860944044060) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 15906676933) (lf 9396019212) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 1062926485121433612) (lf 3293461) (lf 3293461))) (node (node (lf 15033704592) (lf 8855193839290336739344) (lf 9003074065242245660740) (lf 15033704592)) (node (lf 6241689613) (lf 1080959575597203502) (lf 6241689613) (lf 6241689613)) (node (lf 16175177957) (lf 120959097602096) (lf 16175177957) (lf 16175177957)) (node (lf 3293509) (lf 1044916484390125588) (lf 3293509) (lf 3293509))))) (node (node (node (node (lf 1106053) (lf 3162451) (lf 115458653700116) (lf 1106053)) (node (lf 88859811120685952419553314) (lf 8264961079325340647440) (lf 134153975529546) (lf 88859811120685952419553314)) (node (lf 6510223439) (lf 954858786836348974) (lf 6510223439) (lf 6510223439)) (node (lf 8855513644349823500462) (lf 14966784056) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 79791760605869319544422404) (lf 3506559) (lf 91264834207782) (lf 79791760605869319544422404)) (node (lf 26941189349391) (lf 1116985074618007576) (lf 26941189349391) (lf 26941189349391)) (node (lf 9003002017000365523092) (lf 113258019799112) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16712130775) (lf 5460866824533992112136) (lf 16712130775) (lf 16712130775))) (node (node (lf 88520417976457) (lf 92369916067880) (lf 11945787440) (lf 88520417976457)) (node (lf 3825655849) (lf 963862685005709340) (lf 3825655849) (lf 3825655849)) (node (lf 106390194929471084095471648) (lf 9150666047623862812768) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2023663) (lf 8707745983091911983112) (lf 2023663) (lf 2023663))) (node (node (lf 119857170497674) (lf 1008926174237950042) (lf 8707746009480191049784) (lf 119857170497674)) (node (lf 57729259987013) (lf 819747499480105000) (lf 57729259987013) (lf 57729259987013)) (node (lf 66527500754985) (lf 1044940126843371540) (lf 66527500754985) (lf 66527500754985)) (node (lf 3309861) (lf 8707691942095406694412) (lf 3309861) (lf 3309861)))) (node (node (node (lf 872488965) (lf 3440993) (lf 93463857414180) (lf 872488965)) (node (lf 26940786663461) (lf 1080943082922901520) (lf 129756465823826) (lf 26940786663461)) (node (lf 53331750363153) (lf 963870381587365942) (lf 53331750363153) (lf 53331750363153)) (node (lf 141303419347177) (lf 1044942872669577284) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 13624254603) (lf 89619861815312) (lf 8560172046994641551398) (lf 13624254603)) (node (lf 7583703087) (lf 1008906378532012056) (lf 7583703087) (lf 7583703087)) (node (lf 104576584825608357357961242) (lf 1117015860944044104) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 136905775554793) (lf 7305577260705321746440) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14161191059) (lf 1116999921649516590) (lf 945863679390810160) (lf 14161191059)) (node (lf 1414197357163462698) (lf 100060390408220) (lf 1414197357163462698) (lf 1414197357163462698)) (node (lf 1990885) (lf 105012487651336) (lf 1990885) (lf 1990885)) (node (lf 17249018097) (lf 115457848393736) (lf 17249018097) (lf 17249018097))) (node (node (lf 778267) (lf 954842291477086224) (lf 127555697705016) (lf 778267)) (node (lf 6107521035) (lf 8265096200508301541416) (lf 6107521035) (lf 6107521035)) (node (lf 136905372803241) (lf 120952655151140) (lf 136905372803241) (lf 136905372803241)) (node (lf 3244337) (lf 945832893065330700) (lf 3244337) (lf 3244337)))) (node (node (node (lf 882786900221427845) (lf 3285391) (lf 12348489764) (lf 882786900221427845)) (node (lf 31339370061833) (lf 8265105194513416765456) (lf 31339370061833) (lf 31339370061833)) (node (lf 118211795902611) (lf 9150548930943806783542) (lf 118211795902611) (lf 118211795902611)) (node (lf 16577880275) (lf 13557555274) (lf 16577880275) (lf 16577880275))) (node (node (lf 1140973579) (lf 79173158985744) (lf 127554489745446) (lf 1140973579)) (node (lf 1515699) (lf 131948912115736) (lf 1515699) (lf 1515699)) (node (lf 53332555816989) (lf 8855446074954330406990) (lf 53332555816989) (lf 53332555816989)) (node (lf 8389615675) (lf 1062924286098178056) (lf 8389615675) (lf 8389615675))) (node (node (lf 14295408773) (lf 10939760698) (lf 120952453726256) (lf 14295408773)) (node (lf 680003) (lf 1080977167783411740) (lf 680003) (lf 680003)) (node (lf 7047258181) (lf 105012755988492) (lf 7047258181) (lf 7047258181)) (node (lf 3457287) (lf 666609716033650700) (lf 3457287) (lf 3457287))) (node (node (lf 1318945) (lf 1080943082922541072) (lf 13153992772) (lf 1318945)) (node (lf 7315480645) (lf 819750793585803310) (lf 7315480645) (lf 7315480645)) (node (lf 16040943819) (lf 105015306240048) (lf 16040943819) (lf 16040943819)) (node (lf 3522875) (lf 1062930883167944724) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13355835527) (lf 3506553) (lf 655396) (lf 13355835527)) (node (lf 32438747488267) (lf 100059182235672) (lf 32438747488267) (lf 32438747488267)) (node (lf 51132995510293) (lf 1008922871206674490) (lf 51132995510293) (lf 51132995510293)) (node (lf 16443662549) (lf 1062964973599031378) (lf 16443662549) (lf 16443662549))) (node (node (lf 1187857) (lf 136352529055768) (lf 107763548586026) (lf 1187857)) (node (lf 65424633258023) (lf 1080981565829988376) (lf 65424633258023) (lf 65424633258023)) (node (lf 15034196186) (lf 8265123247394833252438) (lf 15034196186) (lf 15034196186)) (node (lf 1056879) (lf 1062924286098276360) (lf 1056879) (lf 1056879))) (node (node (lf 963870385950048390) (lf 954876381639639118) (lf 882803388868755506) (lf 963870385950048390)) (node (lf 56630151028807) (lf 136347764326428) (lf 56630151028807) (lf 56630151028807)) (node (lf 7986815079) (lf 1098983321835044876) (lf 7986815079) (lf 7986815079)) (node (lf 3490073) (lf 7453232280287582666764) (lf 3490073) (lf 3490073))) (node (node (lf 352291) (lf 783705503892357136) (lf 13288210502) (lf 352291)) (node (lf 12249052440094292082700) (lf 963865983540854830) (lf 12249052440094292082700) (lf 12249052440094292082700)) (node (lf 7584211047) (lf 129749620613168) (lf 7584211047) (lf 7584211047)) (node (lf 3260743) (lf 8560090972305744085012) (lf 3260743) (lf 3260743))))) (node (node (node (node (lf 1597573) (lf 3342675) (lf 134150351650836) (lf 1597573)) (node (lf 96218610196615) (lf 79169669513232) (lf 1062964968028782672) (lf 96218610196615)) (node (lf 62127843434569) (lf 9150566940944269787182) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129722695761) (lf 1062954527768805432) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 756683911430455428) (lf 10939293754) (lf 1062940778772693030) (lf 756683911430455428)) (node (lf 96218744414351) (lf 95662343831576) (lf 96218744414351) (lf 96218744414351)) (node (lf 12618104422856248573974) (lf 1080980466318344264) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16577781975) (lf 7453115184498247565320) (lf 16577781975) (lf 16577781975))) (node (node (lf 87970662170764) (lf 819750800632234030) (lf 891813885987192880) (lf 87970662170764)) (node (lf 3825541145) (lf 1116985074618007580) (lf 3825541145) (lf 3825541145)) (node (lf 123709958095008) (lf 105012756471820) (lf 123709958095008) (lf 123709958095008)) (node (lf 9445859000902036996286) (lf 108860778528776) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10477894764999764770828) (lf 1117015865977405536) (lf 909828285167910968) (lf 10477894764999764770828)) (node (lf 57729259986953) (lf 1080956277062320168) (lf 57729259986953) (lf 57729259986953)) (node (lf 62129453998121) (lf 12818186276) (lf 62129453998121) (lf 62129453998121)) (node (lf 3227943) (lf 8117450174931155845132) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1409392645) (lf 3539297) (lf 107756703318052) (lf 1409392645)) (node (lf 31339370061863) (lf 7896134284241535614992) (lf 134155183489116) (lf 31339370061863)) (node (lf 1728595) (lf 1116992771199664182) (lf 1728595) (lf 1728595)) (node (lf 140753663541484) (lf 909835989198389318) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 13624369291) (lf 107212047974416) (lf 909818389563260966) (lf 13624369291)) (node (lf 7583703057) (lf 4832313368) (lf 7583703057) (lf 7583703057)) (node (lf 121510733439131) (lf 136347764326472) (lf 121510733439131) (lf 121510733439131)) (node (lf 136905641238713) (lf 8117233999950018412552) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14161240211) (lf 107214598111286) (lf 1062957271447273520) (lf 14161240211)) (node (lf 1564847) (lf 131948912001052) (lf 1564847) (lf 1564847)) (node (lf 1990887) (lf 882780300131205128) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 129751499767816) (lf 3162371) (lf 3162371))) (node (node (lf 10551960966120767406094) (lf 1080943082922508304) (lf 8707908139066776682552) (lf 10551960966120767406094)) (node (lf 120410416439435) (lf 8265105207707556298792) (lf 120410416439435) (lf 120410416439435)) (node (lf 1117020816129425576) (lf 882796792805621798) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309875) (lf 1062926485121794060) (lf 3309875) (lf 3309875)))) (node (node (node (lf 2617319431) (lf 3482023) (lf 107757508788260) (lf 2617319431)) (node (lf 89464347826477860678582280) (lf 8265123208911926280208) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 133605092909203) (lf 9150593966940080570422) (lf 133605092909203) (lf 133605092909203)) (node (lf 16309182643) (lf 1062960575552520266) (lf 16309182643) (lf 16309182643))) (node (node (lf 3154239495) (lf 10938974232) (lf 801734195516145706) (lf 3154239495)) (node (lf 2007219) (lf 981897974504865816) (lf 2007219) (lf 2007219)) (node (lf 6510321749) (lf 1080977168588996686) (lf 6510321749) (lf 6510321749)) (node (lf 16846250203) (lf 8560036922513145774088) (lf 16846250203) (lf 16846250203))) (node (node (lf 1677910023) (lf 119859854393416) (lf 14093533232) (lf 1677910023)) (node (lf 1728707) (lf 1080980466318344220) (lf 1728707) (lf 1728707)) (node (lf 7315693605) (lf 860288693293219852) (lf 7315693605) (lf 7315693605)) (node (lf 3293449) (lf 747674506507878412) (lf 3293449) (lf 3293449))) (node (node (lf 6509830173) (lf 6715371526736136437776) (lf 115461874925636) (lf 6509830173)) (node (lf 7315480589) (lf 8264961095818015064110) (lf 7315480589) (lf 7315480589)) (node (lf 15772246187) (lf 108864469516336) (lf 15772246187) (lf 15772246187)) (node (lf 3440961) (lf 8560036929110215540756) (lf 3440961) (lf 3440961)))) (node (node (node (lf 7305658333200028598407) (lf 3375485) (lf 14764703780) (lf 7305658333200028598407)) (node (lf 10994736881380117200906) (lf 123151744991256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 134705007206611) (lf 1117012562409111610) (lf 134705007206611) (lf 134705007206611)) (node (lf 16443547861) (lf 15570821224) (lf 16443547861) (lf 16443547861))) (node (node (lf 44531361898505) (lf 107214061027356) (lf 990885382684540970) (lf 44531361898505)) (node (lf 101717107957911) (lf 1117012562409111576) (lf 101717107957911) (lf 101717107957911)) (node (lf 794719) (lf 8855446079352376918102) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 97865662087176) (lf 1007711) (lf 1007711))) (node (node (lf 10330320810210796666888) (lf 1008919579315667022) (lf 11946033202) (lf 10330320810210796666888)) (node (lf 56630687883271) (lf 7822203205952626606120) (lf 56630687883271) (lf 56630687883271)) (node (lf 7986798631) (lf 860285395295158292) (lf 7986798631) (lf 7986798631)) (node (lf 3440925) (lf 882782497342357516) (lf 3440925) (lf 3440925))) (node (node (lf 1466531) (lf 7895990169053459496976) (lf 120959567364166) (lf 1466531)) (node (lf 100949364644900102929465358) (lf 1116988373153153070) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449960495) (lf 105015306485810) (lf 7449960495) (lf 7449960495)) (node (lf 3293515) (lf 107762072190996) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1597575) (lf 3490135) (lf 828753594659684388) (lf 1597575)) (node (lf 100617059360903) (lf 1080943082922786832) (lf 16375513168) (lf 100617059360903)) (node (lf 62127843434513) (lf 9150666020136072118318) (lf 62127843434513) (lf 62127843434513)) (node (lf 62129454063665) (lf 909834889686761540) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 1138699) (lf 89619861569552) (lf 8560090982201348735014) (lf 1138699)) (node (lf 1071961176664260774) (lf 1080959575597105176) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1108007568553951430) (lf 1008923970718318664) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 2039929) (lf 8707493781512778776584) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 927837191689322542) (lf 12348489776) (lf 1543675923)) (node (lf 12416639145) (lf 95662343831580) (lf 12416639145) (lf 12416639145)) (node (lf 876645) (lf 1564767) (lf 876645) (lf 876645)) (node (lf 8658067553) (lf 909801896888844296) (lf 8658067553) (lf 8658067553))) (node (node (lf 10478164980977407000588) (lf 136350381604984) (lf 8707773031077955321912) (lf 10478164980977407000588)) (node (lf 57729796874249) (lf 954855485617012776) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807751456828358694338600) (lf 107764957872164) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3162411) (lf 7453376395475658784780) (lf 3162411) (lf 3162411)))) (node (node (node (lf 4630683653) (lf 3309923) (lf 120952453464100) (lf 4630683653)) (node (lf 57728185999399) (lf 9150512881256066826256) (lf 8707908158857985982556) (lf 57728185999399)) (node (lf 50033618214931) (lf 8855364996966898057270) (lf 50033618214931) (lf 50033618214931)) (node (lf 7852679251) (lf 1044943978019749958) (lf 7852679251) (lf 7852679251))) (node (node (lf 1946263563) (lf 954870333050617872) (lf 945847186716491814) (lf 1946263563)) (node (lf 63225878470707) (lf 131948912001048) (lf 63225878470707) (lf 63225878470707)) (node (lf 120410684874907) (lf 8265105228598277226574) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153058410315284664) (lf 765686706262540296) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 15944596496389) (lf 1116992774085738550) (lf 1044943972181000240) (lf 15944596496389)) (node (lf 175930450837552) (lf 119852807815196) (lf 175930450837552) (lf 175930450837552)) (node (lf 1925315) (lf 12818907144) (lf 1925315) (lf 1925315)) (node (lf 3260675) (lf 8707908112678497615880) (lf 3260675) (lf 3260675))) (node (node (lf 1564833) (lf 783705503086903312) (lf 8117459212916736180292) (lf 1564833)) (node (lf 1053955576127045770) (lf 9150566937645734903848) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7315742795) (lf 882810541734133802) (lf 7315742795) (lf 7315742795)) (node (lf 3506487) (lf 127552744914956) (lf 3506487) (lf 3506487)))) (node (node (node (lf 4764917767) (lf 3277173) (lf 1062957271447273508) (lf 4764917767)) (node (lf 128105521160329) (lf 8855446040869469945872) (lf 128105521160329) (lf 128105521160329)) (node (lf 1744981) (lf 113254932742202) (lf 1744981) (lf 1744981)) (node (lf 66528306159701) (lf 1564752) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 11745239183) (lf 10939219992) (lf 11408900138) (lf 11745239183)) (node (lf 16443187349) (lf 113258019799064) (lf 16443187349) (lf 16443187349)) (node (lf 6510321693) (lf 963886876812034132) (lf 6510321693) (lf 6510321693)) (node (lf 114852675792889672658419804) (lf 801715503818473480) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 3691175943) (lf 131952334995528) (lf 15570108464) (lf 3691175943)) (node (lf 125908377182341) (lf 1080981565829988380) (lf 125908377182341) (lf 125908377182341)) (node (lf 15906709733) (lf 909804096918732812) (lf 15906709733) (lf 15906709733)) (node (lf 3490065) (lf 909804095509135372) (lf 3490065) (lf 3490065))) (node (node (lf 270353) (lf 7822176171160722800656) (lf 134153572876356) (lf 270353)) (node (lf 7315628113) (lf 95662343929902) (lf 7315628113) (lf 7315628113)) (node (lf 8389501035) (lf 115461539381296) (lf 8389501035) (lf 8389501035)) (node (lf 3547567) (lf 93468420816916) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209159) (lf 3473789) (lf 1062970465587003428) (lf 40133852209159)) (node (lf 1053937981793255562) (lf 783718697226534936) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 134705007206597) (lf 131949717749818) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147479) (lf 15839518828) (lf 8121147479) (lf 8121147479))) (node (node (lf 44533509398537) (lf 113260637044764) (lf 115460130095146) (lf 44533509398537)) (node (lf 100617327796375) (lf 1117024657037197336) (lf 100617327796375) (lf 100617327796375)) (node (lf 1843423) (lf 1080981566635507798) (lf 1843423) (lf 1843423)) (node (lf 14093889000144529899614) (lf 828737103596027912) (lf 14093889000144529899614) (lf 14093889000144529899614))) (node (node (lf 1269787) (lf 981901280086278228) (lf 134152364916786) (lf 1269787)) (node (lf 127008023109831) (lf 9150368779262130241576) (lf 127008023109831) (lf 127008023109831)) (node (lf 15638257863) (lf 909808494965243924) (lf 15638257863) (lf 15638257863)) (node (lf 3359007) (lf 990868890009862156) (lf 3359007) (lf 3359007))) (node (node (lf 10773348921001831055364) (lf 9150368766067990708240) (lf 8560280150977884684358) (lf 10773348921001831055364)) (node (lf 131405532717199) (lf 8265069182209072152622) (lf 131405532717199) (lf 131405532717199)) (node (lf 16175194343) (lf 1044940128856637490) (lf 16175194343) (lf 16175194343)) (node (lf 3359055) (lf 8707754996888236507156) (lf 3359055) (lf 3359055)))))))
set_option maxRecDepth 524288 in
private def p37006 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a6e96291b32536204c3cf8f01073a4b043f1873b0eaa1f8439c880f259212a425992a723563fcc31f8447001646841ee8f8d0092032c077904f049a0232964c8130a6214b41e0529b88e611b42338ff3235a46ac097929aa5831524298852d06ba11b423392c10781204e3cf8f01258a46cc2a48021015e3e3401792c923120d241ce92cd06ba204c94d91aca59b1e7c78080af1f1a00bc2a487e70e8a1e3c827824d03f94b260578f8d0ace4b1e8d892b387c64682409c3e7079a4b223cfc8132362159c8c4879f2566466405792bb9f1a4ae61ee91a0a567204c8d8856723120f148d0529b8a6214bc22f8467257549ee12381fc9027413c2ed879f258a16342b592b30f3e46640578f8d007202e487585c10b1a176c962856b03d6027c00885490a624ae43c687410eca0fac8d6836308be11d424091ab1fe6048c94d81488f3f4b148d985490a6614c4296927b209e07ac96391890ace011c8d8802b259a3fcc01e92db0f3e42942b992d70f0e1e3439c87411072204c965c34d0b7e14a23cfd2c5236649ec2998531209e4b1c8c4804700564b6c965879e9027204c8cc52db8c7e19048d5813922d94b3e36e84710cd11e7e82792cd1fe600f496291b324f607ac2a481ff0f0e1ce441c879f0f1a1d042998531258e4624023802b0ace46c42958e0f259e43ac2e092db23320d34053852904ea15c4145919304560e241b1844f25554b6e2a485310a5a204e40983c0a59f49ec82792c72312159c8d892cd1fe600f40f5854903fe1e2439d87ad0a6614b488f861925b64b3c15c52db808e4b560778094a59b413c96291b324f614cc29892c72312011c015812d22da190408e85490ace46c496a81fb025e46ac966845f06c507ee0f581faa5ab4b2c82752b783d64ada966c34f0f0e1e3439c8741101e217c223866909521b748d6848109e14b1e96291b30a6214b496687870e72203c9638043008a3e347f983d107ce11cc8cc91ad254e0f02963d2cd0f1e1d143f3904f00820d2493d92c523661524299853100564b447f98473258e0d72968c11d0f1e1d143f387870e72203c1a492c523661524096812f22da46ac3208467088a0d7424992d0a59b4b3482752d18a6214ac1c78389232549ee968904f00723e3493d828121d549ee968904f00d2429411a92d5236207b403591930ae2014488f828d24f6000a96ac567209e01048c452d1a5a24b5482752d990ca213296ac069214a07b42a492d4a5af07b42a4904f25ab08d40ff52d1a09e014403591930f0e1ce43c98069214a07b42b8823504224b44969d0eb051a447a968c52d0a6601ac8c9857100d242943c387390f2601440f6823504224b3e145827ea59b01042a492cca58b159496291b0a59b07f4965c247223d4b268cc80af1f194b1e1cc91a0a58b15a48c492c387b64682409c81308e211ac960d1ad096646aa409c81310be4a9c33486dd23594afe3a0885f0cd14af634d816d060d08060f58200a57746ac259845aa573413c95bc03904014ace82792b31fe6159c8d8802500220d8c24083d323594ace2b391b10b7e0d342b491b30a92027c00881eb06a2383401e92b31f1a02b4875836308be4ab43c3878d0e721d0439b879f0eca09dc1e991ad08ea4a8c8d5818502461d2a95ac619223d4ace2b383d723611dae00c801101291d36010801102a11d2e0a48147001a07440ab819d0ee61dd43a6874b0efe1dac0db805302f54ac6317862d0e2d4abe235812302914ab62ad8200a5571a6c0b684a2a553075c0db850d0efe221c41552a7895212cc8d592a5869e18fc0918446a54707ac22f84752356048c10092a182924a7e3c6929d909e1d9294dc03903d6117c7068195032606448d6847f08ea46cc8d5834f0c7e048c10087870f1a1ce43a087370f3e203c3b2885f001a09d422381470cd2055c06b86cd096206dc411887b0f014a6635786b30e2d4a5e0258364a52b056c33f817b25271aac948c76f106a21ba947c6010c6d4a3630182a2813b056434082f30d561eec443886681370274007809a8a3713fc28d528b86aa4a2a31dc58104b60bec03882288c6b18d4382863aa517175c05c83be825304ac09481cca51318342035287866e0a82942c505080d1e6e3a4879a90a3221c42852838e721faa93bc35124ed40b62e085bf2059001e439879e8007001c00185c104e94a063a08812a4ff15c41bd527d8e7621123f6c56324f11ed63a087b48f671cec3f647958f2a21d43d95273806a00cc017802d24e649e47ae527ba4ea084293cc35106c949de2b4848506d10a7619b829c8fef1d143fb52758f2a21d43d052739eba158c7b2527190e61e4a937c8310ebb215c3ae526d82ce05ac015526b82d20594015526981a60ab408452678c6e157c31c526580ea08a2931c7c5110e21da930c091012600aa92fc7070e0a09e4150525d8c3e18748db5251a4a2462c1e8919aa4a30f541f39184925724ac8cf83e9230924ae1eb83d1231d07f60f581fc9193494449582ad1191496e15782b713dd4966929925524af32b42148a2ea4ab1084212840d1475494e211842708223222928c2af056e22a2927c06d00e20732926c2af056e27fa925c04b06d149269239249005e00cc7a25249a48e3a8c01c8e8ea48f00c401b803d1d2149169228fc107ce48d2922c3e907ca3ef2921c1e30681) (ReplayFast.packedGroup 6 0x142e27b850aa64b078c992436786a20d9a984c1f32611492e1a8924aa61f07d4987530b86ae4c2a3aac72d0ea94b261aa92c8909b0d5442653418aae4ada951c35525450d961a88364a52f0d4494b528d866e4a3214fc337053d0a9619b82a488171414205533f86aa492a260c50109810d8e1a8836286d30d441b4436186a20d821e1c35507850ef61aa83bc87770d541dd44058a0a1012201c505080510262828408860b0cd41824309866a0c22185c335061508a60f98228844b07cc112422b83e608aa22ec35708b9088e0f9822287130d4c1c444a78a06129a252c5030949128e28184a286070cd41814307866a0c1a92fc0e324bd0b360fb82cc84ff07d413f438b86a60e2a1c3c353070d0e0e1a98382870b0d4c1c243bf86aa0efa1e0c3550781116e1ab845a893f140c24f44a18a061282264c5010991131628084c48987140426144c78a02131a28bc4ff0a2d145627f85148a3313fc28c532b86a64caa955c50325554af619a92bca67b012c3f6463b83e618ea93bc04d24ed4cee3018638a67304640368226a66f05e499ac82f0edb21b43b642a1844608a42c282a08f031e040db479d90da1e7240fc835103d1ef643687bca66701b40e653318c0618ca997c66706ba1f9c430532d8ece218214dc71705360732995c0750b160e2a994c0e701c600aa1aec34906b94c9e29c801f044d4c9627b872d0a194c8e39684db02824c54960931ea01f403c23584671fed403e807847323ad4c069808a8506222e0a980c317260111661ab8458a6430cdc06f928ca63f075498ec18503354c6e2af85b68efb1f7c3be531183c64c42288c4f70a210d9e0238366a63316042db53178bfe17f42a3486b90da21aa98ac4f703ae136c2864a8186320c6c1898a80a61b16042d944598cae11625c6cb8d2619116609c8458a62703044dc531189ee1cb4286879306854c3e1aa85d70a8d1e962e080a10a5209d442087d10f492e3618b831117194c36559830f151d4c2e097845aa61301a411453078b12161438b42c383e20b0a982c357025e1162981c35708b14c061878aa6908f211c3abc8290ead4bfe1848169013121460f9858104491e9e42887a6a5fb034c14a42a3866e0a8a97dc54f0b3d4be614f92f58c16181c2a3427783de028413b4fc5873a0e448fc4fab9f1a05cc7a84f979f564bd47cb83cf1f894bd67d592f5079a3e6a97bc39d0a9e0d7297ac3d31f573eb47d583e51f214bce5fb82ad14614bc69788ee101f63dd2978c0fd01fe3a4a977c7090e021b0a3f3c8290fcd4bb6091803d08d64ab4975d29f028d1d9e4148766a4cb162c932440789fe038420342938be60ac40698292a5d3037c08b52e78e420d02972c5570b8207bc05092b704ea4b8e0038786a5c3079495a52df8d621ae438b52dd814e09d23d8c27904f60f0208dc8730f61045608d81bd0229479e0708112a0c341842ad855723cd418682f855320c14b6e39c87e2a5af0d4c03780eb07154b468e783e524314b36015926b05960c1a965d1cf07d23ec2964c0af07794b1644387a6a5873f241198fd0833313dc2878199258320b43bac87b0ee94ad606f8118a56740ec84782331dcd089e0f98226a54702bc1df526583e649928d5d153079e45027dbcfa723aa46ac8e24fa79f4e0f441e78fb69f4f48141f48fa6a537174c1df83bb00461b542a34f1f9e0e3cac1e78f1ea51306b408351b3830e12c28d5c3d7079e3e4a8b6c50501d64a22426c0af078121167838f2b07d23a62419c5d30a8d1e7e27b81e30eaa143c3c9c7db0ecb20d4419475583c60d123a5c049025200aa1b2c04d06c91d262398121029107fe2a881fe8e8b08cc3a0c1fd0e7b023439dc7890e7321d43aa46c58c0618da109c213235e158c8c4855f0b434b0c8d842138a921e7c7808749209e07ac126873d214a084c8c488130e721e4c0ff839d0f121cec3aa88450d89084e2b391b10f3e3c0439e90a500ae15cc827824d03d64b143a485a1233246cc2a485330a5e07f43c387390f2620e410992cb05ca190496d82cd22d91cf63cf8f01209e09343a485a1233215243a28567236216fc0fe878b0e7a21343a092b50bc51d063cf8f01209e09343a485490e8a159c8d881fd0f1a1d043b287870e72203c39b85a123324b148d9853107ae3e34025828121d6029c1b1845f03d60d3470686dd235a11d424091ab1fe618fc09192a307ae1d2c0c384468fd712a427847458f3e3c04827824d03d61d242a481ff0f3e3c048c4839d258a1d242d09199069a46cc2a4878f0e8a1f9c1ae83d108be11cc3f58f8d1fe601d402492d102a11fae3cf8f01209e09343a4854910261ce43f5481383d61e1c0ff47eb8f3e3c048c980590ae216348c4839d258a413c12681eb0d821d242d09199069a46cc2a487eb107249fc1358ba7174a0ea432e85288d8b07b42b9824100ae0844046859d0562447a360c6c50e061b023a4c033209d168640985310a5a16841a4834f231246ac2b391b1078212cc8d683df234116863cf8f010a924a6c8c48567209e46c412692b31f1a012c0fe87910e92205c8d086170f3e3c041cf85310a5a204c1e084a9258a46cc2a485330f121e2c39d873d108a21342ce85a10a4614942b885732326429403a802b023a0f7c8d684b32356111c33085e2a54f20644438768a5374a6c8d683d92341)) (q (ReplayFast.packedGroup 6 0x4ebaa1cc08527bd50de30680eb08114ec60b193b0a86b10cc6575433866650c63e387d4a6c3078c9b0542f8f8a0cca2ddc40f08521084512429383be0a4c39592c50fa60d122dcc5b90a5616ea944c1d30ebe1dec944542d81ce087c151542b8896128a96ec4f702b64b742884175830a074ca15819701e603e43a8876d02e950ae3bb87730eda1d3c07a8174a8131834a045429810a05eaa13c1d7084e4f02a12c2b10c4d4e0e9c181a0a8474ffc0cd542189ba13a45b3541f808a0252a0ec1650605506e4028830a833056c0db541782da1292a0ad34325da1b8aa09c7c11109504606a80d318054bde38f92f6a81f4ca4151540d8e121312a05c35706aa130aa04c0eb05454ec634482f090074ec4401540783160732a02c7010e0a131ca01c1c3250950069bf819ca7ff1dec3e65381830a1b3c9c0819ca7fb4dfc37153fb84f24a1a9fcc7c50e9e0cc40a982bb060d4fde0e184c6a7e7085414f829d0e1e4fca9fac21505464fce0e38308a7e3112c955534981d64d229f7c2850d894fb62ed93baa7d74bb49a153e9838604629f3c04706c54c563b687d7068905f60eb814102fa4c529f2c77503394d6e0f1935aa35746ac896475b8eb60fda9f1c34327c306749d4c77b0fb51ed69d4835c8e7f1ccc28d415782ae055416187b50e7d4f7e0ac817a9003208c400417da66a05f29eec7ff07ed4f6e1e89136a7b31a4c38b53d7874e4f562fd83f68ca3194438b53d3a4fa1e229e8c7db279f1d9428853cd8baa09fa9e5c73727931e1c100476181a617cc3b053c7830a06729e2c72106851d6e3ad8106a78720bc3f883a2a783138438f850ea77f06143678332a77b15a41b453bb8e424ee61a193b78dca4ed642f87d48fe71fcc41853b3842a0c240e3928ca763206c24b462b819a06b431553af8a224cd40bd53ad80960d8a9d5c079040609929c5c1ad27154ea63c887e8a74f1b4c1d384b0a74b024c0648114a7470d043b7817aa74349ac184539f81b20fe29cec14102f14e6e1438114a733179c2a353978192031c01553958992131c22584f2a727058c24b5391830a13840eb882d0eea03040ce538f855a034c9c5538d8092032a9c5c34326ca041a9c4c0dd02314e1e2f982af26d2216c31353858bc21c7427481870d9a0e9c372936b09614e0e3bb876d02f14e06372937f8efa220a9bec27f05114dee1368288a6f301a411352f7a5ee143a944d28903394dde2c08226a6eb159c1b0537382b605ea9b8c60101c218e4933932f08114dbe2c583888227070c089536d830e135436684b0a6d71f4444048278282066a3b8c70f09491bbe3b888268c570ccc13692868c4b18ac3778624a6d307549b3c72b06854d963af87daa6c7037c94353618e5a0d0a9afd2c103394d7606f934aa6b71cb41a193598f26143a9abc8550c514d36396934ca6ab0f6c7bb5353833a4b0428753518fb60f8c3bd819c90b71f7442d534f83ca146a3b7c76f0fb54d3618b924290b31d9442c475b8ffe1d6a9a5c603250d4d263069286a68f1604984532f8afe16da97fc56306c11f9694087e4895f1b3425752f987a2415a97bc6e525db217c416477f8fce1dfa96ec74f10554b3e032806703994b360db883e8ec3041c313876110b54ab63008408a553156499746318c0218c294dc6cd10c949fe3008638a4f740dc2ac9044a4d31c7c2709342a367038c14e4b8d8c060a7a3e7c7cf106d224637185530dc9204e2ac881285370cdc14d47a583de1e92447c335259922362b285e8911713dc95442a183e60a82444c33525fd221e19b92f88333075c0cc474580661d12286c7250a1921ee2a992ce813b0c5404e4879806a4bda43aca81171921ce0f592ec90db171496e47b186aa1ec2432c4f92365215e1a5927e906b00f495641ff83d607fa414c35525351d2601f8748904b154493d41f983d607e2139c1ef04e509d60f7827487670d341d947df83be49a2287c4f70a1d0de61a5837886fb0d2c1be420f83da083a108c1ed042108360f6820c858b07c416242c183e20b02222c34f08890dee1a5837a88830d3c2204449869e1122221c34f088512b627c84ac896313e425843f789fa0fda3eec7df0fb91f3e3ef87ce8f831f7c3e047718fbe1dc23b0c7df0ec106de41a81b680c720d4031477b906a1dea3fec8350ff9201e41a88068fa320d4412475f906a1d7a3b7c8350edd00363e8800c8f231f443c847b98fa21ee23a1c8290e851d664148758902b20a440a474790ae1d1a42ac85710a9201642b88048fe7215c3f947a990ae1ea240dc86d10351fc643687f090bf21ec43c482390f6208a3fdc87b0ff51f1e43d87c69077221c41d474f910e1d3a410c8871041206644388188fff221c3ff47c5910e1f123ddc8870f75213e427885e8f87213c3e1480d90ca20323d7c8650f5d202e43a880a8f5b21d43d6478590e61e1239bc8730e6d203e439880e8dff223437f488591221bfa420c8890dfd20fe44786fe907b222c37f483b910a1bfa294c83d0a5120e641d85288f0b20e42944783908214a23bfc83f0a5106de3c281b68ea31e0c0db474f8efe06da031c75100c51d1e3a78062801b1d1c00647438e86003239fc73f00191cde39b800ca68b01342408368895f13e4257449589f6125224bc4fb092d0fe627e83f8888f0d3c223534389ee1432284c4f70a11) (q (ReplayFast.packedGroup 6 0x7fc23487b486f30cd419b822b0a6e0b3409680210ada14d4111822d29b60de46d28d7108d200fc1ae87e324fa167430c8d9686f30d240f5804103fe1e1c3c787890c264a0c3f3927d079e0d742ce8d3b0bba0efca92878507e610ec1bc4d9ba9ee0cd419b8df31bea366c70080411bb2088c11681ff045a15c43c4927d0b3a18646e74dd9808201a4698824d0eb5370e6e18e3505ae37ca6e1d4f7071e37d416b8e449b1f38b471f8db11d1637fc02094db05b239b46c78469040236f63c787e706ba0e347314d439a8639da6d1c0ad04fd350ea918da31c4e39ec0208dad29ee0f3c69d951f1a86170469694ab1b7a18646e1838f045a54541004d43879e34ec3d9863d0c8a350a69dc0411b5a53dc69d8e3729560e3c1168dd89a870cd419b9525045a088c11294ab003214d469e83c109660f946a15525808253dc19a83372a5634e469e838f03fa1e3c3f3835d07ca0fa422f8d432a4a3492a95c0411b5a53dc19a833700d208ac29a81fd0f1249f4a9586191bbe0f941f48de729c6354aa95c59d2a530e3c71d47b3879e01041a48dad03e220e43c187b30f22549c11681feaa4f53dc19a833704460894a558051003214d469c8d3b077e0e3c1f988569b5b53dc19a83370ada15c411580691a71368ea9194f7066a0cdc6cf8d2b1b4236d46d9838f295601a42b8822d1b2e08ac30c85370b3a210c6d683cf1b4536b61a481f12a3e36542e08dad0f09548e0f894f7066a0cdca91822d049a088c1128d9f1b4236d46d98051003214d429b856d06920e7413f8d950b820f3c6d183bf07e6215c3d988391b5b19146d68da4aa475434a918da89b5b0cd419b83e507d236b46a784772a4b12cc057845b0782006c29a822a8c2700d41ed83e9079e184aa91d5231c4d1fa601987e8aa4700cc73d875b87b60fa41e781ff0c2715c41cb80590f0e1e3c3c492830eae49f442b808f011a16740ec80d50c32184c3ad552180661e1c0ff551f866e54762eb80b904fd37660fe87891bb249f4a80c6190b391fa6a8087e8aa3753fc22255198ae20d2ca8e4d5d9b7253dc6ae85490ac615a42b38337066a14ac112822d045601a4296801904fe14bc00d82cd2a32014473b8e3b066e09fc6e38da9072e00cc74081ef0ae20d2ca8d81ff0f0e5476941878510ae17142e083f3077e395aa8dc6411bf154666a58d491a7235146958d2d1a6217041a5857103d619043c295178f0e07eaa8ad3d30b39544e2e087849abb3574a588d3e9abb35746dc55018f2207fa6aec07929ee0cd419b8365252e49e40078011002600b4111822b045a14d429b858104fe0b346ae8e771c7636a46c38dc71bf20d2c02c81eb0aa202840909500aa2309340ff550f8a6e0b32a86d4f71c75542e01981feaa13156c0fe55038e0e0cd43889502aa0f13f406c81b6aa0b0c4c4d35503864e19d435d54c38242530a6b5c7870f1e1cdc3b380bf0291357619b827f1ad6356c6928d4f1aba0e5c02c83bf03fe0fcc3c3928310ad5406a7d81fca9ff20543c754fd8c8a1e126aecd6b1a9a356c6aa8d5d1a4a353c6a8834b03e2048402c80a703fe53ee3a1878e8b7716ec92a8c89082628b2a7cc2cd05c553de19a833729eb162c03a822aa9e7382c74086a31ced53c619a833707760ef429a94ef803208aaa76c5cb109953ae2b18364a9d30254a73c019019553963da8200a9c712cc42654e180d60e22a6ec56929b9537e3258678a9bb11fc92554db866a536609c86570599535e2e585e8a9ab158c92554d38ee6067aa68c0bd26f5533e96c85e2a99b12cc27854c78c820484a6382c30f6e046c3b3885d2997051ca64c31b0ccd531e1898311028e4cb433354c5832a0522a61c147253e07fa1b3c56906cd530601e8147253e07f2a5fc38f0ae24beaa5ec57f071152ee3228127088952e638387110d7d52de10094b58cce52ce427878ca963011c93c54af8c82199aa56c7070e221aeaa55c335066e52a60348222a84b17cca1254a78d9e20eaa52c7dd1109528629b83872941528e0fa81f3053d528622b84a68cab1cbc2d786328ca31954328549f8d9e1b929fdc02b26524feaa4ec03d03f1526e06081d3033952662b49296a92f4a1c151827b0432151aa4ac7030949524e0f2873ea923146c0de9284a91f17342f4548d838213229eac0d927a9522e381870f0c65522633f815b092d521e04794858e7607f2a0ac71f2829520e39886bea903036c06e802aa8ff4d941a2547d817e060c0ce547b830a51e63678330a8ef1a64185547583c210bc28854738d12058c179547189c20672a37c15b0cfe1252a36c4e9270151ae3c88782a8d32c0c9c08ac0a8cf459c79f8245210151961249040a8c715741ae5461a5da1ba2770cee128c241441229122a8c3094c12690349dc33b8478182471d85517e27093bf28bb1f3c9a1545b8a2251443e0c7c1106d5166935802b058e0c1aa2bd26d09491d2e05681f50e9551562168415169d514e20d8b42a6bf4d7c9a15451862a0564a27c68105e550be0c286cf285d51362cc809ca897164c5e6544982da129aa23c1dd26e504de33f86a6826704dc09981cca88b114c2775443972e2f2c9df8b14a88348347e083d123b92d8e26e84df099a2d8aa1fc047013150f6225849e94fb137426f8a7ca877112c2465245a48a47625adc4dd09be135c5ad53af83ba) (ReplayFast.packedGroup 6 0x1d6e1c9859c8cbf0234423859c87570e4c1bec61f0b390de62b8859c807f36e419a83371aba00fc428825d0cbe0de4713837d008200d4695437d86fa0b846da437d8aba0cd419b8851045a07f43c787e706fa0cd419b885104ba34fa1bed4f707560cd419b85810456006c007837d06b90ea629e827e86f30de47138335066e214412e858104560064028800f045a53dc6d48d87075205cc69f43a9808215740fe878f0eae34fc1d4808b01de032a32fc379066a0cdc2c0822b003201440078851045a0974a7b865f0eb615643f48da11a5635c41c8803502e611cc3d992db06b91fa63f48d3f02e6361a3f7c69f0ccd1fa62ac804103fa1e3c3ab87670fd203bc0458d2708e6051c09081231a62536c69e47e98ab201040fe878f0eae34fc06583a88eb7367c69a8dd31af6156c019817303fa1e3c3ab808b01de03e40658d588cbf389c2ac8335066e1604115801b003201440078851045a0974a7b837d0cbe032c0778d3f075600d43ad465f8ab2197c6d08d971a56353c01a839101f21d6e1ae92db0119197e2ac804103fa1e3c3f3835d1a7e0eae1c88e3a8753023c04583911bae03e46ad437d88be05421bcc335066e214412d8e0a82bb4afc3f7403f9aba00fc0ae85510a9e367a0aece2d0aba36c201fce771b7235746d4803f29ee1c1c19a8711066e057434f83790d7a15941d4837d1c36366c6fa83970a6a34d4034822a86fb0ea4a7b8335066e01040fe87e90f1249f41d5807906fa15b41358224875753dc19a83371b5a34e42cd80690c22369411543a9845a092c12694ab1a650de66dc869f29ee0cd419b8379064a08942b683a906fa093469f437d80820df21d4c3371b720cd419282250a560de46ae94f71c3634d412683971b350df60fe87e90f1234e493e839d25f505766dc8d5d1b5207ac0ae83ab069201043ad81fd0f0e1e3c3c492830eae1f9c93e8d2d073a21e422f847308ce381471b92fb0b3a197c3c285ed1afa01643d9837b06fa023420883a901aa51bc1fb8805103935f66dc94f705b635f271bd4f7066a0cdc71b4e05a9ee0cd419b8e051c6f15b42b8822b1afa387e007801b02a138161ce865b1bff53cc97d4d2d807e36a4020875b03fa1e2493e94f7066a0cdc6d68d3f00d20de4115852b0a6a34b430885e89a5b166c2ce86a3071e38123adc041069207ac19a8337045a0934111822529561d6c6d680190a6a34c413f86411a5a08043c392830f0a1714a934df5a9ee386c2b881fb0bd21e243088dd9a4fa166a0aecdb91aba057471394f72a5105766dc8d5d1b5200fc0ae845f1bb237ce02094e49bb335746dc8e350aca366c116824d295634d26cdcdb929ee357470d857103d6176c19a833703f61e1c3c78789000e4a0c3ab927d0b3e167430887230bd214d42e585cd0456387c6df805100d221b41bd8d350be60fd401987a7011905766dc8da91b3605746e1c8490f2207ea6cdc335045a092c12694ab064e34ca0aec15d0755352609387369a87159433c853d0bd10eae6ae8e2682bb36e46ae8da9007e53dc02081fd0f1e1f9c1ae815d1c8a0eac1708d7c8757159423494df1c7105766dc8d5d1b52010401f81fd0f1e1f9c1ae878725060d240f58335066e15c43f4859d0c2235242348d43061a05740288dbc82bb1c8c1bd837d0be2104433f813710de207c4038495036205741fb83ab0e85350e3088db91aba00fc19a83371b66350a6a4cdb91aba00fc6d487e90ae201040fe878f0eae1e1c9418d9b1b0e184419a83371a9201a46dec22b1b6714ac6d2c5350bd135266a48d4a9b371c8c02c87b3011a0df40ec831b02b604dc6cad29102f11e9e15894250f4e4bf26c7c5cb254535262b28335066e0b7c33c85371a870894115806904d534ee2b286788fd301043f481fc8f67016404745dd807a05cc124948686f30964a55403f86f253dc01f8e1b1c5a367c71885710bba34d41cb824d006634ec0fe45dda9ee386c2b894ab04b208b46e98e030c321a8c0fd93d30b3500fe1bc803f2a1a39dc2ee8db300821ecc6a494ab04b208b470b81fd0d461fa63c4927d297d1ece020838f0ae219040f8834900b20934a9087e925061e141ae837b08da119c1f983a91d0a39bc72b84b329e1177673b8da90c820cd419b85dd045a0934111822529561ecc00c85350b8209fc696403f86f253dc01f8e3f1b6237fc02094db0eb639b411684671b7a07f2409c0af019500fe1a494f7007e36846fa8e4303d60104a6d875b1c7208b431f846703fa1e1c3c7878d0fce213c43c86691b5a177c3c2403f871e366ca6d875b045a00fc6d98e6f0082119c3bfc7b503f900fe3ad822d29b60e3c2b88349066a0cdc2ee8da50c7e119c409822b0a6a14dc1668021025a09fc6b88d95007e07bc2e0877f06b9204e1c78349066a0cdc0288019003601a41668d2b0a7a21e413f87e11b2a07bca8c475b866a0cdc11182250036543a2eec04103d60e3c2b8834903fa204c3c787890fce49f41ae94bf0b3a197c2ee878486f353dc19a83371a86363c6e18d9b06f2006c03482cd0a6e19341128e351c8a352c6da8e8d045a00d43ad43799b360cd419b8223045608b42b683791b3e38c40fd8d3b8f1249f42ce87e38c32374a1bcc335066e08ac29b82cd025a088c11694db29ee34ec1bc8da11c721f8c6be4d3b9b6639bc6c887e38082)))) (q (q (ReplayFast.packedGroup 6 0x51c6b5807f1a9b2e7c6a5c2cf04d53516809923b024618fc91c907903d634f441a84470f1a12a4427887b09e248ca69ec1eb102e349e3c888349a434bac9a04d198d3651223cbc03900663a523a4c78d03f1148629082008db7084415c87af0f2d15de11781fc841b12cc98541ed9c4e36a405281ed05c6359414085771aee08346b94577850237e4020803f1c160b9c1188121007e083c01f8d211b8d07b66d48e270aee117c05286db1aaa3534693855d008200fc3a481ed1ad91d2632081210aba010401f85db050608046a88d530f0e1e3c3c68d19045e046c3b3884f29860b143a486690cce074438d946c8db736a47138577014a0a1c36d4d398e4e0d0454086a68db71b6c6c883db1b011b6e16e845f1bf21b6c74683db1ccd1b6e73d855d008200fc0f6c2010c8204841a481ed0f0e1e3c3c6811b0ece213c3a486690bbe1e142b98d190db515de2bb8e269a6b156c32081fd0f2b0b0c168c11b0f0d083e168878703fa148428e82c30f2a083a168d27102360b422bbcda9014a15dc6b24d2785ba35ba43cc74f0fa515de2bb887908de361a43cc5771b0e39c42398d270aba010469a81fd0f0e001c01f81ed1bc60a344368879299a393a69ac03f045e08c46f882dd1ba108362ae8041007e0b7414382011af236446ba878705ce08c42e0828d000e49c410682749a6707549f14d278502371a2bbc2810aee35cc140855d00820a1c1008dcd0f0e203c1e783e51b8a349c6e446db8c820b0c16286690cce0b9c17793bf0db61aac696c86b0f9115de6fc8d2d0aba01041a4803f03da15dc0908d33046a15cca6181fd0f0e1e3c3c6811b0ece1f9c427814906ba07441cc8e670c8219a43338785058a13a438d85c1270134ce69685771a663a2c0908d2d0aba010401f833704021e3c3c582870ece1f9c3d78e8d1be20b8c0a3835d045e0a346078b770bc2097c15c80851a9534ce2ae8041007e07b441a8d198c8204843c3878f0f1a046c3b3884f05860b143a481470cd2199c17382ef06520744274871b033a1aac43587768aef15740208349007e07b419b8d191b26190414382011b2235d43c687910b820a34427878317c219a42bb857506520cac59183e50db620eca694d2d9a5a0f3c6994d2d9a5a0a1c72b83db1c8d34b66968d33850e380401f8335066e37b41468bd505ba0b9c70b4d2d9a5a35dc6988787101e0f946c584f1095212cc6c18d25824e3492698c55d00820802696c55d00820b741008787101e0f94693803f066a0cdc6fd8e1105ce2f541468de69a4f13c425484b31cd2048c6fc8d258c8a111a41fd507107d34861468de29a371c9c3538d17868a2a063ee88708f730b143dc87828fd31c9c1a247e38e9e1dcc0ce452582360b0a168c20f0a4a0b0a052c0a51b51099e9388210814b02942ae8e26814b536c01f833504ce0b5471380410fc60b446b18d4d024611a40528d6f0c9a0b4c1668d570026006c11881fd0f1e1d9c0a38173012a3492052ce2705aa099c3f182d11a9a536c6b184690246345c020863f0fd207f4052878f0f1a1d9c42794ca8fd300fc1178d5285a3536c01f8d8705a239b43f48a81045e37aa540c4690246348402081fd014a1e3c3b3814702e621946a247e9a9b639b42348123008200fc19a8e8b0c9a0b4c1668e150026006c11881fd0f1e1d9c0a38173012a3512168c2d10d3e1fa419a881d059a193474047e98082536c19a84730fd207f43c6884f0cce18f440e82cc8fd3010401f81ed045e08c43f4883485a30b3c01f8203066a207416685370a5e0b44432c04329d1207600980210195201611981fc841b002410647e385aa361c01f8805046203bc713804103fa1e3c3c687670eae213c3f18d65103a219243cc4691cd1219616b8e6707b60a1c746481da9b611cc40e8d3d024618fca65481d88e6207431e86670d3e219240ec473066a0b3408e881d028d2196021847329b607dc19a8875012220740a3811d02460b3472e8543078a00ac0578e4a903b11cca6d831b0cce18fc72e83db050e39ba402ce2705aa099c4028d871c16536c16980411d02347c73480a5814a07f2402c03f045e35d401f822f100a37c41698dd0900b00fc117804129b608043f4cddf1a36029631f846b02460d3c01f81ed0f0e1e3c3c6880f0ece213c2228447255e051c33386690cfe056c36684d5030e074438d86ab252a21bc02b87d1036e1cdc05284b08fc7015c0b9808a875b0c4c18d8a9285a309842db4267807e08d41338041075a0b6416881ff0f1249f401f85730b1a37fc1cc8e5e8ddf1a8c33343ad9b0e099c0208349007e15cc11a94db03da07fc3c3878f0f1a1d9c3f3884f0fc611cc43c8e69101e048c31f92af028e1e1422284470cce19a40e8815b075a1b3426988650d461bbc0bd47e3808200fc11a81ff29b639a43c787e708d20d741cc82d71ccd099e01f823503f635643c3878b0f1249c43d7927d04ce34d44028e310fc600fc2b982350b361fa416b8e34900b010c4028dbf103a374c01f8573046a0a3410882b900a24b5240ecdd30c3e388a133c78724e2356401f8573046a015c10882671c6220146df828d1ba5201619b85cd1b45099e01f82350ae601e43c4927d04ce1f8c2cd42678b1a00fc10183350fd238d416982671502380a3f4c6a3059e380a3adc5710c2e1d6a1d5c5710755) (q (ReplayFast.packedGroup 6 0x492a6e2c00f06d1368e94f8da29b7f16643334db988d6199a6dacbc3082a2eb26d8c551048e14a41be4dad82420b0a6d2d4b303f9368e01e81468eff01043bf4da180ae521a6cfc567252d0df62a8824706f9366e0f7854b2a2534362668d0c9b271df444246658dba19923a2c0570e89364601c88249afb0fd46be4d8b83c61cb41a2879326491da63b4817a9b0701a404c4d818aa24ada6bec0610af20dea3d9d4850f6535ee28185050e8d35e62b393449aef14f422e4d7599d60abc6074d7389fe14042774d71884e2b6a6b5c86b0d5521f615b887c9ac74ed43704d5da65a19a26abc30706120b2410e85469a532164287487d8e5617c40ef841f10fa0d1242cc8590c51349e42d862090fb4d5c3ec487b825e117240ac5010a0a1fae2e583ba8e8f01ac1c246ff89d210ac06081d30e3a0adc9c593e28d9b19fc0ad872706360d143eb876d103621ac0bd8685892e0e5c355467d8e421b349dc46438c861b3c16244b183e6098a1afc07526dd064ea2a94531671049639786c28227094ca8040d78372044a02dcd5701ae0d7c3f5812500b618fc22f804700224d043c3880f088e12a41e083d71e41016e016812506be156c3f5845f10f607ac31f834f106a21cc3c3878f0f1a203c3b3884f088e111495786690cce13e40ad81930322065438d86cd0cfe1b9443e888110361f4424b84b101461d0c02d81b684ef018410842098b6a16dc30092de82c316046b14125809a011c09240d7808e013406b812582463ad206bc7eb06be035c31f845f008e0134016800f024a3a8c75881eb0ab6028c9e485350b7a0d3c40787850e6e11142498377102904961af87eb008e04940b08d571a4e355c2ad8047024a05842de863f08be00b41a788170f06111410483771ad620d2104c00f0a6a124c1c480471e2d05860f581ef1d9e173475f4125808e04940f58eca824b154c2de863f069e04943c2802d01ae14d431f845f008e003c1a7880f088a124c1c4820902c21cda104c0a31d8e02fc6ae416186ee0f5c78941258f0e20d46ab40d79aae058415d802d009a011c22f85d70b9616f431f834f03d6156c06b8201024604943c3878d1a523ae475280070f0a213c97282770cd2199c2fc86cf0e3619f442087c706610586023804d1aae035c09381231d51035e22f855b001e00b4023863f0b96175c100878d109e199c334871b03d616f41a787870f0a203c29a8447088a13e424986cd071235c476d868503d6028497287370bf2058406b820906ee1d1c37f4d719dba3c7405083770e6d35be2bf83869abb4a849a0481587123aba3dbc8150f6d1fae3f5887b808e013475a47eb86be355c01681eb10f61fac02381951e651fae0f5883508d618fc09187ea9ab3172c1df4d57808e3b2a3f5c787101e1fac2234d4d83d620d26a2c535044d21ee957929d0f1a20d2430c5d70781177e2a5875b0a534f4c0fe435f808e3ce20b8c04b008e01340168011001e15a42b3835f0ac605c4294846b1e72003c008802d0a5211ac7e1800f002200b4294846b0bbe41f23ccc2532089177e0078011005a14a42ef846b2479177e0078011005a14a4235923b049a15240fe878b0f5e11ac1f185df0a5a455430c82b905164df23b1c3d7241d177e07c80fb22a914a68098eb50a5a14ac7a885df0a520f8c8024529a0363f3c801863f049a163c1e083bf0f0e1e3c25483f32506203c3ab85291ffe0e24249900b08920e7c07d800b0119177e1eb90148b1f0934a8541718a5e14b42a4852b005a004c008800f069e10dc6a281710b1e177c7a98f451eaa07ac31f95110f0e4a0c40787991e9a16fc3c285711e960e2424987631e8e4aac166479987820efc25483f3088214a424983891e95177e2ef90148ec7093431f81272a36542a2efc52d0a9214ac7e683e3201a177c350c3d72001177e31f824d03fa1e1c407928307820efc25483f3088e110400584930712355c7fe458f8a923ae47518ebb1d1e18fc9a087870f1a203c42786690cce1b743518eb71d560b3c75487eb1a4905c6296802d0022003c6ac81711d9618fc091858f1a7a111c25483c11d2e12ac2788e9c8b1f3cdc31f812326821e1c3c6880f109e111c43d84a909e23cca0b8c63f024614b42a48d5d1a9a05c412681fd0f0e1e3c4078767088e4abc2548195078213c491a83d7241105c631f81230a5a1524295834f20f6163c0f881710ece20549578d7300b202fc3a1458f87c6411a294c571072e01641bd417182e21d8c4078d7082e3218431f86670d421a8c83d866902460d3c9578147032605c46b7928120921edc0f882c30f32163c2ef85288f331c6c3cc8d750ae6015c10885290516170413f90309aeb0bcc6a7c7bb0fa60d026a6c5491a9e35341208255045a35e46ba8d769af314ac1148d77859e407a6bac2f51dc135ce22284930712418a6a6c52b0a92353c31f81231ae62174430880f0ece11140a384931a9a05cc1c48397059e412a6b9c5490c7e199c35182cf042535c631f81231adf111c25483c120f635b61eb90669a9f048c1a781eb049a353c0fe4d5d8c7e048c7b1824d03fa1e1c3c7878d101e1d9c4278447255e19a425484d51ab9358e17a82289abb13c47de4d599ab23f0a6adc571072e167a6acd23d07c6487a6abc39710ad35569df8d538e4250c41a04d518bc2325a6a7c78f0ece) (ReplayFast.packedGroup 6 0x129a9bfc0d91007058c401419ba6fe066a41fc67f107d55f60ad93a2aaf7103c2108ac4aaf332bc2068cd0a7d74faca4f53c186364f02401c36d0d12200aabbc247045e3b5aabac71f275d55ce0ac94e4aae31a8c90d556f848a41e299cd379267155b63d68788aad7094c11c8245205154de38d86612a6d0fc6271835b07e155a60a0819ea7af0c949eb5567810a553aab2c9cd081e271aab1cd950d4d558636793f8a66f4cdc285555f82da0c2a87ec3d71e6d432687e828d219155760b18494aab706140db5559842a098aaabc1dd03b22792aaad2c1268538469608e109f6b3ed43518fb8aa7b10b4a9e4ff9966a3fe4623554b885a552aa09c689282651caaa9c1b90989200e40183f8aaa30c6c1888c5aaa670564a99554f82b6125c953d2a702f5553620d954b83ba20c2aa4c31325f5214e3918852aa8f059c22d5545842a550e18f8262892f056c24b554183560662794cf2904a6091c7644f0782b23c1a794d073048a3ca29acc72d26b23ff224bc36d0cfe125aa9fc7290a213fe61ad84e502823fe2a9ec59310615446a888f2aaa7704c417155398d020c5435548318e5220c4288553789c61ba2a9acf350c323cdaa99c72d275d3e3e09a81cc925724ac7c78f87079e3e22a98c2b90f5a1e240fd552fa3de0e448e7552d8e8a4342a95c0330b1e0e5c02c873c8a5314a41bc552982f64a443535527908654969388276aa470a34863552182da0c22a8fc36d23dd546e02081fc84cf099c3c3551980360252a67d4cf0f15545e9c58786aa27001ca8b5511a3aa0e448fa526fa4de040a13bc57904ed543e20c80851e4954360dd851aaa17075497341a390461f520d0cf3723ba0e448fd419f833e068c0d0532b8356066a96bd32b25ae0a72a80c38701ce0a72a7bd4b300ea183474b54f3986a0c4456754f184a208dc81454e58e4e4e8aa69d25d234e18648d254cd80e208a2a65ca8d06222e2a577caef06da2b6a7a5d06f1e9641e2836c04701293d9e82f8f6707a241b296ad2d520be0f747b354c39d9641bc1cd9058a97f32d46568b4320ff13849c1505ba0b641b482f83cd20fd52ce03a8226a9433af411d8ecc9b6b36d45d152939d9608e4813504b8d024a4c82553b981c64ee26a7c72703b6353aa4bc1db28a9521e9c18af8989b056c0ac8c4ca8e318648ea5465a8e25192a42d21b0c324872a38c61f0c3a4062a32d00b0c324022a30c2d70ad551561a08d6b9ad61f5aa29c7050e1e1b0aa24c01100320262a1cc68102b24b32a13d0790476409a9b7c1db082a4dbaa12c06900ce0c2aa0bc1dd0a21501e20793c0a4eb05649d74211a4ea08429fdc3d707ed4f8e76590590722418a6a7cd4f28a14f5e382870f0ce616b435e47f38fe614429d1c1db27454f169e29078a793219c43887bb0fba0bcc0d28340a78b186483d53c183b64dba9dcc0ad05394e9e99b8510a71f078c9b7538b800e07ba9c3c1c702214e0e99287931ff94dbe3969357a7a23ff2423c84701194d060e89382a65b1c1438786baa617085418452fb8d021aaa834d059079e419a82dd06920b60f4c82a5069879e0f9483452e580d635ba429c6210d5621ac42952e381be0a72418c83110aa188296ec2990c1d4b6e96d905507ae3d7296dc3e9079e3d7a96ac3db07c63d7295fc15b275d4ade0358386a55f190409082c4a55b04846ff4e438066390a690c0391a414a86a5193faa4874bd4a4b520f83ba4b723b0c2b10ec1223e2a1888e8ddf153437746658aa61992089c54b0225184e2aa8612a38300f4a6147a78be61e9a87cc1d728e1412e0ec9438a0931cac9c3504783be4e3a752c57b1d49133e0eb84cea03700f40fe475b8a961d6a149c2b70525403606c93d6831306249d3450d89ee143204ec725013939be0b48e6e8f2f01043cb4fff83aa4f12436c1d7278107be0f7886c9ffb1cb49214fc581c24ab27aad0f9051a43127a9c1b90386045a7a6c41301aa077c973936502053d2e1c9906292eb256420689749e8f3b8412182511d993d160508f1d8b8209d278dc4b307813c5634d94169e2715ec2be87169e1b158ca584f078d020bc2782c0ad01524a1a76ec50f28360fe275fc7290bc25184a134ebb8e1e1c2c32c93169d6314e429885b09d5f01cc1c24eab9d560e6c1ca91bc9d573c5c1c68f089d53006c0b394a09d4b171c2af85469d47097c04d4e978b060e1a746c7150e1e140c0b584a51d1701bc0e64e85884210942118a5e9cdf086c1844e6d849e0954a324e5d9cba398e73180fb01fe3df2731ce9b01fa3ba272ed14d1c8f3c9407c8fb09c8b39747228fc5072e391a722ce5d1c8a3c1c1c98f0c9cbb398c7e28e5d1c8d398e7228f049cbb3f141cf91ba9caf0c8419282249c8f391c8e94e4b8ae60842723c39f072a4702722ce451e520e3c78a4e4587320e3478d4e43846638fea42808a9a5f00fc119822f1a5d38ee28280e1039923a60ed8178899f133c9a148e791ce23a42a34e3983aa077c0ed89a09c6f136c8084e358c0a151a718c70b25091e7e396879e9c5b02dc25d83c09c471404a034e1b83ca045a70bc6750d8138560eb819a9c23075c0ce4e0583aa4f1a701c31306222bea700d325056a20dc3ee87549bff19041614dfb832a37d601e92a103f937b62a8859c9ba72064433483583d620d4971886c9b9b10445d54dc98ad2))) (q (ReplayFast.packedGroup 6 0x41bc8d085570e8a096c86056559e423cdcb29c3cf1e1159268cc91b1079e4622a96c0712bf942d602c80572169214e14090f48d5354b4354962b00ea0992354d52d0e0a0454063934f274a1aa407785eb0b1a56c42a485332ca60c3418f825b2c92214cb0e565386a61c3c130964300ea57f2b24c6a9022a4cf4382934f2a5a582c1fd962508464fa438a95cd1c76073c2c696492c9e0c7c39383410fae21ac97d842118a9594622f84f2aa5b1c149a786a92a5a09ac1869485297e3c5eb289653073e0e4c78b56539e6a0e548fc56519e4a47bc1cb921aa90b521430f861d247154b608a80c7274a1aa438795b1267a3ac4299952f2a5a0c34b21964719660c6c567552d8d520454382933d2a5e5874ad885490b1a4d3c07785eb2c920c7c12d885390a652fc30e8f372a5a41eab27d6072c1a41fc68a564d855e41fc611564b9a9e3152a43cd6b14fa521a429d4bf10a60744928564984d6084cad85647a4a20c44b14564586360c4cb0b56439cde51629e7c48d09e5214ea5f962910a64e3cb0348538e461a0497d885310de4f3c15785e11839590627984ef08ea1322b1fd101051a4332b1ec5d104fd54be755952f1e49184e79291cf243648748f7906f0c26163ab1dcf25239e0e7490d563982e64012b1bd63124f158d62b095b0ac67158cad8563180224df2adcc7292b7158be2c18382a70f06ec9c355f7abee2bfaafcc52b2bf158b69c79604ac570994135831f2bf951b639085e128d958a61578bd0ac2f0abc5495615855e3032b04cae516022ac4b048a78abef0abc5505251855e2a5a7cbc1d503b629e41578a6c9ad735ac57c4e8da4a23e5a6b5c2af15391aa6a4981150c0217f495185ff0c6a57342c6933d27d21aa41c196251d5635ac7469579959a0c6c6574e8daaf6103c18d8c8c9ad7180462c8c9f159a32bc0ed872719624b9c33f8d6a98b35854b0b840f19191aa631a85ab267a163430085fd0bfe1c3caca816b094a564c74b80750616007474682610a8e073c186844d09e6589cabc872706821f5c3ed886b0eca552435495f718b2198462155f7abee5602b13d2d12439589690e9201079e473ab11c4e9033930be0ad8159185d223e737888ea8af5654a2b562192f610344b342cb83ee151c1659396ab9b06ecae655758c9a55d2b0fc1f505115816b028cacac3b2d0c1578b1eac3748048e783cd2431586664b82af17d92fbe65082af17dd585e39681e30cfe5152b0ac40f19091b4e66d8b5d09ca1b4ab09cbf7055e32cab08c2af17ed583e2af95b0ac1b2cac1578b6aac171c5438587130e0a3c4cad895f98a5a183aaf9c187030a31daabcd5f92be655e24bbc977081a256a627cc3717b6313c620941b18ad58263408822ab7b14e4ade55fd8e2a1c2c38987052bf947fe2e783be9033075440c51e1a3fe0e448f056079a1e0abc60d5605855e2fca63accaf19a233e44018c568da733bc65f8c4b18ea1c9c34086d2ac0702ac05481ccac03013423e8368abff01bc1c355fda60e08aa9f4c1b927d157ee2e792a2aaeb564c2464b6f96a22dbc5a28b3516ce056420a9574abf32d442068b449d5317fc3008115256e1c3c98b8ea9094a52040dd8116abcf0c54af355f78e3613749a155f5863657ce26f9382abe30c6c83f48f791ea23dc98b55cb8376572aaf7c31b0d0957b618d932aabd7498ca4f533789b64cdaaaac4e12aaa43e23cdc79b10c557a640f87daa683050427293409b2b365435555e78e3607440a086612ac557960eb81852a7e1f3c19653af80f24eba0ccc4df0331578e3878e6f257a05b474b9593094d5786837822f2181506e20a836d28361442aefc57b0b69506ea0d939eabbb00741c355db83e60982aecc4550cb156be1228ed4904707549738a812b5d125e39384968d0b056c33f81db0e4e4b9c9d187d7103621ac34246d389fa0624369882290f305640c28878a65705040ed84e725ce1f5c3ed876d0ef64caaab1c1590d02558aaebc1bb0945575618f9590aba70614a8355d1a94e1f4aae7c307060a05a411355cd838e0462ae5c1c7022d572615d95a2ab8f113425155c5804a4c5aae1c22b04c157061928675290556fe0a0835b1fed56f629f860eab7707cc0fb8304ab7307449a1882f105a1db43ba932ba65605e2411c823108156de2bd85b2ab6b139cad9d47b030a508aad8c57b0b6138d63048e34aacf0764ab355af8e36198435355ad8832200a99ad33502ed56ae192866d29054a4694888e89033139439186610bc21ba49da8340892f206424b55a9a36246241f48f8cab4b0c7cad255a790d61bb432d8136ab4b0854acc55a38e161c3c226866f0cb156862c99548ab3f4f841a0559d88a21302acdc04902a156661648304ab2f11340b5c4a3093e05ac1c3559586ae0d4c24f559383ee0d5c32b8546ab230b24183558f80860262376c68902c61c2c387881b0f7a1bb2ac6c5952b11562e8d78247209d219e9c587e0903319fc40c88670d55509e2ab81fca76307d40f992e28d5b509c12386ac8ddb12549d8843705761962356c22f219d1aa635686ed0d51562633f86aaab0f113424f5585889a4aaa7a3cf47049e3b82284c71f0a11384633086e28a131374284450b9c22142aaa3c4a52a8e127aac1d0c1051a43d2ac0c421081e323a806d21b239e0e3c8f7480190024032abfc4c90382) (q (ReplayFast.packedGroup 6 0x1a1605a8339091e18042f5868514ee2abc56c872703aa1a0427e8afd1a26574455e4685816a0ce4300957b271d123e3008afb14f62b7426f8ad1082a075c9ac4339816a1c2c38a87130e1e0ce495886a9012257f4247830d04c5123e35480b50672179c38587150e261c3c95880910c023a5c0498079091e1dc436995cb16ce12940ed8b6f0d0a53940ac8c4a96df334caa78cfa96cf01e43b894b116a11b4e3548079016a0ce40488093091e179c3b894b10e161c54389870f2562043c08686d28ee31dc4ab98c328ee355cc3accb2f20fe30e2369c5fd0c024a8c74b87150e161c4c2f58b510eb240344bb8975262e4e5c0998af51d7619bc27984c10da6056ca7247598eb21dc25a8c4212019123e2f394b10e161c54389870f2562180474b807916de123c5b38d6b0c0217ac5a889951836334475480d9081a31d25b3c1d10e161c54389870f2562180474b8b6716a259aa5b3c0bd0bb62d9a5a8c60116a21054806433986720c6c61d4e239a1a031c7544c3b8d5202d461d835506a218d412f964898771aa405a8c3b0671313e01c94269877313c61d86349c2b464c8d7838f231130ee0ed87272c3e180404980790b1a16ac71192951d5205646178c4b26de30ea627c635267a097c2fe86012546592219cc6a9012257f405a8601012617ac70a830d04c616ac75889411d1a3aa419c83110676313a4a0c31112813a3670a830d012257f4131933d021a043c75885ab1d1a0c4461b4eb1862224fa746c7150e161c4c3879397262e04cc0948af50cb20c4433784f31ff1385670a8c37195e05643968e2380f24e8a70ac0910c023a5c31a825f1e1a266a6b5cc37195e32340ac840f0e5a4eba686d26d0ee1266e8d08997a3120e348c9448f932e5884a998940816b266c24780b50bb617ac6b595f703c61c946868a79157e12b45804d0daa7a494266cc0610db5266e05a8287127a57e4307c5c70bd1123e05a85c7091e0a1c49e95f90bd1123e307848f0d5202d4b07809100f2266c13195fd06361c3ca5f8c7d1a223e5c97394e50fa631e40d881ab0366558263ec4212781266e30786a9091e01e4186831f2ae65992307c48f16d6343c05a872d03ba176c63e8d15095b13849f5448f891e0c6c05a84ad0b8e084c2f444ad8d52123c18f8079061a53940d281592c52164cb0b448f8d52024405a96072c1a0a1c0f1899b2c1e171cae58e8d0c1e098c71180e12bfa0b2416387f3037233649308e350ace159416a8729050602ec1d283b709de3434af99343105620b441087751c2a0504b0a848f086e12b41578c169d1b0c34b264af58e2a1c4c0988f8e927b07943f9c0e1022d02d605a81e5127a0a24b1e80db022d133ea1787d282ab1cac1a040c5860e096418540b5927a1aa4048870b051209b42e8963d2a3a036c05a87f3018a0554186860f0c1210141c48727272a0c6c6b58a79157e2bd458081850d9e0ccc3e784ce82ab1aa449e80c5297e1fcc144963d016a036c012951d0ba2587c0498079045a1c2c3879487022e073c0dd8eb129ca06c40d581b302aa0564b32831f2b220c1c3078e3505ae0b542a4856b06c6590422f8e8d084231e46888d130d9e3ed69fc87d29d1b41347c591a31bf63fc23acc15329c90316354893d05121744746830d0c1e18243f9963d016a036c04f951d012203bc116870b022e10140dd8389272a13bca1093c51c460b5c16a9465007a52743c78759018a108c2139604818b3ed4062819524060f5c9115421861a1aa4387825d06125912746c93d051258f406d80b52a3a174435480910e2a1c2c38987052842534c3078f131e1a10141c4939509de3a32a10c6a904be5212758d5b104be084a3f9c93d051209b4b03960d03c63ac43f98c7d1a2a0ceca2f460fac16183c2c282628fe7581c49e82891d62078cb1e80db2a3a045c0dd94850e520c3435480790e1e163412e960b06121014b23836b085a1fcc1d14eb1ac0e5834b26964e9a1b3434a104c7b808200f47fb493d8d52336406380910e0a31ec75881c1189a388c9a7893ca6831dec7024e238e1e0c1cafe8262989b07dc09a9260927b1aa41868eb10382031c087810d19b231ec05e80790e2a1c4c38782db05ba0c7c49e81330316128c277848b290a388c9a08c4d2c1124f61868079031e498429994b1127a123425b8490927b266ca428e232c12056449e553b87121012758c705269e3ac24cdc99b055e24b2758c6a90126031c66c8c7b0e2a0434389810f039a3ac40a98079061a388a758c4b104c649aca964e23a90a593ca72948698f731ecb054d138e4e0d0266cc3532b7931ee30286090d52043408780c701221c54389870f2b62097c75896350a66498409981292a76388c426840509460e225b3cd1318f62d9ca10872127012d465a8907f19b15086a108d129a1b5084686566d825e0542354c115050e1aa2b35ccb720fe2d12b34c2af1839597eb2f84c8accf178497b566598ba2ccc83f8c54ac2f0abcb0b96651656137cb035665855e585c9c18c1aac2f0abca2a86812c2e2f5cafa8b1aab7b0d54ade966381c210129a0caff26822daaa2ac72728a94d066748c4d2681598615781db03aa29b2b2fc4c708a613ca06ec0dd00ed59760198d34822715c4089565b80b21d060198740acb30c4c55854978e4e525a39ec0330e7a07e2b2bcf25243a) (ReplayFast.packedGroup 6 0x249418d956699a7222c2bd80b51a192a4e2c682ad03be2a4c473c6810626515224bc8c10b560274445858d016a334c24b889d11364c5c71c8e471ad6239a24bc8c119a618042d5809d111615ec2c680b50e1e3434add8c131c8e4c5c18d84969c8f1c143878e23aa1a5642686c86f10ca570a669c6010b56222c05e80b50e1e26e446689ff147e232c0ed931709fa03644e88a6916ce33443c087752c4533460a981592b22284a5b3c1851441266e0c284e9293523062bd85b1016a222c55c8a290636084a04ec88b0af602d438788c11cde306c5b3862d0b5617f43008c13070e027494b899a96cf02d45b38ab9063628a260dc0430129304e2bd85ab0bfa1804af14b67911615ec66982130b61284660d8a109183222c2bd80b5182618047118cd111820c6c1898941855a2a4a460c6010bd62bb463a88c116ce25043b58043256e3432711c0b50af6222c6098cd31ad735ac18d95049ad726e41888a1299a7180444580b519a316ec8d04c13957228a42d882132c8a5542497c2ad125d2306156941117b62fdc60195ad1825125e46088bb119a22dc24b889c98eb0ab44964c598da64e0c5304c4b855a247261dc2ad17b1306e15789ec982328041578a6696a30e448fe488b96a2222c2fe86012546096c12f828105b60b7435480ff1daa3b2c7908f391d6a3b6c5b7c28d10692d9e1568bf72a1e300a473c8e7134d222e382888b0a2a132c28d81cf016a2d9c186858d017a0c7ca2a8d130d021f6c501934113812d9e382888b0a2a132c28d81cf017a02d44e8830d14d24b9c3ed877b1c0a28824bac2b712e92d465a880b5061a163418f8a29055a076405a8ab9056e239c5ec4b518b1a02d455c830d063e2d441578a111f2e239a5a8c9fd13da59844734abd957a28ba445c88b0c5a583a56fcb6716a227da4bbcadf12ed2d9e1568b6695bf0adc56f4b67856e30424bbc97714bd2d461578a5095fb0ab454e4af1855a306a576c2ad15412b7e1568c18957b0abc4f84ab9957249341568c1e957349345324a2994520adc15789a494fb19fc5054a29936e0ab454f499baa5e266c4d54977855e27ea445c0b5111616ac2fe860112ed262e765839520c525de94b92a30b765892473c68128a9222e12f80b52c1658cc44588e712ed222e12f830d1116581421382b72cad222e211952f07f65892309c0150046032a04ec7150e161c4c387809d0c264ac4135809d0e161c54389870f0c264ac4300962f1e2e02d4186898b154a27c45128a31138a28a451680d903a2056c39285bb09be4e9c44581911f61262e04e870b0e2a1c4c3878613256202d44c547599e4a58e48d04613816a184c53e8759154b398c7234a7d8c26027405a86350bfa18043ac933d13374a8c4cd4a7397e60ab4516499bacaa03fcb12475994622714516831b20fe28ca309c09d0c0258bc2fe86130ffe16acb1b952e8c270274300962f0c2618d2354d06f2b0643d49009005106a487a309d33d2a5d027630980b52c5609ac13280750436080c78b961d03a2581418694bf0d521d64391945b0c3e0272309c6130e2a1c2c38987051e26582cb0782892a3a58f400c80b12a75184e05a86132c1e262eb15886f801e539a309c0b50c2658cca428977009658cc78b858329ce0e22309c0b5045a21bca42826506be184ca97925690df56c42c680b5131658740e8886f12ee0c6cb08498b816a239cb054977945e25d61568bf490df5814b0e94bf042659ac394831f0eb24bec43787652686144427084331465239ea9783fb1d0a58923ffd62b05120064b1e46d394c229a427089d08d534934b27433992ee103c2108950816b02d4a498338891f1c2c387957e86731aa404880b50c023a5c2fe85ff06721b4c3428aa512f647bc2478acd15b20db4576448f8e1e0ce435480b50c021b4c2478685296225ec4cd830d2b76473c049872503c6144441587ff11ce238454b8ac52c864f541e880c71f61239e35480b50c0217fc2fe80911d2e0ce4369848f0d0a2a940f1870f12f61c94288882b0f8a52c44cd830d23de1844077822d0bd6403412e830521820b2403085790db60a344ba941b11cd25eeabd8acd081a2b624bacadf14e64efc55c448f8da602d419c85fd0bfe18042f58afb15a229ec5508add091e078cabd80d9061a0cec26f8edd06da2bc434295e28da71aa405a83390da60c6c30086850e1e024c4bd899b12ea25dc98b831f1316590a4bdc97b13370c7c8d0497b8842560483f840f1671223e1c783788da71aa405a83390122180474b85fd0bfe1a1455286d3195e334467c840d2a3d1b4e35480b50c0217fc2fe83390d0a2a9438786d3061a56ec04985eb03ba25ec98b888f1317031cae5959092f724bc4bd896713160ceca0d46d38122180474b87150e161c4c387868529621b4c9588a7d195e3344206900c8da752c431a86d304be266c6574aa5863e578a53ecb512cd51b4ea5885fd0bfe180431a858d04be578c4cd8c5923411a162d585e70c690ce605a8685061a1aa404895fd04c616ac38587150e261c3c95883390c023a5c0498f0d0da61dc4537818514fa0c4c5574a7d8c021c940f1957b14fa143c4168775033a02f4144928b1f6d29be1898a6e91df0614285477186262a92369c6010bd623b457d8ad114f623bc5508add03c655ec06c833b09be3b741b68e2315e1))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac387831b055a1c9c5968b2111ee13f406a84131a262c743ed87d30faa201ca53885f07f219fca9b836b164a561c59147bb8da6027446486852c3e17fc2fe82892c7a00942a3827f063e04dc24b8c1303b20ab457a8b1a892f02d446486d30d0a04dc30085ff0bfa17ac0ed89d11142274c44f89c706361c842a384fd092e176c68989c30fa61f54a53885f0cfe1a04a9b89cb138256144e44497816a2324342889f0bfe17f4450854713a2076c13f831f15ea27021fbcf8b01f23bfa09bc3f70ffe1b4c464809d026e125a13fc0b5013a23242fe828904fe00643b582611c8e57f209bc1d10c020c6c15695ed25ce1f5c3e987d510be21e409b801d2c3e1eec48f4879804a21e4b1e828890f31804490801f0f7718b4b15807901823d3209bc7c50e361a143828137277e09b414485db2186527a09bc5ff0bfa151c435881b0c021c3c5f0959717c604dcad382c9179d125e34281d10c0217fc2fe870f06360ab44988933180a151c27e80d51a261f6c5f58185036e054c0ac95d514390fde05a88c90ffe1a141fb81d10da617fc2fe809d0e0a1c3c18d92e70fa6125c27e88cd115622a42a387bb063e388a3ddc1d106364b9c3e987c52bda1c6c05a85eb0f76235450147bb83a22bd224bc1d106364b9c3e987c50fae21ac40d871b0c0227cc45c88bb14321eeca3d8a0705760c7c95e8137146d0fde46483f7016a180424b8a3287ef1ffc46480b510f2232c18d88c90d0a02d4464822d013a074446684fd0e3617fc2fe86110bd61c3c97387d70fb61f4c40d886b100e1f141fb88a91156151c45688b1063e0b24ac892bd026e054caad8a1a91631f14af6871b03a217ac45887bb11ab529ca3d8a090cfe0aecad18a0a91632bd450148ad857227bc3d5938b277d22ae0f9961f114e22bc31687bb2a8622aa454c1d1115222c40c286cf0f762f7445648cd89fa1c6c0e885eb01b222a445389ef063657b497393170d9e27d43e9883b0f8a19fca3d95c913ed232e0e886010e1e27cc18d92e70fa61f1450c81850d9e1eec9df8a07051e0c7c70493f890f30744300870f11a223545008a410636036427e8d130fa6288c0c286850e9e4c5c0a981592baa28523ffc6d30ffe21e446480b518ea23343429317061a1c1438782ad0622388c5ed4879919202d430089cd0ffe104c46d88c90c02504405a89cd09fa0274465872110f1232e18f80c11f1521e615681d117d22f6c43c83408fff02d44648601139a13f446d88cd03a21b4c2fe809d0e1e232c4ff872101b228ec1868d6b1cde28840c286cf27f221dc57e9631012a1ffc2d58e47262d2bf62ed8af189d2527a51dc0b5119218044e689ff01b2236c39088cb09fa23340e883410fb61a1498b81d10e1e2d9c0db815919a20c7c50949cd947e0ab460148db91b629a2369c9cd15e22bf44e68af11476232430086d30e1e07648fe831b055a2c9c5f28bff030a1b3c27e92e70fb61f4c0db815917ae2f7618f93f895e3232436989cd0c021c940f18af124de0ab45368a95153213849c8841d0a1d2bc636988c9139a1804578492581822492578c31b055a2f7483f8af116412f766028af1883a4f0251dc2ad183928761568bdc939b1b4c4648601016a17ac3878af1136a27ec53189cd143a28ec71c831b249a061436784fd01b24b9c18f8fb495e31b4c4648601016a1c3c39281e315e226844d289a9137626b406c86cf030a138427b929520fd2bc6578831b278241fcab24c59aa3a0a22578ce8d27811b4e05a8af10da6304c46d8c59085221b262cc2ad27222fa2369c0b515e22324300870f13fe28fc06c8a2114d21b3c4e881850e5a1b4c0f184f718b24a569a1830d1ad64fe44154f9783b62bd2464c0b514524a547cb80b51572027415b88c91f1d209e273882691930c7c0ec88c90e1e0c6c1568b2917ce57b460592e70fa61f14a3d936f057604f49d353af8f9a4eae274877b030a526a9d3d2bd060e2b7c0a984fb02e94a5605a8a291f2e304405a81db15721c9c18f9295139e27f450f831b25ce50c49d35295816a2ae4460831b016a0c7c55c809d0e1e4a529d3c1850d9e17ac387947b277e0aec14792bd060e2b7c0a984fb0cfe4b329b7c70f063e56eca3d93bf057609b418282e30512087433b866f0b8e151a94ad25b0d9e076c39392e7252a1f5c3e987d504da1db43e2885f051251ec2ed82bb0dc20c1c32d815305c604f40bc53418bc2527a3ddc7bb0f8a514414693bea66757ac9df5295855e4b9c92d84cf137d3e5e05a8a2903b62ae45088af58d020c54a2a858d02b20c547cb4a1195ea2842937c2ad1545494646282ad124d49363938a3b14c6283c50e81db09fa1a04a5387d31a2504dea378137086e196c75d51fd81aa034c5ff4af195e22982861c4cb0a293fe687b828d21853fc630f861d24813e5e6a793ab29c93aa615b8ea89f1f0ab46104ea9855a302a04ec0b5013a3aa276ed1a12ae2487a758ca49055e27d2754c86f10ca58aa746c40f14813436a398ac899a70c6ca034c4b83c6144261dc26b04c601a460d46df90be1b7a57ac2b7187524be57a802a919b24bc46647138e2a1c4ca9693330455304e1568b2a924b49bc28748db855a308a460c2af137d222e09c845a892f1034520409d813a222c38788c10b56180424b8cd32b76304c7239317189624bc15688db1242) (ReplayFast.packedGroup 6 0x50e01e81fd253e050aab2c2610b0216c2ab0c5370b61556e29d95dcaa9f077c0819365068154f629b95feaa77320c64c8a27192e2e7c2ca887c80cb025c032806b0811506e891941b206954de1c4806f250954ce5d98593176144d68ac913508d23f9aa96c04d06c554862e983ba9dcb3bac1e98ee4aa3f1c2c3808632aa1f1c0438486ba8eab078c3aa55058e161c0431b473b8e62146a0a5c5af028b1cbc31c408b81f21cec0454005829600140a254fb8afe16d2a7bc1eb0466015ca73d4fb03f152fe02c86190a96094c2b883970cbd52ce0de928c9a531ca40eb8d289f372c141578b149daf0d4c7cd4c059dae3012a50c4730f69521e1578b7ea187174486145558aba155253bc5db14ed51ce34995c6a8bf1a54ac8545d8d2a5692783c3151e0d4e7e2fd939ea8b71a6ca9054218b1652ca3dcc1f10f710826282820882af05640ab4889911221d2820d0950462410289cd13906325082a17c58529ed50861878c369113222418480432b9530763168c1ca83708d48445411862e0c645734fb7a15a08c482c4f9b8b06151a7c8cfb71f360f6c1f183c91f214cd68ec8fbd07a248220eec1dd2669501e009801b01314fae1ec83c722551e76898914d071a44f212bc2570f3a1f5a7d6c5cf07753e6e7cd83cb07ba472a7cdcf9b078a3eb29eacba3084e2e829e8d1cf27830f9c7d853a7802a007404c538b80d63a5a9b7d06f218208d490d536b9f6248041e891cea6c340ec3da912c97eb40f48af823521252f965f282b5054e2fd29a9c4231785333e2118421081a333a99bc56729614b762c183fb256d494e0e084c49447288c9294f5f9ec20f147af4dcd87c20f9c8964db59b6a109c6e65295854e0ad4605527b854e3002937c31915f5317e62f841118c9494e59c84111685479e0f291e68223037c088524da35e08ec85251fd8b0a0892311c62313493b5e15382b5183130ae76b8c2aa2732e941898b82a2532e9418d8a84a1a72a341578a7e97172dc41578b8a8c4f189c4d250c38b0a4b72840c1d702824cda79fceef049a410a76cc3e307923ea2760cec121a642041198f3e9d833b0476782351db13b061268ec0a0a34684780839f235d188e42d8622a057189c9b3502997120c4c5e2501f811205ea7dac5990b2e33a2366c1db0d99189e42d86269f1f11b49544ed7aad655dca504ecd96ee0abc5d8473b8e7607e23dacd310aba01043da4ec3a01e41f2760d02b0482420275ec5512481095612a8ec11d9a3af411f8ec29d833b0412582311dad3b067608f0284ab3e3c12a823d049240a27c7cf8f203e09048284f8f849a08cc85345558aaa153c8404ef58aa2155c2ae91e29ddb0f1485e4ed3a0ea0f3c8324ec1846a3b4a756d27b0ab6157489c4e8d8c7e190477a4e478c8219a2721d1311c6f458c2398fe49c47012423c966c9c133bb41258ec09c0718fc3344d579dd2424c66cc2332079334689e913107223ba2576caed229931d689e8ee9072e457a62bcb9d081e2e82615cee922be0904849450b89be075c2854bff859e2ffa60ec57b1827157c2da4c0597860abc5bd4c038aa209343a04bff86160c9a5f4c0571c852f965ba82af17452f8e5d1841117392f76774903d049a457a5e7cf01209e08cc8524b67966a2564213895e966b10842118992964f3c94837823321812c9619382cf2abd2bf62078c8a95eb0c4c5544aed9dd20e6c8984aaf9f9a05cc8274a999fee05cc8c4492f83ee24ba445c65711152a4e01e8eac94ef15548304a6f87920f6c89548f794de23dc89a838d227d29be896913b071e4542477c1d711dd28ee1888b2e9447108c2068b4e943b06146994a1983aa239a454ca191151286e33f94548e8b155c3a24a19863629ba505c31306362ac2503c4271965274e387858302d658ba4e8d253195927365a08e0518c521e6701887906362aba4e4c1db03aa29c24e1cc2906222afa4d2c72b068925067be913107a2450a313c72b0c4d24ce12c92e2924330d420d8c2a91ef0e4c1cc912882ef076c0bb48dd98aa0c4457c4755a7a21d5246dd11f22be1a8c8b148d5828238da466c31b062623723c9c1e30e5a14443c993608c471cac31148cb8e56188c42d936691931bcc19948bb863e56ec6ab48b185aa013a456c279018e0a22455c1e303b6075453b413789a204da0cdc6cf030a066c37248a9966a0c4453d48a183b6075453d489d853209823e7c86d0f9e4efa44dd42b09dd21e67018c56907f062cb2f47ff8af23362228c45109e51eee1e891968ec70e447ca46d3856e3e3a24bc8c1139d02d60f080b484ff138438f945c83131d8c7e141378e4206249b5949e816b030426f9352813b02d409b809d055a29b204ec8c90da604dc05a926f0f761b3c30087ff01aa13f4576871b0e1e074c0c28497063e4fe443b809d0bb620fa04ec70f063e56ec04e88c90d0a0a2413f95c52c79125e93787bb0d9e18043ff84fd0e3617ac24b85db10f2529c340894090f349bc38d8877107f13a437247ff855a2a623ddc2ad1529125e5498634816b02d409b89a1137638e44dc88c9092e18044d684fd0e36269444d889d0bfe17f42f5870f0d0a0c7c2a395912bc626a40a989b1030a1b3c41f4497816a232430089ad09fa26e438d85eb134e35ac3408d130fa6529c4d44137826e232424b8c130f76176c0ec86850c02)) (q (ReplayFast.packedGroup 6 0x1c14398873314b22fc464e8c8712aa329c655844d080e10242f0837f0b62151c2e58e8897e305c427e84f9118616c42bf840908463322461c1ff1cf120ce60a8d9902e213e428a934f0a36132c52c81bf167e338c30092850812109427a864f06ae13e427d88c3149a12641bf88330e2d2cfe27e84f9035e1bc46438b3f1456180406092851a662184156934917e1202e60a8e8309f2324c40584f10a29338e27e84f9084a28e252cca592cbe329a52cc42508462962649c1e509e2145a405c7310e66202cb398c930862342a649cce3192536660de851b0e663662685cd090cc2342ab39ca4514b6198452e4d9989fa13e46cc8423190e0384b2fc42b1455366627e84f91992329c070842514b1305627e84f909ee331c6529665182a13e427b84fb19de366424c84fd198e0dfc652898f06ae05c47419285084610946818a572cbe151c2e596411c524a5cb38d4b1022959be1b08e28acbf13e427b8ca509f633bc27a844d0ca659bc67083611a0a0d6c397965eacdf13e427b84fb19de113467086611a0d305627c84f709fa331c300860d1a0630541578de49b3313dc27c8ca509fa331cb378d99081159be27b84f909fa5994663566ba50a5996070842514ad36663008d98a7ef071c25344058806101438593f6a8071304261870b280559860b88360acbf347438b524b92b210944624e5589fa13ec9254e4d948610ac66e4d7f879238ca6afc3d908ce0f741e284731caa357c6bf8e231c9937a66468661191d123e247840299c729142188ce29b971b5436b85469b77372c6dd828d1bd1591618d8d958df606a40d986f11b293906720838d1c5d57160708408a9ff01341b4524b9972330c3308cc49ca313f427d84f7197e327c211842519ee3f145274df394aa19845294c91992210945214de1994a36662118d029a8f02dc1e048118e1e0fec253480b992632ac3308ca88fcb0e6c6a34435966a2562106c57d0d26151a0ffc20d07b638a4ae287e502e210d41cf81fe886b083430b81711d0613f427b83c91cd639449a28d8908d61104408880b086a0f8c0778d671027012c40947e5841a0f6c0b88e2907be0f8c7398d6708ea492a106c20d0fca36626d5c4fd09f613dc6618cbf1b4f1cc428a4d9982e24a5c6b347e5841a1f940b894b08fcb083474183e11b32117c6a08e731b5611d42c787e51cd5366610693751cf936162388d88901b172c2a347e5a9fe1102106c20d1c5239f4741854d078a39441ee83d91ace02bc3f2880d08e615341e28e51015e1f942e58e7329c636146d38de10092032c0779644901b20346f98dae901b172ca718df31b4d1f962a684fd09ee119c3f28441005a01044088d991016187c40680caac630a2ca7a480d81de10d2106c17107320e7c71481ffa96235020b8ce83041a159c4068e7d0ac639e41cf817103fe39ac23a95c483ff4f9c6a041718a9205c431f836308be36ac22095c5102e203c240879110ba07fc6c455c587be39ca0ffc03d03fd2036106880d2cbd37be39795c4901b15246f796311bca185c0258dab048e203427e84f7086a0f2407788131ca158c62b38e7c9bdf36ac6b385672c620f8c6f7565f841a158c73c563189fa13dc30f8d9101fa58c2b22c4fd09ee187c1238435101b20340fd420d9c520834b22565787b23a1ab22c3d91ce508366d58e832c8a0f741e2854900821f94297852d1be611cc6b3820d1b0b35fca718d84841b117c2368e731cd6083472847e588ce0d743f2844189f213ec31f8440ac8b59146dfce29073239e20ffcdbf03fd593e0878e3aac9b02bc0155645ac8a38a2b23c0ad005559162af964187b639f2b1cc0a9015e4a12b1bc45f06c558d6097802aac671ccc28a46318e6618c2b18c435101b20343c542c38c8a0b0a2bbc55d0aed58ae017808c8a1f1ca4287535983c64d62b11c3350d221c5a9ccc5e527315886301814a90c302e443056178c0618e431b857f2bee4d248b685cd01720f042818603066e499c98786512bc6193c34986d50cb1585624d8e3a97eb01d45fa56118b52168c2a3524fa49e08aa5fac58b070d1ab63568bf4ac1f1a5c252560d8a6a14b42db53ff830a4efc9ff949aa96f156ca5b5423830a508c9df560b81ce08a2b04d28b01c60efa327c6530c9e1c5ab03c56724f157fe6ac928b01c7038c94355f988ea4dd2afbcd6f0afe57fc03a928cabe7160411455eb8d9e4efc93186e2abc719243238716abbb096c98c541ba8620cba707c72f0d89382e7078e0b03994fbe9ae873327de506aaeac55f0b615746346868b0a8d57261a281b10fae1db4a1455c78be64bf2a3fc1df28fd571634786baa8ff51fc08455c3856e2692adec6010e6618e2ad6c15b0cfe1c9c1a287d70eda206c43588e928de11ac353542983b250a23b7c76f1349144639485108df31be4314451183c210cc28855a780460f02ad2c49b2b2f01cc1c455918d1e1292a0dc0df1c354106774915f073a44c25bed58116fa0ab44f34eb19d523ac211fd41b2082092c11f901caa6754cc5cf55878b0e1c5aac2cf130b61560eab285b896a316041304abda3be2d4479c497592ea2af2ac0c2b7055e2752abfc35f05461834b17557b8e621462abbd4a300564ca403482a2aae327a415b8bc8a14f08bc12190a6812f005400e8096aad7077c815406f80de0e1294fc1df0685) (q (ReplayFast.packedGroup 6 0x1c3caca86050c1207fc2a3483382e215942b4849d9a0239641e28e3288831c3c64e8b4a83ff1804387845f002a0da40ff934f0a36184c0dd860f094a0fec7c841ff8c0213dc21a41719d0605c4220849d03fe145428d84eb037a230c45f8ae106c24a14300860f106522fe461849d03fe146c0df81bd0376110428a84eb269e272c0b884f519be22f645f88bd16a635043878e351aa311542514d419b961c5c9428693076a151a66fc8c3093a07fc220851509d6132c21584251676326c51ac6f7035e1bc4a4d877b11021b942ed928f192d230e24e844103fe1454275934f09fa230c51a84251905230e66f8e83093a07fc9a784fd1a82230c2128de89a8312740ff851b037e110428a84eb139605c427a868f192637bc25a8361256220ca66fc49d03fe146c0df84410a2a13ac9a789cb02e23a0c27e84f51a821a3c64984b50e2e183c1b088339d0605c4220849d03fe14544198cde9a83230c2158d50906712cc41993451a81354666b866119a934061e483db1c41230e5208661147d07fe220849d13961c0c68088c30e661cc40ff8e8309fa35446af8de91cf2347c9728e189abf320c2118cba9aa3110424e89cb0e065984680c4eb2856330e0dd8516918705c422089cb0e0656545a9849d0e661cc44614b538a6e14ec1bf8d94946f354464d48c38b62230a4e5c49d02e213f427d89cb146e1c1439887331986340467e842b0bc22d4c5294a37893a13f427d934f1abe28dc2128c849abf1274220851509d64d3c27d8c91093a146c0de84410a2a13ac0b88e8306c220cc94286050c0217a466fcd5f1afe38824e5c49d088205c474184fd09f637cc4e5866119be146c0de8cc515c24a1266fce83139619846f9849d088205c427e84fb0e6633146c4840715c3361441949cb893a110427e84fb139632e427585150a2e1ccc0f28cc1085628da4e5c49d088205c457084eb0a2a145ca02873303ca535c27d89cb084a10ac65049cb89f6295452889cb0bc213a47434ae1893a37cc0b884fb15c21ccc66e8cdf085617845218b53880e535c73e4ae189f606bc0d486f10a2a4d3c2658a4316a60304570831b2b3d37ce34f849d08823a0c27d87050a2a4d3c2758e550c0239346c4c69f0cc237cc67fc42b19fd361622f8369009a361473984b31a8336242358e6a8317062c01548339c52119c2368e6b096639ca24ec17109fa13dc24e8c891066347ca588e3d072a35026f2c4551c6120ce6f288329c631a4c0b54de583fe412a419c4f709fa12746448171070e4adc718449d888205c474184f509ee12741ab8e51089611544198959192a38d46ca849906fe372c2a383b5250a072c0708717145a3794928c42b1959379627b872f196219846574d959c6a100c20483b5038e583c2a34833893a1104728844b02e220cc1b08d1f9c520e3471e4833893a1104728845508960d5c0b884f706fe347c1da83611066151a68fce51093a1104225817106c2230c8b68e5106fe127424c844106ae05c427a84f71a3e38a41cd8d41276e4a14070948d2b4e37949288dcb1b2a1c5aad3c72f0b5e1c5c04b8dcaa91b13dc4bb8de4a76f1c1430095df2b62097c35f4e898afe538470c4e5189f613dc64f81ff1ca112760ff84fb09ee127464f8e519ca23a24825c57f1cf13a260b8838929c238c600792791c3338a41cd8d409b3307040e38e31099112762208b4b093a1c3c64ec70b07f65234251449d96960dfc1a9844102e213dc64e81c7250a127425c8dcb002a256493c8487106726041ad8e28893b07fc73c8b4b193a127427a81c90e2e11040e39285076e059c1c0837f06a64aac0b88e8309ee36640158e19159a30cc744904b0b6232b435c8cb129ae0c44419504b8e5e32bc6588661192a053c2464e8989ee4a5ca589387168228b40608d669c3305c427a81c90e2e07fc0d484f71c324a5ca5893871d0a1cbc2128a6111ce283a70cc1711b2a1cbc2da93a51d0936560b88d950b6136660b884f7002a10d493c8d958c5e342eb208e28993b2d2c22084a30e12314494288c3169605c42518441076a1a3c1a992ab03fe13dc1068995127606a44734c5183860ff42644b4b8942127c0e3870f0811202e27c84f709fa331c30095b11cf11106741817110162d2c27c84f7193a07fc27d8cef255631442208d051a1613bc2454d0b89f213dc09e8af3062a365242ec3152095110627b8b4b09f213ec677880b02e21a3c2518441027a123427b84f9194a4a5ca588425270e295a220c80b0d3e117c0b88e831cd6362431f8441101e21741b28e290ab2199a64ec4f909ee3384735846708d638a4a7f8d8896972d2c526c4fb09f229343998cf108463272526c4f909f64d3c5264c938e761a3caeb4b4b90161bdc27e84f903521bc45a584a30376145c39d851b09961ccc6498ad719963334664831b0bc2338e9db834099272d2c40584a30376146c39987050e76071c24f81ff02e213e41bf928514b216c4a6b8e8919264a5ca5891e6992707fc1ed8e2e96971c0c387868f0a2a4d3c28d84cb037a324c9428b4a9927202c381851b037612841a9934f0d2e1a4c387817109f22fc42e5863714b12d2e27e84f9035e06a43788b4b14722b5c665831b293630569d4834097e3569c2a34a4d949a109464e48338bc23862405c80b182a36641ab81ff02e213f427c84fb1066) (ReplayFast.packedGroup 6 0x6a43788aeb07fe163435288710fba4b9a1ffc1710cb61bec0d486f11cf21a9c30f8d16862b06cc25e87330e6207fc0b8864b0a5e14dc38184a3255616c40dd851709960ffc18a89cb1b7d0c560b8865b0df61bdc27c86f11952329c6558c3115960c543538e7910d2185c36f44bd89ee07fc27c81b30e0a05c432584fb19de329429e842514ae0384942884d0e06572c25141ff82e2192c0d987050e020fec0ff83ff1acd123e26281b90a2d0ffe337817083ff05c433781ff09e50fee2018c51250907fe0ff81b3099614bc29e8705035e1bc427d87330bd20feca1b840901c22b7c1ff8b3d16be2944202c0c11a650ffe67f8a5487f706cc0b8851303fe192c29b87070e0a1c0427a8c51250a12ecacb81cc83ff06cc0b8864b0a5e1c14380870303fe314494284f30e66535c0b889cb1a1507fe9fb8408836705c40ff88bd13120ffc0d9864b0c8e0fec2028d99094510160b8852f09f213d427b8ce1194a11fc3358ae11b7e163440543fb82e206cc325898909ea2b841fd8b4a836705c40d98811117a07fc27b8677192906ce4c48405091e0ffc45e81ff02e213d40d986f109ee12f44c0847f27e224ec4ac8e1900f223ac18893a2891f0d5c1aa8353091d12f671a8b531b2a372c2a383b5250a072c6af8716880b0ffc4c488bd03fe05c427c84f509ee2644670898f08ee11fc5a5837f194a36fc4088e350a8e101438487110d1e5614947880d2cd5101625181c703924a142e9871687ff262445e817109f213d427b83ff131e101425e837f07f63294570880d193920460b88569102112f64c48171097a192c5a544bd89f222f427b83ff1322263c4c481ff19c212f471a8409038e10140b88b4b2c1e11ec4068d00897b05c427c84f70ad215841c08ca4880b22f41ff84f903fe13dc67081710cde22f41ff883309ee13e44c789911c6a13dc1ff88bd09f259ac65243ff931222f40ff817109ee0ffca01840506ae192c225849906fe260464a8955097a4a124aac1710c0a3b5c66f88118ac236fa1ffc989117a07fc0b884f509ee20440e181cb07fe0ff4af184bd0e121a5c262844b13023502408c3b5131222f40b884f712aa2044384870b0c92290c0fa81f3086a492c4cc935d124e240c2748dba94870d540b88547101a15a468e481189ea05c44c4881112aa0ed41aa8a451486348c2a34a43917a07fc27b80150a66290a522c4f502e226244088955117a07fc27b8565101a0054521c98124f2290a408c64b098a07040e288112bc5290e4c4817109ea112c26281c1038a2044af187170d1e122409e8a430aca3402521c98912aa0ed41aa88bd09ee151c4ac89951b7e1634b2288ea931322f427d84f719f622f427b84fb13122d7251acdcb0a8e0ed4263498982e226240ff88bd14570b5c17082dd09f613dc66d867519f213a46c68e131b5e37f418d8319293a00f409092ea931305c445e81ff09ee13ec66d8a2b0cde2d7467d847f0996262432d86f7035e06a437886e311021deca4d819d149e0f741f183cb1f8a49fc7198e210afe2032515c8bd09f613dc506ccf70846327a45ec515117a28342758a4c941b22f40ff84fb141a4d3c5214a0d89f607fc45e80ef192122f645e80ef0a2a132c27c851b037a283451584eb167e2962515ca0d117a145426581ff1676326c2158a34941b109445ec51502e213e445e847708fe13ac955934f141a26cc51583111b7e38647518e0c917b07fc0b884f909ea146c9a781bb037a06fc52288bd0ad215846df8a2695d713e427d831b15d5208e1898822917f22fc73e4b3d8bc239f20ffc1ff08be05c44e581710cb61bdc0d781a90de213ec69b8b3d1592340c6514d379a3e3a246df44018afe53820ffc4f709f2100469b8ca5080207fc69b84f909ee599269bc1ff037a146a3f2cd370fca38ba200c1ff037a146c0ff81cb09ea05c420095e301c213dc25e8d5f08060d5492588c31b292a061a28a810d4935061aa81711a8236526b3c1711ce60f641f08e291ace15a499f4d7fa4a228b26afc7090932314225ec0e10396071c27a8717097a0d4c1bf83fd09ee492c4198dca897b129c25e8402880307fc0e3870f0802129269bc399073e34da6a0c80d1a4715a4680cd011a45347627a8d011a3a1c5c25c8d239c560f6c7434d1d9a3a0f6c6914d0389ce4ff44134d0187b20f7c7194cdf8ad20da400a854692d3158433c49558c120dfc20443819c820e641c98e1c83ff05c427c84f703fe25a438786010702192c25181bb0a3637821c0c70f2b2a181422f81712a8e0e041fd89550ad20da400a8ed692ab25544198e3492d307fc0b884f5250a1024570837f12d2176c27c8cdf269e4a3c52c4cdf8bb613e427b8ca5193b108c9478d0292ab13e427b801512aa263c70c934f0129272e2b4836092d30d540b88e7d0aca172c5f8480d86aa159440641ff88be05c427a84f703fe4a142048355076a0dfc4618361139639f45708547261e07cc15289691b8236dc64e8927051a375264ec5150966324c69d49698dee06a427b835b07b225649a7891b116625a415693ba95c3578c3258ae09397230c1ed89ca95c3191c0e484a29397117cb3748c382e215a4220ce2902e21594b2041ff82e213dc300844103fe15a42b28561106612cc1fd85151a3e32b445f96571c6522fe1ed86171c5d07fe0b884410c96)))) (q (q (ReplayFast.packedGroup 6 0x4a1c136871f15022b049df87cd0f8a1dec43b8e0507c6527a450c8a11606296445085db0c421ccc31b4a518ca20b32450c8a11372077c581872114f64c4c528946891434fbc57f862101be4a1c1368ac1160629ec52893bf24c62162310cb030c062bfc3068add0bd617842088621151e0ad4450902a8c4329ec450860315fe183456e84e9082217843108ac090ff14bc2f446218c1a2b743018aff0e5613f42f5949f10ee21fc44187c5294e21543ee947b0c420554175858d061a5564559441f856e107c81546838f8a13843678185277e529ca4f889121f21a0c34387a4950309b43e78ac094b3178457f4a5589223c6c2464a51960613a453d4a4f88fe4ef237cce051581069eaa88afe82170114b1a4105820a069c08546ab8e461f5c3ec886b10aa1be43554a4d949a2be42088ad8949b103c6b84a45807e34ac11c8d9694871c840c384d51a6528e634a82c9061528ae9b481852865283611e82410d5502d621480b490b31c749a045118d221b0a158c2b10be61ca4288843310b1271e102944c9333076c98a42c3824e0b0a4c8c55103f5263e4c792f920c9263e1e583dd20a926262e583c09303076cad64649854e1922401c4170be2200a4b8c5a70b5a151a3ddc7bb1f0e3e2c1e28f888f771eec8c383cb23091eee1ee87ba92df14ec29985b092ab2044b0f48e387ba0fa483a48c38a9e156491d48bfa5960f8c1ed8f94917b0c5c57f486990d23b6490083d71f6121a690e8fc107964832419c5350a5a16ca408c5410a6617a2405c53f0a6217a23f2c52b07111f2e29a852d0b611ea619b87330c061c5a37ec691060d1bee16383028def158c99746f18e4e056c94895888dc74c5c31946b58e5e18da33bd01523ba11a4917467183b6077c4da466b8bf64dfa324c30f040a4222323c0f9297d1276146849c8c2f156c6d28e028a1f109c2874523824611ac31f844689f3159ca6b44f58096032a24ec0a10421123e11c8cd88423123c28f851d042209d2247c1fd04ce1e1c291800704e911062a8824d0b1e4f4c6ad426784ce07f21ffc4e103ae50521fdc6710cd6151a18ac3370c161c5a14ad3170c7106d60eb935e835f0b5c95e41a98afe0e0a0b8c1b502e206bc0d482950ad2145c28a81b90e62191c325847b0cf10a560d78171036a06a427589ca835306bc0b881a9036711fc4e541af836613f427c83fb035e321a0d4c4fd036613e40da81710cb61bdc0d486f10a2e14540f28ad70e621ccc51c8ccb1992333415b831b052a0d120d7c441036a0fec0d981710dee13f40d781a90de213ec18a85370cee2ce40d981710cb61bdc27e81af03521bc41ff844b1906323c6818ac487ff06d40d981710cb61bdc27e81af03521bc427d8cc515aa340c65c84eb0a2a36ac399831b07fe330214ac2951ac50c560da81b302e21bdc27e81af03521bc427d83150c92192c24e8b4909ea13ac24744f5998a32e432d86e2893b06cc6f24315836a06cc0b8865b0dee13f40d781a90de213ec33b831512e225f447f88e30896340c4b7431589f61bc40d481af09fa1bdc0b881b3036a19dc1ab86170372372c2a3849d09d60c54680449d89f61bc40d481af09fa1bdc0b881b3036a19dc30b81bf0cb613d433c87310a2a12cc35a849d0b8e1c5c3478cb9198a1b8e6818ad48d6b06d439881e5037e06cc27e84f509f62d244e3868f08561c5c2fe8b4e8cef185c0dc865b0c8e13ac33c8c931972331456a8d031691191e26287010a29185e28b873b09d619e20c5c18d03150e06021964c836b13dc27e81b319120fec1c084f7036613f464481b509f632fc27c8cc702e2112c23f925529624a5c9c380d7281a50aa1fdc1b31c3236fc9728d1e8703272c0b843159b96203426341ffa8021b8a0dac1710ac215a429581b309fa13dc6448381256e1f920d9c171036615942b08635036620440b885610aca15a418a84f7117e32b20d9c1b30e06185caca8315036a07fc38284f716a60fec21a8547076a4a140708e851afd0fee0d987030c2e56540da8b53062a07fc382870102e206a427b872f0c8e112c9f8942b07f607041da84c50a8e11fc4ca8959127636fc2c688e68c2f230c27d831509ee07fc0d981710c2e2834323c72f0cf1185e0b8831509f613dc30b8cfb08be28ac5ae461789f60c5427b817108fe34dc64f43ff852a358c6894315836a06cc399870102e20c5427594050a2e0ed40dc888d098a11ec680431583661ccc39881ff02e219e42b481711a86342a0dac1b30e0605c427c81b50d3e185c18686470e661ad4526867707fe0c546df8e1928b61b7e12e85b88d6b06d434f81ff02e219e430b81b509f2204433bc31b1595191e27b84f9036a185c18d8af28c2f06d430b88710fba06a4689461782e2196c37d86f10d4d0ffe23d847f1986128a14ac1710cb61bec0d486f10c2e187454041b583660a540da83fe852b06cc27c84f71a0a1cbc6f041b5861a191c37e86f709f206bc0da87310e66342457b8311062e314c5df92bd28b60aec101821518ee305c19882af0f961ea414a464789f213ec27b8cef0e6233ca1ffc3ff036605c427c84f71a0a1ad470643ff836613e4398873307fe342225ec1e50a2d0ffe2118ca8862b0c6c1898aac83ff06cc25e87330e6207fc18a83fe8a271b8c9da8d1287ff13ec27c8cf119e633d40b8865b0df6) (q (ReplayFast.packedGroup 6 0x26c629888925ca4d24a0493470afe53842dc8321257a0aec136858d00f20dac59e87c9056a22ac19688ab15f2344463c8b65062e3552196cb3718fe2c045b68185065a4d3259bcd4114f22cdc9a686cf2835350638f84e1268620ac41b87c50fba4efc9a68abe8f9322ac3e48bc3162a2f2ca2184e10f9a1d949924b959a8218743e747c98f922d245d38b091722350430e95e48f932e845ca8bc716264efc3e487f108460e8a629c889066e35ec035835301360264ac79449274e037c0238d9517ea162ca179265269224f45df8c5306420a0c16e87350ad61c5c6e58aff2509314e444809b01be55fc0358d9524ca05b45fa93490132011c95e827b18a60a0ca304d999d0a4f526cad4091d2e0a8a44dc89b09e534de33986c09113222404d4c7d855a2dd25c5c6370c7215fc98d4b25977e0c22444c06b0132011ca24958f1a6e50846cc88890e8e2c94a2d88751ab21eea444cb8b1a6e36946ca942118fa362431c8703111236bc2108ba71b6341fc5844dafa84234dc63e8d891b2a18e438188890e3201acac787f3039e4d5c5c54889861a222263ecb8b1a6e369463e4d99971634dc6d28d950c6a31f65f290d318fa36625dfc5870d3653825c5c06b274e563c6ca8d37284201e41b583531b4a2efc3a38387164a14ac29b945b10ea36bc6d890d31b3255cc5c54db18e660a526d7c875178a2a2cab98b88977f24f45e28a8b0636076c5df8bb7164a5394a2d815917112c96193869b1649106e20d8b9c9b57473c90f8473200936966ca8cda9b33521c5e44d959a6e01ac2bf960d26362a0404c4d9189c2075c97b4d8d8b0e1a3ca704ca9995253c49264d87a8920efa66dd4210d59336625a86d8999b336c66c83d11b0e08bc6664d879ee6091c7ab43a18fe20d6c1d04d379a6e1cbc6c48d870c713626300938a9b0f1cbc03583530afe4b94a7080e10c024a3c5a985cb0e5e563c9d395cb022e58445a581bf0ca61be269bc06b013234dca7d852d0abe2a0269bc06b1b0e02640238045021e2f9459e9421180a10849b78f9b09be34dc9b592190b9622346784d8780d6361408b80e1070e14ac29a8cc5296217a47c84d8580d6563a6bfc5c70b921c5a64fcc9f27a20f847ca4d71a0fe26f26b3c8a3055a242a6b2c42b08222772165c30506120b2cae54d23856a348a6b1c2b314cd357e97a85470b9a4a1a694cd291519356e5ab8ce520fe33aa6a2c5c70b9a4d8a6a0c71f09c24cca69fc299051134aea0491ff1a5534de45f921c9a17273c1568b288a07059c28181331a16146a699c68902b64a9c9c94d2ba5160a7a694c2b3136d348e4d182b7151934862278d1f82ce2d2a1dcc0e50771155677a855520be152c82e4d1d9a3a187ca384d1da3a618748f14d17a0f21a8c83e4d0b8e06128a684d571056a0acc5324d0594920acc5d84d01a8124a2a67fcfbb08ce3f0a67dc5731b6133e61be93d31b2133de0fa806b06a6010cb234009851a1704725800904e933d625984ee99e70a9c15989f499e313cc2778cef89661232670d44509e5337e41f84ee99b7336c810823b20b9336e123822f215d336666c8247045e42ea66cd06b0476408a581c53d1605333611d8f6499970ad415382b313f9331e16392bc998b038406d83be9987429414690ea997f46941e2919c997319041624c5386a607cc2c58c5324c932a612390a699230f141e7921c991332446444c9f87b24f02406c64b10193276301809c99230f141e88fb0991348041ee8fa898ef1c0c387863887730ee49424c53a8be151a628c55d0efd305e128824320f12efe0ad92a729112d7e398868f0d852d7606f82a296a70384300928496971a3c2514b49885a4f0ca9f4b3f8e7e06f494285cb251d2cf6398934e96731a6caaf4b0384f6221a57fc3c115ee3512323c02f0c8d12e62e984b907812bee2d495d095ef21849a483bc95e714dc29785b095d712e4a904ae1808a01a412e809895b31204a964ad78246348256ac4b308b52b2e10a82a295834d94082476183a603043b04ab3884e34a2556c311055e189a540c01100864df253dc31127bd296690d825f23412286126952a8c2f0ad415b89ea893b48cc30c9234838b071424e8df929b61c3445084c51ce206fc38385191cd200fc0e481cb0e220b5c16a82cf1b523a046c38e0b0d7e156c01e8463024608c430b94c11bea1354270831b1a09228624e8df929b639a401f81c9039606fc0e288a11d0218fc16a82cf1b52361c705855b007a11ac091823103fa53043c6884f2991228624e8df91142389c19a864d059a004c527449d9b5200fc0df81c50392072c24e82db1c1608c417382e11d02156c4508e27009a07ec3c3811b1bfe049c734847d2cd9127653d8d651b0e36a401e88a11c4e00fc54080471a7e015c1198a59007e0a0c6e3849d1bc52a064508e272c0e29ec52cce7b14b20a2253dcda91b0e00f44508e27007e072c0df82810096371c1438de31cf608bc14694270b821e1c003927104ea002404f8e4b019639dc7868118914329ec4508e7b050e359253dc3dd1cbd29661408d65066e54741eb8e4e91430f6c72f432da8620cb237cc50327b1188629b852f0b6d107658188a115f629644dc8a7b09c218840758add083a21b4416877526261be2310c4e10c424a1c13693ff1581296653d8b0311422bec270862101be) (ReplayFast.packedGroup 6 0x14e66918d288a6310ac20889ac8a4b157c2f445218c7e52d4a8d451f872e460a255c4d70f3d1226396875489073bf41c78f0288930e441ce9194887b1cbc2d786bc88731a44184441f8e3e4d0a1d8c6cb0d9220e21d3c68106261a9a1bad49f25da4c921b9c0c11f250dc6233921686df3c2c78c838f1e750d5e64e863282bb15340ae885686ab037c5654353854e4c421a8c31b2a150d1e2f8841e85b30f1488c42ab8e560abc31441b988561d820dac3a72535029ea18947a8147028c1218237204d028e81e8231212500de2ae951a80531a441824025806e531a00bd2d321490036006843d002d007e806838d073247e200bc00d004a0d4c1aa91eb071a4802006c00d003e117c014801702a100361a8905903d60d5c8eb8355238e0d4c8de8025068e31ec7fb8123014e477405181b5001a147c29382010f0e203c2448736836b150c00f845f1b5e0d4405391dd1a762db41ab91d70a6214fc21c81b512e635ec2f441b586a20d541d391c6801b07ac0da837106da003439b88170f0e06e20dac1eb076606d43fc87f506ea1e4494081b98a421122051c35106aa028c8e341b5801a1fe41d940a7803e36bc22f85430a6219e4012835106aa471c1ab91d720b2007c63d8daf068e2db4053848f0c8a0b5c8b840a786a20d4c8de81b506de0dcc2bc857112e642b48ed8bbf05b1007e1a884ab23be0aac15d9059037200940da85430762155c2a891dd23b6007c2418ae11a7642b416f86af23120c141738938803f0d440f581b5003e005c63d8ff7014e1e1ca4e822d0131029e1ab835123ae049c3228355238e0d4c8de8347101e11141ba87370147029c05190ef050a3e521d8c35706a2475c15581270c8a41640f58355238e0d4c8de8025068e149463d82010f0e203c692844506e60dd41d887848a4b0d4425582e123bd12ae1ab835123ae0aac82c8355238e0d4c8de8025036a0d1c2ad84ab1fee14948c4853903f6092c7db8ae123b514e61ab835123ae19140da87870f1a046c42782c30dde0b9c8ed8ae1215914961a88353237a06d400f80170132097c8ed8393239d13060f584c085570d441a3802506a646f41aa91c706ae475c82c917105ae477c25582aa898300e405193ca895718fc2ad81eb007a353409187870f22203c222844706e60dd43c183b187621cda247c1eb0aae16fca35820089130dd422441b9891e0d441aa83570a4a471c8eb84ab0a7206e424382e1091106e61aa835712fe502c260898703721c0428c89008a730d5c1a891d708c611948ef82e11fed14961aa83cd07b24802247c02506a20d4c8ec91f7071a486221fcc8926d6471c1e58f94887716848c44339a66a14948e383d51f290b6612e9326804b0b641aa8c89004a005c065835306aa598c21e89512402104421d8338887b0d54644828719210b661a88355238e0b641e491ce85b30d441aa91c723ba202c4b6828711fa251c7ca81d509d2030436783cb116e4bdca49895a836b0d441a9952f03690aae16a8ff6836b123c45b88fd055602f44a3818505b2524c4ad872d09be06d216cc43d06a2258c4b6880b0bc24772155c8fd091e22dc44c8351087a3c241a991bd00b20d5c8eb8355238e0b641a38f9501ae4e1c01783d7079602fc25091dd12a614e41d3843f12a21cdc5df8fc50ea624744b182ab2c5514e61aa835712ae1324363896d1016524c6c8895a891f0d4421e8f0905b2009400b80ef01f2032c7ca443d887a123c4a34525879a0f9c7d4448f887a23f4012801706aa149424785390195177638f95548a4b1494116843d05b2009400b83570a7222dc06580f91ec63eec2ae877f08d233fc1708f508a73061421e82d906aa14e448e82af12c6524c5a9895b0672254439684df189617ec06c81b510560f449ee4539887a2efc4a8852506a20d5429c935d12c6045420882872c4914e6077822d087a0d441aa828305021f24a20855d0e71149621e82d9122236fc15982b5264e22dc4b1935d05020452247cf2107a23a6a21ec35306a254ba21dd49312c50b6681e8ee906a20d4c668848f045a44c401a913d00b20d5c8ab855d0a72447c2ee8fe50f660b9468c895305b2458c2338c5085b30d44898855d06ae455c62881fd05b210ec21e87870a4a443a3d9c93706221eca29cc35122621574774835319a2123c116913d00b20d5c8ab830d064a0c7c3a08c5112ce24dc470846708d21c9c0ef9562891f007c2988539122240f4247824d0492424c8af911f04520c8498c4dbfa52608bcad7473986a60d541e78f2123d6016401a808d0e721e240fe90669b771c2438086be9b6f03047be4daf86a20d5c6d2d00f23be405c23492309b130854130423f995208fa6bdc35306aa2bfa6a8c2fd0451350605e93c693070f3c90149058d9e3642480c90109ce13844c14901920213644824bbf8c1a0d4c1aa80eb08152db63479594966f48ac8ec8467246d2bfe300840291130e5c8df46e38a5614dc2d186e28f934b6c7b3432d91122cdc1968d89294601ac1a98b6d17ea162c9328bbf02da51243e4939901362d4c6a88afe8f933504444832d0c6a1f2437b806b2b1e355664f92449a8322241968b6d24ca2efc59b816d01364fbc44d4b6d865a2224a0492e516da18d263fd3bf18a750c4a854b6d85062e3259bc35f28121d1a3e4c09b0e5e037cb0b957e865b))) (q (ReplayFast.packedGroup 6 0x227c06584e92c3e1c8445785db293e220c3ee950b061a0254aed420b841622ce45988c70e3a227c20f88af0faa217c2f08af0916722cc399805f0c02227c457863709d2075436793ec9167231426e935b084222ca105c20b012d228e32d82e28417017c45186010296082c21289650e3623ec4a280c109d22872105c0150a6649e401180150196587c7bd85db0182373447c81df0415228e451842b120e23fc4a648a3914607a448380c10e42411a451c1e90be61784ab54097914623cc48a8097121a23fe7ff93ab0fb5025e0f4828b012d22e61c48e4491271cac0f4842b0182411a3b0c68f0d7d1a1e398949080bf1a1c02f8761082623fa3b0c68700be1d84209897c8ec31a1c02f84130d0e07a4156841f0fb61dec4cd89488d0f22e402f840d1165030e22584a0812f0a9c6b3405f83e61d8402f809711464acc05fc6871145017e3b088d11172227c0ea8d3b115e227c0c28721045a224c0f481f30c26587c27485db12324e040cd93331102030c05f828d100e541c812939f00be047c5df476183d20ab43b08d3b803a008c2a08015077e184c04a822d03ee07cc0fa826105b63dec84790db221640ec773914124923f8c02b80a1069a1f7e0908bbe8ec307a41568d3b0e42107c82387db0ebe1f7c0608760900320040da4d3b83e6025c95989149a5f01cc7454d2981824a22691c0e9005534660d8817a908f50848b68bf48757091c2a8803300b203fc42383aa9a0b172c2b3857f24f2003c0088389078208344e892b109f133fe000800b028d111e0918446994b14ec29985b699233cdc8ee839b243931ee8608ed5073642b203bc53b0b0215fc03b802a989b1c9c3d283130d024f22625c70f0e0a1af25f8c47926092efe0f594e696fb13ac28c81bb28552db62c081f30ac21acc94c95e30baa151a581c5832b0d00360068d5e8dc700343714afb801a503a570c00d15f52b2e0068b02821700340854971801a25c21fdc00d07f50e060068380948b00345f84a35801a28d24e8c00d1b950836006820c831700340c54295801a0a524c6c00d2aed261e00695d092ff00349d04973801a4e62497c00d125d22ee00688ba92db0034b214967801a31324b1c00d1c69256e0068eba92af00347524955801a4a824a9c00d290125460069242928f0034a2c474b801a1d2a4a1c00d25e924fe00693969273003498b4887801a221a49bc00d24d524c6006926c925b0034930402b801a00aa2a3c00d0a8d24a6a8593b50dcd038e9458af71f5a038a493c653096a1172492c641296d1e5609086410f290bb60f481f703e6250c4a7890911a2076c59c818501a60cf44c682ed0fb5248e0fb81f3064200a23dcc1210c821ee248fd6151add2476385863886eb1c841ba44ad83ae12b2470c52f11c117760eb85dc92371c8494f41b589a206d248cc721293d0aae2f982aa922f14dc6f24577808215da488c2b52b01242e3968c4a920334bc522467183c619c23d4c1df2b8513fe27f87a88df7059437d43b98c0a0ee20b8c1711bb923f60b88e6091eb003414581e9265123b618d964a895b1c7c25648e18a6e55d20abc1f102ad236666789d0904f074441348cd8636525a45bc7272b4113ee27d9412914f17c4aa6489986365392389c4dd1d7d16162c28712912b1a2cad548918622353a3d2c7272a911df69a492d68e87038494244ab885212aa1a3c8cd068e24fa372c5330a7616d2343c2a703d113f6960850e883f1c8494f8fff113d0d1e188831311d90cc601994f685db13eca0c423d847a409a174c6cf03c613dc0c2886d09c220ac9ac87c50e9e0ba419842cb86560bb417792cc857f077c1a341e983d20af69d881f303ea2e34309895483d323d40ea81e903ee07cc15e82bf083e249c39989310e4224640c282cb0bb60a1ca4f8e1b127a572c43b8883019a247c3e287dd09fa51ec1a0874f061a0ba4181891685970034367872103d223d40ea801d0a6615040f9853b2c3e4a3c31b80bd123e1c3c2f58e0509fa1dcc3ba87c510761f54a3d8341061a0bac1658916883f24c415e88f512321b3c34380bd1c0a1df420f468791ea587c2ed8d910842246a15fc2bd11ea07544538613018224c439089192702176cb0f42bd91ea13a4498420b8d9e4eea0f4c93111ea22dc44c8929123223f446c81d525ce1f5c435872b03ee07cc0f4891716720c8418f8923125a563448541e983aa4b9c3e987c5277e51ec36781850faa217c3ed877b0fae1ef4395889503d20af415f815911c204fc274819d0dca22440508f450f4a1e8c343874304160bca470c1d525ce1f6c3bd88e091fb075497387db0ef607dc171813d11c313a498f48b783ee07cc18688d906360c4445b892c9133226447a48b78052245a44cc1d5125224c432d872b1232061436784e903fe02f44aa46eb884e1ba626f935a883f075c2708837083d031600680e1066a05b434d80c51c76313405581168dcf1ba437586e684ff074413f947a9073340497148178c1a47fa405c58104ba4c223fcc0e102311fd6ac48dd329111ece057938c8f0732c45a084d519491dfe3bf93eb228a0f14899477fa282453c1e6912c8ec3227c4798755810e23ea39cce8d1df2191479846ef83ae137c21489248d97332c5be46c9975e2c3483f8bb48c533de489583e92291150e68282b7056a277a29fc1731dd1) (q (ReplayFast.packedGroup 6 0x30dc2068c409bf704846fd4f69860e3d64381870f24cd3d9e12e863494ef043c53b4f6582d6071c9424f598d2a0c1a7abc76b04c13d165188891140918ee0e3863b05453d064f4808517493cee2ec85469e073c0c1304f31889e1282228c45109dd3c664868915122612b44794f13a63251da785c1c50e2d29de0868129125915662ac855d14ee4212205c0af08153c0e2c088f09dfb23e4327848c8ec73a6c3b18fa29df30f349064ef5859e0b6c09d4ed98e1e1c1435f410b821607b40994ebf8afe583a75dc14d00553a968c491a107363c02751d059071a418a46aca8517422c2446a8b9e9d2f261c35d4e8d808602bc1c089310266128a745c68d04553a1e0e28e869c6b006471a44c389861b62744d2bd06bd2476380891c87c30f841c448238d02208a743c6950e2d3a0e9968e6b866e0a7c943806d1cd53a0603682289cff0c24167830a9b632e9c6d88ba09cfb4e3c5d04e7b82024cb273ccf3723ba0e7491c4e7799be00aa73ac28b03d20cdc38b82a30d2a16241144e7393460c444eb4e7186222e3a736cb1915222f34afa8bc69cd723141144a0393520c4450146ef935e0c4450446978df21a5c2a341ad835a1bba734cdfd271e28b2507c313141d39962398fc29cc32d8c9c14e5f9f4a3e741c88ea08d4748a435192269cb73eac74d4e5993a2576272ac1332605394e572831118891a66239847123b11a5634c86950a8d3436a288d0c9ca30a2c0f4860b0c0e0fec9964e4f8ba61c5a0eec1dd282d3936a4c86c09c9352641714e4182020b8a71ec5cd0a8d38d6010816e9c6704a41714d5da0b23f34237907681db30d46598891159d02c605880ec97b724b44a980ba95432f6c1888aa0829335740a44e31838a0732717d28b1f2138ae34886bc9aa316246a84e29840600fc3288301126a151a712c31118b93886101803f039a24dc4784e1d82de0732294c0410aba091c1c785289c3309649bc484990921e4401b4e13863e53d232fc0570ae6197a5fbca9706362fda708c72f1c1b514c31c4e0b8202312a704c8c50455381609286c10aca261a096c12d005537fea9191529bfb28141898a309b47368ca4e4df99be60c220e5c1bf0396045a20ac42d082937ce381870f0c6d37bea6c82e2834f5544b2c81a691970abc4654de98622310220ac415187d3006600841a9bcb0a9c4fd4de38ab6406a6f0c3131865377649884a092cf07dc4b3892d026207326eac68f02d520561fd88149ba7447c827822f21493736826911b045e428a6e5d5e12299371e4ad86369b8b0ab45bc4dc1846e090c8124daf93e20a9c4ed4c01980a0a9c15a8be5082a300256bd00524263ec490e8ad720dd2d3620b8b4c9b43095c1a24d9b93a2131a6bfc1171ea635ee09d89529aef433483b822f22b935ce28b8515037652526b4cf77225a0f2c8954d679ac218d499e8f0d022935866cf85672ce1357e8d58d4f94de452469dc3c5226d05960b2813a921710b44854065ab8a019220dcd3b1a9e276c5d095c50835353e216841713ca57145d54d3b97462f0c4f384152b8a2eb2697c20d28ad34162af94fa955f2abc12282471e813056275942b0e061462449c4e7112501c6038806d03992efe1ce824d18a12db631f805e960711cc62843ff8d9e0ffa578c6750b5e0c943604aafa08a45a41268ef092db0c7c4b64a518e1e161c3a18386933f2abc765497daac219e24b2c47f25fd253e2ab81fa87c30f84697494b87c22db24a4c3e1160525161f08d04926b0f846bf490987c2294218ac3e1062923fe1f096028c9f0f8432748f987c2578a478c3e1249d237e1f0962291a30f84789465187c219423a5c3e10e9504ce1f08132918f0f84967429b87c20a6a462c3e1260d22ce1f092de915f0f8494c489f87c24ac2094c3e102511c5e1f08716839b0f840e64897861a39b47a38e0891271c6c708488383aa305498f4815930e1afa3cfc06904ba4dda3aac5370a5e16d2344c5790f091a163c4927d06f1192601982331b41184e00883bc8bf318fc6cd43e187c235cc73a416184b605822fbc2e705850e2e2bf838a8af716042da43c39aee0f0a282c039296d14062ad8e46883f164c2cb8b1687c3107c1f08e52883f0f841e383d5079a140420f43e1902a0f82280ce251b3e358220fc41f07be0f4c724441f9cb60f1c73243e18a0214149648e7f07d635a2176c68d0d161c3c4b98654855313743cf42958d0a24e414a86370b4a25ca105c70f0e0a1824302820582021afa0b8c2dd035d052e344955c821313749ac41018ce619b42a340bf855a0acc5bd40978af6158cb17838728e6371202fc12308d2111200ec01d03d2017c15481f703e6025c4a7889711f21c847ff87d3258a02fc49a8649040a0b7416d9087203a4bf484c8fd10ab617e42fb87b8817f07dc0f98b391296237c0ad8083062e4e8a04bc01d03d2017c15480d303be025c48486cf083e1f6c3af87550202042405e961f0bb60f849dd409780be077c00e81e90552184cb0f85db012e1b3c27493ba812f007430981e900be0aa40f980c11eb23da4102823105da23c202fc01d045a02fc45988d0803b0074468801d041607a4069809700be253c48481df030a224c4ce860102e2052c4cf8727253e1f6c0db888302b223c2441c8f106360bb2105c2ad03d1007604b820b03d20ab400e8023002a) (ReplayFast.packedGroup 6 0x26432f95a88d8f367401f465f97b6202c04c85db0c5e3c340e58d6d105e4c6c9b8913911a2360473886c71f5240a432f84211b2120be04c8bdb1ada202c9908f0d105e2d4c7388f530bb635dc48988f3122a243421089049ea72dd45c18ba717422e745848c5701b20ba45c84e719b963702417c5a30396179c2f28d811f8a20bc6c6889e9b97263c1218d689adb2f6c786862f013235b49b887bb1b0351246ac4d778b4618bc2f28d669adb2f6c2f280990b4618bc9d38d6795c20812671c3d723311af639786bc993f17947024bdba0be2f6c31a4c63a236314e88a83dd1ee92f6e08a8aa917b652a499b80990c2221d488f8d81065a38525fece7115212f6e39780991c19256e27284e919cd24ee0ea80dc91d7568c49c445199622b3464a932b168103763908ce2813323ac06e809908a2096c12f933d050e0a0416d82dd061a524c2d79321017a24ec11694930c2203bcae68df3192254bca61894f0f161ebc4ad8cf111362d4c0d4495b845a2bb496882b907be58fa49dccb1159a30cc5a08bf3195e318c3358721112213a41468a1c91d702648ca84508cd732c45a08c530cd5114682f845102291fce6b68f628ddb2b346198f97195d114604c949301ba01e422888eb1276056419288991329114604c82db05ba1142335cb41277e318a228d4930c6a3d4c6b3828317b613cc207cc9f1f7a48641ee91d8878f58349be409981321bb4207949301ba0a049ae8851078e355c48943c7881e1bb4140935d10a20264193872f0fe64a3c99e85a90d6e031ca4980dd0d6a47fc49c82cf121e256c64884511aae409c9684099864e1cbc3f9928f0dda103c99e86b70d620324063949301ba202c972810f021a4e9c04c932128ae18dc033871523fe073416d8bab09e6243c3ce905b0cd6372c1178d77078e42e2487cbf317fa2e82207c3270e5e1fcca45840e8fe70a1c376c115064e1fcc376880b28924c8414493cd2c7a245a3f9c3270dda587c48746ed864e1cbca4985e50bce1bb42d186b10c5a04540e587f31ace51249d38717077e46f64e884ef06711bb619385e70bca524c06e872f237a1bb40f98c2b122546f639785e70bca4e9c376519d8a0e46728d5c931094546762778b63204348cc83b91f711423cca06ec0dd061a417c99e90209e7724e479d505f850e18d206ec0dd20be465612f8114a0bf045482f8634a0d70c349c7505fa66e0c34810c2db05ba34bc730c49109964e0a6c5c50709e62d6c9049237219a41dc8ae910116de40425edc093092212346788ce117b534be5ad9382997b141c2108c5697fb0a9c6af4927924e124206ec0dd064d12d627984b509192ea61e783d723b24cf47de490f8e5e243a554c28326b9245e0e288b2921f417c31946ed930e103e16e86ba81bb0c343f9840f022a031c26b85a90dda17f430191fd23fe0374aad962f1dae245c73040dd822a359c06480c72b9a54bc06e8aa91aae243a554c70b0a0e00ac41f8e608ddb1cbc143863689af1cbc31c870f0e5e4082207c7f3061a01e4a2493a717523c3435b85a925ca202c9908bfd0bfa18b449c91ff197a135c207962489af1c2c3768aa909ad32f62d48d2f2b220324ae54bfd8b4616a418681c5116627447304ba9a74e1cbc8354aa9899656745b147f38e5e2d4c300928f0fe6172c31c9267037e168c358889f273620bea2493a713a20f0226bc4d70ddb1cb40f193430dda362a26bc4dd09ae32f2376c82f0dda2ea41538bfc8ddb1db437694471551460e10a9320a2d346bc8c982131c2a0e5ca588f00a2570aeca3d510b9ade4b949c44fad9f5a516a87cc79f28b610023ffc28d0ffd436e16489388d2f1a5c38b5023857255b40fc4d9d9ba208bc6ce4e8d8e061c1c7464dcd816e0ef26e0cdcd1b82408a6c2cd85223d42ee7999077048a45726abcdbf1aad42be12982471d95429e64f915c9ba7028c6e9508f9c8640f43da91309b0b3c04122904e8fe71fcc7e28d850ff141ae82f8638a0cb0714457506383a24e7219fc727067d417e2fe85ff1cf52c96a108b249b0346bc8278f8d214a15446c08573046a545282ec045280e054276ac24904623b52705c5fd0bfe382a82ac203044a231601f88c4a09714d4426448f869a123a806c31706322b42120c54d04812c4e26e8b129ebf11646d24ee1866a24dc01581cd026a0c2a70ec18b1a8d263e4c78f5f1eb92ede2708b3a97132a2c1888b88970f0c445c34bab8922123425b84ee96f7231c70e466b97122dec5db8bab081a19aa44bc8971dc1260618d89808cf323e433c4b1389d22c4a00fd00d003e46f41c991da9e63059c7984f5f931e3d7a823c15b1131409e2068baaa04740ec84782312235408635d82dd28a538fe0198e3e8cbf2c5c1898b068483090432f501d9b0640721c7d1f523aa0e3c913498b931641ba76dcedb073643ba776d0c71dda42c225dc0af09760ef280ed449126e39fa807c3bf1f213eee795824920e91e4e3c98ba08dc71cbc371948b0c661af42fe81009f6f15a493c49cb8cea272a7d6cbf51e293eae79b923920f622848fd4fa9971e0c4c5e64fa5a07a3ba48af88a12279249e493848c9f4715f434e4f9397ea54ba7c4cc3715a20c4c5534f87a2be0e648984f739f8a2d4c20085cb04191e0e5b18782986f0c4418d8c369ad335a41ee83c51ef131064bd83110636)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1bf209ac135050e0bda540c3e5229d1ede69287b70585243e1228f2485ef0bdc31a4451860e56ec49b430b978a2a2a17bc01704fa01dc09a80c9018e329449b82f70ac24cf4b06828126ba2a046f98f6906160c34a1082db1f8a4a8c487952f1cc21142487d52f121d2a0609a828704fa01dc00b8df3284a563a4cad56f1e691146697845092ff3d640f98302826b04d408a44598992131c23a84f2826b09f4a248459026a01dc00b86352b9631dc2f29337060e0c2c18694211f8a0efc00f8db10f3f4dac4c78d691912091c8ed4459a6ba04d41a9c2830c690bde78985b6826b045409a862f04fa18b45c58fc50bce17942ed95cb1e1a163403b801705ee1e7c61b830b0cf61a5401182dd1ab23c640f481f5061a22ac16d89951b161244265835285ef04d4317827d0c5a2e2c7e285e70bca3c3400b942d294657fc99080df044246f473a413580ee572c00b8df304fa0c2c2c09379170e3c3409a8f9104fa361a09ac27d12fe3f1203bc0770e5e2c940fb80170c6a18dc2d490da80ef01dc13e8fc5002e2c9431a8df3026a0bdca10934904f201d40fb845900ee09f47e28b250c6a1bdc08a897f865a25ee4bd8f8126aa3dea4bdc97b225a0fa48a9497b87c60f7489b44598192251a17bc57f0612516c0b48388826b0bd417b8e7e81af090c774407784fa07dc59280d70192031c00b8937059e37cc18482c7127e03bc22c813512a601dc03a933d2c1a16dc951897f042625ec6af824f1e3d25fe37d8a8b197a5892323ceff048a413204cc09907b20f7c8c74135818e07dc0648937066a04d46fc4459964a18d206bcb2503ee09f400b82cf01ae11649c3897f0c8e4c624bfd60d06121a54323c5631219116606b827d2c1a2c947869449201d035e1678b2504fa005c077948b2a3e25fc06b938706122fd4144889725163e443238f151516467426484c708ea11621dec3bb077a14d400c822692ff2c9413e897f00d250fc486497f802e09f459282cf29160b24a2481f7264225fc54080470a6a14b4144930f1f212ece5d9831b15112c961438b24826b07dc087810d00d204d40e64b25964a572c7e285e7002e07dc2f28695059225cc2c58e7e964b005c6218b250bce07dc2f28695066a18b431786512b9625cc2c08308964b2c9408a4bc5862e49ba545cbc506362a2a671d04d18a2461a62bc24723492c96621827d2892356499b828326ba005cae58b25003e1eec9b58dcb18ad3136799915d04a648ca621c01705ee0bd42f381f70bca1a5473f427d802e0c7c13e4995a8aa2652289c71b0a252fc62648bf11b3509f613e828704fa005c8c18115186e12c4621821d12e6572ca2f4c43a3060454aa18c378bce17943cf95cb06060c240fb869484fb005c13e80c9018e30dc7b38df3188356ec4bf4c3784fa005caed80c9018e37cc4b64135826a24fa37dd1931e020164620427d822a587c00b82890c6a460c3cf85a50b561bec496827d0d2a56642a34b53a2ba3df41ea91428ddb3e3467191b0868f32dc18d8ad2840b4cf41354099a34e461c1f291a2802f026410280172bb60d1c61b8b530dda16ac1308df30192031c8d5945700ea53d449f80df08ae254261bc2050132005c130835f068e02641028c430dda163499e8b53002e09841018c36988346c48c48f01209e464c2ab83910e8130dea97843b186e2b446268aa6802f2d4c10286ed068e4cf406480c7017a310c04c809104ba043c0868df31882005c496810b235531061a382050dda09745a9933d188608b404c861101de10047e2843b1882430490e914d23de473c1e787ff24024a2c87a4b53850e0d1e08a86ed068e0814144961f16a63c347174b53812602442d585a516a63f1498780b9071237cc496845723550d1e10286ed1886026407795cb03960d1c99b825d0b4a4adc116861119f23104860936b229a47bc94587ff21e90d1e10280910b4a3f141c4825d0b56310c04c8d81002f07d40f48347002d3606317862d12e63dcc554c64f0945191e780919323623e348d78647223d1bb637686348f0715a4a5846ed9552179c10280990962310c37680c704c609aca7a94b1125a3f1448e8d8f19be20fc00f87832c3631048d646ed840a0264376826a9adb45a482787b523111bb637685e72962117c1028c430132098ca7a8fc5003e33e4620906f0f6a473a67ccf8d25724622376c5e7040a52c40488c43040a026413184f329ea08ac00f856d0dda2d6c9198fbd243241dc67c915c9887026410285af09620bb409249d38622310a32fcc3306222b32102c2050cbe0a049ae420593a6081443a4bdb879e466a4e9cd6d0cbe274c1408bdb10a208145ed80990c2203bc21d86f7214a447c87587ff23252e168da918b07b6468a543c1350399274e04c8bdb10a2374a325cb8506222a1a102c2051b021cbc6b6928f17b6197c99e85a9013237cc31b85fd0d7e4c04a97955b13a6192c76b497b862e25ea102cd6d0e5e18dc2fe8df317b6168c04c8204960f29ac1888b06840b4e9c102482f8c6e17f44174d818cbe35b45ed933d013210ea6b6c2870cbf197c08a4d67802653e25c3c27b26b924565c38a88905f168c3978d668cbf20bc32f8874846f4a2c1444231807e08c411b8d9692270c5c1878aaa8cbf2f6c32f8f0d0e5e4a3c486ce2f051120be5ed8f0d105d23ce39786be905f) (ReplayFast.packedGroup 6 0x1b240219453131922f6364958f00d6007c04d86c9002e010c6c186ad27aa39f2169c1350d92563c035809b021a005c0218d83274e0b4c3aa88bd0ac21adc738914d1ba636d245ec6c92b1e01ac3ce908e8977010c16ccd8305a7005c16c41358d920b4c25d9297026a1e7e364809b002e16e46cf8213290a22f209ac09b0d9212ec94b852f29324eb46cf82d32b1e01ac00b80431b06501c03c879f0d92026c087944902691e7e18685b9290a1ab43cf8bc917722a345e18ba30e4e108495f44bb85a612ec04d86c9002e16e4ac7806b0086360c62b801f25c63674142843a89770b4c193809b0d92005c2dc958f00d6010c5b88c5685a7026c36480172b1e01ac08780431b06512416993ad097604d628b84eb026912ee2dc82d9a29a457c89e86ad07264f52169c09b0d92005c2dc810f2b1e231c03580431b0623dc6ce8f730a36145c382806509760b4c88a82d922350b4e364958f00d6010c04d810f1b063dcc28d8703002e16e447b8327284a0b4c8474f73802e16e447b85b9229a1ab49ea479f9e2a1e7a489c30d0872244a0a8c1511ec307140944f59866a04c4a0e4f49a1a60ad41538a9e9cef04c40154a87a2c244c41ed914c826304c4543423f847e393e628903495ab39445ae45118e621442419c24718a118a678d853d15a912de25b845c8ba735b41e044c7898e18a22e7c5cf0ba622cc41948e3a0ae238c7b04d879db256da677ccef092135b62e78e4e84a30944121907287a30f448f447478e8e53843048742995344b481d915529423f8a62bc01f17c92cfe18686c09073315c826479f864e53e2364cb3f01361e7c3648047289252c46c1852d10724df260bd14d22c20f8c7be492b982e32a44958f8099530f8c1e48f78982f3dec8a083d722a52de67ba83e322492cfe3cf886892570f2c8a447c99f6248041ea92188f3f4cdc364d4490f923e1c68186c90f3e2f143e48be5182e16d465490d30d8219d478c82e12b7e363a3e4c09b0f9224ac41c8f9092571f2404d8bc51a7e2cfc9b147c981361e7c3648d031eb21eee14193628f3f1b245e294491a061eec144879f26fa2f94a8e853512561f249bc8875117a090ca2d8b788f3f1eec3cf4b3f865a39da3ddc6c91a0616e45e2832d00f21eec5f28c1719522cfc78a88751c29305e6818db326f11eee04d8f7301361b2468185b9178a0cb4a038d83008a0a0c6e58d870f7621fc2b282e31e2a35a46978d6d182e2eca3ddc09b0d9251246819363269247fc3dd8f4926d53c4e0208f12999b137c5a346c9999a1b24a248f87a6fa175e14485d71f213336364879f978a0cb473b82888d93340c36482dd06422f14a03944901363e1c49e8d590f3e52a42da8ccc9d9b108c2068bac999b1cc466686bb0d1e3b323cfc2dd06421e7a7c3cd03061a2f147c38be5180a10847cdcd8f09be4d627c3cd030d920b74190809b0f3f351406f85e90a4a14ac984932d05451b2604d94490f3e356449e830d178a340c16e82db14aa0a0c9a486c8967f2de45468b3f17913dde27486cf12752de61578b7f14fe2de4af78b809d9b0b6c43f8d69260636947664f7385064b8a3cfc09b1a062f1419685b9003e2f9406f8e1b26d61e7c9ea4f718dea4eea7acc5c71eb13db6a6b8940955b325c5638bed155a30b27b4c8f7211d3d9e279943b09dd3d6660e8ab5911a312a187c317061e2ad273bd4371c5d131e7ac93db1f0102ee0c584c7017639da7acc3cf1eb1363e6c782b51f353d7e61b8f7107a242da7acc3d71eed0ea61d482cc9b0309ec6c04daf8d22251a45ec8bd1b5e2a3245ec31911793a8e751906e9ea73e1c8a64f49949a0c5c6da4f3ba70632b278fd1db202611cc91d44d989b613645a34f19a52a3b324c6d449280e26345f24f13807200f47a44ed7891232b26fcc70b0cb2258a5b8d40728920af44c6870f203911862309230969b0abc5b8831114fd24562708a749227244c48a45b58abe36cc2da419383262d045a68b648d931b246028df91f36136c9c14df9980a37e49c146c9a52a1b2220fc41f16d6166458a4c17982e562a73acb1517962f0c2568b969ce3258c2044e6192860a8a030c06104cd37e694a82b51b1e0a9c2738c209b9735142f44daf86362f226ced00d2251366ea1689549b1f3e6c1538b289b1707440a084e703352cfe3938b3f1771361ea5580692952037c1504d818442151a43fc53d10fd35a6248848d09d61172697c45f1ebd340e00b809a900b00cc4024b3f863655f2006c2bd00192ab60ed8aac8117091404543a78e4e0e9a1d5c39f07552beea518afa959714b456545fd8bfa2cfa378c31b0de1254627493fe91c314f44704887857a2542363c2bd110d08c611886c699f3075c9344cbd8082518a22dc4b308ea14b41e080210a5e116a462c203118932960e88d0298871c8468144c1869a130252ac5cb14a92ab62f98aac811700cc0454b3f8e662cfa559c4df1565251eadd8946986f42ac85483cb1ed92f168988f7d07ba45324adc95b09c62da25aacb5b12b62d525c3c04505c522fe45f91dd1f820f7490e4b85a3b2477c2388ff6813302645c24b25802e007479d4a8ba3ba473c1ef91d884fb33cc4ef82ad16ed05a61598dae826b563ca03818f118d005ea49801680ef274444f4017802e09f403b81692b9a563cae54077826a005c03b82f78642)) (q (ReplayFast.packedGroup 6 0x118e23191d697071ed47b183e720ed208e1568b0489932744264451f9bc232ba1b9c42506b60dca241cba517062e9c5848823173d11263c485511bb106a628f8449090503a60d48389003203a44c49284890b32f42424a8b83be239a3cfc311188d09a67808bdb231109561348255002e007464f826915151a36346879e9aef18fc0ae4bfda50a05fc074838897172b4c1888c38862b23e44b9426984aa005c00e8d7704aa16bc18a42559b9a005c5fe8b8b04d2095424282871cb937365458b8b84c2373418a862d0c5e2e2ca974dcd97fa09846ce440b8152102a6e0ceb508e63ce26d4ce651ea1361678480f91f2923ae00b801d11d52ff67528d7d07ee005c6318bfd04c2276a6bec287087530069c189e497fb2ff46be83dd180135f674982391ed535c64f289bd13d612b44ec4cc393ca35c44f54bdb8722464a545c2690629147e8c6851f1df520be212842113c91bee54583d907b648d20e6c0b3039910be37d842f07ca2f6a37dd18f236a0f348cf4315862a18d222ec48d09361172217d18b07a646121e3c8ff01950d866be89a282d305a437d4315885e0c543998017003a20ba18ac42f1986158c00b801d2c1a18842db9319127215f41b0929724f20c5400883c6998710bc39986c52c1a005c6618581044e0064437937c99a302146be4aa99c9e445218ac733062a0a8c0de851909d61b62106cebf0a8e08345544bb3a8222eca4b4c8f912d132f618b8319137131f63018d9a885f10bc00b801d0e5e20ba37dcc7d13b510be37d801701ae1214217933d1cb910be37d8d9d0616005c06b8485085e58346618581197926360d08cd10ec603e44c64d8385024d2265ec01701ae12146ce952f108e397479291cf06be02bc0428cbd06b62a22661c6fb10ea330c6ce4d7d855a29fa661d45b1be654bc184857f2b2d1beeb0682130b6e4c642b6857f223e3c048528239216a46c4109904f0aae00cc133828b19861bec94b8f8d26fa0f5c05c91988df70ab437d4cbd847a112c6f9838d0782211a62bc2ad16fd093e121824f1d910e3678a838c98033bfc11c90a297fb445477d823921412f3e2b194fe971354dc0d44b71a43a3ec41f59218969b533c0fe4b218e5606e20c7c01b031d08fe2b3823e861f0c3c5fe42bf93b62e7415f8ba28bab175436c48af97ea22ba583c1f5083604021f0c57f07c12b56af982308a7f4e4467c42d3a23e14fc7f240d79b0a035c6c2824f05a526361f48f088e8b3c94837921d0e8a4302489c40901d24dda471d03b1dce092488d43f7a5e20fdc88d423184622f3a463c563261922f634a8308915f516c1c18eaf0b0e0c222e8c60d0ba11f864ed842917411e7e34783888eab58ec3aa8f3507323c223aac39f0736476a364c3cf2411192e07d89da8ba303ac152448593460c6c4f4445d891a124424c889a831f00640c78070860b1a54182442dab9e214220dc5d10baa22ba1c6d4cd09490cd6094959a85bf076c4d242d9829e3aea169cee9049240f2118ced5046108fe23f8360847b4aac932849f09421624a6640d781ae3b2a118c23d1d9506661f58f3682ff258c20141358c8a123a052c18b1b99028e2f985f11641019e96a88e280cb1b24ac7806b0136010c033871500ca0cd419b801701462f9405282311d9a381c5a694ca814b026c00b8067066e028c364958f17ca01ac021871500ca0cd405e83270d3e029478694992959029601f8e27014a07b46d4855d0aee0d6c16f822f0f1a3b344278df7295e399a051c6c92b1e01ac04d804300ce1c540328335002e376c05182311ba24c04a6584170c95028e0338d970d92563c0358dd70136376c01f8715066a005c07783270d3e028c7868b3d1bd608d420d40a39b2e02f471380a503da0e340208dcf05be37c432092a91f1e119c6f38e231bbd019e05186c920ba019c786848502fe4a5c09a86c10f3d05fe36480672b1e010c04d80a320ba120425e806b1e1a0b62033c135047e028c364809b021e563c4638067008604f40bf806b002e360c05e842d0872117459e82d31b821d545c494cb0e520664583475585a6468222ec6c90086026c051905d0cea005c76c898c885b026c00b85b90d92563c11f806b003e315a11fc0a30d92026c087958f118e417422f8067008601ac00b8d83280e04d4216869f2b2219d421c823f0eaa1e7422e44b78842108c46e445da602445481a9089222e446c8938cbd00821f8495492830c7e35f488e9119097e117211fc8f7260208fa216c13501461b2404d958f20ba117c021806b002e360c2dc88f71b3a08fe11f9114826b0b6c051c6c9026a028c7868e4d085a04d425b80a2897710849a944b7861a1b24ac7806b1e1a026c59e8017275a526407780431b064cb456a8065180a30047cd442d813604d459e86c92b1e01ac0518f0d0976026a051c13501362cf405142d3999e1084a1b8c048147026c00b813505a622f43aa86c92b1e01ac0339591021e231c0218d83280e374c5b884391caa12dc48980a306b6532c5c4842d239d12de33a84b69cab16d421d4b718136005c09a82d3117a1d54364958f00d6019cac8810f118e0434a0386b7096e39546d2809b0d92005c0218d8316e23c6225bc491096e12326e9c2d318af026c00b86c90086360c5f28b7185024b8a45ec6c92b1e01ac00f8b71061a22f25b8c09b002e) (q (ReplayFast.packedGroup 6 0x543257ecafd063e01842b39279001e36f257ec06115fa08545904afd80c22bf4590d33704c92bf612c828704060a0c14d8f17118739744614a559d0a2ffa30bc6171ac62f2a51ed20320e243dc9128835200d03ee77580fb1efd263e9ba806092ab085c677488d842e25522e3cbf522da0f9a2c1d259229915264aa822a87a33ba48af913d207a397445040bb838a2342030c0bb00c2097c03240618176019416e8060857f004ca8c406185b60a1c15f80bb1d26096411685830c1e1524030809d1ed101861e889410516007c0304463884610342128a3c857f02ec2e3825916ba024c40882db0b06176c00f95c5050e0b3c2318491057e13ac3f5843e857f236415f4463ab96118c0f284bd1afe13c4259843e88c70c3446c846326d51dfe0e281328b8f0b6c18f80bb1d2609642c1830d003e1dac03c85db10ca0a0c14f8975178a2c842e388f687a3502457e4061931e3c4c0fd878724e201841e88c3719f637421e8c061078a374c1ee82771f3d01867af82771f420f448dd403980720182072c0e50811171e55c86d31d62198438d8ab9145228440ed868102b254a22c1ca550b0602ec670938b0c1a386496e8705269e171c385806b102222349968d050efe250466f893e99c329542c180bb2716183470c806b18364b742e3888d265a34144a0418b831613225f9c2791a212bf6670881694ab0b7405d806514aa024c0358db310220e1c1c480e10e86172c70e82db15fa33c40e2840f018e24c4b274afd83ca4d3c7468e1a88c733c457e8463170a2fcc6ae445d88ba13ca52ac0bb00ca0c9452a4aad9bb641ba52ac0bb00ca01ac18f876b1836025402282dd0bb63abc5568a55087d2ab675d8e43155a375c8a64ebb95721b4c75886611b56477c1ee8fc29d5f0a0c14d4e97992e165464c4949838a2522749c32500c939560f482af12bd393600e881d07013416196938b2812027205dc0bb1c9a341419280bb1caa3932741cef71cef45c41c891729ccf0a6ca7a4e6584b615ea72ac55f0b6215fca974c118ca60992369c6d318210a6e9a4829a9c9b1d5405d4385aafe039c075838485370a6c5fa852b2a0111de23b94de8177393405d4e51a08a42641198ef09c9f06f428c4e4d8a4a16d419287ca85f70bec81f4d0789a6341a713c1c128e508be11c822f1d91384e3e585249b2f071449a4d019c4e24046288d96955f3404a8e4799955e420c3cc8ed09ad33c4407c8f9c9a8723c41324d1191ea0a72677c29912a92ffe92b842b084e28b25edc29b28412eae8a78fb301f23c9a433cb17018227a205dc2dd050e045405d4225996a0abc5fc40bb850602ec11282db04ca2eac14e829f1a86071c3878bfe844b219c6d9887f05060a1c05d82db0bb62f6ca108225044e2c8478a801b1ad12f6e2448e43061a4d246a18bf517b633bc4a04bf3a022528491b486790ce36cc143831f05b608ac00c89750bb62c845e2ca551281219e43382871789219e10a820310cd230e7a289aa90cf0a1c05d828326920b6c145822d064a2fcc22f849109d61fac4c792491186219a5f9cd111cba36ac5f98f1e99df33bc3f54e079c72344a6fbcae5056e26ba6f8cd15056e29a26f5c7311d2d36a60f281109a871cc4190950f1d0534465638c99112230b2433cd1110ce41648ef90ef106a471a433cc5106ba419c43390309a233f346288ff6993f2e8c64f842b13b5338694591b28913122415982b5145d327e5f28a851746327c5ba4bf38c3e28ba5c1cc97056e289a590c9751c862c8205dc283017500fe101803f03ea0a5c10b82791ced02ee14380ba95fb325464b84271705236646c842715f92e0e64d8109192923568988c5120791a767b0959a8ca7384ca10448993b60adc5d143e786be4aaca7a42bf861a58b415f42fdacd2344215fc2bf1dad0bee6289132857f12245f9429ba6922fd4363953d053902ee14d80bb05b636cc27982dd064a4cb417d83250642395c9b182be85f730ac46a429b81760b6c6a184f3053613cc5aa8b8285372e146d483e720221a6491b40bb85360c9417d82db009e0a6c1328203007e204439a831f05ba124424684ef19c233c46d9887f089612d44a9869d0e2e02ec847821701390bee16d829b10220bec16e8975211d0bee0278265042e0b74248848d09de338467884b511ea02ea14dc29b18560c346d8429b85ba0a6c190932d057e4d8c6f5429b85b60b742468491009e540c4088735064e0bec17e89350ca60a6c67084ef19e2254c05d908f043e2f9214dc73503ce0a6c5d5c6cb211d0a6e5d5829a857f176c6f59349057d37ae6d98224857f0afc92c8de79e5240ec8a8824d1dcd37867288d2391ea4a1a682cd052a5d2fce5f99049168103960728d229bbf01b42044ddb98a2473a66cc40901ca26225c1cb8323b1194e3298cd89bb3108c21289e6955b325c556842b144d375e212842314912c8659d8c9717da2c8451343d187ba0f426e9cf5f07ba0f147b74dd1a3920f2c7cc42678ae6099a6e7c6ab05bd230e461855b0aa247926e6ca33085632d26a3d5e9291132f6a258bca966f13942718b1888c3118459b446389c613945a3446188c211b4231446188c2477a42dc85b13491a5e3818696993f076c2f986268d2f1c243878696988f0304082485b90b618925edc01f2a751c46384870f0e221a5a5cfc5cb1a8d) (ReplayFast.packedGroup 6 0x3c3400b896f0f9610bc032825d04be4b9413b865b0e0e005c46c806501220a2405e810d021e24fc7ac88a910f2069c26f88ef0e2632043b88cd318d909de0328091045a1c1c144810d021e4a8c144893f1eb2031c13b84f319be0b643868d708e0f0a04717442f967a10bc4a980170f96005c2928288885f031c0328017085e24b459e896e885f0794383851684ef005c217905b1f12069c2118277130747548e283d323a109de01b878724e225f48fa90fb1dda37fc13b497d87ca260a383c707050e04340f2806504be005c094813105c62df459e856112f92df608681e51e1a019412f825d1eb2005c59e84eb0f962134b248f89034e108cb1247078e0e4d3a4a9c28105062cf400b85b912de254c01087cb03ca4ba49be49538126254c49680ad1c3520a61ed83cf23d1008e2af80230b9616042a380b30172008400c80110c5a18bc9a585490c9e3a1c1f380e510511466275844b16fa14643849552839b100c20481c70399230ea7a8ddf04552126143884904ca0c9418f87550406230a424c0611a3a0964308822d1ea6212268ec061064a327431c873305b60b7421f8cf1081d1aa62dd8d590d513386035941e889311240fc4c5f952e0ab44d547f9a2223b7c12690328fc7156c6fd4745942a29a444889ba8c9354747c840ed85b603b225ac22d1755058e0f287f881db0454076933d002e0c943e585250502058c39a84b509e6256c90c923507b6476225ac0ed04b64b8c99e8017064a2bcc18f822d08be124424684ef096a112c7d18717013a2bb446a416381da57349f48017064a1f2c292933d0ab202f418f825b01de079408c8e3b019a442c25e934f11fa54bc26587030e8a129462f8a230c92058c0c281d10fc532a61e991c6994f005c567842715991f963f2927881db0b3c0764a3d9b562ab2450c0171ac2018239ec56700c11c465a18ca7148632d209dcc4519d23e5c57240ed827603b4132813b0ca6045414380ef0e221cf47d2483f8792451239ec653064a005c04e95c511b11c4632980ef0e2240ec7739151114244ea388c653045a0c3478b873c81db09943298115050e080c0f995cd27d24e94192831f03ca338408c852b0a6a254c6628ef5097a20fc72280ed0e22353c9e294651a3a52847f847119c8a0a1c00b80ef0e2232a42f08224907f11d41b4413b822a0a04063826503e657349f493a505164b8410b8dd326c64d24015860723fe04ec41f8227147a4b846ebc01711b1372e00b8dca81db005c076473d802e581411284dd0e79374e385828126c5374630c82b89b7b55b415c473d802e03bc79d8fab2a6a4f1430c873d00b247e26a1cd25254a3fb2120c031048130be00b80608bab19442ea871682c730bc5648163154d33869f48d428c9333841ed864920f536be2968e709b0b4eb43aa46499e6e19248684d7f9da6415a6b9c41f16122d142ca8b429ae304c41714c99aa663ed474b4c2d9e0609aa50ccc2d1676286464c45598ab241826b2c1f300ea00aa6b1c4e116611c468fa8f2b20ea228491344a78e22129a6aec755297a54ba688d02f204a0a3481d4d0787ca3be25eecf53065a007a1e1c67529f10a961af82a50ba258ba05bc0b7097e0f0a4cacbdd215e265220bc417187912ee25d93d48d57164c3554d05974617845d34a7d8d0229f25e3cbc30bc22f1a67dc6f30a250f661ec913694b70f6c74f4849a07a44c44248a5a889f008422791aa99df0854a044ce19e12416432490ac9757390c46a4b6983b6077c4d74b63abfe172ca7783be91c706ec106483981f64082323c1c511f10946471824f849e191a125c24b04a220e2125d1512076092c88d41ad835a02d209dc4f30276337a5b0c2dd00192c4e7968fb901f24552462c8c50455040e0ec810292d307144b44a5ba2be424c2b98dec81fb2c4c07e8b18844f089c5b18b6909a22d8252bcd852261288672e8d70899b133452b84d114c5256e5aa8b5b12b504de52d8a69144204dc51f437594c229a41ba8a2094bb3ccc07c8fbc81fb137c5e340fb975603f407d44cd89ba133452e40b1852e02c211dc31b1bd1002611d800891b3333c46c4c9f90de3932113c4df044d310e1908dae986f0af473048058ab62012096c1f7025926760fa8e3c9327007400b8992930b007400b899c920f007400b890692f3007400b8978929b007400b894c92bf007400b895e8e3f007400b89848d071c7c341410b804e042a5d4c3d317512fc64e88bf0923f247ca5e4c2b83e638825ffc1f71c5117be0ed8c428bdb17b42f78784973f21e46b58433034d03f607f80fd1d3907365cf81cd13112dfe10a945a91eb23d4590c943250d2bf643c84291ad51c46381871095972cdc5aa4a7f94fe0c6c5bf48bb8d2a22ea3efcd6b018222a239dc21d04c5114e7048264844f13a4683405b9d32016c791400d844e0c942da8453044e3a4c1908325003a01842b3932d09f236cc0068e57185645346cc873b037a4a146b28bad0826279a229c0610ace089c00e832506421b2c006c5e91b6621fc565960b001904ee010813b08a60f021e8c34b00b21f7a113ce1300c2159c2ed830d15fa019419385e91b6617346cf9279001e0b3c113838707a249e400783871e2e1222113d279001e4d24365822718562ce464f838918e92bf657e8b2100c12f165e284751ae52f1624f84a10e06)))) (q (q (ReplayFast.packedGroup 6 0xa3421282b90f5a25cc3c488f9006e3c2440291de84230a6c317862d0abe15fc5ed83e706be399c12d95a509322ffc1834147838a005c00e87550c5e18b430894c315da157c2c6952f0afe0dac8e78f25006a157401b87870f1a1e2c003880f0f5e084480284671cba0ae414690f5133a193c47c9213243e36ac0a38b6c88cf071414290f5051a07bc90094ed0b9612a42a3864f11f21944909921f1b56350a108cf2500ae00d400b8611027a119c72e8049050a43d41468211013e032a233c0370f161ebc3c3880f0aba00d40e28be905720a3487a899d0c7a193c47c86512426487c8bb8467296e1bc4a5d4143801601ec0a146678b4a09aa313c3350b0208c22fec25900c90e8e12d83a28bf305b4733457981de24fc0288740828f18fc091929d109e380c0a386670e3605cc3fa45218b724c6412a409580d6025222bc0ff08ad13b612e806489bf1544126858f072e1a1223cc5510d0a406a22bc3950e8110d62598860885f29548d2441b856e2b043d444178d9248d220ac55716990e8e2b1857a8703098c0324335845a019444b4309869e17e2174c60d22da2184943422f845a1224a0482e90b7608bc86042e9802e1ccc28d94b302d109dea0495f684170adc218811883db0adc35587a883971a449fa4193863e4c2a0a4c641024205220c5c2b5062e0d120bec1db0cfe0c6c68d416f82b6407a099c7330e7e499c2fe88e30c7104a618d8dce82330764042872706365724a3f410b8c4e1f6c3af880727f6041a05bc09100c9029e03281148147019408c4039814e3ffa013c065012609dc2d6927900ca09dc217825d04be08b400b810b25ca009c05b80a3025223648d4911b2322428c8268f8b0ab60abc2bc80388253028c032825f085e09dc08592e5004e572c00b81290266293456791912b222bba099c01700ca097c13b810b004e572c051872d00f2097421784390266064c93a8b328267005c032825f02164b94051872d00f210bc116858d02fa04cc46c8ce28253028c032825f02164b94217858d002e04cc65640a380ca097c12e842f04ee042c01395cb0872163400b81290bb6062c97181cb11ba072c0b781ed153a412445580a283db0c440ed8c3d17ae17c446541cb82de072c0f6820b0622552c45385f317a5082e0f180a32092082c55140a38146232c536420ba09236443678a9483db005c0f68e25160107b600b81ed185212b459941ed802e0c4454f8abf15b629e406c82e8839705bc00b94f303960c4454b904914e1072e5e89049165d05be00b8a4d062205bc20a892082df005c526831102dd062e094806504ee16b42d3801710fe26720b7c8dd082e30ca094c42f0216009c00b8289251623649008fb107ae487205bc1cb0b4e1abc35980b70202106c0944133932e2962094c935051102de2d68308804f09dc05b810f021a19d434e8277016e19d4087810d017a0194217825d012207b40138133086a24fa013c065017a07b413b85ad016e19d435986af0216169c21780910126005c0948027020235b40c584ed11b2586a094c06504ee169c0858dd50b5a10bc048816f03ee0e04094416f80ca02f40f6827704ba02dc33a810f085e0244049825f005205bc47f8435005504a603280910126005c0fb818b09de089c46c9218816f042c972806504ee16b42d3842f04ba097c05b80c7074502de6eb810f021a019411694b9066a117c10580b7207644b43ce8c50816f0194086810f1bae52e419a812901221d2c22b8065021e0434094809105aa00a40b78b7b11fe02dc53b8541002e17a4b12445788f21a3ca1e893f044e3fe40f4420b821a043c03294b9066a117c34f822d08ae3754086810f066a117c03280910252082c0fb893e88af3ab48aa903b225a14848a5420b821e0434094806501221d2c34f822d005205bc47f8a7703d2344410590c88747043c08680bd03da259c171420b8ab607ec3c6884f0cce52bc31f91748217019413b85ad0122024c0708457017a043c1d186af04160084013810b235610043368e70841709dc22b806504be137c496820b2c71137e13b83a300ca10bc12e8675086b07a40fa84f3086a4534b1f81e916b60abc4c94435802e2cd421a8e5516b64c421d1c27700ca097ca5c806504be09dc12e85a708ae137c3868029012602440878707005615042d6842f0b1a01e476c8dbb2b8a1d0c1b584011b1a1afc38c83a3123e12fc42643a38946054c0e085450a8202f400b94f9148a04f4acd84c508be132c389819f0eee1fc41d18e5512be256421393608747005c59a83a28e27005c47d88d712062cd40ee470d83ee24b4383ced92c71137e03280e10122115c0878021017a042c13b80930b5a009c26f95c51a3e100226fc70f125e37e222bc06504ee097c0e584df0e0e3b64032827709be009cae284010e1a115c68f470d8b5a169c3a18971261e172c1444707804e1abc35987070e8623e46b689708e0f009c10544df80ca097c13b85a70b5a0c2449683b909be0404032892d051202e476c874289bf0ee400b85e88613150400b85e92c3d09de00b87cb0a4a3c34032825f087610bc032825d0126097c2c682772812038426f966308121c3c2f5809d0e0e310418480af2b951c1e00b8879034e2acc45444df84ee019412e9409085e097c2c6807906d643e400b88ab1f1221e45a481a684ef) (q (ReplayFast.packedGroup 6 0x13245ef451382d225d400e850d85da16bc1928124899b1c9ca8589290a261f5c2ed86f310d60d5c2c686a48993317c97981df055a0c6c68987db0ef6266c58f44b980920f1a255c0170b75129e391871d196d128e2dc8b512ba9128625184a10b0e0e1a24fcd371c2e0da2243c22d00c9119e0aa8ffd195911866cf806088a700cc01e8eb287072b344d58433159d0dd6393872d195d0d5e3998356866f0cdc27484dd16810cde6668cb0845f08bc12bc01700462122117c31f0046159c93c94b1001e08bc382870b0e2a180c229422f8ace52c4afc8d9f064a0c7c00b802306ea0cdc12b826518ee08641c18385045e16ec72e8f171cd10e0e24f837d8506399a1bac567296257e46cf802309960c9418f830d002e099431c8c771822080c399849f1cba3c5c5028a2d1462343433887c10a190dae3498e58854b071c1838e8080df0d7c2e8806f05490ce649884a685434d2c1508667045507c60f88d4886630c44624432d8aa2370c1be431598360b460348380852b037c051425798ee1ccc48e86030e2d0836399933a84130e14a1b41cda4423c9c8388bbf23a103b6076826a803300646ee41c9838a03b20dfc1d12ba505ae2748858828f0e7c32541378c7e36e2099d5592b624fd2074c72b06261a04a5287a8816702240ed872b0b2e095c0c54077803e4adc3aa40238c5e01dc00b801d052a18b40e280e90a3606f40e781bf004616bcb1988f90c9e02cc12f830d0b1a04cc0a3813714320b6c6d2413785b63bf2099c58d003a176c6cf9375039239742758409026e29f4a2a40e98c5a18bc0e28077002e007414a88f90c9e02cc011825f061a16942d7855f0b1a176c09980e913a2227c33d816b1b3e4dd411f84cb1cba22aca2a837482d705ac16d802282d705ac316862f038a01dc00b801d052a23e4327802304be369477e8147031b289c2148c9482d718b40e2862f00ee005c00e829511f2008c12f822d05b6051c51e413380ee008c12d82830c5a18bc0e28017003a0a5447c864f016616942af8b8915fe16ec09984ef0992063416d85bb0d524532099c62d0c5e071403b8017003a0a5447c864f0abe08fc16840b380ee16940e2862f0c5a005c00e81cd002e007403b85a512e602cc3168017003a01dc2d281c50c5e157c37c869313a205ac09984ee816718b400b801d00ee16940e2862f016607363278972816718b400b801d00ee16940e2862f0abe02cc18a823e816718bc2af862d002e007403b85a5038a16bc33c93750bca0a5434b80b30ca2396410494ed081d008e03b85a5038a18bc316855f002e00742f282950c9e194447c81cd047e083434b8e59016608242e980231ead08fe2438365091508363178077002e007414a862d039a06fc2d2820d038a193c32896330b7608fc1308b6305a34dd4b0d423f9e1a202c8d0906f229a484c8bb90c1239e15dc16885f6841b0714316862f00ee06fc11f41cd841a073403b81bf0b4a0714317862d002e08fc6ac8b631ead08fe00b801d052a23e432885a5045e098420082bf170e0392117c35f042350dc461420d8bca0734716862d0c5e071403b8017003a0a5447c86510c9e06fc2d2855f0d2e083472c85d302d606ec011876b281230b20e6c55f00ee0714316862f002e007414a88f90ca207341b282e2839b0a1c21f40e981d233643f541bf84220b9403b85a5045a0714317862d0abe005c00e85e5052a1a54743864f0ca223e41838e6f13a24aac18281bb297a073412e851b0b7606fc7924211863e01da0dfd177243e41bc90981272cb902ce34b849e80ef01dc03281be80ef08bc0e285e5042201dc3168287047e102420180b30972429a11fc94115d6429a117c23f0c5e005c0b4822f0a3606f413bc283269508be11f801702d250dc2f2862d2c12340c0e2821100ee157c00e85bb045e168c4e884ef050e0ce2117c01702d24c646ce822f1cf908fe03b8017047e005c03b827701362bb213bc32d028d08fe04d952e842318bc2af8017003a227c4688ae10b6d01de2f2855f24f2003c9ba862f002e007410880171e1a367c72e81bf0c5a18bc03b851b037a1024b19937509d6355c15189db13d6278c4ee89bd13aa10344004077802e3c346cf8e5d0abe06fc1b2927926ea003c22f8077099657e411f82771aae276c45289e513d6262c4178509229a40147928fb12182487c909882d00ae022c2ad81230eea555c198947d1be909de2f2862f0abe005c00e82118b024c64af98321102901de0e2855f002e00741088d5701ae42ec2c08d5100ee1332108c01713b627944f5882f09ba4862104c57f17123d9410641bf8afe157c317862d002e00744b985e5042250840e48255028e0c3413b838301d227440df820884ef0c342af85b704ee06fe0df890102d2146c4ed8ba10956340213bc6b70d16157c00e88b30c9e08344e8816b1926071c94294ed09de11842438c951936289c26e80fa839315fc2af927926ea003c6b7838928e6071c0e489452509084619b8277070a193c11e4147838a54bc2bf862f0c5a157c00b801d042217344ce864f11f219440a38277070a171c34b8e590f61051ea61952f050a0f9c6ab8c7b028e0dac1cd83dd1d350dae8eb91711e12477c7ca812700ae156c260951d238d0846a6181c515da54bc2bf862f0c5a005c00e86110422355c63d81471db6) (ReplayFast.packedGroup 6 0x2cc6068595084604a2059c3290222005c78c833115360c5c60582df0fae1db40ed8bed011202cc0bd879f0406054c2228bd486530cc408887170652005c2878ae5062e356a287cb5506620ad428786eb14e9143e19883171c010ca6194801719ca2b8c18b850e8e2f019497043318222005c5bb8bb115121cac0ed8065161a0cc45d78da9017a2ed42f084e927022e4a198cb0d002e2ec42138bb50bc224145c9432983c6076c571415781be08545ae93b90e1e02440498ee08223055c402801703d204441948e531ab50ca60ab81e9022222ac40287170e460ca43b783111ac60cc23b7c91515d10ca63959343262220ac416877510be1dbc4728ae9155629d455d83290c2a527a3b7c82d10be0c441988b31184e1514a4f472393a62b8a38bc8ab0a1f2d5439581550fb61f543b2885f0a1e339c9a08c6e8223201400b811102761a2438b8ae914ea2aec2f08f768e2f076c0aa87d70faa21ac42f87170e4622dc5988c2702d63122391cb3b146e318464d84e912311c5e6398b5902d633b2088c0df03ca0c94391827b02221dbc0988f610e2e2d720abc823109a2054604832502ad2136606884d002e302c5f68593153604a418d8017104646bc436898f247121b600b8c0b0bc235d2426cbed002e108c605484985ba0722411c81518122a6c607882306362cf46064823802e302c013816317f617c42c6872b164610442f08d272a1520566078a9b03b6005c6058bed121620b442f8b2317c2138448c85458bb61512405c017004e07242dc480581be085418f954516ba0a74013889c87ab3f0491a83d5241912e6132865304d507160e284b88543071415040ed838a03b22eac1c50ba920060e28c2c87c307141f0418f838a063a3fdc1c5160d04c60e281308b9f07142e747f5838a35b23f8c1c51df901c60e280708a07071428147eb838a24223e5c1c511fd1f060e288f08ca30714328444ba856112c92947b1838a0a644a5446f89c2075c43692c1278d11b6237846c8f3f076c53d410b83be0adc2f880d502161ea21e1c013029e0f0a255c4ab11b11e762f780648eef004401087128e2b004438a42678aa2099a3b8c31b1a251dbe00b860d2186227401382628e970c9439147418fae1f4c3de87c511920bca39ec31f27651516416877510561f142a293c6822309e415e892d0222227406487128e47071406f829d042e4d8c303860b057a4f5c0808dcb051222b4064893f125e38ca38bc2191c811c560108bf285d7075436795b509ce220c98f82eb1b251c4e4468afa8e1b158c98c4707a676008c36246f980ca2652379c7270636076c1a04545a9a24efa1e6c545240a0f3491146f18c0250dc48946c986be34846b24009800e49c4004446d88da405a355c3912cb51aa62b194fa8d4b009c08a454faa4e153a06ec6cf0e421a6418680dc8d33527c0cd8877027a1f1489582e28d2f07643b794288d2b345c82743c7838a012c1e346939d9a2f8a344c68906360c4c55546898f3e2b9a342c5570aa2459a341c78d109e04da33cc99911d108ee11d8af515b919c62b983088ccf05cc316442d8b0210b224bc0f9092d193e3fd87d48c97005c54646378c6a279a317ccbd174d18a61598822891f2e1434c846f246d116e4ed841317390d2e1a5868888a7114c7e580311d911116190843886d3116c23a83690022004c31443afa4160f5c7df8377a4160f3c8ed862f06ee2b6480943778c5e537491d8377245a11d49d64377a0f2482c2fb846b075e18fc091803d03d60d346a6848f0f0e15b44078737088a01442498377071247e2317d20b07a648ca316d4c1001638fa2fbcd3d0a4517be0e28a768ba7008c70245d1852a4ce22e6c9230a1907c61a781f08a9f153c447418b83b6062a2a2c3db12f9113e009844e86d715141b545c78e664a3a04ac047012902c603680b08b0f009c04d45378bce1cf227bc2290a6e07cc2958b2104450ca627b868285970ca4165457792c62ff2257c2bd11e90dae29b836a88cf15fc5c441f583ea3602112c42b0826322a0cec5db26f505a60f284eb2af502d62c380b5002e2f94112816908ce584c18d961d1f2e13a40ce84af063e15da257d6291869067600b81690636076c97387db0fa21dec3eb876d2bda58640f280790122411c0bd81530356067405e893d17de128460a8437095e30c42d1c31f1f59161e05a8017044a05a423396130636581483f961c8aef084c00b8511aaca09aa233c0b5002e0894288960509ba05a40ed8e5517ca0c942bb8c6516861b3c0c2858708ce53cc13f82bb2b961bf2233c4dd08ce4d649a8893a8b0f005c05e80c9018e1434a7993e108cd15de21382af0bc22c7c4828bde8a232cf405a450d8d2225b20b4ca97055e2b3a0abc26b0122098c39886c30a223a2a05ac01d12ea05a4286815714e64bcc05a82ad14662714af88c5e816b2c7c5ef815714e627c49798727030a02d2289c4e1099b21b448287cf105a176c13687751a820a220abc157099a0ab45fc44cd82ae28ca264c639004618da0dfc5af064a382a0abc16912ea007426489c5142e1b3c0c2815705da0c945788c5f087a289c32d85ee82af132450b86cf138a07540b4897509d227c445a87210e664bcc62f831b06a2220c266893b0fb61f4c09f865d0bb61dec3e2928f28fa51ec5128157037d1326156851317f2))) (q (ReplayFast.packedGroup 6 0x4643998023193a541400580190b5600142d28cf505c60a042ec9592811716bc08c8733001600642d59297000a4f3c2d781190e66008c00580050b56169400b808b09e6117c94b822d003a19bc2a3886510de13bc1da85bb1ade04aa045c1190e66541494b8017003a13cc3378547164a09ec05a886504c20f9ca9740198b564a5c00b801910ca0952005c00b00460a242d7808b0232005c00e85a50b56001427789d109e6008c3818f9119ea2abc98780190cde238432c408b802e00742d285ab0046002c00284ef13a213cc14485af193a08b43088f0d0fda0d9423f8011002600b4171808b0e06030c1d4828b025e2bf43ef8fb0825f10f41fb902281871cf404cd51d10d1022e78582f90fd5002e0118289000a16bc64e85ab0e66002c275808b1e1a1fb41b2896500260b8c3f582f90ba9022e01185c71219002e01185c705124a2c97f8f90800b08b401180991e1a4cf42d583650fda00b497f845f025e169411f800504b6022c00886111752002c9048d2b18b1002e00583eb03f2155c7e1878d0dba213c28083cc81170b3c8be901520f648d47e087e3247900161b2861105c6564c2de818f0016001480a83eb1ea100160c680051cb605cc1f591b0801741ec1f58f62800b07e46d1878f00161d9c045800501863f020c7d011235a3ccc91a907714ba05cc2ab862c825f026497f8f0d0b560d9499e80230b4a08b423d866f05ba063c097418d83323a6a097c6ed025e0f545d487f30aae481c90484652001026604c82dd0046355400b809904b616bc2c6831f05b611b424884c5015e34ac088818d055a28245b488e6831b0ab45254099802e026400c825510ca111a04cc017013212442369633031a008cb1340998b5e131c28b825d004606bc14d93f3102a02620d7c017088e131c43785a50456097405a81af1ab9145e1408446898f111c12a8023002e327c20b44c58046105a223c0231aa90f3620a85270b7a19a4ac9917e872318fc22384a909dd0a860198a92831f4c3c144416da1e243b42358fdc829f0f344c140c389d21052038c9d1098a115451a40198186006403885ab00460a240a7814d12aa02d4a8e8365098d006600c80c3979e01c401188be8033008c2d5825d0b5e577403885a500320d7c0b680c3042a0a24a8e83651f2104be74d90fd1e41030e038825d0b5e005c72e8d6a8033005c00e812f01863cc40b68d6b029e0b544c688eb2c0200642a4416d9e02464c1c883652311030e00b801d06be2fd4300812f00ea53d43bb82d880e3005c4378017271a16bc2d595dd04ba02a405682a10e9a01c41af80c305ca02b401180a926960974116845f267a063c116816c831f02bc0d093e3129e1e1c08d82d5031e39dc16191d7079e481a0c7d6531e4105b605a88d4818716ac0118017003a02bc055802100e216bcaee85a52c02030c29e865712fe566c71181bb08be05b464e83d882db0d7c12e822d002e102c28b85bb025754bc55640c397e221ea038c5af0b56577412e8071037a030c09580ad054204be16a92bc8257005c9c640c3802e21ba038c0490b5e16acaee825d0b4a005c00e80710382070c09580ab02a2359401580c3031d01c60248017003a01c409780a9015a1f2c0b682a0825f01c4498812d005638c495e812f0f8203ac2504841801e1fb241ec2b7118120ee1598c568473091411c8fc685f30be4180826090470c8c1304815aa5e3e22408c017003a24e20f4c28b03d2250a3c0c26304d601a446242eb91fa0baa074c8fd01d10b2e47e82ca8ee323f4a1c476f91fa529a0bac8fd02e91d8647e93f88ea323f441e474f91fa1d4239dc8fd0f0106de47e81b68e4b23f43a7472391fa221238bc8fd10811bae47e883a8dc3391405a43d98dc2454c1ec91648dc31b8489683df22651b861ed8a80891f04b422840e3a692038a236cb85091e11b4808418d831a10842128a468a1f1ca4aa0908089b313646588b4109ce325226cc4d9176e326a20bc50f082d191e2b086470a8d11960b9812308ca5302319ce891ccd14664088db312ae1584aea86330a8d112e28c87030895195601184f888971c0422546338b924192312c47d2a59168e27486988a871cc43b045298c3214a2287cd071952477220bc41723b1115e18b8ad2887b41347ad83e320a50ca602c845685db0ebc913427d8e6618ca0dfcf190a860a2c1944111837e09f408881e9037e02cc75882ed087a04941928110887b06fc059811104fa16bc75841bf981e10f42c681bf181602cc4fa85a312361f6442a85e10c4910f660781bf18161cac05989f517c2246c36787d510be10f432d85e10dc110f60888b3f0a1d06fe088850f15360c445ea8691062e2ddc18681e90b5e10f40df866d0caa1cec4b945a3816627d42128bec8b2b13cc890450f816627d454d81d9067a1f6c3af8bed010a143c08280c11645143e059842513e911164b892ee83c33464a3f4119993a1322088cc0d016627d45f68a9b0222082c605411183c230345f680b313ea04445fd84191536046413e831b2ace301c393850f0b1a2174222450f8e66327431c44458b462f52088c11103c330245f680b313ea30343929475106e1f746048c0d153602cc4fa81e10ee104460888c0b0663180439984c8822302cc4fa8bed181a082c54d40b386522fb41948111002e3c641988a9b1816) (q (ReplayFast.packedGroup 6 0x67628c82548337066c2af8011008a0134024819d0baa3db20d4cab7062230920cec3950337013402280112082011444b804d00220124631826b1612066c6db89da83370114024938705aa367437e930080230114024811505b60114026819b002206741c2829b08e64af2016c89b081d005671c81bf060a185a008c049008a003c008801505b20b6c0d4819b009a00b409e82d505c2120c1168d89016a3ac451486d3257a2b7c0ad82e51d563a0c9f18763157a1904a8486610f0e2ae408d869129060b0439089772646125c0ee44839c721b2c24481bf0c2e08847228c13051209b406b830584ee0bac58a82b713790bae273942284ef276415b8b9684531cc471542218a5614d41108304833b066c0d482db008a0b5495e80bb0d95066e16d8073001e06a400a80111c720b64024813d04520cec0cd82b71ca609dc1888b33033a317213bca79033a2c020cdc33b1c721bbc13b89a7136e26844dd84e705d618540cd42779c720c444e08a15033b139c0cd819d284508a64e182b7140506a616d800f002a004416c8045009a09542ea822905aa0b8413b85b72be6499437181a884ef4af413b869111e509de12a835f00e636742d28e448453011416d85d5009a095400a85e70452120c29085bb044225cca2f81c704ed120e00a85e505b6174a114c04505b617540268255001e005400882d90b6e57cc11492650b1206a417086bc835321d40d484828bab001413545bba8421b822dbcad51e8d16c626185428077001404d402f80761e5c762802f1eb90ba607582e886cf4cb4302860907f60d9a2d7d5c51bad16ae37d96268b431adc2dc4357800a0d5a2c3c0170146038434945458a8a33e228ed42123fa10221e5c6831bc50eae2b081c4872b008c2da437b8afe0712194c55f03890a16a1a8cb2842728c415b8cb2836730d42138c32828f24b4086813080e701cc7808213296246246be92ba80e701cc8c485a1050e06ca039c1b3028e46bc03c820500e506ce8d08f8d07ba46240d98147235e0f2c2c34147828e46c410991a107c63e341ed92972311051e8d08329214a163403c8213028e3e34142904f04d6447c1d58bdb2325051e8d080bd0b1a01e488f811504a609ac0a34329a3420e7c02b911f01fe300c8274073a3423c041ca86a923260164039904f0066447c06b80ff0652023428e85570ea646c4941837b07ea161e32a9198872b0e542c38f8c872b008c96340739e02084c752905123420e548c986a90dee01cc01186b48b0f084c94b42af8b0e0abc57245a5800a14622c3c0b31bed14c62c081c48a3302c49bb45178bf20d7a287c1e9250d140618d8ae489ef0ddc80c446581aa119226dc0090f0d112e275844a898f14d429681c4898b1c9c3908d14898753d43d88e6688ff10942118a6688ef108c2068cc119aa2b6caf78cd688df0ebc91f420183d600c410087870f1e1cdc3b3807f19fd11ae7608f43210a49048b5910721aa00cc02b828d04cd10eea58852b29c10c2e41787e085ff157c13541c58b6e00142d841c38a622b6c20989b681770d7c13040b181621ccc011800508ba005c03281c3017a02ec025804901ae10ec242830b08521d647368a6b08de2a0a05dc60303863c1400280b10e06008c22e80bb087602c4301845d000a1c0c0e18f050176468403280170dee50dc8c981c5102646620e2cf01223e03fc002801707ea035c4ee41c3800a0194011845d002e397424281b3a58e3e3205dc875285a251a058c00500ca02ec01181b30176005c0e180eb016253ac12a41c388ba4a3414080052632005c1098e5d090906ce00b934b051206f40e381c481770bfc17180050b0e02ec22e8561000a148205dc2ff0046001422e86030ac64cf4386960d0c4216dc14482a3281202ec0e1928b05c625a40d9847b09850bfe002860305fe0c043f58013003657cc3f68254860300142c342ff800a161c002845d0c06005c00e960d05fe0a8c12a81c70ac622f217fc00508ba180c98c870d05fe0c0478582c71b3611ac239c281116111ae1638561000a117414d84a505aa34bc4938bb3042511960c281b70f9a0cca22ec45d0046383a224c247089111763018144888f2a442f08a8c887b3d3c7fa83e920150fde43f851887cb1c5469543d5ab2625fa1e6c7250ed10ed60a084db0a1d0eb6487906e87531abc3fa8646807700ec01a80411d210e4600f93371e2d0d9618c831b1521097e909921f08d6401211fc3ad1541087e9f2873a83db001431a41af82c6288a0ccc43103d902fe05f8de513c9063e4a08d7916a506360028264825f13dc356412b8392098208cc1df1a71025e10f8c4281171a4482a4073802e007449c86011ade01cc04b400b9f9a11cc83e4005800a008c005916122ba0f941f5913100334cf47be400b80160064275808b00160014011916112f6171c7be83d70fda184c8a1408b801600142d58023252e357c2e392c88033001401192ff150d002e00285ab0046002c94b8a86801700142d58023045a45847be903d12f60f5c1f58c4f06ca4bfc8a1915d0f0e3f9422f836908fe203c8ab839122c50016005825b000a008c4348aaf05110016005825b05022e3400b886f0b564a5c00c800500460b7405a808b1ade52f4061c5c708b9022e2d592970016097ca97401985b6002e00285af0b56022c23b808b0b5e) (ReplayFast.packedGroup 6 0x2b683288df1e161a2ca7c40a586da47c2031c55b0aae48a202fc06500020c3401384b100c6017c06385ee80c70c3401384b1021e02440868131127d017e063828100be0194000830d004e12c4021826300ba18cc031821d126e0c1c056870f0e060292056c30d1c910296b318027014a453403b80b4814b4d3c2d7406380ca0004186805d004e098c319966300be010c2588091002e08b4115852b0a6a15b493c8339050e15540fd878924fa018c052869f015a167c1b340ad85820cb2052c4771f11018e116914d05da02d41c786191416166a02fc06500020c3401384b1021e01740ab916d05020c34131821905c61d2ca4c80771f11017602180af193e009c0868091021e000c25882630bde0a04319805d102e4a1a02ec05d0a6a14f46158daf0149017601583bf1c3a57140b285848003019402180ad015e327c013810d0122043c03982591a56000c02e82db0001017605788a10efe24fc29d85410a660f04a719279097e38c4ad283d9003e02d2001c10f03ee051a000c0ad193e019403982591142009c116828100024534342800300ba3f6c87190d721ba00f480d83db0bbe1e1c091820f21b10176342804300ba425c7e89087212200f480d85df0f0e423440783db018a58dc845405d8d0a15cc7f2901b00ba1e1c886911306120f6c8bf9499221101762b980af03d6406c3c3880f00ba456c1a786450f0a16f41e084a91a4a117c23493e7226d017680d8787101e00f42b981eb0bbe17041ed805d225e0d3ca7e405d80860d8c89e915708be0312001c68503d6459c8709095222245647f3949d0b8219143c3834b101e44fc062845f27ce44d2000c0ad015e327c0328073114209646958281004e005c077822d00f202d402f8423000600048c08fef213e43a42ab901b051a36f2000c423213a00048734003815a327c03280af00e6096469580b500be108c4508027002e03bc11681eb00f204d40b6855107260004865834f024e1914001828f1faa00f480d878702360b0c162826f04e207c43c2815f00c615bc3df82f280070ae43d587ad000e1e240fe901b00063f62000c573051a1b6c54f800100ba2264224416d815e34ac0b6420f901e03120b6c0b5084605b480c8fd70aae0a34a98416d807a07e43c587af05720a348674135815a327c02f8281004e440c0568065015e01cc12c8d2b016a08b41c9839921fe3f7c2a880790242406c3c3811b101e0b0c0918df5238252ec0ea8d328247117c9f382dd02d9017e14090f5015a327c0138065015e01cc12c88a11a560a0409a80b501de08b40f5807900be4854862922720123d541a781230c8a155c2e0803d2036083c3c3878b05de001c407834b0f0a1ebc13991f30aea0ae419580c50c360e843a8405f815a327c013806500e609644508281026a08b42a881fb015a327c0328073114209643c3805f201600247e9405f8f161ebc2a880ad193e0194057807304b234ac05a88a101de08b402f8dff242e0ae42c983cb05ba48a202fc1210f164b643d78787101e046c30c85c1001237442f190bf05221c843218645058613eca5d805f08be4f9c85541359fd645e484d917b21ca00f426d8824818b52ec69284930952412ca7040ad90ca01940218091018a1d1c52880ad06c64a5c2998304815b02b401383cf185e0d9a062c027015a0194062813506ce0a0c1bb8385079f32fc8c6438584b24b8c05a4377815a009c03280c5026a0d9c2ed912322a20e148a3436785da0cb61bb9211078a478a09ad663004e005c6cf82ed11b24d3c382915f016a0ddc5ae8259236d0316b318027002e010c0628d9f06c60bb446c8b3d178a11da062c027003d02b62c680ad026a031400f42c187320e4c8dc83c9238503160328865018a1d0caad8091021a29443a3810f0086031c49f877f2355031603288650b1a02b409a8091021e031412c810d1b2a3d4c749809c818b024470a82630e8e2fd43a1916d018a57f209ac865015a019409a836705820cb41c283c522290e1600b84611a750cb603280ad026a0d9c1608017045a0f141c2825908c242c42b9832c870b0a1cb2442c1a29a0b040394367826a005c1b3919708c248121b3c135021e0194048810d002e02b41b381f304b244648c2861f10662b3c5a1893f02823d847f9436780ca024408680170b1a08b4131836708c245221b3c61f016a11841458d95239642f42a791ec826b043405680650bb604d41b39649058229ba1b3c091232e47148a682590a5202d46ca8828826b176c08780650122043405683c9229a1864b2483cf12be24fc12c877f1ec204c485591cd1fea45bc2b9803d02690b0605a8281126502b602194e9070a0b0403280ad01de08b40398259079245348f790c10c321ffc42940ada52e14cc295804306c6163421d92b7015a4d243a18367013a0f248a643858b1a019402183850876367c1b192970a5614cc95b80ad012a4d243a18367013a45821c2c2c110ca598c6cf91fb1b3e0e141c9921c870b010c1b18d9f243a005c03c88d907ea2cf45e28ac5191a411c64242c18582367c90642c18582025494b853300860d8c21d806b14a20c16227893e815b01ac02180ad19ee032c528844e85830a04032807321e608b412c914313221e1c3c4800924fa42dc3ad90b283370a2c9bb404985b601240cd8011009a25ea0eece890051))))) (q (q (q (ReplayFast.packedGroup 6 0x1d743ec833c820b292404182b3020a109464b434f81820b0a17dc0d301aa04446778cba84af0614638422f8a0233a20e6c1df0d9e246c3b087d281d71c7c186831706360094674954527e6517413d897080e31c84ac4948902fa19fc2a683790ae21974421927d25061e141d888570bea1c8a030cb4506ea32bc0d68a30801b01840068071266e095a038c0eb001a0184002891d063e09940388733041a2312075c0610a6e0034007927904ad01c60068061000a099400b8537003a08bc0e6865317ea0d7c1bf870724be03ac8b688871312095c0388e2726e90736030822f001a001400b8611045a0d3c6cf881d0eaa0732117c061045e00320e6c337039a117cacd9011246647dc23c9076839b073417d84ab06a750dc05a434f801a0184117800507220cdc41c4339968210a49ac423580ae08d2193c039156d01860308d6116c1003616e800c849b3f241268fe6801b0ce4193800c8673051401183270b420032193c06527350c2e185801709750b2695687f88447158c1bd414598ee05140928223028a18d41c8823d9b3a01ca111c635028a019411182551b3e1ab470885db002e08f4ade8a20847b22bc15041458c6a179400b801d047a05142ff8e7b064d08f637c823d059218e4399830d00ca005c1858f171cf90b2611e8065002e180430186f91e2e116c05a914c847b18d400b801d044608f44b982c914722ce4acb423d84461ab431a83530536247400b89490e660c2c8a680b5041e01942ed8d9f144105160a28326844718d42f3942124ca2f6c1af884704f207d457b8455047901b6111806d0a390a161428a30829f49640a740bb880202ea175c00507ed026e04d802710c9055e14381568137055c04d4271a8124df20abc15704e216b4a6b8f0d087d09c6709809a82af16d404dcf0d117d00965e5802513ce2a340ec809b17622c545cb87210282139caf681850d9e0bac98e8883020603141368773061a532c36593490d222eb406a87608263181c76c860b07f5026e0ab80251b32026c0988f2482af034458a8bcb004a279c0608271177a13ac0ab8ba3084a3eca138c02513ce2f2c0c3834f29361dcc3e28821036a2eb49a4826d2885055e2258bb9004a279c0e98281172e06144cd834f0eea4d245d680d50e76056c5464025962a09c432581db179600945e184e119f241fc4168775172e39d41ff931d04fe154c0ab402580ca2c541388bb10c9600940b1810317462eb41a895ef0fb62ee43e8844b06c909c60128271020500960128b3d178500963258339004a2f2a19cc30d162a41fc5e540258a0e0d9c22f8073172e39d458a818504fe0ffc2a984e10bba009419c436797622e5c9918b1486cb06d45de436383b6351c3f441a383463ffa1a7c0ef0d961c84068840486971a2c32c4339a63e4b04992417f8a5a14f42e5817e865b2644698949d1ff50cae41e8d0a861f496c5f382ad143d017e086810f127e1dfc02f4309a86e0274ae24307802e1eec6a28ab485e747341f48fae85df1c0c384870f0d361eec3c0420985de180c22e84c7041212acb0480232c4a4cf4434420985de1174002820928124d24a1b916d00461bdc11e84350b550bbe00b800505de09bc18682f284df0014a10826e85e701946ab830b01a236c4600914d19a23c92177c4ab000a005c8a6906b017d0b1636a86d7088909ce2ab8ebc848315f419441d1863632ca0b4ce9514b621120a5c4e91a51046618d81590f4a0e9c3cf9451048223a2083c74d0022173207ec31100e503de060946c81a303f408380d1002e03dc26884e916220bbc5358b0902d2076c20f81030cfe0c6ca2a40f781fa041c068801716322a4426981d117820b140b481030cfe0d94317945481a3041c07e84cb01a22c6426880f71621034608384e909a603445e04107966e2c342748bb481a303f426580d101ef29ac6d384a905de26f4225810306362c24366956705e618a2068c4e913d6030407e89eb03a612a41628b3709962a44068814b030a2e6a068ca9113d609cc06881a50205034606880d506361bcc33f90470fae1f6c08c9455010a03d407b881b020e35dca444273861e369c139414b82b6074c0db87250e9e1f6c3b9881b0de6065c081813d0cea06942458b8f086e052a182c31b00e50bce1048b0a85df2c3c2258b10858b2f042258bba8347068c9b641a58d2219d41909482825f08b40974107903e1d7c24a81b1034a041a161c4e927c2542a160cf3f04a6091c76742a190ea09ce193807284e3005c3258b152bda2f2a089c397022509be00286f0821710440854225884a0892001c00300c9088629d822084cf1cac262404180820a820c5c72b031508e6297836a822302cc088414384be2b5a099d3b3026501f603e8142846b08d4133420f97ba1d520fbc239258507c623f8dcc83731c042644135974634144ed8b09094e06e45ba4103820604d20b6c5e109c605967b8902a82072c5c5e6816502062a3a0b2c4e9002e219c3908a1d1731057e26e9666820704d400b89e910762f3458b80171e822e9430189e9084a2e64060899b0d9e1dcc3bc87c50eba18ac0814135826a2a3a0abc13f298d04d658b8bcd026a27a45e485e109d21c840ed8065022a02f49c08b98826b1bfc5e440cf8f0e0344067873682632a344f380851745048e3368673110d03167ff93a9104d) (ReplayFast.packedGroup 6 0xadc067813f02ea0a040c0d3f329e505d606e8181056e32d436780b502ea0ccc13693491916035405a8489027e03740c082b7196a1b3c0ba81df0e420d043ed80ed036e0ccc0ac826d27e630d20bac0dd056e06040c28b42827f037415b8489063e0c940768c351f2e084a067c0dd056e32d4390818103be0bec067830d001a0a241008340819f037415b80b50912077c0c08cb50d9e0bec0c182c7186a06b40c2872112c2257411680ed29e605641a08f831eb605d43ed8121293a04fc06781b6858f085467793f30606322c136815308c90836a7981d12a8a51744b841ad818203720cfc30d1145037650b82fb033e28bc06e80bd28da28ca06eca3305f603b4517872b033e1b3c0d68d8b170613a406e893b0cea0c6c1094155861a00341448155040309b426741ad8d9e0bec0c280ed145e1cac0cf84890bb6185430e82890a2609b451693bf0f9a1f143e3877b0fa61c5c41383510cf62e0cae08212833f076c0764183857606149d7947883030adc6324061800a01840068634826306140db4061816a00141068005016a4cec38c96212a8a09ac03c833700c204c40398dfd035a147a098cb2f138a0c4c19c411d89c2075a077c7c5184a4efc59740ed959e0adc4d540678136098201ac0350016019c1228e4280cf37047844035801600b478f82471c8500b6180809a8017002c82c4009801201e408a906f00120e4c06380c9001201e4077939b050200b401591cf0aba1aac01a806702563594a7a835f1092331a033c00900f200b401591cf01de157435591ee806b0a6c9b1934923ea57ec414402da29a0a0400480792736005c077802d267a473c2ae86ab006a3d24202829b23e900d601680170b72453499e91cf006a0d6c0df8b3d1156002437280d1004a0a0405e8067061a05cc0988d8f180a13f40cf4067802e00b42dc914d267a473c01a835b167a00242ae834901a2009414080bd00ce30146c7850b2b72060c0c0820080cf002403c8037853654ba01ac02d267a473c01b878f0fce157400b86e50b72009400480792b9a453405e8a85161200d416380b5076a4b845d0402d802e00940048079229a4e6ca42402ba9324cf407640098012473c0158f25266e4f9c016847516e100b68e794b10ad24f9c1d0848b20de473c99b94b10a5a15a41d090052426487c43485f709520eec49e84ee8057002479291cf252e14cc05b805f20dd00261ac8f25005a010c0878065021a02dc0638067001207cc12c802b0efe0172004c487005a0a1c8a68065004e03bc1408263061a000483990251a2240bc83a80091ba1019e1438065004e019c6bf837904c5019e14380b703e6017c6bf402d86b200b400688be805b45340138359005a007c03383531219019e013801f00ca453405a9559060e0c9a016c02707020194016802707020d7c2498bf5127a121c0328c8909620d6403382891aaa02e44308435125a12a408e9651006e1e1c407835908860bcc90b402d97ea24f41af95cb06b20bbc016440f801a128a202c017088d0ffe23681be86bb18341aa4035806a0d721fdc0171a1e0c6c57c43f7802e2be4192831f1a1e3e5c62a43f5864a385a098c13126c50b06160946687df164c2cb810282cf006c0b384a0879f17840b243c1875e48e21d0d1cf070a0e8493b82db243e54b422f848108fa4864909863f07820f3c6cf921d0cca218c3c8921f243a154c0fd906e879f487c909863f1f62141483743c18d3e0f021e5c5810a3216ca1e0cedd077f158c29841c58ac607121d8c26b02050e861c283a1239d0eb68a6863504ca186401243a1a4ee049c16d82e78d823b741318102824f16342b182db05c20b5499e8f0d218201cc792921f22ee41bc93982e71a6a049cb00921286db0db41114393848a45321c7c7590a710a96357866d0f620a942874385a29a0eb48e7906f229a3c34123921a84a34534122822d1bce09445938eb305ba214479682e505ea35343ca8ef286ff3eec8d3437b8c9e0fba096c0490259002600487aa86f30c340004377804e0244258805e85ef4fa495a8800858f4c042bc82c705ed04ae09582dd04c10dd686383d7216d0db635488410d1a23ca1b5c329004636ca1b3c185069d0cf60068380864f3e2403941d783ae0d9a17dcb43056e2712154d14d0eb228a2147c09b05ba095e2b09582845f0c9c56941cd8cfe2b220d5c2dd00e5067600282dd04aa02c4216419783be07544e740a3814657349f48d7a82df1b4c274832a820b15ec11840f1802e21bc0ce40eb8d222142044c0f1032d01c6572808900e20414012407180e208bc1868b57011229245728e5305f61a440758ea918e206140e68cea80e302245248b5703a633ac12b834e80b30d8c9b9805900e10226147808882770c94039408981120dac039831f02760222059c31f28b50226675872115ca076c1b58c97016606fc012834501121f5c3e9876d0f8a05bc66e82a919d232644e3817b1b4231140d58203167231c415d94788553325c675836b037e0cf421082a886d72b9418d8ce9051f0a3c19ecb3d19c90a3e6758721192e02cc57284210a1220dc3ee8b5718e23ffc19e87cf030a3374147920e808b03840f2869d02a201148f343678a8a12b21b2c00d05110cf667c907f10561f141868e53257a0aeca3d8c70820b2d5c52480c1062e292415981df020a)) (q (ReplayFast.packedGroup 6 0x9e1178a708007009c0068003005624ac0328003004e0d9412c8aae804f000c004802b01224cdc5bc800301224cdc1448065274a0174004802b004e24ac94580b9127a1b0409f80dc8123009c0158f53004e00ac004800300ca314c1c093a500ba25ec85389410b96331470d84f31bae13bc06e83b718961b242d7400380ca031c001805d004e0244258879d05c50246015830d000240f202ec00900560244a4c805d061a0034000817480bb02440329499016e043408780090056009c1bb84b1206e24fc3bf805d078a40e2048c0090302375c9a78703167a079416e87830056009c03281171ea64e9404880db0356251c7c4418180ca24f401580270f063d4cae582dd0962002400b8ca7035603741889453036616bc3a183550d2210e410e835f07ce226c40683d882eb410c1ed90368027008c0094109895603b6076802302120d642d54109804607b41c280ed01a24862076c109030203b4084900506b2008c00b87b32c4903b6076810902ea06061d0900481db04240118fcb07420d640c080ed0c92060e0118288830304247e583a1002e1ecc1ac80231afd042601d8108823f015408f87368213008c90e813d004604248a695051be641bc0c082dd03060e14128824506b213fc67896548307059c09e801710de060416e80230306473c6d58c512a5e35742bf83870b8e3d9a0c1d33d02cd06068a68167004607b400b824f0eb202c41b0412788ea5352084d06f02ce3ec41f491cf070a491c09380230c22155c0fe878d109e042420a8527030606041b488688307059c093802303da005c58989ea830304f412f866882133ec41f4838502ce473c2b1812701da04f401181ed002e00748a68181061a042405f92ff0e6611d41678dc682eb059c0ba80231f62060c0ce819f07d22c0c805419f82ea00ec0768250833b0d6401d80231f620fa4648417582ea059c0c1c127243d05d6056816705b60d6401d80ed00463ec412a826f02ea0fa47d38d55077a0dfc259837118a105d6076835900760954a1080231f620fa4a88403b802e00ec0b340ed82ce03b410480b081db008c076412782ea0b5c8a682dd049e001405880231be6005c0ce842d024e06063ac836082eb008c14482dd01623c343244167804618d20a3c811099105163678892826b001499840df80c21e4a06ec0392af2367406e831b01be02b414240df802e281a06ec039194e00e46ce80ad070500e606e831b1b3a00e40568ace8073037401c831b085626aa01cc31b15a62adc18d8017159e3e246ce880517ee17cc393830d00c22724538834300721f4c15d876f257a073206ec06115a232dc0ed80dd1462005c65985e118ce1b3c9dd84e9168903765688d9d0856104c0e88c8d0046001431840ad83da008e0068017003a17942e985e70046037c056814501ba12ac3008409038e007403988bb15f9037601180df028a003400b801d0bca174c2f387332b7a146c03981bb003a22ec06e40df8046037c056839082570dbc8f0839d1111037e030914c81bb3e2411d84191ad502b6011814500460374056835e816b0d7c13140ad816a4aac05640dd801a008c13140b58936008c2c5800d0bce02b42f283d4815b00341be8262809b1c2c0dc40138ace581c2f485c90c1e0134023801314aa13e400680b506d61cc405640b584d6225c3498dd922da1a1c09a40a785a241b204cc01f00c1024e2ad827280db50dc036402b8056002404c811501be386c6eb860d0f7650242fe8203014e0d7404986a5002e01842118421096e2be447695a9093e343a04cc02b1b0600ac063800901be0af400b8061095607949708295125a1dfc59e816708ed00ae004802b022a1a9400b80610846108404c85db001a0cf499b801f17ea53d41af893d11562d94039842108460cec0b882fd0b4631e204cc02b01320a2202fc011091d00ae00b800901ba017c0b18061016a108c01280c9018e04ac015813f028e53d4a974147863e01ca09fc4230842005c25b85cd07f5017e063800900c2108c06e813f120e017a09fc0dd004e005c05a800900c2108c01280c7017a04fc02fc79d00bd04fe0ea84b1130a253418680e1830a0b0a02fc017016a00240308423004a0a0408780c70006009c070892d0efe017c131805d0c66598a02fc10f01c2005c05a800900c2108c01280c7125a1dfc048805f0842032419283f7061204fc28187e4827f0b74761848d00e1037600b80b5001201842118025081a031c05e8ccf144625e40f280dd0f3a051c0ea8c6b19ae0614367872109d20b0c0cf81fe81bb01840048017084602d4012812b00563e4a05ac01700c208b40328009084210342118c0502c649ea030c061016a04fc0ba85fd022a4b8414080dc82eb018405a813f0406005c004818105060a040ba86a5014e2d0c5389559147649720c0c061016a4d8c9a48705269e033a0bac061016a037c00b826d05060a0435280a725d2386caac81cf02ea53cc0d48b8b172a197a0bac061002e19aca69872d159e319461a8341030a05643a0413f81be502414e80cf0502386a06ed349019f12ac0044061819e037409f820900c104fe06e80cf016a0034076c7330d89018606780610289037606780b508ba033c030823c819f007405a848901ba077c15b8cb5027e033c3e287d325ce060413d820d01d9033e05a848901ba) (q (ReplayFast.packedGroup 6 0x66c16d82810096293c0fb8233275a11d47f2901b0f0e458c849916121be457c338915684670a6ca1041f782c2019463a8127061a06ec5848ba71722077c1b34161a67a08ca097c2dd1755049e81e819b00ca0b6c14082d1060e0b74119817f02c204bc75381f7024e09320b0c7991ca2049e0938160825f02a46a68787023604bc0938d5702c3158c025937702c257cc7828c7d095e1c2c1a588c6825f1ab409782e505ea0b22119c00d150d066e03282db05020c1c123825306a20cf481e82dd001a0b04119838703363fa21c3d14d07be20fa160cee51ddd066e8b590e30582452484b819b10690d4600683d884a703448ae824780ca0b6c140800d048e0b74129833d02fe02a41a8933d08de1274012934b24124404799901120ee48dc5b784df219a50848fb4351a67a3132129c2dd048e019416d90bb092211b458681a903a60c345c983671769091e16e80d100ca0a0400682db06a20cf499e82c1075e0f4c12982471d8d0d460688035092206fc4ad835126961ccc72740db86160e1c20684250b8e07ca001c00301b5004e0018012814f000c05341978006065a187c003061d0aa600182a8871f000c1c7417f800613d20b7c00302dd0026004817e8853000c2314423800641b2162c009058910860018a0e883f000c2c14277800609da00ac00300290ea600483a8817f000c05f41c38006070a20cc0091c81104e0018e38878f000c1e34407800618da202c00318750cae001832a8803000c30b43fb8006507a18ac00306290256001809487ef000c21743d7800633821e2c0030e890ef60018a7c8777000c5cf42bf80060afa1dbc003193d0ed600186d2873b000c3ef439380062952072c00901c90e460018e0683e3000c0f84387800637621c1c0091bd50dfe0018df085b3002416c4379800620ba1bbc00319850dc600187b286df000c7394361801215da1aec00309090406004810086ab000c68443538006332a1a8c00319e50d260018538868700244b8433d8006204a19dc009130d0ce60018910866f000c365433380062842193c0031d610c260018d6a860f000c4374303800628a2180c00312ed0bf60018c1a85f7000c55c42f78012258a179c0030ed50bbe0018e8485a3000c40e40cb8006032a0f3c00303cd0b1e00189ae8587000c4db42bd800627ba152c00311a50a5600188ce850b000c4f042738006275212fc00313ad094600189bc849f000c50f424980062762122c003135108f60048546845f000c4fc4213800626fa106c00313d908060018a0083ff000c4fd41f3800627720f6c003148107960018a3e83af000c4f941d1800626b20e7c003137507360018a608393000c51941bb8006276a0dcc003135506de0018a248367000c4f841af800628b20d6c00314a506a600189de8347000c52f419f800627920cec0031345062e0018a308303000c4fb4175800627fa0b1c0031369053e00189b0827f000c4dc4125800627aa08ac003142903760018a68819f000c4e740c98006268205cc0031425028e0018a648123000c533406d800627f202ec00314c5011600189e28057000c4d9401d8006053a00bc003065605bc369897703ae0c3a004c01d000702440018849000600244ca802b002e16e2015c00900ba0244001832100564cf402292651aad0116001952f008900ae0488009064200ac356926500da033a004c02b06160022022c017008900ae01584bc808b011402c402b8006045405c802b008a079404880030eaa5374025929715b24eb40e4853308ea0b3c051402b8006005c02e802b00b202e46c2402b802e017405e84eb019200240018059005610340b18cc91486335a064c0170012000c0d740b981220b7459e880a808b02e42f0804481730324004800302c60492022c0c9167a03740648091001a12f49a784eb0e0a04fc49e8045080e4eb405c84b30cee2b1a09fc0c901ba12f42758009082202441868017191a288c40c8c828173032406e89c9097a13ac26580bd0056024418689a50faa217c3ed877b0006005c9dd86e70dea196c31181c91ae602e464c40dd80120374092802b002e104464384d1016e288a092c411191d037609f80c9800604540488009061a00ac65382df0fb61dec0c040c7a22a40dc1248ee2812301cc00b8009018e108c092842115f2000c18b80910976081408a40c78012049400b805d16ce329c06380c9031605d406e83110a1a06ca0bac18b00ba000c102822d005605d422f8aa883170024092801700b20174653830b03161f6c3bd8017024a01640048181817a109c19b89cc82eb00ac09284d90b29049602e8175024a07cc0f28003269e1c0c9d280c712da0bda0bac12503ca000c2e8862703ca161c004413f8006058a092c12500e604fc00b8025167a00242118d9c827f000c1304125800608c208bc00310c902d620080b4821f03ac2c082a4821b02b402c40eb81d610b2045c72f0046049497793310115036e52a914c816f075452181a307ae19f202cccb5159e076c390806106861f6c3bd8765168602dc05c807100b233e465640b989ce55a202ccb4300c202dc521871103b61c841a187d30f8a1f5c43587bd10361db43ee895d12c2117c22584eb1942369c65981d1208e0164a37808302321edca3d8c64816f02f45a180c100ba28ba048c02b00062bb202ec0030229) (ReplayFast.packedGroup 6 0x1ae4031803d005200340468f910b9e12cc054860d122e1fc436c40a9801a08da04fc49107fd018e0008010807b0b6c008402980220c841ac808d005250dc031803d11b20e1201ec063011a00f4008802511564cf413b840102aa0272031c03d0ac6018c0f4808d0e16004478686b105ba00346d38349267a0b3c1448d3f0cb209b423a81bf1b7e0052031c08d002200f42b18e6500c5005600a802480c70234008803d005250dc78682dd0d720d64006828b054606f428d806111b2262c1c283a108a6018c0fe878723de5494860403d802201940148995011a100434f802500ca0034a9a93c50bc247ec2209238805f0adc1424029a4ca0234354808d0d5a0094008800d29090046054802f002219b433982d702e200a411081f50ef9004604f802f0cda19cc33a80110152196c046926501561ab436387190e6209b401e40aba8a61b0c735827b067502a600880650082272c017409f80224bba00ac0150282027204bc09d004900f6200802504ee2b2caf5809c805f1b04008c01105020044032933d0536058200dc2b7033d0046046840100220aec2098349005e1604609828904da006c15a82b3049e1b3c19783171aa5006e209808d004a006c04e402f882601940468401002208c4012809d003609b41448c1d053d006e0468277030a1b3c012834905760cbc3e687c50ef61f4c5ca8827037e006c0cf92e7034a0dba00dc08d04ee03dc0124011811a004417185610cda043c61b86c70052039c140828300ca00f40d58025056e0dba008c2e100360a0416880111db2348a00dc011011a025c144802f04da09e413d82e11e1a158c19d8d871b76114400d8afb0b0218941a5823c803704f400d814d0b6e005204bc011027a157c60e857b15f6019414f8231029a09b400a402f811a026c170828904da004409e808d005e08c400a814d1db22bea017c2e1051209e40088097005d027615b8250805f4994af9802f0d3e387c22f806127c63a0c13481a1124a090c1b78e5f07d235a2046c72f004603b4362928f00c2023415382b3081a075a046c0ed0046036c030405d81da026a021c04302d20f8c787405795a62e9c04181c8808705a41ee8844806302744388809022a010c15280dd052a0f140e786f30fae01743de8f070eda05640ed872710e21a040bc817b25f61a9c08c812100ae283401885730a9a19040468753023617b43c28cb90da21c8a02ec6f30fae1db40ac81db0e4e22dca9c809102f616342cc8023072e0e7c092938f00ba1ccc318813503da4e7c100409d81ba1f7437981ce80870c4c06e403d845a0b7411882890f620f2a00ec225082206da00bc0610005001e78b806080030a0416d80c30002045c00b817f013e0b3c99e82651fca08b4003831f1ccd005e000811715da000406182dd05b612d2003d03d1dd200f488783d12279001621491ce8003001400e80010086001c0618281060e0c7c054800d064a0c7c1ab80af0139001600e80010086001c0618281060e02ac0028017015f4d241c58160803b0004021800701860b6c1408307017a0b74192831f003a02a4006835708260c3412d80af26920382057c413061a038414e829f038e1c3c6b784a4803b0034055800504b6005c9a483e51ece0072055c31f015309940308e671c89010672280608003032c00380c3060e00341928001063e38d43e581e706ae027438a825904b6010204ec30306663e5c17d4041843222e403040018196027416e830d0002001c16d8041018608b4006855903fa1e2493e800d000e15640618325015e02ac0548281060e02f418682cf063e104c06a80f50212038619583b501c20c3a084c77702121c3c3858659047211342784109801a1c54443825b0ad503d6057800d082d0356116861126960014a8f8357031a12e49ca822b09de089c2b6846f0256167204ec0cb015e0034003906920f5001e99e809d02fe027c19e80c3045a0b6c14082d1017a0034084828b2692497c3bb87150e1e17ac1018259042a049c0cd83c1001a035483d855120361e1c00380f503de483207ac00d2209035618680f5205a419c06a8275206103561e4854b0c321e8c3d080070fee49f43d6884b0572178c0cb92e70fb6201c08f80d51e9a044c1fc411f832e2d3c1d98187069d03d62a58619061a406c3c3878b032e001c3d782b901ea3c7487940f58a96406c3c3803d0c320d341e485bf082a4b9c39087d70fb61ef440380f51e9a553c66a8c3f0362513a07ac03d03d6137c08f80f507f23354a278c3e83370cf400684f70336152c7e68fdf0b82544c13a419b9d723f3c8018fe12a2e163a097cb3314f222445b54127809637846e486ba8213027405e83b506560c34187841301c102760bf80a901860a04006934b000a135c04e835705ba05fc055833d001a030c002951f08b213bc02582db060e04249d687e50916126c0f383c6821305fc2058108818704bc99e80c3024e01940b0d52f00c1030e09782dd024e066c16d800d05020c1c99e8d6f297a0a6c0618336825f04bc0328f1705020b6c0328127053650840b08eb51f9a3f7c7ea901300660a3411a4161825e0a0414d9421001a049c37c80db03360194107833d0096293c1e0816108d6441483d90d116de48320b0c00d075904be0308127824e058416d81f7025e019482041f7801a40f40b08685024e)))) (q (q (ReplayFast.packedGroup 6 0x4c60e4805900c20c8ca2d8b7f0406571c5fc40898ef60614044813082df141c030800282d3076c1a287d70eda07820b3c661265610720b0c01315d904be1f7802481c721840714021804204ba002c0210009057e010825680b3008402c41578042103a0aac021051d0536010830e828f00841544145804205ba038c02100e100960108024827f008413b413d8042099a09ac021088d04ce01082ae825b0084ac1412b8042070a093c0210d51005e0108016823f008419541198042100208ac0210745044e0108af2821f00845e3410980420ed2082c021072503de010857a81eb00840f840f180420dfa076c0210dbd018e010806281d700841a440e780420cca072c021064d0386010830281bf008418040dd80420bea06dc0212b61036601082ee81ab00842dc40cf80420b0a065c021049d030e0108abe817f008454f40b78042033a058c021156102be0108c1e81470084051409180420242036c02100d902b60108be68157008467e40a98042306204bc0211651022e0108bd880bf008462d404d80422c02025c02118b900660108c20802700648b080132299006600c83e32299006602580191efa537401d4019a29a0f8c00c404ba29a0f7c8ae403b8002029c36088db112e0ec2001c0210005008e0118021056a0acc0674023812e00860b3803b0042012c056802300be0134104892b09fe005201dc021009602b40118167016200544954021815602a404580b104de02ac054808b00761804056825501da008420481bd0e7e08c418540218afe088c010836c8157022cade80a9007602b405588970616037a055c08b015200ecade80ad112e0de407640a982ce022c1988208811702a4025c0ad00ca0004025872f1c1a012c045933d04a9022e39780ad0e0e022c2d4885101d61a4435f864d028d012e056804b01e2059a025c0ad009602ac00a86031e0a032a055d33d112e4cf402580ad02063edc46d40a9a516060a04fcf510d42405204ecf0d014d026e5d386ff1611023619181ca80370ad400d407789a602da033c31b06c5018e008835480bf008c6f940418046535a01ec2b70d2d00d618f8d888053109c0af40218d660ea200ec2151045005e214801d00b1003e233952e8013008c0068105112d001e003800d011a00841308035004200a40038017011a169c006855f00461494a6b887f291e003c00483b922da0d8403a8e670d1e017c154400f802e157c003808d001a0bac01194d7005200d40108bf502c2367c93c93751f621f2423a805b01f2003c039403580460e4a010c035002f001c0118041001a09ac0068007014e1014360856500460e4ca6b936a800f003400b8021000e14bc2b2855f05fe098c03482bf07f653e2003c00d004200f413182030052005c01185db00e621e41dd81a706121ca428887a700d208fc10c837d00c250dc03b8423000d00f645583290b02163400b8023001a176c039800f10f20eec0d382b1106208fc2f8940904750086150801786d6008c00680170aca159c19a839300060b9c030820f1dba085417d401786d6005c010803d00ca3c5a01ec00d0042005c1b582630436007c2118f168043005c1b58023001a00841319559043a0f9c1af95a509320f5439a8d968043008c00680650eaa0d6400983a1071e453200bc023002d003e2af858d007a008c00685db00ce003c09f818b014616e4120954b061217cc0998174801f008c02080210136018c00685a70abe008c01a82610456003c001927902c1018e01194f500c5026e757800d0042157c0119437083e21fc0ab816126ea0f0c93c4021801a023417580211db2072a010c6910abe008c00685a71cde00840ee838928b613b404d812d07260aa2010c00d05d63b643488e6f0046008404e841f11b20c0c02e8758813b003476c855f0046535c20140218046003402483fb091e0084072841f11b20e841ac816081372fd41f383b92b250236011804080cf008c34f8e1280c70034033403d804600f47098023034606bc01e81cd0b2600341fb8063007a073401180030046003418095590841018e01e80230b72067c0068393049501060088002807b06bc011800d007a0104a1b841f11b2018c046805d2a5d02361ac8f0d07421d640b14063801a1b0400f80070aca52c201ec0231d5e00f2020c023007b0c0400140358046026a014c023000500560088063005200f40c2801504e6074c01a8a7f069d00f6031803c8053018c0144015855a0044031801506ba0dda00ac063066e008c2e381f301b217ec19c84070b1a00f40148185006a1b3c0ea801102061c9c0ce835d07221dc43eb87db0fa6097c4359507008256240a9867b002a39fca1085810719018e15982a706a600441098201057a05d418c950b0fb61f543b287d110be05140888063011a33e405f408d8046171c22581d7036a08ba031d50b0fb61d943e981d5002205d43938023030219fc3b785eb19f207fc13e858d28a9010636787c50dd60a449df403d960a0ab4128403597020ab4092402996e60ab412440159b8a0a12008c08d066e004416e808d080200540468029007a027c2658063002200341908e93051215ac209804104f60e0c93294090d5a009404e82771b6a133400d401580c600f40148011001a0234054845f051200d41a4826d002902a60468029007a027c0df848d0022) (q (ReplayFast.packedGroup 6 0x54008802f035203140c28248805f00d40928251002a0044398802f00ee0112017c4eb0a290056036806503760584081806d024a00a40dd802b002a0c6c0ed802504a24b9c50d88e70fa600bc12f87c5027e3c549df826d05350056036801500ca05840dd406d804a00a4081820b013500d601a830b00520344036831b00c64d6a036c0d106164d6201ac007004a043c00d9160805303ac00281df1522009409a80d10856059200cc029000a022400c4029806a080400c80291846082c5fc4035803200d437f8019006a00a458f820b165500d60148175063601bc03d8f9700e60c7c1064029805201b40ff81b300de01ec1928035022219d40d283f50a86083401e802d000a02ec1888268806b01b401a82130032178400280190e56362c15e406d80320adc0018019006a1bfc21582b703be1784037807b00da044404483f5034a163458d831110b501b601a801908560adc0ef816c806b00641008109006a077c9b384310fb62a8c3af8085188e2cb200cc019012e020405f806d011601bc03d83251f2e02ba040c0bf00da03f4045406d810e00a40548083017e1c8403681df00de01ec046811109ce57b40a080af020e020436781852b66329415d88a2811b02fc0d28305015d021e037831f00f5020e7ff87db00da0164212814a805300a40848b2d0032080421986e880530204014808300d900a60f180810d9e00a2041c53f012d02065f58b1d015a1bfc15e406f845a0234041807b002a021c00c8013010201ba043c07b011a020c2188087002a004c04091610bc22cb4060841b062e2a8a040c01501010236041805917f21bfc58f408995461bfc536406fa2c2004c04b8fff018213a43ed928914de305c1db800100dd020e0d98015002601b403d82010bc24584040c39519b623da03dc0651702009400a85e1002645841ca904116e901be8b083db018d016e05b80cb18fe024201ec05b1e1a00f416e808902bd00f602d94eb1e1a0d6401e807b00de4cf4924808103ce04141c28759011a020c039408d9e1a01bca7582e3010204143ac8007267a53640a140838d3e0b9421c945b063a07041f087c30e92262a040c03d00de3b646dd94eb05c61cc43f6865111be359a037c03d064a01ba013c2e305760184013407b80b2018401e805b29d63c342c6807b061a0c94093808105be1f6442a8083037621f45ce933d286e2dd473182aa81073c3402d8d56810300f478694eb00b601ec1928d57150901ee118807b04c22a1203dc06105a5017e2f08034807b158c786812d0ac6036c0e280d50b1a4cf41b2831f04da01ec046803d1d7e18ec06e8109029a047c04180e6807b0c342c6803d0102163405083bd119900f602d856301b60c3406e805f083a50241518159019a00f405080a310060792050cf0d1cb900f60d6803d01550236786816080f74cf41b2826d01aa0c7c186858d00c201ea044c26100dd02060028a8b033202c203dc03500f602040028a8b154d01ee02c8b4500f6319a040c0810069020e9df8d2d0f49020619f8f9701de1f4a02dc08100ea0d7c1df81150b0253ac78680891db2150c0468b4b2556347c28b8549050204140018fb100b61d64041408d811253ac08a82e30272195ca7c856329d6045404482e3077e02041af82bb0a8603dc10a80030212038406f811f04fe0532044c08106be2fd42b180f7077e045426181dd2556193423d82f711160b14832408381f20012040c56301ee020417583bf022a160478687fb040a0a22040c115077e3b64a7582e31e1a158c07b8081011a0be40a394830209020608a83bf1db216040408211002d020678694eb022a45343ac8005267a2a9202fc05f056e02e2037c0110025019e79e81951d4100ae34f8066800b073c06785e100de001401580c900ee4e14070808303a101be002802b019213540e74005848a073c064800501c23ffc3ea885f02d6033a002c1cf048a06e406484e9019e1784044808102c61c7414584a9266609b4002844b09d6053c0379349014a0742002c0c909d2033c42c88810ffa1c742f0933304da06e4163835b07e20fb405e80a10b8a07bc3d187f707660fcc00293750511022606480cf025617842748083819e1c74064934904da4ccc1224081819e109c0f180c90a26091203dc6cf145501e667d8d3880cf1664097404da34e48f490b86a3026d012e078804d1f2e012a02bc4a901c500d65698035039207640b78cb100b201846348b47068e115c5c59369174e1a443eb87db0fa657043b692c5193604c40a08ca302b602240bb4035806a072402c80610e5603d40b44035839201ec02c80610e561ea43eb881b10d601e465b8083006a328c0be806728de562431f810b02b900d60418c9b00f232dc0308059006a17cc0e487a90fa64b1497e82030fae21ac3de872b01a6020402b81d902de32c422580b3195630e41d381591e0e1e9433c87250a9a061c0a4408380f232dc0308059006a17cc0e487a90fa64b1497e82030fae21ac3de82930e56034c02b81d912d6260465180b318720e9c0ac8f07040e03a433186790596170c3dc40798276015a01ac0f500ae00d409d8cb6806b01640308129168e01642c881c90f521f5c43587bd0eda2fe403d8057010601e40a99063006a30e434083a705e25144723879b1c95054e0a9815902b630e4651869b0325) (ReplayFast.packedGroup 6 0x150a001c0d90006013400c4021805a001e13580a7062a008400388be804309ac0538b5f016a011a00dc2e3008600140998039091a006ca6c401d955e3e42008c0110049002618f82650012080c00b861900520304010401985160112005c01d00310016002800a809b0a2c0a2404b800a1a5201fc03f0031011e0028ea2808700144cf4041aa8a006201dd409003100e614580e0806f0a2c06e4035800a530a019c0051e9500c610b8018805f0a5c00c402b84f60062013c27900310096002903c8047001482c401b842a006200bc00520f10056002906e8027001483d40099ec600160028013072a004c0068017112e0022009c005002a004c00b80d6802700240098001051209b401740138002305a004c015000b006c1438013002e09ac01e801b000a00241b896548013004c00b826b007a09842c0800500120b8c1d586b30d5e04043fa96548037004c0048017006a00f4011828304c218cc0158061004e00160028025050e006a012c0050012004c14180170049006e00280070012004c01a82eb0abe0b8c01e801b29060cec2e5802b00c2063a015c0172a5d001600280130012005c0118281004b18cc1304023804a22fa002c025000a005c0d08022800b001402f810c800b00940098009002e001414082610c6654ba002c005004a004c00b826b04c201241448649042a0a6414b827b0e263d840f3802b00e60e7444a834280573ec41cd8f94800b004c004801705c6098400280250046005c73c8031034100160158013002e00dc0028557006608b400482e304c207e43c787570ece009401c808f00a6015403e8cff03a60304272821f030a030c37f8ac28073005c3aa80312a5d00de0b98072806b004c00b826a806300241af92bd002e130c0af402b80560f6c802402b9fee00960098017007a09aa009c013001a000445f401385b6004c00680350026009400b803d1e690096000822d129e1e1c08d8013007a005c1328203063e0c94186800905ba009c30c836508260084025826d00b600c42658eb5004a11d439c8f2f00563ce477b8dad10e606440798159079900962098071004a050420e816700f100c600b803100ce1b740608e9c80633a3c1f58eb6804f005c7744013800200f400680132472009c2a8800d002645840048031007200dc07c800522fa483409084c100fe018201cc2dd045a00cc0fc8787101e00f400b800d06d200dc07c8fab247a48bc25c80570a4500de0068fc0804f0b740068013045a00cc0fc878f0ece0024018803722fa48f491a8121004d00de00680131f8100c600690150027004c01c803d063e0c941868fbf01f20d94018826d0bc2016a009c03705ba08b401981f90f0e046c01e801704ca080c18f8325001a0c34004803b002618641b28021009609b402d80f912a23e140c492af013d00ee265822d006607e43c587af007a005c132820306b20c7c192830d074a0d94209951d0516004c30c8dd10042030407f813d06f60d0201bc03d006e48cc01b803d07d63efa01cc03d22bd00de00b8037002618641b2826d01f600a201bc0130c3200f400b826504060c7c192802109d2012a01ac0171e6d00ae00b8e9a804f11c4a624009804e002401e8017059e225c00a4027801200f400b8d4a8037005c0ab400985aa0b5c00480010012009c00d80611c6e1ed200dc017050e0a0406b8d310f1a213c2ae801506b60b440158005084a005c130826b0036051a015c01719220f6c3ac4027802e44c4015802700120a0401b80e080572a64784402380c2016402f91608037005c10a829b29f22af431e87ef022500261678008801f00ac0314009802e006c0038009002a003c13581570a8634bc05d952f18a1002600b8008801f006c0038017002a09ac0ab8ed9112a0d0c2a191310b96003c030401b802e00d406b855912f601841ad807300360e6c0114035802e3c2454c8a570009002611688970abe0022011cfb1087a03e4333401b802e010c4224017802e00b41fd806905b60e0200bc023008e006c243801504b2003401682f308463edca588051012614b40fd878724e2045c144827126fa4a2c00b828b05da3ec47258374804b038407380dd023e0424af380e48047121c00d8015005a0bcc0118001001a305a011c259001a018400f806b05fa24342eb82708037027400d8413005a0c541c0848700460bcc00a8025003e00d45fa80b529ea399c1748283089656a434488a906e60c22012c061004a318a01ad559003e02d40b88f530212047c0a680dd028a1c6c34c85db1f0d009603080392299008e15f802316be005405a83150ce6026460b80411281008e1718c4b0e6208a43f5401b805a009402394b11f6e14bc171801b05a2019401195450599006e2438025008e0414003802d00060a2400d803504c60afc4aa4025890e00b4196878d109e04148e780070aaa00541798003062a01842eb8f911aaa3ec400f937d201e3c6c21e95a907d20ff4aa2804d02460e72011c06d0075006e45580250616006c011813f0a260462036c0df0212047c08e814c808b22ac06f8109023e13340a6403581be078c08f814d0a260422017c24305660ad402d4029861a016a00ac02f002a004401481db004a4d9c3ed8045006a2c62022c02903b60054008802f004a034421583ce806b0094068842b1a5100be014812504a2))) (q (ReplayFast.packedGroup 3 0x1e0168005800a099401280611e2e09ac18f8e670502001401280611e2e0994135831f1cce09b4006801300060022002c005004a01843c18015002e0e640114005804a01840028095006500160128061003e01ac002800d04b20bf400e8288800b0014012800300e6012c01b80411bde123434440038022000c030802480070c94003803d000600640108261001654bc2d880ba803300f40f3801904c2002c0138e672a5d009e1308031050200bc013802900920b640a84029805609842d3803d009e00fc20c401984ba00ec255805c8007001c01e8003005a098400c96312a5d0066016803d003202eca97401982e2) (q (ReplayFast.packedGroup 2 0x2678b80a7003d001e0028007007a00940238060800f000416d8262800b0014012807500c2000416d83fb04d600f401a400580020b6c1eb8260800300140018155000e00040054007800e0022005c0050006001c00582dd02bd002e0018005000e055c144803d0012096c00e4009800a00f4130801b0049) (ReplayFast.packedGroup 1 0x14001800101aa005a002c001004a003c0304001800e0014000802500c2002c16d80088017000c01e80ed2a5d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37006 : (runProg 6 (evenMask 217) (s37006,get4 s37006 0) p37006).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H4_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z751 := (m.upC 14 1 [10, 6] (by decide))
  have Z752 := (m.upC 14 1 [10, 30] (by decide))
  have Z754 := (m.upC 14 1 [6, 30] (by decide))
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
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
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
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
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
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2533 := (m.upC 48 1 [50, 16] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [52, 32] (by decide))
  have Z2536 := (m.upC 48 1 [52, 16] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 0 [48, 60, 20] (by decide))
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
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3249 := (m.upC 62 1 [63, 58] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3252 := (m.upC 62 1 [63, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3256 := (m.upC 62 1 [60, 30] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3347 := (m.bitC 2 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [30, 46] 1 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5899 := (m.poolC false [23] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [18, 36, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [20, 24, 43] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h32 h38 h44 h76 h82 h86 h88 h90 h94 h100 h102 h104 h108
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37006 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3682,(R (R Z7147 u44 44) u108 108),(R u1 Z3 1)⟩,⟨(R (R Z889 u22 22) u26 26),(R Z4812 u126 126),(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R Z889 u22 22) u26 26)⟩,⟨Z2022,Z5485,Z2022,Z2022⟩,⟨(R u127 Z2840 127),Z6442,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z152,Z3878,(R Z7290 u82 82),Z152⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z4924 u76 76),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2180,(R (R Z5707 u93 93) u126 126),Z2180,Z2180⟩,⟨(R u63 Z3025 63),(R (R Z6686 u44 44) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z374,(R Z4164 u78 78),(R (R Z7479 u44 44) u108 108),Z374⟩,⟨Z1382,(R (R Z5055 u76 76) u126 126),Z1382,Z1382⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5862 u126 126),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R (R Z6824 u44 44) u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z619 15),Z4658,Z7630,(R u15 Z619 15)⟩,⟨Z1809,(R Z5221 u126 126),Z1809,Z1809⟩,⟨(R u113 Z2624 113),(R Z6142 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3462,(R Z6957 u88 88),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3733,(R Z7178 u82 82),(R u65 Z28 65)⟩,⟨Z961,(R Z4847 u93 93),(R Z7827 u104 104),Z961⟩,⟨(R u38 Z2041 38),(R Z5507 u126 126),(R u38 Z2041 38),(R u38 Z2041 38)⟩,⟨Z2880,Z6539,Z2880,Z2880⟩⟩,⟨⟨(R u1 Z200 1),(R Z3980 u78 78),Z7333,(R u1 Z200 1)⟩,⟨(R Z1179 u88 88),(R Z4964 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R Z2237 u108 108),(R Z5776 u100 100),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3073,Z6730,Z3073,Z3073⟩⟩,⟨⟨(R u1 Z414 1),Z4340,(R Z7508 u88 88),(R u1 Z414 1)⟩,⟨(R u90 Z1424 90),(R Z5094 u78 78),(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u49 Z2511 49),Z5943,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 (R u32 Z3268 32) 63),(R (R Z6858 u44 44) u108 108),(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩,⟨⟨(R Z697 u30 30),(R (R Z4733 u76 76) u78 78),(R (R (R Z7668 u44 44) u104 104) u108 108),(R Z697 u30 30)⟩,⟨(R Z1840 u44 44),(R Z5273 u100 100),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨Z2673,(R Z6198 u82 82),Z2673,Z2673⟩,⟨Z3519,(R Z7002 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3774,(R (R Z7212 u82 82) u88 88),(R u1 Z45 1)⟩,⟨Z980,(R Z4882 u126 126),Z7852,Z980⟩,⟨Z2104,Z5630,Z2104,Z2104⟩,⟨(R u49 Z2921 49),Z6591,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u38 Z262 38),Z4028,(R (R (R Z7378 u44 44) u104 104) u108 108),(R u38 Z262 38)⟩,⟨(R Z1257 u26 26),(R (R Z5000 u76 76) u93 93),(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2342,Z5825,Z2342,Z2342⟩,⟨(R Z3121 u108 108),(R (R Z6750 u82 82) u88 88),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z472,Z4464,(R (R Z7539 u88 88) u104 104),Z472⟩,⟨(R u32 (R (R Z1629 u30 30) u31 31) 32),(R (R Z5153 u78 78) u100 100),(R u32 (R (R Z1629 u30 30) u31 31) 32),(R u32 (R (R Z1629 u30 30) u31 31) 32)⟩,⟨(R u113 Z2536 113),(R (R Z6011 u44 44) u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3324,Z6882,Z3324,Z3324⟩⟩,⟨⟨(R u79 Z747 79),(R Z4755 u78 78),Z7738,(R u79 Z747 79)⟩,⟨(R Z1922 u102 102),(R Z5306 u126 126),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u49 Z2707 49),Z6311,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3579,(R (R Z7029 u44 44) u108 108),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3848,(R Z7256 u82 82),(R u1 Z104 1)⟩,⟨(R (R Z1017 u82 82) u88 88),Z4899,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2141,(R (R Z5665 u93 93) u100 100),Z2141,Z2141⟩,⟨Z2977,(R (R (R Z6635 u44 44) u104 104) u108 108),Z2977,Z2977⟩⟩,⟨⟨(R u79 Z335 79),(R (R Z4084 u76 76) u100 100),(R Z7408 u88 88),(R u79 Z335 79)⟩,⟨(R u94 (R u90 Z1333 90) 94),(R Z5036 u76 76),(R u94 (R u90 Z1333 90) 94),(R u94 (R u90 Z1333 90) 94)⟩,⟨Z2364,Z5843,Z2364,Z2364⟩,⟨(R Z3199 u30 30),(R Z6794 u88 88),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z530 15),(R Z4579 u100 100),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u15 Z530 15)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5183 u78 78),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2569 113),(R Z6076 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3399,(R (R Z6910 u82 82) u104 104),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z767 15),Z4778,Z7763,(R u15 Z767 15)⟩,⟨(R u38 Z1939 38),(R Z5447 u93 93),(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R u38 Z2767 38),(R Z6379 u88 88),(R u38 Z2767 38),(R u38 Z2767 38)⟩,⟨Z3632,Z7080,Z3632,Z3632⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3688,(R Z7155 u104 104),(R u1 Z8 1)⟩,⟨Z936,Z4831,(R (R Z7808 u44 44) u108 108),Z936⟩,⟨(R Z2028 u104 104),Z5490,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u127 Z2849 127),(R Z6467 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z161,Z3882,(R Z7308 u88 88),Z161⟩,⟨(R (R u86 (R Z1125 u82 82) 86) u88 88),(R Z4930 u76 76),(R (R u86 (R Z1125 u82 82) 86) u88 88),(R (R u86 (R Z1125 u82 82) 86) u88 88)⟩,⟨(R Z2184 u108 108),(R Z5764 u100 100),(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨(R u63 Z3037 63),Z6703,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z378,(R (R Z4186 u78 78) u126 126),(R Z7491 u88 88),Z378⟩,⟨Z1392,(R (R Z5063 u78 78) u100 100),Z1392,Z1392⟩,⟨(R Z2475 u44 44),Z5866,(R Z2475 u44 44),(R Z2475 u44 44)⟩,⟨(R u127 Z3253 127),(R (R Z6843 u44 44) u108 108),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4678,(R (R Z7647 u44 44) u108 108),(R u15 Z634 15)⟩,⟨(R Z1815 u100 100),Z5243,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2635 113),(R (R Z6151 u44 44) u108 108),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3489,Z6974,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3756,(R Z7185 u82 82),(R u65 Z32 65)⟩,⟨Z967,(R Z4862 u100 100),(R Z7832 u104 104),Z967⟩,⟨(R u38 Z2045 38),(R Z5595 u93 93),(R u38 Z2045 38),(R u38 Z2045 38)⟩,⟨Z2884,(R (R Z6551 u44 44) u108 108),Z2884,Z2884⟩⟩,⟨⟨(R u65 Z221 65),Z3992,Z7354,(R u65 Z221 65)⟩,⟨Z1188,(R Z4983 u76 76),Z1188,Z1188⟩,⟨Z2295,(R Z5781 u100 100),Z2295,Z2295⟩,⟨(R Z3095 u44 44),Z6735,(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u65 Z434 65),Z4358,(R Z7522 u88 88),(R u65 Z434 65)⟩,⟨Z1464,(R Z5099 u78 78),Z1464,Z1464⟩,⟨(R u49 Z2524 49),Z5959,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3272 63),(R Z6866 u104 104),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z4739 u76 76) u93 93),(R Z7672 u104 104),(R u15 Z730 15)⟩,⟨(R u38 Z1874 38),Z5286,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨Z2684,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2684,Z2684⟩,⟨Z3540,(R (R Z7011 u44 44) u108 108),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3800,(R (R (R Z7222 u44 44) u82 82) u108 108),(R u65 Z66 65)⟩,⟨Z984,Z4886,Z984,Z984⟩,⟨Z2109,(R Z5637 u126 126),Z2109,Z2109⟩,⟨(R u113 Z2943 113),(R Z6604 u104 104),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u86 Z285 86),Z4040,(R Z7382 u104 104),(R u86 Z285 86)⟩,⟨(R u90 Z1265 90),(R (R Z5015 u76 76) u100 100),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2347,Z5829,Z2347,Z2347⟩,⟨(R u63 Z3125 63),(R (R Z6757 u82 82) u104 104),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4482 u93 93),(R Z7544 u88 88),(R Z484 u26 26)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5166 u78 78),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨Z2541,Z6022,Z2541,Z2541⟩,⟨Z3328,Z6891,Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),(R Z4761 u78 78),Z7745,(R u79 Z752 79)⟩,⟨(R u38 Z1927 38),Z5310,(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨(R u113 Z2731 113),Z6334,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,(R (R Z7039 u82 82) u88 88),Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3859,(R Z7268 u82 82),(R u65 Z117 65)⟩,⟨(R Z1021 u88 88),(R Z4903 u126 126),(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨Z2145,(R (R (R Z5671 u93 93) u100 100) u126 126),Z2145,Z2145⟩,⟨(R Z2990 u26 26),(R (R Z6654 u44 44) u108 108),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4100 u76 76),Z7420,(R u79 Z344 79)⟩,⟨Z1344,(R (R Z5041 u76 76) u126 126),Z1344,Z1344⟩,⟨(R u38 Z2368 38),Z5850,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨(R Z3203 u30 30),(R (R (R Z6801 u44 44) u88 88) u108 108),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4586 u100 100) u126 126),(R Z7565 u88 88),(R u79 Z555 79)⟩,⟨(R Z1763 u102 102),(R (R Z5189 u78 78) u126 126),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2575 113),(R (R Z6084 u44 44) u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3432,(R Z6918 u88 88),Z3432,Z3432⟩⟩,⟨⟨Z811,Z4782,(R Z7769 u104 104),Z811⟩,⟨(R u38 Z1943 38),(R Z5452 u93 93),(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2800 u102 102) u126 126),(R Z6387 u88 88),(R (R Z2800 u102 102) u126 126),(R (R Z2800 u102 102) u126 126)⟩,⟨Z3641,(R Z7093 u88 88),Z3641,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3699,(R (R Z7163 u44 44) u108 108),(R u65 Z20 65)⟩,⟨Z940,Z4835,Z7815,Z940⟩,⟨(R u38 Z2033 38),Z5496,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨Z2859,Z6478,Z2859,Z2859⟩⟩,⟨⟨Z173,Z3886,(R Z7314 u88 88),Z173⟩,⟨Z1133,(R (R Z4936 u76 76) u126 126),Z1133,Z1133⟩,⟨(R Z2188 u108 108),(R Z5768 u100 100),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R u127 Z3051 127),(R Z6714 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4216 u100 100),(R Z7498 u88 88),(R Z400 u88 88)⟩,⟨(R u32 Z1400 32),(R Z5068 u78 78),(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨(R Z2479 u44 44),(R Z5870 u126 126),(R Z2479 u44 44),(R Z2479 u44 44)⟩,⟨(R u127 Z3259 127),Z6847,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z676,Z4696,(R Z7653 u104 104),Z676⟩,⟨Z1822,(R (R Z5248 u93 93) u100 100),Z1822,Z1822⟩,⟨Z2658,Z6162,Z2658,Z2658⟩,⟨Z3496,Z6993,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3761,(R (R (R Z7197 u44 44) u82 82) u108 108),(R u1 Z37 1)⟩,⟨Z972,(R Z4866 u100 100),(R (R Z7836 u44 44) u108 108),Z972⟩,⟨Z2049,(R Z5612 u100 100),Z2049,Z2049⟩,⟨(R Z2906 u104 104),Z6562,(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4004 u93 93),Z7360,(R u65 Z232 65)⟩,⟨Z1192,(R Z4988 u76 76),Z1192,Z1192⟩,⟨Z2319,(R (R Z5785 u100 100) u126 126),Z2319,Z2319⟩,⟨Z3106,Z6740,Z3106,Z3106⟩⟩,⟨⟨(R u65 Z446 65),(R Z4366 u126 126),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u65 Z446 65)⟩,⟨(R (R Z1470 u30 30) u31 31),(R Z5120 u78 78),(R (R Z1470 u30 30) u31 31),(R (R Z1470 u30 30) u31 31)⟩,⟨(R u113 Z2528 113),Z5978,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3296 127),Z6873,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4745 u76 76),(R (R Z7680 u44 44) u108 108),(R u15 Z735 15)⟩,⟨Z1891,Z5295,Z1891,Z1891⟩,⟨(R Z2694 u100 100),(R Z6222 u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3553,(R (R (R Z7017 u44 44) u104 104) u108 108),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z88,Z3826,(R Z7235 u82 82),Z88⟩,⟨Z988,Z4891,Z988,Z988⟩,⟨Z2115,Z5643,Z2115,Z2115⟩,⟨(R u113 Z2953 113),(R (R Z6611 u44 44) u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4046 u126 126),(R (R Z7390 u44 44) u108 108),(R u15 Z305 15)⟩,⟨(R u90 Z1317 90),(R (R Z5019 u76 76) u100 100),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u38 Z2356 38),Z5833,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u63 Z3139 63),(R Z6763 u82 82),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R Z4560 u100 100),(R (R Z7549 u88 88) u104 104),(R (R Z507 u76 76) u78 78)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5170 u78 78),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2545 49),Z6042,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3347,(R (R Z6896 u44 44) u108 108),Z3347,Z3347⟩⟩,⟨⟨(R u15 Z759 15),(R Z4766 u78 78),(R Z7750 u104 104),(R u15 Z759 15)⟩,⟨(R u38 Z1931 38),(R Z5433 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨(R u113 Z2739 113),(R Z6354 u88 88),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3613,(R Z7054 u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3864,(R (R Z7274 u82 82) u104 104),(R u65 Z128 65)⟩,⟨Z1038,(R (R (R Z4911 u76 76) u78 78) u100 100),Z1038,Z1038⟩,⟨Z2155,(R Z5690 u93 93),Z2155,Z2155⟩,⟨Z3005,(R (R Z6674 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨Z354,(R (R Z4118 u76 76) u126 126),Z7452,Z354⟩,⟨(R Z1364 u31 31),(R Z5045 u76 76),(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨(R (R (R Z2399 u78 78) u102 102) u126 126),Z5854,(R (R (R Z2399 u78 78) u102 102) u126 126),(R (R (R Z2399 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3235 63),(R Z6805 u88 88),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z567,Z4626,(R (R Z7592 u44 44) u108 108),Z567⟩,⟨Z1772,Z5209,Z1772,Z1772⟩,⟨(R u49 Z2597 49),(R Z6102 u82 82),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3439,(R Z6925 u104 104),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z4803 u100 100),(R Z7778 u104 104),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u38 Z1950 38),(R Z5468 u100 100),(R u38 Z1950 38),(R u38 Z1950 38)⟩,⟨(R u63 Z2814 63),(R Z6398 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3654,(R Z7111 u104 104),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,Z7170,(R u65 Z24 65)⟩,⟨Z950,(R Z4841 u93 93),(R (R (R Z7823 u44 44) u104 104) u108 108),Z950⟩,⟨Z2037,Z5503,Z2037,Z2037⟩,⟨Z2872,Z6487,Z2872,Z2872⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),(R Z3934 u100 100),(R Z7319 u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1168,(R Z4958 u76 76),Z1168,Z1168⟩,⟨Z2229,(R Z5772 u100 100),Z2229,Z2229⟩,⟨(R u127 Z3062 127),(R Z6724 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4322 u93 93),(R Z7504 u88 88),(R (R Z404 u88 88) u104 104)⟩,⟨(R u32 Z1412 32),(R (R Z5072 u78 78) u126 126),(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨(R Z2504 u104 104),Z5883,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3264,Z6852,Z3264,Z3264⟩⟩,⟨⟨Z693,(R Z4718 u126 126),(R (R Z7662 u44 44) u108 108),Z693⟩,⟨Z1830,(R Z5256 u93 93),Z1830,Z1830⟩,⟨Z2667,(R (R Z6179 u82 82) u88 88),Z2667,Z2667⟩,⟨Z3505,Z6998,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3765,(R (R Z7207 u82 82) u88 88),(R u1 Z41 1)⟩,⟨Z976,Z4878,(R (R Z7846 u44 44) u108 108),Z976⟩,⟨Z2084,(R (R Z5616 u100 100) u126 126),Z2084,Z2084⟩,⟨(R (R Z2910 u88 88) u104 104),Z6578,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z239 65),Z4018,(R (R Z7372 u44 44) u108 108),(R u65 Z239 65)⟩,⟨(R Z1205 u22 22),(R (R Z4994 u76 76) u93 93),(R Z1205 u22 22),(R Z1205 u22 22)⟩,⟨Z2329,Z5817,Z2329,Z2329⟩,⟨Z3115,Z6746,Z3115,Z3115⟩⟩,⟨⟨(R u65 Z452 65),Z4444,(R Z7530 u88 88),(R u65 Z452 65)⟩,⟨(R u32 Z1623 32),(R (R Z5149 u78 78) u100 100),(R u32 Z1623 32),(R u32 Z1623 32)⟩,⟨(R u113 Z2532 113),Z5994,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3318,(R (R Z6877 u44 44) u108 108),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z742 79),(R Z4749 u76 76),Z7733,(R u79 Z742 79)⟩,⟨Z1913,Z5300,Z1913,Z1913⟩,⟨(R Z2698 u100 100),(R (R Z6274 u44 44) u108 108),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3561,(R Z7021 u104 104),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3831,(R (R (R Z7252 u44 44) u82 82) u108 108),(R u1 Z92 1)⟩,⟨Z1004,Z4895,Z1004,Z1004⟩,⟨Z2133,(R Z5649 u126 126),Z2133,Z2133⟩,⟨Z2961,Z6623,Z2961,Z2961⟩⟩,⟨⟨(R u15 Z320 15),(R Z4062 u76 76),(R Z7402 u88 88),(R u15 Z320 15)⟩,⟨(R u90 Z1324 90),(R Z5032 u76 76),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2360,(R Z5837 u126 126),Z2360,Z2360⟩,⟨(R (R Z3175 u93 93) u126 126),Z6777,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4574 u100 100),(R Z7554 u88 88),(R u15 Z518 15)⟩,⟨Z1712,(R Z5176 u78 78),Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6062,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3378,(R (R Z6903 u82 82) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z763 15),(R Z4772 u93 93),(R (R Z7759 u44 44) u108 108),(R u15 Z763 15)⟩,⟨(R u38 Z1935 38),Z5440,(R u38 Z1935 38),(R u38 Z1935 38)⟩,⟨Z2750,(R Z6370 u88 88),Z2750,Z2750⟩,⟨Z3617,Z7066,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z141,Z3874,(R (R (R Z7284 u44 44) u82 82) u108 108),Z141⟩,⟨(R u86 Z1052 86),(R (R Z4918 u76 76) u78 78),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2169,(R Z5702 u93 93),Z2169,Z2169⟩,⟨(R Z3012 u126 126),(R (R Z6679 u44 44) u108 108),(R Z3012 u126 126),(R Z3012 u126 126)⟩⟩,⟨⟨Z365,(R (R Z4142 u78 78) u93 93),(R Z7471 u104 104),Z365⟩,⟨Z1371,(R Z5051 u76 76),Z1371,Z1371⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5858,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),Z6817,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R Z588 u44 44),Z4638,(R Z7615 u104 104),(R Z588 u44 44)⟩,⟨Z1786,Z5216,Z1786,Z1786⟩,⟨(R u49 Z2610 49),Z6122,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3455,(R Z6951 u88 88),Z3455,Z3455⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),Z4808,(R (R Z7788 u44 44) u108 108),(R (R Z885 u22 22) u26 26)⟩,⟨Z2002,(R (R Z5472 u100 100) u126 126),Z2002,Z2002⟩,⟨(R u63 Z2824 63),(R (R Z6430 u44 44) u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3670,Z7133,Z3670,Z3670⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3683,Z7150,(R u1 Z4 1)⟩,⟨Z917,(R Z4826 u93 93),(R Z7799 u104 104),Z917⟩,⟨(R Z2024 u104 104),Z5486,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u127 Z2841 127),Z6454,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z158,Z3879,(R Z7291 u82 82),Z158⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z4925 u76 76) u93 93),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2181,(R Z5761 u100 100),Z2181,Z2181⟩,⟨(R u63 Z3031 63),(R (R Z6687 u44 44) u108 108),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z375,(R Z4174 u78 78),(R (R Z7480 u44 44) u108 108),Z375⟩,⟨Z1388,(R (R Z5056 u76 76) u126 126),Z1388,Z1388⟩,⟨(R u127 (R u79 Z2446 79) 127),Z5863,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),Z6826,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z620 15),Z4660,Z7643,(R u15 Z620 15)⟩,⟨(R Z1812 u100 100),(R Z5237 u100 100),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2632 113),Z6146,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3463,Z6959,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3735,(R Z7180 u82 82),(R u65 Z29 65)⟩,⟨Z964,(R (R Z4848 u93 93) u126 126),(R Z7828 u104 104),Z964⟩,⟨(R u38 Z2042 38),(R Z5508 u126 126),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨Z2881,(R Z6542 u104 104),Z2881,Z2881⟩⟩,⟨⟨(R u1 Z201 1),Z3982,(R Z7336 u104 104),(R u1 Z201 1)⟩,⟨(R Z1180 u88 88),(R (R Z4965 u76 76) u126 126),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2238 u108 108),(R (R Z5778 u100 100) u126 126),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3086,(R Z6731 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R u1 Z415 1),Z4346,(R Z7509 u88 88),(R u1 Z415 1)⟩,⟨Z1429,(R Z5095 u78 78),Z1429,Z1429⟩,⟨(R u49 Z2514 49),Z5947,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3269 63),(R Z6863 u104 104),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4734 u76 76),(R Z7669 u104 104),(R u15 Z726 15)⟩,⟨(R Z1843 u44 44),(R Z5274 u100 100),(R Z1843 u44 44),(R Z1843 u44 44)⟩,⟨Z2678,(R Z6202 u82 82),Z2678,Z2678⟩,⟨Z3524,(R (R Z7004 u44 44) u108 108),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3793,(R (R Z7213 u82 82) u88 88),(R u65 Z62 65)⟩,⟨Z981,Z4883,Z981,Z981⟩,⟨Z2105,Z5634,Z2105,Z2105⟩,⟨(R u49 Z2930 49),Z6594,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u38 Z265 38),Z4030,(R Z7379 u104 104),(R u38 Z265 38)⟩,⟨(R Z1259 u26 26),(R (R (R Z5001 u76 76) u93 93) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2343,Z5826,Z2343,Z2343⟩,⟨(R Z3122 u108 108),(R Z6752 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R Z480 u26 26),(R Z4466 u126 126),(R (R (R Z7541 u44 44) u88 88) u108 108),(R Z480 u26 26)⟩,⟨(R u32 (R (R Z1630 u30 30) u31 31) 32),(R (R Z5154 u78 78) u100 100),(R u32 (R (R Z1630 u30 30) u31 31) 32),(R u32 (R (R Z1630 u30 30) u31 31) 32)⟩,⟨(R u113 Z2537 113),Z6014,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3325,Z6883,Z3325,Z3325⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4756 u78 78) u93 93),Z7739,(R u79 Z748 79)⟩,⟨Z1923,Z5307,Z1923,Z1923⟩,⟨(R u49 Z2718 49),Z6314,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3585,(R (R Z7030 u44 44) u108 108),Z3585,Z3585⟩⟩⟩,⟨⟨⟨Z113,Z3849,(R (R (R Z7260 u44 44) u82 82) u108 108),Z113⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4900 u126 126),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z2142,(R (R Z5668 u93 93) u100 100),Z2142,Z2142⟩,⟨Z2979,(R Z6642 u104 104),Z2979,Z2979⟩⟩,⟨⟨(R u79 Z340 79),(R Z4090 u76 76),(R Z7409 u88 88),(R u79 Z340 79)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5038 u76 76),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨(R u38 Z2365 38),Z5844,(R u38 Z2365 38),(R u38 Z2365 38)⟩,⟨(R Z3200 u30 30),(R Z6796 u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4580 u100 100),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u15 Z531 15)⟩,⟨(R (R Z1760 u100 100) u102 102),(R (R Z5186 u78 78) u126 126),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2570 113),Z6078,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3412,(R (R (R Z6912 u44 44) u82 82) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u32 (R u15 Z768 15) 32),Z4779,Z7766,(R u32 (R u15 Z768 15) 32)⟩,⟨(R u38 Z1940 38),(R Z5448 u93 93),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z2775 u22 22),(R (R (R Z6382 u44 44) u88 88) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3633,(R (R Z7088 u88 88) u104 104),Z3633,Z3633⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3690,(R Z7156 u104 104),(R u1 Z9 1)⟩,⟨Z937,Z4832,(R (R Z7809 u44 44) u108 108),Z937⟩,⟨Z2029,Z5491,Z2029,Z2029⟩,⟨(R u127 Z2850 127),(R (R Z6474 u44 44) u108 108),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z162,Z3883,(R Z7310 u88 88),Z162⟩,⟨Z1129,(R Z4933 u76 76),Z1129,Z1129⟩,⟨(R Z2185 u108 108),(R Z5765 u100 100),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u127 Z3045 127),Z6706,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z379,Z4194,(R (R Z7494 u88 88) u104 104),Z379⟩,⟨Z1393,(R Z5065 u78 78),Z1393,Z1393⟩,⟨(R Z2476 u44 44),(R Z5867 u126 126),(R Z2476 u44 44),(R Z2476 u44 44)⟩,⟨(R u127 Z3254 127),Z6844,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4688,Z7648,(R u79 Z657 79)⟩,⟨Z1817,Z5244,Z1817,Z1817⟩,⟨(R u113 Z2636 113),Z6154,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3491,(R Z6975 u104 104),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3758,(R Z7186 u82 82),(R u65 Z34 65)⟩,⟨Z969,(R Z4863 u100 100),(R (R Z7833 u44 44) u108 108),Z969⟩,⟨(R u38 Z2046 38),(R Z5609 u100 100),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨Z2885,Z6555,Z2885,Z2885⟩⟩,⟨⟨(R u65 Z225 65),Z3998,(R Z7355 u104 104),(R u65 Z225 65)⟩,⟨Z1189,(R Z4984 u76 76),Z1189,Z1189⟩,⟨Z2300,(R (R Z5782 u100 100) u126 126),Z2300,Z2300⟩,⟨(R Z3096 u44 44),Z6736,(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u65 Z437 65),Z4360,(R Z7523 u88 88),(R u65 Z437 65)⟩,⟨Z1465,(R Z5100 u78 78),Z1465,Z1465⟩,⟨(R u113 Z2525 113),(R Z5962 u82 82),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),(R Z6867 u104 104),(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R (R Z4741 u76 76) u100 100),(R (R Z7673 u44 44) u108 108),(R u15 Z731 15)⟩,⟨(R u38 Z1875 38),Z5288,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z2686,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2686,Z2686⟩,⟨Z3545,Z7012,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3810,(R Z7229 u82 82),(R u65 Z68 65)⟩,⟨Z985,Z4887,Z985,Z985⟩,⟨Z2110,Z5639,Z2110,Z2110⟩,⟨(R u113 Z2946 113),Z6606,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R (R Z295 u78 78) u102 102),Z4042,(R (R Z7383 u44 44) u108 108),(R (R Z295 u78 78) u102 102)⟩,⟨Z1277,(R (R Z5016 u76 76) u100 100),Z1277,Z1277⟩,⟨Z2348,Z5830,Z2348,Z2348⟩,⟨(R u63 Z3126 63),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z485 u26 26),(R Z4490 u93 93),(R (R Z7546 u88 88) u104 104),(R Z485 u26 26)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5167 u78 78),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2542 49),Z6026,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3331,Z6892,Z3331,Z3331⟩⟩,⟨⟨(R u79 Z754 79),(R Z4762 u78 78),Z7746,(R u79 Z754 79)⟩,⟨(R u38 Z1928 38),(R Z5311 u126 126),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨(R u113 Z2732 113),Z6335,(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3594,(R (R Z7046 u82 82) u104 104),Z3594,Z3594⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3860,(R Z7269 u82 82),(R u65 Z118 65)⟩,⟨(R (R Z1022 u82 82) u88 88),(R (R Z4904 u76 76) u78 78),(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2146,(R Z5684 u93 93),Z2146,Z2146⟩,⟨Z2994,(R (R Z6655 u44 44) u108 108),Z2994,Z2994⟩⟩,⟨⟨(R u79 Z346 79),(R Z4106 u76 76),(R (R Z7429 u44 44) u108 108),(R u79 Z346 79)⟩,⟨Z1345,(R Z5042 u76 76),Z1345,Z1345⟩,⟨Z2375,(R Z5851 u126 126),Z2375,Z2375⟩,⟨(R u63 Z3232 63),(R Z6802 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4587 u100 100) u126 126),(R Z7566 u88 88),(R u79 Z556 79)⟩,⟨Z1765,(R Z5190 u78 78),Z1765,Z1765⟩,⟨(R Z2593 u82 82),Z6090,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3433,Z6920,Z3433,Z3433⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4783 u126 126),(R (R Z7771 u44 44) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u38 Z1944 38),(R (R Z5453 u93 93) u126 126),(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨Z2806,(R Z6390 u88 88),Z2806,Z2806⟩,⟨Z3642,(R Z7100 u104 104),Z3642,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3703,(R (R Z7164 u44 44) u108 108),(R u65 Z21 65)⟩,⟨Z941,Z4836,(R (R (R Z7818 u44 44) u104 104) u108 108),Z941⟩,⟨(R u38 Z2034 38),Z5497,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨Z2860,Z6479,Z2860,Z2860⟩⟩,⟨⟨Z179,Z3895,(R (R (R Z7315 u44 44) u88 88) u108 108),Z179⟩,⟨(R Z1153 u31 31),(R Z4953 u76 76),(R Z1153 u31 31),(R Z1153 u31 31)⟩,⟨Z2189,(R Z5769 u100 100),Z2189,Z2189⟩,⟨(R u127 Z3056 127),Z6719,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R Z401 u104 104),Z4238,(R Z7499 u88 88),(R Z401 u104 104)⟩,⟨(R u32 Z1401 32),(R Z5069 u78 78),(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2496,(R Z5871 u126 126),Z2496,Z2496⟩,⟨(R u127 Z3260 127),Z6848,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z682,Z4710,(R (R Z7655 u44 44) u108 108),Z682⟩,⟨Z1824,(R Z5251 u93 93),Z1824,Z1824⟩,⟨Z2664,Z6166,Z2664,Z2664⟩,⟨Z3498,(R Z6994 u104 104),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3762,(R (R Z7202 u82 82) u88 88),(R u1 Z38 1)⟩,⟨Z973,(R (R Z4867 u100 100) u126 126),(R (R Z7843 u44 44) u108 108),Z973⟩,⟨Z2050,(R Z5613 u100 100),Z2050,Z2050⟩,⟨(R Z2907 u88 88),Z6563,(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4010 u100 100),Z7362,(R u65 Z233 65)⟩,⟨(R u32 Z1199 32),(R Z4989 u76 76),(R u32 Z1199 32),(R u32 Z1199 32)⟩,⟨Z2326,(R Z5786 u100 100),Z2326,Z2326⟩,⟨Z3108,(R Z6741 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z447 65),(R Z4368 u126 126),(R Z7527 u88 88),(R u65 Z447 65)⟩,⟨(R (R Z1471 u30 30) u31 31),(R Z5124 u78 78),(R (R Z1471 u30 30) u31 31),(R (R Z1471 u30 30) u31 31)⟩,⟨(R u113 Z2529 113),Z5982,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3298 127),(R (R Z6874 u44 44) u108 108),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4746 u76 76),(R (R Z7681 u44 44) u108 108),(R u15 Z737 15)⟩,⟨Z1897,Z5296,Z1897,Z1897⟩,⟨Z2695,(R Z6226 u82 82),Z2695,Z2695⟩,⟨Z3555,(R Z7018 u104 104),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3828,(R Z7236 u82 82),(R u1 Z89 1)⟩,⟨Z989,Z4892,Z989,Z989⟩,⟨Z2116,Z5645,Z2116,Z2116⟩,⟨(R u113 Z2955 113),(R (R Z6612 u44 44) u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4047 u126 126),Z7395,(R u15 Z308 15)⟩,⟨(R u90 Z1318 90),(R (R (R Z5020 u76 76) u100 100) u126 126),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u38 Z2357 38),(R Z5834 u126 126),(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u63 Z3140 63),Z6767,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z512,(R Z4568 u100 100),(R (R Z7550 u88 88) u104 104),Z512⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5172 u78 78),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2546 49),(R Z6046 u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,Z6899,Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4767 u78 78) u126 126),(R Z7751 u104 104),(R u15 Z760 15)⟩,⟨(R u38 Z1932 38),Z5435,(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨(R u113 Z2743 113),(R Z6362 u88 88),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3614,(R Z7061 u104 104),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3866,(R (R Z7275 u82 82) u104 104),(R u65 Z129 65)⟩,⟨(R Z1045 u22 22),(R (R Z4913 u76 76) u78 78),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2156,(R Z5691 u93 93),Z2156,Z2156⟩,⟨(R u90 Z3006 90),(R (R Z6675 u44 44) u108 108),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨Z356,(R Z4122 u78 78),(R (R Z7463 u44 44) u108 108),Z356⟩,⟨(R Z1366 u31 31),(R Z5047 u76 76),(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨(R (R (R Z2400 u78 78) u102 102) u126 126),Z5855,(R (R (R Z2400 u78 78) u102 102) u126 126),(R (R (R Z2400 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3237 63),(R Z6811 u104 104),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z579,Z4628,(R (R Z7600 u44 44) u108 108),Z579⟩,⟨Z1773,(R Z5210 u93 93),Z1773,Z1773⟩,⟨(R u49 Z2598 49),Z6110,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3451,Z6929,Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4805,(R Z7779 u104 104),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1977,(R Z5469 u100 100),Z1977,Z1977⟩,⟨(R u63 Z2815 63),Z6410,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3656,(R (R Z7113 u44 44) u108 108),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3719,Z7172,(R u65 Z25 65)⟩,⟨Z951,(R Z4843 u93 93),(R (R (R Z7824 u44 44) u104 104) u108 108),Z951⟩,⟨Z2038,Z5504,Z2038,Z2038⟩,⟨Z2874,Z6534,Z2874,Z2874⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),(R Z3974 u76 76),(R Z7325 u104 104),(R (R Z192 u76 76) u100 100)⟩,⟨Z1174,(R Z4959 u76 76),Z1174,Z1174⟩,⟨Z2230,(R (R Z5773 u100 100) u126 126),Z2230,Z2230⟩,⟨(R u127 Z3063 127),(R (R Z6726 u44 44) u108 108),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4330 u100 100),(R (R Z7505 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u32 Z1413 32),(R Z5089 u78 78),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z5899 u88 88),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3265 63),Z6853,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z694 u30 30),Z4722,Z7663,(R Z694 u30 30)⟩,⟨Z1831,(R (R Z5257 u93 93) u126 126),Z1831,Z1831⟩,⟨Z2669,(R Z6182 u82 82),Z2669,Z2669⟩,⟨Z3506,Z6999,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3767,(R (R (R Z7208 u82 82) u88 88) u104 104),(R u1 Z42 1)⟩,⟨Z977,Z4879,(R (R Z7847 u44 44) u108 108),Z977⟩,⟨Z2086,Z5626,Z2086,Z2086⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R Z6582 u44 44) u108 108),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z244,Z4020,Z7374,Z244⟩,⟨Z1235,(R (R Z4995 u76 76) u93 93),Z1235,Z1235⟩,⟨Z2330,Z5820,Z2330,Z2330⟩,⟨(R Z3118 u108 108),Z6747,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z455,Z4454,(R (R Z7532 u88 88) u104 104),Z455⟩,⟨(R u32 Z1624 32),(R (R Z5150 u78 78) u100 100),(R u32 Z1624 32),(R u32 Z1624 32)⟩,⟨(R u113 Z2533 113),Z5998,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3320,Z6878,Z3320,Z3320⟩⟩,⟨⟨(R u79 Z743 79),(R (R Z4750 u76 76) u126 126),(R Z7734 u104 104),(R u79 Z743 79)⟩,⟨(R Z1918 u102 102),(R Z5302 u126 126),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R Z2699 u100 100),Z6279,(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3572,(R (R Z7022 u44 44) u108 108),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3832,(R Z7253 u82 82),(R u1 Z101 1)⟩,⟨Z1005,Z4896,Z1005,Z1005⟩,⟨Z2134,Z5650,Z2134,Z2134⟩,⟨Z2965,Z6624,Z2965,Z2965⟩⟩,⟨⟨(R u79 Z328 79),(R Z4064 u76 76),(R (R Z7404 u88 88) u104 104),(R u79 Z328 79)⟩,⟨(R u94 (R u90 Z1326 90) 94),(R Z5033 u76 76),(R u94 (R u90 Z1326 90) 94),(R u94 (R u90 Z1326 90) 94)⟩,⟨Z2361,Z5839,Z2361,Z2361⟩,⟨Z3188,(R (R Z6788 u44 44) u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z519 15),(R Z4576 u100 100),(R Z7555 u88 88),(R u15 Z519 15)⟩,⟨(R u38 Z1723 38),(R (R Z5177 u78 78) u126 126),(R u38 Z1723 38),(R u38 Z1723 38)⟩,⟨(R u49 Z2550 49),Z6066,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3392,(R Z6905 u82 82),Z3392,Z3392⟩⟩,⟨⟨(R u32 (R u15 Z764 15) 32),(R Z4774 u100 100),(R (R Z7760 u44 44) u108 108),(R u32 (R u15 Z764 15) 32)⟩,⟨(R u38 Z1936 38),Z5441,(R u38 Z1936 38),(R u38 Z1936 38)⟩,⟨Z2753,(R (R Z6374 u88 88) u104 104),Z2753,Z2753⟩,⟨Z3618,(R Z7068 u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z146,Z3875,(R (R (R Z7285 u44 44) u82 82) u108 108),Z146⟩,⟨(R u86 Z1053 86),(R (R Z4919 u76 76) u78 78),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2170,(R Z5703 u93 93),Z2170,Z2170⟩,⟨Z3018,(R (R Z6682 u44 44) u108 108),Z3018,Z3018⟩⟩,⟨⟨Z366,(R (R Z4150 u78 78) u100 100),(R Z7472 u104 104),Z366⟩,⟨Z1375,(R Z5052 u76 76),Z1375,Z1375⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5859 u126 126),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3242 63),Z6819,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R Z590 u44 44),Z4644,(R Z7616 u104 104),(R Z590 u44 44)⟩,⟨Z1788,Z5218,Z1788,Z1788⟩,⟨(R u113 Z2621 113),Z6130,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3456,(R (R Z6952 u88 88) u104 104),Z3456,Z3456⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),Z4809,(R (R Z7789 u44 44) u108 108),(R (R Z886 u22 22) u26 26)⟩,⟨Z2015,Z5481,Z2015,Z2015⟩,⟨(R u63 Z2826 63),Z6434,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3672,Z7134,Z3672,Z3672⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3684,(R (R (R Z7153 u44 44) u104 104) u108 108),(R u1 Z5 1)⟩,⟨Z922,(R Z4828 u100 100),(R Z7801 u104 104),Z922⟩,⟨(R Z2025 u104 104),(R Z5487 u126 126),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u127 Z2846 127),Z6458,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z159,Z3880,(R Z7292 u82 82),Z159⟩,⟨(R u86 Z1112 86),(R (R Z4927 u76 76) u100 100),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨Z2182,(R Z5762 u100 100),Z2182,Z2182⟩,⟨(R u63 Z3035 63),Z6694,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨Z376,(R Z4176 u78 78),(R (R Z7481 u44 44) u108 108),Z376⟩,⟨Z1389,(R Z5058 u78 78),Z1389,Z1389⟩,⟨(R u127 (R u79 Z2447 79) 127),Z5864,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),Z6839,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4662,Z7644,(R u15 Z621 15)⟩,⟨(R Z1813 u100 100),Z5239,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2633 113),Z6147,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3465,(R (R Z6966 u44 44) u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R (R Z7181 u82 82) u104 104),(R u65 Z30 65)⟩,⟨Z965,(R Z4860 u100 100),(R Z7829 u104 104),Z965⟩,⟨(R u38 Z2043 38),(R (R Z5588 u93 93) u100 100),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨Z2882,(R Z6544 u104 104),Z2882,Z2882⟩⟩,⟨⟨(R u1 Z207 1),Z3983,(R (R Z7338 u44 44) u108 108),(R u1 Z207 1)⟩,⟨Z1181,(R (R Z4979 u76 76) u93 93),Z1181,Z1181⟩,⟨(R Z2240 u108 108),(R Z5779 u100 100),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3093,Z6733,Z3093,Z3093⟩⟩,⟨⟨(R u1 Z424 1),Z4348,(R Z7510 u88 88),(R u1 Z424 1)⟩,⟨(R u90 Z1435 90),(R Z5096 u78 78),(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R u49 Z2515 49),Z5954,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z6864 u44 44) u104 104) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4736 u76 76),(R Z7670 u104 104),(R u15 Z727 15)⟩,⟨Z1871,(R Z5275 u100 100),Z1871,Z1871⟩,⟨Z2680,(R Z6210 u82 82),Z2680,Z2680⟩,⟨Z3525,Z7008,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3794,(R (R Z7214 u82 82) u88 88),(R u65 Z63 65)⟩,⟨Z982,Z4884,Z982,Z982⟩,⟨Z2107,Z5635,Z2107,Z2107⟩,⟨(R u49 Z2932 49),Z6598,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z268 u22 22),Z4034,(R Z7380 u104 104),(R Z268 u22 22)⟩,⟨(R Z1260 u26 26),(R (R Z5013 u76 76) u100 100),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2344,(R Z5827 u126 126),Z2344,Z2344⟩,⟨(R Z3123 u108 108),(R Z6754 u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R Z482 u26 26),(R (R Z4474 u93 93) u100 100),(R Z7542 u88 88),(R Z482 u26 26)⟩,⟨(R u32 (R Z1631 u31 31) 32),(R (R Z5155 u78 78) u100 100),(R u32 (R Z1631 u31 31) 32),(R u32 (R Z1631 u31 31) 32)⟩,⟨(R u113 Z2538 113),Z6018,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3326,(R Z6884 u82 82),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z749 79),(R (R Z4758 u78 78) u100 100),(R Z7741 u104 104),(R u79 Z749 79)⟩,⟨(R u38 Z1925 38),Z5308,(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨(R u49 Z2719 49),Z6318,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7032,Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3854,(R (R Z7265 u82 82) u104 104),(R u65 Z115 65)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4901,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨Z2143,(R (R Z5669 u93 93) u100 100),Z2143,Z2143⟩,⟨Z2986,(R Z6648 u104 104),Z2986,Z2986⟩⟩,⟨⟨(R u79 Z341 79),(R Z4095 u76 76),(R Z7416 u104 104),(R u79 Z341 79)⟩,⟨Z1341,(R Z5039 u76 76),Z1341,Z1341⟩,⟨(R u38 Z2366 38),Z5847,(R u38 Z2366 38),(R u38 Z2366 38)⟩,⟨(R Z3201 u30 30),(R Z6798 u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4582 u100 100),(R Z7562 u88 88),(R u79 Z550 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5187 u78 78),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2572 113),(R (R Z6082 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3417,(R Z6914 u82 82),Z3417,Z3417⟩⟩,⟨⟨(R u79 Z793 79),Z4780,Z7767,(R u79 Z793 79)⟩,⟨(R u38 Z1941 38),(R Z5450 u93 93),(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R u86 Z2783 86),(R (R (R Z6383 u44 44) u88 88) u108 108),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3637,(R (R (R Z7090 u44 44) u88 88) u108 108),Z3637,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3691,(R Z7157 u104 104),(R u1 Z18 1)⟩,⟨Z938,Z4833,(R (R Z7810 u44 44) u108 108),Z938⟩,⟨(R u38 Z2031 38),Z5492,(R u38 Z2031 38),(R u38 Z2031 38)⟩,⟨(R u127 Z2852 127),(R (R Z6475 u44 44) u108 108),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z164,Z3884,(R Z7311 u88 88),Z164⟩,⟨Z1130,(R Z4934 u76 76),Z1130,Z1130⟩,⟨(R Z2186 u108 108),(R Z5766 u100 100),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u127 Z3049 127),Z6710,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z380,(R Z4206 u93 93),(R Z7495 u88 88),Z380⟩,⟨Z1394,(R Z5066 u78 78),Z1394,Z1394⟩,⟨(R Z2477 u44 44),(R Z5868 u126 126),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3256 127),Z6845,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4690 u126 126),Z7649,(R u79 Z659 79)⟩,⟨Z1819,Z5245,Z1819,Z1819⟩,⟨Z2647,Z6155,Z2647,Z2647⟩,⟨Z3493,(R (R Z6977 u44 44) u108 108),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z35,Z3759,(R Z7194 u82 82),Z35⟩,⟨Z970,(R Z4864 u100 100),(R (R Z7834 u44 44) u108 108),Z970⟩,⟨Z2047,(R Z5610 u100 100),Z2047,Z2047⟩,⟨Z2886,Z6558,Z2886,Z2886⟩⟩,⟨⟨(R u65 Z226 65),Z4000,(R (R Z7357 u44 44) u108 108),(R u65 Z226 65)⟩,⟨(R u32 Z1190 32),(R Z4986 u76 76),(R u32 Z1190 32),(R u32 Z1190 32)⟩,⟨Z2317,(R Z5783 u100 100),Z2317,Z2317⟩,⟨(R Z3097 u44 44),Z6738,(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u65 Z440 65),Z4362,(R (R Z7524 u88 88) u104 104),(R u65 Z440 65)⟩,⟨(R (R Z1468 u30 30) u31 31),(R (R Z5101 u78 78) u126 126),(R (R Z1468 u30 30) u31 31),(R (R Z1468 u30 30) u31 31)⟩,⟨(R u113 Z2526 113),Z5970,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),(R Z6868 u104 104),(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4743 u76 76),(R (R Z7678 u44 44) u108 108),(R u15 Z732 15)⟩,⟨(R u38 Z1879 38),Z5289,(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨Z2688,(R Z6218 u82 82),Z2688,Z2688⟩,⟨Z3546,Z7014,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3813,(R (R Z7231 u82 82) u104 104),(R u65 Z70 65)⟩,⟨Z986,Z4889,Z986,Z986⟩,⟨Z2112,Z5640,Z2112,Z2112⟩,⟨(R u113 Z2947 113),Z6607,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z300,Z4044,(R (R Z7388 u44 44) u108 108),Z300⟩,⟨(R Z1287 u93 93),(R (R Z5017 u76 76) u100 100),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R u38 Z2350 38),(R Z5831 u126 126),(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u63 Z3127 63),(R Z6761 u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4502 u93 93),(R (R (R (R Z7547 u44 44) u88 88) u104 104) u108 108),(R u90 Z495 90)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5168 u78 78),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2543 49),Z6030,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3341,Z6893,Z3341,Z3341⟩⟩,⟨⟨(R u79 Z757 79),(R Z4764 u78 78),(R Z7748 u104 104),(R u79 Z757 79)⟩,⟨(R u38 Z1929 38),(R Z5312 u126 126),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u113 Z2733 113),Z6342,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3595,(R (R (R Z7048 u44 44) u82 82) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3861,(R Z7270 u82 82),(R u65 Z126 65)⟩,⟨Z1023,(R (R Z4906 u76 76) u78 78),Z1023,Z1023⟩,⟨Z2153,(R (R Z5686 u93 93) u126 126),Z2153,Z2153⟩,⟨(R u90 Z2995 90),Z6662,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z349,(R Z4114 u76 76),Z7447,Z349⟩,⟨Z1355,(R Z5043 u76 76),Z1355,Z1355⟩,⟨(R (R Z2397 u78 78) u126 126),(R Z5852 u126 126),(R (R Z2397 u78 78) u126 126),(R (R Z2397 u78 78) u126 126)⟩,⟨(R u63 Z3233 63),(R Z6803 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4588 u100 100) u126 126),(R (R Z7573 u44 44) u108 108),(R u79 Z557 79)⟩,⟨Z1770,(R (R Z5191 u78 78) u126 126),Z1770,Z1770⟩,⟨Z2594,Z6094,Z2594,Z2594⟩,⟨Z3434,Z6922,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4800,Z7774,(R u49 (R u1 Z827 1) 49)⟩,⟨(R u38 Z1945 38),(R Z5466 u100 100),(R u38 Z1945 38),(R u38 Z1945 38)⟩,⟨(R u63 Z2808 63),(R Z6394 u88 88),(R u63 Z2808 63),(R u63 Z2808 63)⟩,⟨Z3644,(R (R Z7102 u44 44) u108 108),Z3644,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3704,(R (R Z7165 u44 44) u108 108),(R u65 Z22 65)⟩,⟨Z948,(R Z4837 u126 126),(R Z7820 u104 104),Z948⟩,⟨Z2035,Z5499,Z2035,Z2035⟩,⟨Z2863,Z6482,Z2863,Z2863⟩⟩,⟨⟨(R (R Z189 u76 76) u100 100),Z3915,(R Z7317 u88 88),(R (R Z189 u76 76) u100 100)⟩,⟨(R Z1154 u31 31),(R (R Z4954 u76 76) u93 93),(R Z1154 u31 31),(R Z1154 u31 31)⟩,⟨(R Z2212 u44 44),(R Z5770 u100 100),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u127 Z3057 127),Z6721,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4250 u126 126),(R Z7502 u88 88),(R (R Z402 u88 88) u104 104)⟩,⟨Z1404,(R Z5070 u78 78),Z1404,Z1404⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z5872 u126 126),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u127 Z3261 127),(R Z6849 u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z689,Z4714,Z7657,Z689⟩,⟨Z1825,(R Z5254 u93 93),Z1825,Z1825⟩,⟨Z2665,(R Z6174 u82 82),Z2665,Z2665⟩,⟨Z3500,(R (R Z6996 u44 44) u108 108),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3763,(R (R Z7203 u82 82) u88 88),(R u1 Z39 1)⟩,⟨Z974,Z4876,(R (R Z7844 u44 44) u108 108),Z974⟩,⟨Z2055,(R Z5614 u100 100),Z2055,Z2055⟩,⟨(R (R Z2908 u88 88) u104 104),Z6566,(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4011 u100 100),(R (R Z7365 u44 44) u108 108),(R u65 Z237 65)⟩,⟨(R u32 Z1200 32),(R (R Z4990 u76 76) u126 126),(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2327,(R (R Z5787 u100 100) u126 126),Z2327,Z2327⟩,⟨Z3110,(R (R Z6743 u44 44) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u65 Z449 65),(R Z4422 u93 93),(R Z7528 u88 88),(R u65 Z449 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5125 u78 78),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2530 113),Z5990,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R (R Z3316 u96 96) u126 126),(R (R Z6875 u44 44) u108 108),(R (R Z3316 u96 96) u126 126),(R (R Z3316 u96 96) u126 126)⟩⟩,⟨⟨(R u15 Z739 15),(R Z4747 u76 76),Z7683,(R u15 Z739 15)⟩,⟨Z1911,(R Z5297 u126 126),Z1911,Z1911⟩,⟨(R Z2696 u100 100),(R Z6230 u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3559,(R Z7019 u104 104),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3829,(R Z7249 u82 82),(R u1 Z90 1)⟩,⟨Z990,(R Z4893 u126 126),Z990,Z990⟩,⟨Z2121,Z5647,Z2121,Z2121⟩,⟨(R u113 Z2956 113),Z6615,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4048 u126 126),Z7397,(R u15 Z309 15)⟩,⟨(R u94 (R u90 Z1320 90) 94),(R Z5030 u76 76),(R u94 (R u90 Z1320 90) 94),(R u94 (R u90 Z1320 90) 94)⟩,⟨Z2358,Z5835,Z2358,Z2358⟩,⟨(R u127 Z3162 127),(R (R Z6774 u44 44) u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4570 u100 100),(R (R Z7551 u88 88) u104 104),(R u15 Z513 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5174 u78 78),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2547 49),Z6050,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,Z6900,Z3352,Z3352⟩⟩,⟨⟨(R u32 (R u15 Z761 15) 32),Z4769,(R Z7752 u104 104),(R u32 (R u15 Z761 15) 32)⟩,⟨(R u38 Z1933 38),Z5436,(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R u113 Z2744 113),(R Z6363 u88 88),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3615,(R (R Z7063 u44 44) u108 108),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3868,(R (R Z7276 u82 82) u104 104),(R u65 Z130 65)⟩,⟨(R Z1046 u22 22),(R (R Z4914 u76 76) u78 78),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2167,(R Z5694 u93 93),Z2167,Z2167⟩,⟨(R u90 Z3007 90),(R (R Z6676 u44 44) u108 108),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨Z359,(R Z4130 u78 78),(R (R (R Z7469 u44 44) u104 104) u108 108),Z359⟩,⟨Z1369,(R Z5048 u76 76),Z1369,Z1369⟩,⟨Z2401,(R Z5856 u126 126),Z2401,Z2401⟩,⟨(R u63 Z3238 63),Z6812,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z586,Z4634,(R Z7612 u104 104),Z586⟩,⟨Z1774,(R Z5212 u100 100),Z1774,Z1774⟩,⟨(R u49 Z2607 49),(R Z6114 u88 88),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3452,(R Z6947 u88 88),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4806,(R Z7780 u104 104),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1978,(R Z5470 u100 100),Z1978,Z1978⟩,⟨(R u63 Z2820 63),Z6414,(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3666,(R Z7130 u104 104),Z3666,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3721,(R (R Z7174 u82 82) u88 88),(R u65 Z26 65)⟩,⟨Z952,(R Z4845 u93 93),(R (R (R Z7825 u44 44) u104 104) u108 108),Z952⟩,⟨Z2039,(R Z5505 u126 126),Z2039,Z2039⟩,⟨Z2875,Z6535,Z2875,Z2875⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),(R Z3976 u76 76),(R (R Z7327 u44 44) u108 108),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1176 u88 88),(R Z4962 u76 76),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2235,(R Z5774 u100 100),Z2235,Z2235⟩,⟨Z3068,Z6727,Z3068,Z3068⟩⟩,⟨⟨Z406,(R Z4332 u100 100),(R Z7506 u88 88),Z406⟩,⟨(R Z1418 u26 26),(R (R Z5090 u78 78) u93 93),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨(R u49 Z2509 49),Z5915,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3266 63),Z6854,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z695 u30 30),(R Z4726 u126 126),Z7664,(R Z695 u30 30)⟩,⟨Z1834,(R Z5269 u100 100),Z1834,Z1834⟩,⟨Z2670,(R Z6186 u82 82),Z2670,Z2670⟩,⟨Z3510,Z7000,Z3510,Z3510⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3771,(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u1 Z43 1)⟩,⟨Z978,Z4880,(R (R Z7848 u44 44) u108 108),Z978⟩,⟨Z2087,Z5628,Z2087,Z2087⟩,⟨Z2912,(R (R Z6583 u44 44) u108 108),Z2912,Z2912⟩⟩,⟨⟨Z247,Z4022,Z7375,Z247⟩,⟨Z1247,(R (R Z4998 u76 76) u93 93),Z1247,Z1247⟩,⟨Z2338,(R Z5822 u126 126),Z2338,Z2338⟩,⟨Z3119,(R Z6748 u82 82),Z3119,Z3119⟩⟩,⟨⟨Z459,Z4458,(R (R (R Z7534 u44 44) u88 88) u108 108),Z459⟩,⟨(R u32 (R (R Z1627 u30 30) u31 31) 32),(R (R Z5151 u78 78) u100 100),(R u32 (R (R Z1627 u30 30) u31 31) 32),(R u32 (R (R Z1627 u30 30) u31 31) 32)⟩,⟨(R u113 Z2534 113),Z6006,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3322,Z6880,Z3322,Z3322⟩⟩,⟨⟨(R u79 Z744 79),(R Z4751 u78 78),(R (R Z7736 u44 44) u108 108),(R u79 Z744 79)⟩,⟨(R Z1919 u102 102),Z5304,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2700,(R Z6294 u88 88),Z2700,Z2700⟩,⟨Z3575,(R (R Z7027 u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3842,(R Z7254 u82 82),(R u1 Z102 1)⟩,⟨Z1006,(R Z4897 u126 126),Z1006,Z1006⟩,⟨Z2135,(R Z5651 u126 126),Z2135,Z2135⟩,⟨Z2966,(R Z6630 u104 104),Z2966,Z2966⟩⟩,⟨⟨(R u79 Z331 79),(R Z4070 u76 76),(R Z7405 u88 88),(R u79 Z331 79)⟩,⟨(R u94 (R u90 Z1327 90) 94),(R Z5034 u76 76),(R u94 (R u90 Z1327 90) 94),(R u94 (R u90 Z1327 90) 94)⟩,⟨(R u38 Z2362 38),Z5840,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨Z3194,Z6791,Z3194,Z3194⟩⟩,⟨⟨(R u15 Z525 15),(R Z4577 u100 100),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u15 Z525 15)⟩,⟨Z1736,(R Z5179 u78 78),Z1736,Z1736⟩,⟨(R u49 Z2551 49),Z6070,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3395,(R Z6907 u82 82),Z3395,Z3395⟩⟩,⟨⟨(R u15 Z765 15),Z4776,(R (R Z7761 u44 44) u108 108),(R u15 Z765 15)⟩,⟨(R u38 Z1937 38),(R Z5442 u126 126),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨(R u38 Z2756 38),(R (R Z6375 u88 88) u104 104),(R u38 Z2756 38),(R u38 Z2756 38)⟩,⟨Z3619,Z7072,Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z147,Z3876,(R (R (R Z7286 u44 44) u82 82) u108 108),Z147⟩,⟨(R u86 Z1059 86),(R (R (R Z4920 u76 76) u78 78) u126 126),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2171,(R Z5705 u93 93),Z2171,Z2171⟩,⟨(R u63 Z3023 63),(R (R Z6683 u44 44) u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z369,(R (R Z4152 u78 78) u100 100),(R Z7473 u104 104),Z369⟩,⟨Z1376,(R (R Z5053 u76 76) u126 126),Z1376,Z1376⟩,⟨(R u63 (R u15 Z2421 15) 63),Z5860,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3244 63),Z6820,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4646 u126 126),(R (R Z7625 u44 44) u108 108),(R Z591 u44 44)⟩,⟨Z1789,Z5219,Z1789,Z1789⟩,⟨(R u113 Z2622 113),Z6134,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3458,(R (R (R Z6954 u44 44) u88 88) u108 108),Z3458,Z3458⟩⟩,⟨⟨(R Z887 u22 22),Z4810,(R (R Z7790 u44 44) u108 108),(R Z887 u22 22)⟩,⟨Z2016,Z5482,Z2016,Z2016⟩,⟨(R u127 Z2834 127),Z6435,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3677,(R (R Z7140 u44 44) u108 108),Z3677,Z3677⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3686,(R Z7154 u104 104),(R u1 Z6 1)⟩,⟨Z935,Z4830,(R (R Z7803 u44 44) u108 108),Z935⟩,⟨(R Z2027 u104 104),Z5488,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u127 Z2847 127),(R Z6466 u104 104),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨Z160,Z3881,(R Z7307 u88 88),Z160⟩,⟨(R u94 (R u86 Z1122 86) 94),(R Z4929 u76 76),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨(R Z2183 u108 108),(R Z5763 u100 100),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u63 Z3036 63),Z6695,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z377,(R Z4178 u78 78),Z7488,Z377⟩,⟨Z1390,(R Z5060 u78 78),Z1390,Z1390⟩,⟨Z2454,(R Z5865 u126 126),Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z6841 u104 104),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4672 u126 126),(R Z7645 u104 104),(R u15 Z622 15)⟩,⟨(R Z1814 u100 100),Z5240,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2634 113),(R (R Z6150 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3488,Z6972,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3741,(R (R (R Z7183 u44 44) u82 82) u108 108),(R u65 Z31 65)⟩,⟨Z966,(R Z4861 u100 100),(R Z7830 u104 104),Z966⟩,⟨(R u38 Z2044 38),(R Z5591 u93 93),(R u38 Z2044 38),(R u38 Z2044 38)⟩,⟨Z2883,(R (R Z6550 u44 44) u108 108),Z2883,Z2883⟩⟩,⟨⟨(R u1 Z213 1),Z3990,Z7340,(R u1 Z213 1)⟩,⟨(R u32 Z1187 32),(R (R Z4981 u76 76) u100 100),(R u32 Z1187 32),(R u32 Z1187 32)⟩,⟨Z2241,(R Z5780 u100 100),Z2241,Z2241⟩,⟨(R Z3094 u44 44),(R Z6734 u88 88),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨(R u1 Z426 1),Z4354,(R Z7511 u88 88),(R u1 Z426 1)⟩,⟨(R (R Z1445 u76 76) u96 96),(R Z5098 u78 78),(R (R Z1445 u76 76) u96 96),(R (R Z1445 u76 76) u96 96)⟩,⟨(R u49 Z2518 49),Z5958,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u32 Z3271 32) 63),(R Z6865 u104 104),(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4738 u76 76),(R Z7671 u104 104),(R u15 Z728 15)⟩,⟨(R u38 Z1873 38),(R (R Z5276 u100 100) u126 126),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z2682,(R Z6211 u82 82),Z2682,Z2682⟩,⟨Z3536,(R Z7009 u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3799,(R (R Z7220 u82 82) u104 104),(R u65 Z65 65)⟩,⟨Z983,Z4885,Z983,Z983⟩,⟨Z2108,Z5636,Z2108,Z2108⟩,⟨(R u113 Z2940 113),(R Z6602 u104 104),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u86 Z276 86),Z4038,(R Z7381 u104 104),(R u86 Z276 86)⟩,⟨(R u90 Z1264 90),(R (R Z5014 u76 76) u100 100),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2345,Z5828,Z2345,Z2345⟩,⟨Z3124,(R Z6756 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R Z483 u26 26),(R (R Z4476 u93 93) u100 100),(R Z7543 u88 88),(R Z483 u26 26)⟩,⟨Z1659,(R (R (R Z5156 u78 78) u100 100) u126 126),Z1659,Z1659⟩,⟨(R u113 Z2540 113),Z6019,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3327,Z6888,Z3327,Z3327⟩⟩,⟨⟨(R u79 Z751 79),(R Z4760 u78 78),(R (R Z7743 u44 44) u108 108),(R u79 Z751 79)⟩,⟨(R u38 Z1926 38),(R Z5309 u126 126),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨(R u113 Z2727 113),(R (R Z6330 u44 44) u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7037 u82 82),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3858,(R (R (R Z7267 u44 44) u82 82) u108 108),(R u65 Z116 65)⟩,⟨(R Z1020 u82 82),(R Z4902 u126 126),(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨Z2144,(R (R Z5670 u93 93) u100 100),Z2144,Z2144⟩,⟨(R Z2989 u26 26),(R Z6650 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u79 Z343 79),(R Z4098 u76 76),(R (R Z7418 u44 44) u108 108),(R u79 Z343 79)⟩,⟨Z1343,(R Z5040 u76 76),Z1343,Z1343⟩,⟨Z2367,(R Z5849 u126 126),Z2367,Z2367⟩,⟨(R Z3202 u30 30),(R (R Z6799 u88 88) u104 104),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4584 u100 100),(R Z7564 u88 88),(R u79 Z551 79)⟩,⟨(R Z1762 u100 100),(R Z5188 u78 78),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2573 113),(R (R Z6083 u44 44) u108 108),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3418,(R Z6915 u82 82),Z3418,Z3418⟩⟩,⟨⟨(R (R (R Z810 u76 76) u78 78) u96 96),Z4781,Z7768,(R (R (R Z810 u76 76) u78 78) u96 96)⟩,⟨(R u38 Z1942 38),(R Z5451 u93 93),(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R u86 Z2792 86),(R Z6386 u88 88),(R u86 Z2792 86),(R u86 Z2792 86)⟩,⟨Z3639,(R Z7092 u88 88),Z3639,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3697,(R (R Z7158 u44 44) u108 108),(R u65 Z19 65)⟩,⟨Z939,Z4834,(R (R Z7811 u44 44) u108 108),Z939⟩,⟨(R u38 Z2032 38),(R Z5493 u126 126),(R u38 Z2032 38),(R u38 Z2032 38)⟩,⟨Z2855,(R (R Z6476 u44 44) u108 108),Z2855,Z2855⟩⟩,⟨⟨Z165,Z3885,(R (R Z7313 u88 88) u104 104),Z165⟩,⟨Z1132,(R Z4935 u76 76),Z1132,Z1132⟩,⟨Z2187,(R (R Z5767 u100 100) u126 126),Z2187,Z2187⟩,⟨(R u127 Z3050 127),Z6713,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z390,(R Z4214 u100 100),(R (R (R Z7496 u44 44) u88 88) u108 108),Z390⟩,⟨(R u32 Z1399 32),(R Z5067 u78 78),(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2478,Z5869,Z2478,Z2478⟩,⟨(R u127 Z3257 127),Z6846,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),Z4694,Z7650,(R (R Z669 u78 78) u93 93)⟩,⟨Z1821,(R Z5246 u126 126),Z1821,Z1821⟩,⟨Z2656,Z6158,Z2656,Z2656⟩,⟨Z3495,Z6980,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3760,(R (R Z7195 u82 82) u104 104),(R u1 Z36 1)⟩,⟨Z971,(R Z4865 u100 100),(R (R Z7835 u44 44) u108 108),Z971⟩,⟨Z2048,(R Z5611 u100 100),Z2048,Z2048⟩,⟨Z2896,Z6559,Z2896,Z2896⟩⟩,⟨⟨(R u65 Z227 65),(R Z4002 u93 93),Z7359,(R u65 Z227 65)⟩,⟨(R u32 Z1191 32),(R Z4987 u76 76),(R u32 Z1191 32),(R u32 Z1191 32)⟩,⟨Z2318,(R Z5784 u100 100),Z2318,Z2318⟩,⟨Z3099,Z6739,Z3099,Z3099⟩⟩,⟨⟨(R u65 Z441 65),Z4364,(R Z7525 u88 88),(R u65 Z441 65)⟩,⟨(R (R Z1469 u30 30) u31 31),(R (R Z5117 u78 78) u100 100),(R (R Z1469 u30 30) u31 31),(R (R Z1469 u30 30) u31 31)⟩,⟨(R u113 Z2527 113),(R Z5974 u88 88),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3295 127),(R (R Z6869 u44 44) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z734 15),(R Z4744 u76 76),(R (R Z7679 u44 44) u108 108),(R u15 Z734 15)⟩,⟨(R u38 Z1880 38),Z5294,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2691,(R Z6219 u82 82),Z2691,Z2691⟩,⟨Z3547,(R Z7016 u104 104),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3823,(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z87 u82 82)⟩,⟨Z987,Z4890,Z987,Z987⟩,⟨Z2113,Z5641,Z2113,Z2113⟩,⟨(R u113 Z2952 113),(R (R Z6610 u44 44) u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4045 u126 126),(R (R Z7389 u44 44) u108 108),(R u15 Z302 15)⟩,⟨(R u94 (R u90 Z1315 90) 94),(R (R Z5018 u76 76) u100 100),(R u94 (R u90 Z1315 90) 94),(R u94 (R u90 Z1315 90) 94)⟩,⟨Z2352,Z5832,Z2352,Z2352⟩,⟨(R u63 Z3128 63),(R Z6762 u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4510 u93 93) u126 126),(R (R Z7548 u88 88) u104 104),(R u90 Z505 90)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5169 u78 78),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2544 49),(R Z6034 u82 82),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3345,(R Z6894 u104 104),Z3345,Z3345⟩⟩,⟨⟨Z758,(R Z4765 u78 78),(R (R (R Z7749 u44 44) u104 104) u108 108),Z758⟩,⟨(R u38 Z1930 38),(R Z5431 u93 93),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u113 Z2738 113),(R Z6350 u88 88),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3596,(R Z7051 u82 82),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3863,(R (R (R (R Z7273 u44 44) u82 82) u104 104) u108 108),(R u65 Z127 65)⟩,⟨Z1037,(R (R Z4908 u76 76) u78 78),Z1037,Z1037⟩,⟨Z2154,(R Z5689 u93 93),Z2154,Z2154⟩,⟨(R u90 Z3001 90),Z6666,(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨Z353,(R Z4116 u76 76),(R (R Z7448 u44 44) u108 108),Z353⟩,⟨Z1356,(R Z5044 u76 76),Z1356,Z1356⟩,⟨(R (R (R Z2398 u78 78) u102 102) u126 126),Z5853,(R (R (R Z2398 u78 78) u102 102) u126 126),(R (R (R Z2398 u78 78) u102 102) u126 126)⟩,⟨(R u63 Z3234 63),(R Z6804 u88 88),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4622,(R Z7590 u104 104),(R Z562 u76 76)⟩,⟨Z1771,(R (R Z5192 u78 78) u126 126),Z1771,Z1771⟩,⟨(R u49 Z2596 49),Z6098,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3437,Z6924,Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4801 u93 93),(R (R (R Z7777 u44 44) u104 104) u108 108),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u38 Z1946 38),(R Z5467 u100 100),(R u38 Z1946 38),(R u38 Z1946 38)⟩,⟨(R u63 Z2811 63),(R Z6395 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3647,Z7104,Z3647,Z3647⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3706,(R (R Z7166 u44 44) u108 108),(R u65 Z23 65)⟩,⟨Z949,(R (R Z4839 u93 93) u100 100),(R Z7821 u104 104),Z949⟩,⟨Z2036,Z5501,Z2036,Z2036⟩,⟨Z2871,Z6486,Z2871,Z2871⟩⟩,⟨⟨(R Z190 u100 100),(R Z3927 u93 93),(R Z7318 u88 88),(R Z190 u100 100)⟩,⟨Z1167,(R (R Z4956 u76 76) u100 100),Z1167,Z1167⟩,⟨(R Z2214 u44 44),(R Z5771 u100 100),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u127 Z3061 127),Z6723,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z4318,(R Z7503 u88 88),(R (R Z403 u88 88) u104 104)⟩,⟨(R u32 Z1411 32),(R Z5071 u78 78),(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨(R (R Z2502 u104 104) u108 108),Z5879,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u127 Z3263 127),(R (R Z6851 u44 44) u108 108),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z692 u30 30),Z4716,(R Z7660 u104 104),(R Z692 u30 30)⟩,⟨Z1828,(R Z5255 u93 93),Z1828,Z1828⟩,⟨Z2666,(R (R Z6178 u82 82) u88 88),Z2666,Z2666⟩,⟨Z3501,Z6997,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3764,(R (R Z7205 u82 82) u88 88),(R u1 Z40 1)⟩,⟨Z975,Z4877,(R (R Z7845 u44 44) u108 108),Z975⟩,⟨Z2083,(R Z5615 u100 100),Z2083,Z2083⟩,⟨(R (R Z2909 u88 88) u104 104),Z6570,(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4012 u100 100),(R Z7370 u104 104),(R u65 Z238 65)⟩,⟨(R u32 Z1202 32),(R (R (R Z4992 u76 76) u93 93) u100 100),(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2328,(R (R Z5788 u100 100) u126 126),Z2328,Z2328⟩,⟨Z3112,Z6744,Z3112,Z3112⟩⟩,⟨⟨(R u65 Z450 65),(R Z4432 u100 100),(R Z7529 u88 88),(R u65 Z450 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R (R Z5135 u78 78) u93 93),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2531 113),Z5991,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3317,(R (R Z6876 u44 44) u108 108),Z3317,Z3317⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R Z4748 u76 76),Z7685,(R (R u15 Z741 15) u31 31)⟩,⟨Z1912,Z5299,Z1912,Z1912⟩,⟨(R Z2697 u100 100),Z6255,(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3560,(R Z7020 u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3830,(R (R Z7250 u82 82) u104 104),(R u1 Z91 1)⟩,⟨Z995,Z4894,Z995,Z995⟩,⟨Z2125,Z5648,Z2125,Z2125⟩,⟨(R u113 Z2958 113),Z6622,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z4050 u76 76) u78 78),(R Z7398 u88 88),(R u15 Z317 15)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5031 u76 76),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨(R u38 Z2359 38),(R Z5836 u126 126),(R u38 Z2359 38),(R u38 Z2359 38)⟩,⟨(R u127 Z3164 127),Z6776,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4572 u100 100),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u15 Z517 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5175 u78 78),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2548 49),Z6054,(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3357,(R Z6901 u82 82),Z3357,Z3357⟩⟩,⟨⟨(R u15 Z762 15),Z4771,(R (R Z7754 u44 44) u108 108),(R u15 Z762 15)⟩,⟨(R u38 Z1934 38),Z5439,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R u113 Z2745 113),(R Z6366 u88 88),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3616,Z7065,Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z139,Z3873,(R (R (R Z7283 u44 44) u82 82) u108 108),Z139⟩,⟨(R Z1048 u22 22),(R (R Z4917 u76 76) u78 78),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2168,(R Z5700 u93 93),Z2168,Z2168⟩,⟨(R u90 Z3011 90),(R (R Z6678 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨Z360,(R Z4132 u78 78),(R Z7470 u104 104),Z360⟩,⟨Z1370,(R Z5049 u76 76),Z1370,Z1370⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5857,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z6813 u44 44) u108 108),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R Z587 u44 44),Z4636,(R (R (R Z7613 u44 44) u104 104) u108 108),(R Z587 u44 44)⟩,⟨Z1785,Z5215,Z1785,Z1785⟩,⟨(R u49 Z2609 49),Z6118,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3454,(R Z6949 u88 88),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4807,(R (R Z7787 u44 44) u108 108),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2001,(R Z5471 u100 100),Z2001,Z2001⟩,⟨(R u63 Z2821 63),(R Z6422 u104 104),(R u63 Z2821 63),(R u63 Z2821 63)⟩,⟨Z3668,(R (R Z7132 u44 44) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3722,(R Z7176 u82 82),(R u65 Z27 65)⟩,⟨Z960,(R Z4846 u93 93),(R (R (R Z7826 u44 44) u104 104) u108 108),Z960⟩,⟨Z2040,Z5506,Z2040,Z2040⟩,⟨Z2878,Z6538,Z2878,Z2878⟩⟩,⟨⟨Z194,(R Z3978 u78 78),Z7329,Z194⟩,⟨(R Z1177 u88 88),(R Z4963 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2236 u108 108),(R Z5775 u100 100),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3071,Z6729,Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),Z4338,(R (R (R Z7507 u44 44) u88 88) u108 108),(R u1 Z408 1)⟩,⟨(R u90 Z1422 90),(R (R Z5092 u78 78) u100 100),(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u49 Z2510 49),(R (R Z5935 u44 44) u108 108),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3267 63),(R Z6856 u104 104),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4730 u126 126),Z7665,(R Z696 u30 30)⟩,⟨Z1837,(R Z5270 u100 100),Z1837,Z1837⟩,⟨Z2671,(R Z6194 u82 82),Z2671,Z2671⟩,⟨Z3517,Z7001,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3773,(R (R Z7211 u82 82) u88 88),(R u1 Z44 1)⟩,⟨Z979,Z4881,Z7849,Z979⟩,⟨Z2096,Z5629,Z2096,Z2096⟩,⟨(R u49 Z2920 49),Z6590,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u38 Z256 38),Z4024,(R Z7377 u104 104),(R u38 Z256 38)⟩,⟨Z1248,(R (R Z4999 u76 76) u93 93),Z1248,Z1248⟩,⟨Z2339,Z5824,Z2339,Z2339⟩,⟨(R Z3120 u108 108),(R Z6749 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z470,Z4462,(R Z7536 u88 88),Z470⟩,⟨(R u32 (R (R Z1628 u30 30) u31 31) 32),(R (R Z5152 u78 78) u100 100),(R u32 (R (R Z1628 u30 30) u31 31) 32),(R u32 (R (R Z1628 u30 30) u31 31) 32)⟩,⟨(R u113 Z2535 113),(R (R Z6010 u44 44) u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3323,Z6881,Z3323,Z3323⟩⟩,⟨⟨(R u79 Z745 79),(R Z4753 u78 78),Z7737,(R u79 Z745 79)⟩,⟨(R Z1920 u102 102),Z5305,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u49 Z2706 49),Z6310,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3578,(R (R Z7028 u44 44) u108 108),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3847,(R Z7255 u82 82),(R u1 Z103 1)⟩,⟨Z1016,Z4898,Z1016,Z1016⟩,⟨Z2136,(R (R Z5664 u93 93) u100 100),Z2136,Z2136⟩,⟨Z2968,(R (R (R Z6634 u44 44) u104 104) u108 108),Z2968,Z2968⟩⟩,⟨⟨(R u79 Z334 79),(R (R Z4074 u76 76) u93 93),(R (R (R Z7406 u44 44) u88 88) u108 108),(R u79 Z334 79)⟩,⟨(R u90 Z1330 90),(R (R Z5035 u76 76) u126 126),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨(R u38 Z2363 38),(R Z5842 u126 126),(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨Z3198,(R Z6793 u88 88),Z3198,Z3198⟩⟩,⟨⟨(R u15 Z529 15),(R Z4578 u100 100),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u15 Z529 15)⟩,⟨Z1758,(R Z5180 u78 78),Z1758,Z1758⟩,⟨(R u113 Z2568 113),Z6071,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3397,(R Z6909 u82 82),Z3397,Z3397⟩⟩,⟨⟨(R u32 (R u15 Z766 15) 32),Z4777,(R (R Z7762 u44 44) u108 108),(R u32 (R u15 Z766 15) 32)⟩,⟨(R u38 Z1938 38),(R (R Z5444 u93 93) u100 100),(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R u38 Z2761 38),(R Z6378 u88 88),(R u38 Z2761 38),(R u38 Z2761 38)⟩,⟨Z3620,(R (R Z7077 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z150,Z3877,(R Z7288 u82 82),Z150⟩,⟨(R Z1075 u93 93),(R Z4922 u76 76),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2179,(R (R Z5706 u93 93) u126 126),Z2179,Z2179⟩,⟨(R u63 Z3024 63),(R (R Z6684 u44 44) u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z372,(R Z4158 u78 78),(R (R Z7474 u44 44) u108 108),Z372⟩,⟨Z1381,(R Z5054 u76 76),Z1381,Z1381⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5861 u126 126),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 (R Z3247 u31 31) 63),(R Z6822 u104 104),(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩,⟨⟨Z618,Z4656,(R (R Z7626 u44 44) u108 108),Z618⟩,⟨Z1808,Z5220,Z1808,Z1808⟩,⟨(R u113 Z2623 113),Z6139,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3460,(R Z6955 u88 88),Z3460,Z3460⟩⟩,⟨⟨(R Z888 u26 26),Z4811,Z7791,(R Z888 u26 26)⟩,⟨Z2019,Z5484,Z2019,Z2019⟩,⟨(R u127 Z2837 127),Z6438,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3680,Z7143,Z3680,Z3680⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37006 ok37006)
