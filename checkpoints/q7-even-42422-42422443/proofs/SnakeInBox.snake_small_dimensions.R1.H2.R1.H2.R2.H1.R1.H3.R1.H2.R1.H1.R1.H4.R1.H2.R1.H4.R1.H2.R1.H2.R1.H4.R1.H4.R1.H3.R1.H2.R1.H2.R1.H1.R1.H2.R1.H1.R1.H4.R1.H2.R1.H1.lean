import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s29173 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391803) (lf 57349) (lf 57349)) (node (lf 6715398561535624495238) (lf 783712100156669976) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14832771275) (lf 963886874261880884) (lf 14832771275) (lf 14832771275)) (node (lf 16846250155) (lf 127552744914956) (lf 16846250155) (lf 16846250155))) (node (node (lf 1206980094371930122) (lf 3260781) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 133602945163411) (lf 1135012667535654936) (lf 133602945163411) (lf 133602945163411)) (node (lf 8929188018558074372242) (lf 8855392031758801862734) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 112434676543674628493180980) (lf 120958225186866) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 46731190542357) (lf 756694358065217564) (lf 46731190542357) (lf 46731190542357)) (node (lf 94300641436780481642561560) (lf 7896134290838605381660) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 8120868889) (lf 1004417076045676564) (lf 8120868889) (lf 8120868889)) (node (lf 68727329366109) (lf 882806686598234160) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 702640710196887568) (lf 121508719730829) (lf 121508719730829)) (node (lf 70922862534689) (lf 7084369475098456277038) (lf 70922862534689) (lf 70922862534689)) (node (lf 106994141370981130044981282) (lf 1004417078058942514) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162371))) (node (node (node (lf 1335443) (lf 3260741) (lf 1335443) (lf 1335443)) (node (lf 1400875) (lf 927833887449874456) (lf 1400875) (lf 1400875)) (node (lf 100949364644900102929465358) (lf 864791190456238134) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 7449731119) (lf 115458653700116) (lf 7449731119) (lf 7449731119))) (node (node (lf 1140973579) (lf 3252619) (lf 1140973579) (lf 1140973579)) (node (lf 64325524299797) (lf 119853210615832) (lf 64325524299797) (lf 64325524299797)) (node (lf 7852433477) (lf 1080980466318442580) (lf 7852433477) (lf 7852433477)) (node (lf 8121147447) (lf 12617351228) (lf 8121147447) (lf 8121147447))) (node (node (lf 1237015) (lf 1080959575597277230) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 9150666010240467468316) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 138003542139035) (lf 12819251250) (lf 138003542139035) (lf 138003542139035)) (node (lf 1153060609606975708) (lf 990899676335603760) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 86441664369572614215221262) (lf 7084333429808762830864) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1614019) (lf 8855301942174068244526) (lf 1614019) (lf 1614019)) (node (lf 7852597349) (lf 936856481008582724) (lf 7852597349) (lf 7852597349)) (lf 3457297))) (node (node (node (lf 1237127) (lf 3162451) (lf 1237127) (lf 1237127)) (node (lf 1540236) (lf 1116988373152940056) (lf 1540236) (lf 1540236)) (node (lf 5436465169) (lf 9298023806540972556346) (lf 5436465169) (lf 5436465169)) (node (lf 111225898279995991999184976) (lf 97867675353126) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 44533509398541) (lf 3473791) (lf 44533509398541) (lf 44533509398541)) (node (lf 93696104730989123407757334) (lf 7895990175650529263644) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 1135043453861691488) (lf 134704470204565) (lf 134704470204565)) (node (lf 8121131065) (lf 120959835799626) (lf 8121131065) (lf 8121131065))) (node (node (lf 6107144219) (lf 113262784675918) (lf 6107144219) (lf 6107144219)) (node (lf 1548349) (lf 7600878305864728363048) (lf 1548349) (lf 1548349)) (node (lf 68725987057749) (lf 13959422032) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105583) (lf 8560181064089500958776) (lf 2105583) (lf 2105583))) (node (node (lf 1318945) (lf 819734303461523472) (lf 1318945) (lf 1318945)) (node (lf 127007486173319) (lf 9298140893534214635566) (lf 127007486173319) (lf 127007486173319)) (node (lf 15638257831) (lf 936859779543466058) (lf 15638257831) (lf 15638257831)) (lf 3440927))) (node (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 62125695688745) (lf 100062001020952) (lf 62125695688745) (lf 62125695688745)) (node (lf 102157552558725185994768402) (lf 8855392024062220468288) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16846332147) (lf 13153894448) (lf 16846332147) (lf 16846332147))) (node (node (lf 5570207763) (lf 1080953530431176720) (lf 5570207763) (lf 5570207763)) (node (lf 35737953558553) (lf 7084369465202851627036) (lf 35737953558553) (lf 35737953558553)) (node (lf 9076798001593970114710) (lf 12819005460) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 2056315) (lf 15570141288) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 1117024657037197347) (lf 51131384569877) (lf 51131384569877)) (node (lf 12953559197) (lf 8855392010868080934952) (lf 12953559197) (lf 12953559197)) (node (lf 16980353181) (lf 882796792805621798) (lf 16980353181) (lf 16980353181)) (node (lf 8658067569) (lf 7674737355146901635140) (lf 8658067569) (lf 8658067569))) (node (node (lf 352291) (lf 9150512881256066826256) (lf 352291) (lf 352291)) (node (lf 860241) (lf 927843783054671924) (lf 860241) (lf 860241)) (node (lf 136905372803301) (lf 115455969452114) (lf 136905372803301) (lf 136905372803301)) (lf 3522863)))) (node (node (node (node (lf 548869) (lf 3522875) (lf 548869) (lf 548869)) (node (lf 8486322024707295297670) (lf 954848888546885656) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14832771269) (lf 1135023662652096564) (lf 14832771269) (lf 14832771269)) (node (lf 68727060930661) (lf 882782497342357516) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 9731940491) (lf 3375473) (lf 9731940491) (lf 9731940491)) (node (lf 1089971177395601554) (lf 1080977167783411736) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 6241820755) (lf 1080977167783559246) (lf 6241820755) (lf 6241820755)) (node (lf 139104933028069) (lf 103366441533496) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 83418980732527781374738436) (lf 837761900606865448) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 136902151184553) (lf 8043735265026314502172) (lf 136902151184553) (lf 136902151184553)) (node (lf 991257) (lf 1004423673115541524) (lf 991257) (lf 991257)) (node (lf 114852675792889672658419804) (lf 1044936275599491120) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 8117414157133615939724) (lf 8855139796094808195088) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557171361) (lf 9150404811357684154414) (lf 106115557171361) (lf 106115557171361)) (node (lf 1876163) (lf 1004411580903374904) (lf 1876163) (lf 1876163)) (lf 3227907))) (node (node (node (lf 1409392645) (lf 3211591) (lf 1409392645) (lf 1409392645)) (node (lf 15772016811) (lf 1080956277062172696) (lf 15772016811) (lf 15772016811)) (node (lf 114912858267791) (lf 7896161326730020814902) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194287) (lf 134150351650836) (lf 16175194287) (lf 16175194287))) (node (node (lf 5301985295) (lf 3187075) (lf 5301985295) (lf 5301985295)) (node (lf 1499191) (lf 131948912312344) (lf 1499191) (lf 1499191)) (node (lf 51132995510293) (lf 9150566962934502342742) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 127556503011396) (lf 16712130791) (lf 16712130791))) (node (node (lf 5838675991) (lf 10939531316) (lf 5838675991) (lf 5838675991)) (node (lf 138001394393267) (lf 7822203205952626606120) (lf 138001394393267) (lf 138001394393267)) (node (lf 9224371956933029675210) (lf 12819333180) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153060609204125884) (lf 1044943972181000240) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 1564833) (lf 783705506442493968) (lf 1564833) (lf 1564833)) (node (lf 1613893) (lf 8855364992568851546158) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 1044942872669577284) (lf 7852564549) (lf 7852564549)) (lf 3277077))) (node (node (node (lf 13355835527) (lf 3293523) (lf 13355835527) (lf 13355835527)) (node (lf 91277957943850287122137102) (lf 105557411659800) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 7584096337) (lf 963872581281824826) (lf 7584096337) (lf 7584096337)) (node (lf 141303419314385) (lf 114360350015526) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 82209907429036952849072140) (lf 734172510832263184) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 100617327796375) (lf 9150368772665060474908) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 12818939916) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 136905775554745) (lf 115462680232016) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 10537361547) (lf 1080980466318344227) (lf 10537361547) (lf 10537361547)) (node (lf 33539064504349) (lf 837761896110571560) (lf 33539064504349) (lf 33539064504349)) (node (lf 12839492374438441861204) (lf 14765514844) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2056431) (lf 8560226100085774745656) (lf 2056431) (lf 2056431))) (node (node (lf 6509830173) (lf 7822257235954015617040) (lf 6509830173) (lf 6509830173)) (node (lf 1035941177349128326) (lf 9150666020136072118318) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16577781927) (lf 990902975072010314) (lf 16577781927) (lf 16577781927)) (lf 3211559))) (node (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 35737416572945) (lf 864793387331960856) (lf 35737416572945) (lf 35737416572945)) (node (lf 120410953392339) (lf 8855401031261475225664) (lf 120410953392339) (lf 120410953392339)) (node (lf 16577880243) (lf 14093533232) (lf 16577880243) (lf 16577880243))) (node (node (lf 12013707411) (lf 10939170840) (lf 12013707411) (lf 12013707411)) (node (lf 66524279136281) (lf 7822257242551085383708) (lf 66524279136281) (lf 66524279136281)) (node (lf 5839167513) (lf 122605479002132) (lf 5839167513) (lf 5839167513)) (node (lf 16980599027) (lf 846767993437683750) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 79168327057424) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1135012671898730652) (lf 1080956277062631464) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 778331) (lf 105015708942384) (lf 778331) (lf 778331)) (node (lf 8658034785) (lf 9002956971651933814852) (lf 8658034785) (lf 8658034785))) (node (node (lf 1466531) (lf 9298113855443775946768) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 1135009369000722484) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 1117024664621465828) (lf 127550597431391) (lf 1117024664621465828) (lf 1117024664621465828)) (lf 3309875)))) (node (node (node (node (lf 1106053) (lf 3440961) (lf 1106053) (lf 1106053)) (node (lf 57728185999399) (lf 1080949679992307736) (lf 57728185999399) (lf 57728185999399)) (node (lf 120960239354052) (lf 1135026961187029044) (lf 120960239354052) (lf 120960239354052)) (node (lf 1639378441600868458) (lf 9932505108) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 10537279629) (lf 3506545) (lf 10537279629) (lf 10537279629)) (node (lf 31339638579221) (lf 116554675683352) (lf 31339638579221) (lf 31339638579221)) (node (lf 51132995625029) (lf 9298239990318203011150) (lf 51132995625029) (lf 51132995625029)) (node (lf 9298276040563618513108) (lf 114361557975096) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 83418980840616371656237060) (lf 1134999476013858856) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 136352328261800) (lf 9298113862040845713436) (lf 136352328261800) (lf 136352328261800)) (node (lf 67626206978123) (lf 1099000914557960212) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792886373586534460) (lf 891816085010481200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 270351) (lf 756683905725431824) (lf 270351) (lf 270351)) (node (lf 1153027620231151800) (lf 837765194645454894) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 1892547) (lf 882808887433527356) (lf 1892547) (lf 1892547)) (lf 3350935))) (node (node (node (lf 1220741) (lf 3195211) (lf 1220741) (lf 1220741)) (node (lf 129205167055019) (lf 837765192095219736) (lf 129205167055019) (lf 129205167055019)) (node (lf 8781650092566125297862) (lf 1080963973644025910) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040911023) (lf 1098959680723877908) (lf 16040911023) (lf 16040911023))) (node (node (lf 13892722831) (lf 3416479) (lf 13892722831) (lf 13892722831)) (node (lf 31339772698647) (lf 1135039055815114776) (lf 31339772698647) (lf 31339772698647)) (node (lf 134705007206611) (lf 1135024762163822678) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577880247) (lf 114362497499206) (lf 16577880247) (lf 16577880247))) (node (node (lf 12282159239) (lf 927843788759089210) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 837761893560385576) (lf 138001260109995) (lf 138001260109995)) (node (lf 9224371956382669815962) (lf 14966882372) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 1098999263142838320) (lf 1007735) (lf 1007735))) (node (node (lf 1564827) (lf 819734300642934800) (lf 1564827) (lf 1564827)) (node (lf 14295801989) (lf 8855392014166615818286) (lf 14295801989) (lf 14295801989)) (node (lf 134155989721284) (lf 936857586962661446) (lf 134155989721284) (lf 134155989721284)) (lf 3424537))) (node (node (node (lf 11342585991) (lf 3490139) (lf 11342585991) (lf 11342585991)) (node (lf 131403384971407) (lf 119852807651352) (lf 131403384971407) (lf 131403384971407)) (node (lf 16174948559) (lf 9150666026733141884986) (lf 16174948559) (lf 16174948559)) (node (lf 140753663541456) (lf 11140956198) (lf 140753663541456) (lf 140753663541456))) (node (node (lf 14026940559) (lf 837759150552727568) (lf 14026940559) (lf 14026940559)) (node (lf 9076653869361651925142) (lf 864776894657495068) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 5839151175) (lf 1004411577950584844) (lf 5839151175) (lf 5839151175)) (node (lf 136905641238713) (lf 134154378182736) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698111123) (lf 1080981569252753494) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311925) (lf 8855301938875533361192) (lf 68723839311925) (lf 68723839311925)) (node (lf 139103053766869) (lf 15570108511) (lf 139103053766869) (lf 139103053766869)) (node (lf 2023647) (lf 7305793462074738245692) (lf 2023647) (lf 2023647))) (node (node (lf 4362346513) (lf 7896071233846752313360) (lf 4362346513) (lf 4362346513)) (node (lf 581701) (lf 864791188308672564) (lf 581701) (lf 581701)) (node (lf 8121098345) (lf 990906273606893648) (lf 8121098345) (lf 8121098345)) (lf 3162411))) (node (node (node (lf 11476885643) (lf 3228003) (lf 11476885643) (lf 11476885643)) (node (lf 11216124835161333678120) (lf 1116994970222805016) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 120410819158163) (lf 1080969471202164800) (lf 120410819158163) (lf 120410819158163)) (node (lf 9224480056519836713138) (lf 16375513136) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12013756563) (lf 116561319460888) (lf 12013756563) (lf 12013756563)) (node (lf 31339638497305) (lf 9297996768450533867548) (lf 31339638497305) (lf 31339638497305)) (node (lf 991319) (lf 846758100181942292) (lf 991319) (lf 991319)) (node (lf 16846315739) (lf 7748569350945473429542) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186389) (lf 954842291477086224) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 864786790262145070) (lf 516143) (lf 516143)) (node (lf 1827031) (lf 122609103093808) (lf 1827031) (lf 1827031)) (node (lf 8657838145) (lf 9003056057440805912656) (lf 8657838145) (lf 8657838145))) (node (node (lf 88859811084653856798556166) (lf 981863890047156240) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 15772278987) (lf 105559559241780) (lf 15772278987) (lf 15772278987)) (node (lf 1117024664621449384) (lf 9395634188) (lf 1117024664621449384) (lf 1117024664621449384)) (lf 3359031)))) (node (node (node (node (lf 1138823) (lf 3547567) (lf 1138823) (lf 1138823)) (node (lf 128105521160359) (lf 92362466721816) (lf 128105521160359) (lf 128105521160359)) (node (lf 120959836651660) (lf 7084387493895012302902) (lf 120959836651660) (lf 120959836651660)) (node (lf 7584211047) (lf 107762072190996) (lf 7584211047) (lf 7584211047))) (node (node (lf 10537246853) (lf 3228021) (lf 10537246853) (lf 10537246853)) (node (lf 64324987412501) (lf 117654187327512) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158293) (lf 9298122900026426048596) (lf 64327135158293) (lf 64327135158293)) (node (lf 1135041812513980628) (lf 12348915768) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 116558702747794) (lf 95668451147822) (lf 116558702747794) (lf 116558702747794)) (node (lf 67623924949035) (lf 9298140883638609985564) (lf 67623924949035) (lf 67623924949035)) (node (lf 121510733439179) (lf 12819185706) (lf 121510733439179) (lf 121510733439179)) (node (lf 141304224719069) (lf 103361341259824) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 778267) (lf 8855193839290336739344) (lf 778267) (lf 778267)) (node (lf 565315) (lf 7822284274044454305838) (lf 565315) (lf 565315)) (node (lf 1990851) (lf 891820484734795844) (lf 1990851) (lf 1990851)) (lf 3260685))) (node (node (node (lf 13221666949) (lf 3359055) (lf 13221666949) (lf 13221666949)) (node (lf 12617859212) (lf 963865983540641816) (lf 12617859212) (lf 12617859212)) (node (lf 8781650092016033906830) (lf 7822284280641524072506) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 9002893894868871446548) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 13892706439) (lf 3359103) (lf 13892706439) (lf 13892706439)) (node (lf 65424633258023) (lf 756690505747988508) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704470319253) (lf 1135026961187078234) (lf 134704470319253) (lf 134704470319253)) (node (lf 9150697582724241866934) (lf 13288439878) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 3825410069) (lf 1080969474624847936) (lf 3825410069) (lf 3825410069)) (node (lf 9224227824150620029098) (lf 92365419610152) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555816989) (lf 13557555274) (lf 53332555816989) (lf 53332555816989)) (node (lf 909407) (lf 7305793459875714990136) (lf 909407) (lf 909407))) (node (node (lf 1826967) (lf 1080943082922737680) (lf 1826967) (lf 1826967)) (node (lf 6912860231) (lf 9150548926545760272430) (lf 6912860231) (lf 6912860231)) (node (lf 6912794663) (lf 990900776048754758) (lf 6912794663) (lf 6912794663)) (lf 3473693))) (node (node (node (lf 92368641507460) (lf 3277149) (lf 92368641507460) (lf 92368641507460)) (node (lf 1071961176664227982) (lf 138546787024920) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 131955422773392) (lf 9150512907644345892928) (lf 131955422773392) (lf 131955422773392)) (node (lf 7852679251) (lf 11409391658) (lf 7852679251) (lf 7852679251))) (node (node (lf 14027071633) (lf 963859940119330832) (lf 14027071633) (lf 14027071633)) (node (lf 35737953558581) (lf 981870486713958428) (lf 35737953558581) (lf 35737953558581)) (node (lf 1108007568553951430) (lf 990868890211549196) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315284664) (lf 134154512400466) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 8043618171440365453450) (lf 131952334995552) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139101174472891) (lf 8855364989270316662824) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053766813) (lf 1826924) (lf 139103053766813) (lf 139103053766813)) (node (lf 1827007) (lf 8560226102284798001212) (lf 1827007) (lf 1827007))) (node (node (lf 12953329821) (lf 9298023783451228373008) (lf 12953329821) (lf 12953329821)) (node (lf 860231) (lf 1080963973643681844) (lf 860231) (lf 860231)) (node (lf 108807751488355205487820840) (lf 122609506025552) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3359023))) (node (node (node (lf 1155085) (lf 3211625) (lf 1155085) (lf 1155085)) (node (lf 63225878470707) (lf 981890277923356696) (lf 63225878470707) (lf 63225878470707)) (node (lf 133605092909203) (lf 9298239982621621616704) (lf 133605092909203) (lf 133605092909203)) (node (lf 68727597867061) (lf 108863597101106) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1220629) (lf 13087014936) (lf 1220629) (lf 1220629)) (node (lf 66524816023593) (lf 8855301932278463594524) (lf 66524816023593) (lf 66524816023593)) (node (lf 8120967253) (lf 1004411578487455764) (lf 8120967253) (lf 8120967253)) (node (lf 16846119099) (lf 936842186350526506) (lf 16846119099) (lf 16846119099))) (node (node (lf 103914654638229) (lf 1080943082922508304) (lf 103914654638229) (lf 103914654638229)) (node (lf 1564847) (lf 981880382318608430) (lf 1564847) (lf 1564847)) (node (lf 942181) (lf 14966161456) (lf 942181) (lf 942181)) (lf 17249018097)) (node (node (lf 127005338443943) (lf 9150666003643397701648) (lf 127005338443943) (lf 127005338443943)) (node (lf 15772246155) (lf 954876376337989684) (lf 15772246155) (lf 15772246155)) (node (lf 7181262891) (lf 111060070252556) (lf 7181262891) (lf 7181262891)) (lf 3522871))))) (node (node (node (node (node (lf 90117) (lf 3440955) (lf 90117) (lf 90117)) (node (lf 8486322024707362447522) (lf 85765396856856) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14027415693) (lf 981901273039798324) (lf 14027415693) (lf 14027415693)) (node (lf 15772246187) (lf 9396125708) (lf 15772246187) (lf 15772246187))) (node (node (lf 1206980094170578948) (lf 3309933) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 133603213598867) (lf 954876376337989656) (lf 133603213598867) (lf 133603213598867)) (node (lf 8929206032956583854226) (lf 963883576398102606) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028083) (lf 127555295051826) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 29138736029701) (lf 927831143905607708) (lf 29138736029701) (lf 29138736029701)) (node (lf 106115288719529) (lf 927827291588378652) (lf 106115288719529) (lf 106115288719529)) (node (lf 991329) (lf 945837291984273428) (lf 991329) (lf 991329)) (node (lf 68727329366077) (lf 891813885987192880) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 7084252365015470014480) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 96718788228421268288241696) (lf 7822239238048180518958) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1892581) (lf 1004418177570586674) (lf 1892581) (lf 1892581)) (lf 3187075))) (node (node (node (lf 1597587) (lf 3293509) (lf 1597587) (lf 1597587)) (node (lf 10994736874783047434250) (lf 954855485616750616) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 100949364644900102929432590) (lf 8855301946572114755638) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16175194347) (lf 120956211920916) (lf 16175194347) (lf 16175194347))) (node (node (lf 1140973575) (lf 3424633) (lf 1140973575) (lf 1140973575)) (node (lf 11363716799950966136882) (lf 1080983764853276696) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 5704818709) (lf 1117009263874277460) (lf 5704818709) (lf 5704818709)) (node (lf 7986798647) (lf 134153036005436) (lf 7986798647) (lf 7986798647))) (node (node (lf 1677910035) (lf 1116988376039227438) (lf 1677910035) (lf 1677910035)) (node (lf 94905178124558541550600218) (lf 9298239962830412316700) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 138003407855819) (lf 14966734898) (lf 138003407855819) (lf 138003407855819)) (node (lf 1153060609606975676) (lf 1044942872669356080) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 1319067) (lf 7822203192758487072784) (lf 1319067) (lf 1319067)) (node (lf 1630403) (lf 9150449847353957941294) (lf 1630403) (lf 1630403)) (node (lf 7047258181) (lf 1004417079266902084) (lf 7047258181) (lf 7047258181)) (lf 3490065))) (node (node (node (lf 1368199) (lf 3195219) (lf 1368199) (lf 1368199)) (node (lf 1433647) (lf 1135002771930857496) (lf 1433647) (lf 1433647)) (node (lf 62128917192783) (lf 927843784262795322) (lf 62128917192783) (lf 62128917192783)) (node (lf 111225898279995991998988336) (lf 101166210285606) (lf 111225898279995991998988336) (lf 111225898279995991998988336))) (node (node (lf 10035244966473436872716) (lf 3506559) (lf 10035244966473436872716) (lf 10035244966473436872716)) (node (lf 101717107957927) (lf 8043564128240474112028) (lf 101717107957927) (lf 101717107957927)) (node (lf 1098999269653364932) (lf 9298276037806919712880) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 8121032761) (lf 127556905664586) (lf 8121032761) (lf 8121032761))) (node (node (lf 3959644171) (lf 1080977171206242382) (lf 3959644171) (lf 3959644171)) (node (lf 35738222026805) (lf 7822239234749645635624) (lf 35738222026805) (lf 35738222026805)) (node (lf 53332555767837) (lf 14966980688) (lf 53332555767837) (lf 53332555767837)) (node (lf 2105567) (lf 7674755362948341383224) (lf 2105567) (lf 2105567))) (node (node (lf 2214830105) (lf 8855256889685120040976) (lf 2214830105) (lf 2214830105)) (node (lf 127008023044231) (lf 1080959575597514798) (lf 127008023044231) (lf 127008023044231)) (node (lf 16040911047) (lf 1004417079669555274) (lf 16040911047) (lf 16040911047)) (lf 3490079))) (node (node (node (lf 2885787659) (lf 3440993) (lf 2885787659) (lf 2885787659)) (node (lf 35737416622097) (lf 1080963973643681816) (lf 35737416622097) (lf 35737416622097)) (node (lf 102158438002440724053245970) (lf 9150539929242110165056) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16443662547) (lf 13288128560) (lf 16443662547) (lf 16443662547))) (node (node (lf 5570453523) (lf 1116982327450206224) (lf 5570453523) (lf 5570453523)) (node (lf 66524816023607) (lf 7822239228152575868956) (lf 66524816023607) (lf 66524816023607)) (node (lf 6510272597) (lf 9932890132) (lf 6510272597) (lf 6510272597)) (node (lf 8389615707) (lf 134155988795496) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 702640708586242064) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980123837) (lf 963862685677174824) (lf 16980123837) (lf 16980123837)) (node (lf 1135028616763703452) (lf 1004410480183771174) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 8658067553) (lf 8560181070686570725444) (lf 8658067553) (lf 8658067553))) (node (node (lf 417827) (lf 7896161305839299887120) (lf 417827) (lf 417827)) (node (lf 1663051) (lf 954865381221548084) (lf 1663051) (lf 1663051)) (node (lf 132506789388457) (lf 1099000918718709842) (lf 132506789388457) (lf 132506789388457)) (lf 3326257)))) (node (node (node (node (lf 155655) (lf 3350935) (lf 155655) (lf 155655)) (node (lf 1384489) (lf 963856087935844376) (lf 1384489) (lf 1384489)) (node (lf 14027366541) (lf 117654187327540) (lf 14027366541) (lf 14027366541)) (node (lf 13429788193594314408036) (lf 7674674273965792755724) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 10537246859) (lf 3408241) (lf 10537246859) (lf 10537246859)) (node (lf 1089973376418857106) (lf 1117005965339246616) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 5704933445) (lf 1117005965339394126) (lf 5704933445) (lf 5704933445)) (node (lf 139104933028053) (lf 107764488110136) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 83418980840616371656237074) (lf 864783498371137576) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 105565532897448) (lf 954848889352650780) (lf 105565532897448) (lf 105565532897448)) (node (lf 12691900407449786155032) (lf 1044916484390510612) (lf 12691900407449786155032) (lf 12691900407449786155032)) (node (lf 114852675792889672658419772) (lf 101162317971504) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 8117414155484147122316) (lf 9150287701274697891856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 141300197728441) (lf 7084387489496965791790) (lf 141300197728441) (lf 141300197728441)) (node (lf 1876131) (lf 936849883938816056) (lf 1876131) (lf 1876131)) (lf 3260675))) (node (node (node (lf 4630618117) (lf 3227975) (lf 4630618117) (lf 4630618117)) (node (lf 12550758539) (lf 1116985074618007576) (lf 12550758539) (lf 12550758539)) (node (lf 131405532717255) (lf 954863183003811894) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040943823) (lf 882786895388868628) (lf 16040943823) (lf 16040943823))) (node (node (lf 9731956875) (lf 3219847) (lf 9731956875) (lf 9731956875)) (node (lf 31339772796967) (lf 136347495694360) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327672045589) (lf 9298140915524447191126) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 13154222148) (lf 16712130775) (lf 16712130775))) (node (node (lf 5838921751) (lf 927841589735833654) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 783718700582027304) (lf 103916399583387) (lf 103916399583387)) (node (lf 8191345281055680184474) (lf 14966816828) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 1044949469739221040) (lf 1056891) (lf 1056891))) (node (node (lf 1826977) (lf 8855220860888101011472) (lf 1826977) (lf 1826977)) (node (lf 6778691653) (lf 9150512897748741242926) (lf 6778691653) (lf 6778691653)) (node (lf 16443580645) (lf 107759388057668) (lf 16443580645) (lf 16443580645)) (lf 3293461))) (node (node (node (lf 11208417415) (lf 3342675) (lf 11208417415) (lf 11208417415)) (node (lf 91277957943849737030778894) (lf 113254932578328) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 6510223377) (lf 1080966172667281466) (lf 6510223377) (lf 6510223377)) (node (lf 1153054011731804368) (lf 115459861659686) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10035389090458612408334) (lf 756694357259911184) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 135801968418983) (lf 9297942725255005323292) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 9396019212) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905775456441) (lf 120960238452816) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 12550643867) (lf 117658683703382) (lf 12550643867) (lf 12550643867)) (node (lf 68723570860085) (lf 7600923341861002149928) (lf 68723570860085) (lf 68723570860085)) (node (lf 12839366271999406669852) (lf 14764728412) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2056415) (lf 936849884811231288) (lf 2056415) (lf 2056415))) (node (node (lf 2214797329) (lf 8855274904083629555728) (lf 2214797329) (lf 2214797329)) (node (lf 1035945575395639430) (lf 9298239972726016966702) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15503777959) (lf 111057922941002) (lf 15503777959) (lf 15503777959)) (lf 3309863))) (node (node (node (lf 11476770955) (lf 3539297) (lf 11476770955) (lf 11476770955)) (node (lf 62126769446953) (lf 954865381221548056) (lf 62126769446953) (lf 62126769446953)) (node (lf 133605092925651) (lf 9150548936441364922432) (lf 133605092925651) (lf 133605092925651)) (node (lf 16846315731) (lf 14764703792) (lf 16846315731) (lf 16846315731))) (node (node (lf 14161191059) (lf 4496719896) (lf 14161191059) (lf 14161191059)) (node (lf 35737953542185) (lf 7896044218846057807900) (lf 35737953542185) (lf 35737953542185)) (node (lf 794711) (lf 801722103908155412) (lf 794711) (lf 794711)) (node (lf 16980599019) (lf 936839987327270950) (lf 16980599019) (lf 16980599019))) (node (node (lf 85837127663780156267462668) (lf 819734300642705424) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 1116985074618466344) (lf 532543) (lf 532543)) (node (lf 778327) (lf 122607894986800) (lf 778327) (lf 778327)) (node (lf 8658034753) (lf 8560226107782356140102) (lf 8658034753) (lf 8658034753))) (node (node (lf 1368103) (lf 963849491537641488) (lf 1368103) (lf 1368103)) (node (lf 12175328519691862294538) (lf 954868679756480564) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1080992019110461608) (lf 81373255860236) (lf 1080992019110461608) (lf 1080992019110461608)) (lf 3375413)))) (node (node (node (node (lf 1138821) (lf 3473729) (lf 1138821) (lf 1138821)) (node (lf 57728186064937) (lf 1116978477548142616) (lf 57728186064937) (lf 57728186064937)) (node (lf 990906280788394124) (lf 131948912312372) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 1639378441399517284) (lf 97866467393556) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 10537279629) (lf 3539313) (lf 10537279629) (lf 10537279629)) (node (lf 64325255864371) (lf 1080980466318344216) (lf 64325255864371) (lf 64325255864371)) (node (lf 51132995624981) (lf 8043744303011894837332) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135043461982863588) (lf 115461069619256) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 117108525670547) (lf 95661001654307) (lf 117108525670547) (lf 117108525670547)) (node (lf 1531963) (lf 963856088607408156) (lf 1531963) (lf 1531963)) (node (lf 51133398212635) (lf 12819152934) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 936852081955274800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 778273) (lf 7084306408210998558736) (lf 778273) (lf 778273)) (node (lf 9445602264933595545760) (lf 8855274920576303972398) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1892515) (lf 909830485197799484) (lf 1892515) (lf 1892515)) (lf 3178765))) (node (node (node (lf 1613957) (lf 3244363) (lf 1613957) (lf 1613957)) (node (lf 129204361715851) (lf 864786790262095896) (lf 129204361715851) (lf 129204361715851)) (node (lf 8191291231262545068174) (lf 1116992771199860790) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16040714415) (lf 7674674278363839266836) (lf 16040714415) (lf 16040714415))) (node (node (lf 11745222795) (lf 3473789) (lf 11745222795) (lf 11745222795)) (node (lf 65424767508519) (lf 1135043453861691416) (lf 65424767508519) (lf 65424767508519)) (node (lf 121510330785941) (lf 9298239994716249522262) (lf 121510330785941) (lf 121510330785941)) (node (lf 16577781975) (lf 115462009143366) (lf 16577781975) (lf 16577781975))) (node (node (lf 14429642887) (lf 102265520914490) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 864783491727261736) (lf 138001260109979) (lf 138001260109979)) (node (lf 1810525) (lf 13289119814) (lf 1810525) (lf 1810525)) (node (lf 1007711) (lf 1099005860212703280) (lf 1007711) (lf 1007711))) (node (node (lf 1826971) (lf 864770297587728400) (lf 1826971) (lf 1826971)) (node (lf 1026937276495052932) (lf 9150539919346505515054) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1892455) (lf 936857580520210502) (lf 1892455) (lf 1892455)) (lf 3490073))) (node (node (node (lf 11342585989) (lf 3178845) (lf 11342585989) (lf 11342585989)) (node (lf 855780147877691534) (lf 6442876952) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 14027448465) (lf 7822347334334842257472) (lf 14027448465) (lf 14027448465)) (node (lf 1153054011731804368) (lf 134151559610406) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10805715085) (lf 864780748316999696) (lf 10805715085) (lf 10805715085)) (node (lf 9076653869361651826838) (lf 927827290380206108) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 135804116164807) (lf 909804096918732812) (lf 135804116164807) (lf 135804116164807)) (node (lf 141303956185273) (lf 120960372670546) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 12550627467) (lf 119857706958938) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311901) (lf 9150449844055423057960) (lf 68723839311901) (lf 68723839311901)) (node (lf 121510733455517) (lf 15571083368) (lf 121510733455517) (lf 121510733455517)) (node (lf 2023615) (lf 8560172059089269456956) (lf 2023615) (lf 2023615))) (node (node (lf 6509830161) (lf 864770299735310352) (lf 6509830161) (lf 6509830161)) (node (lf 7047012421) (lf 927841584031383604) (lf 7047012421) (lf 7047012421)) (node (lf 66528037642281) (lf 1044949475577888848) (lf 66528037642281) (lf 66528037642281)) (lf 3260715))) (node (node (node (lf 13624369291) (lf 3260771) (lf 13624369291) (lf 13624369291)) (node (lf 1466419) (lf 1135009369000722456) (lf 1466419) (lf 1466419)) (node (lf 133604958691475) (lf 1116998268757999680) (lf 133604958691475) (lf 133604958691475)) (node (lf 2007157) (lf 101167015591986) (lf 2007157) (lf 2007157))) (node (node (lf 14161240211) (lf 117658683621400) (lf 14161240211) (lf 14161240211)) (node (lf 66524279119913) (lf 7822284264148849655836) (lf 66524279119913) (lf 66524279119913)) (node (lf 712729) (lf 882786897200971796) (lf 712729) (lf 712729)) (node (lf 16846315707) (lf 8560226090190170095654) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230805) (lf 963849490866044944) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 927837185984856110) (lf 1581247) (lf 1581247)) (node (lf 1827023) (lf 114355585286192) (lf 1827023) (lf 1827023)) (node (lf 17249050873) (lf 1098992666073202768) (lf 17249050873) (lf 17249050873))) (node (node (lf 88859811120682653817520134) (lf 1080943082923098128) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13893197963) (lf 1080969471201902644) (lf 13893197963) (lf 13893197963)) (node (lf 1925227) (lf 97865930522636) (lf 1925227) (lf 1925227)) (lf 3408183)))) (node (node (node (node (lf 1204359) (lf 3178821) (lf 1204359) (lf 1204359)) (node (lf 15637749927) (lf 819747494782369816) (lf 15637749927) (lf 15637749927)) (node (lf 120960239304844) (lf 837769592691966006) (lf 120960239304844) (lf 120960239304844)) (node (lf 7584211023) (lf 108861583835156) (lf 7584211023) (lf 7584211023))) (node (node (lf 1155205) (lf 3277173) (lf 1155205) (lf 1155205)) (node (lf 33538930286613) (lf 1080981565829988376) (lf 33538930286613) (lf 33538930286613)) (node (lf 6241820741) (lf 981901273442500692) (lf 6241820741) (lf 6241820741)) (node (lf 1135043461982748884) (lf 134152767569976) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 116558232961156) (lf 95663954616366) (lf 116558232961156) (lf 116558232961156)) (node (lf 67623924883483) (lf 1080949679992864796) (lf 67623924883483) (lf 67623924883483)) (node (lf 138003542139091) (lf 14966669354) (lf 138003542139091) (lf 138003542139091)) (node (lf 141304224719037) (lf 1098981670956531760) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 188431) (lf 783705503489703952) (lf 188431) (lf 188431)) (node (lf 581699) (lf 7896071250339426730030) (lf 581699) (lf 581699)) (node (lf 1990819) (lf 1004411581708681284) (lf 1990819) (lf 1990819)) (lf 3293453))) (node (node (node (lf 1105927) (lf 3457359) (lf 1105927) (lf 1105927)) (node (lf 1540266) (lf 981880382318559256) (lf 1540266) (lf 1540266)) (node (lf 1712209) (lf 7896071256936496496698) (lf 1712209) (lf 1712209)) (node (lf 62129722695729) (lf 8117513229723985657876) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 13892968591) (lf 3383707) (lf 13892968591) (lf 13892968591)) (node (lf 93694038668630720082395158) (lf 783712100559470620) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134705007206597) (lf 9298239996915272777818) (lf 134705007206597) (lf 134705007206597)) (node (lf 2039929) (lf 134153707094086) (lf 2039929) (lf 2039929))) (node (node (lf 3825475609) (lf 1116998271643877440) (lf 3825475609) (lf 3825475609)) (node (lf 9224227824150620029082) (lf 1080956277062271016) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 68725718605909) (lf 13556768842) (lf 68725718605909) (lf 68725718605909)) (node (lf 115457138689183988937637950) (lf 7674728341350577111096) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1564815) (lf 1134986279256490000) (lf 1564815) (lf 1564815)) (node (lf 98531217821735768159698950) (lf 9298122879135705120814) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040927463) (lf 1004423676470984774) (lf 16040927463) (lf 16040927463)) (lf 3490077))) (node (node (node (lf 11275387012) (lf 3342685) (lf 11275387012) (lf 11275387012)) (node (lf 8781505959233624260750) (lf 864791188308672536) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 1728595) (lf 7896161332227578953792) (lf 1728595) (lf 1728595)) (node (lf 7852679219) (lf 11945787440) (lf 7852679219) (lf 7852679219))) (node (node (lf 936836693155233932) (lf 981874338628845584) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339772813337) (lf 85768349843484) (lf 31339772813337) (lf 31339772813337)) (node (lf 999917328870719638) (lf 1044912086343999500) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1121531563521933496) (lf 127558113624156) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1286173) (lf 131954482479200) (lf 1286173) (lf 1286173)) (node (lf 12685107357) (lf 7896161319033439420456) (lf 12685107357) (lf 12685107357)) (node (lf 16980353237) (lf 16376127604) (lf 16980353237) (lf 16980353237)) (node (lf 9445859000902036996286) (lf 936852083834486844) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 12953329809) (lf 7822347307946563190800) (lf 12953329809) (lf 12953329809)) (node (lf 663621) (lf 1116992771199516724) (lf 663621) (lf 663621)) (node (lf 136905372803303) (lf 1099000918584492112) (lf 136905372803303) (lf 136905372803303)) (lf 3408175))) (node (node (node (lf 15944059559947) (lf 3260777) (lf 15944059559947) (lf 15944059559947)) (node (lf 92487031301390908245950482) (lf 105559559241752) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 133605361344659) (lf 9298276011418640646208) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727329169461) (lf 111062620389426) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 15944596496403) (lf 131952334995480) (lf 15944596496403) (lf 15944596496403)) (node (lf 66524816023577) (lf 9150449837458353291292) (lf 66524816023577) (lf 66524816023577)) (node (lf 6510256153) (lf 909808494965243924) (lf 6510256153) (lf 6510256153)) (node (lf 9298289549712696230074) (lf 7674647268860702900266) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914386137229) (lf 1116971880478343184) (lf 103914386137229) (lf 103914386137229)) (node (lf 1581121) (lf 95663954493486) (lf 1581121) (lf 1581121)) (node (lf 876647) (lf 1004410480989077554) (lf 876647) (lf 876647)) (lf 17249018049)) (node (node (lf 100616656707719) (lf 9298239956233342550032) (lf 100616656707719) (lf 100616656707719)) (node (lf 129207314800843) (lf 113256140750900) (lf 129207314800843) (lf 129207314800843)) (node (lf 16040943819) (lf 114358605185036) (lf 16040943819) (lf 16040943819)) (lf 3211577))))) (node (node (node (node (node (lf 155653) (lf 3473723) (lf 155653) (lf 155653)) (node (lf 8486285992611741450374) (lf 819740897712504856) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 14832722117) (lf 116554675683380) (lf 14832722117) (lf 14832722117)) (node (lf 1126030764498567338) (lf 134149814779916) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 1206980094371930116) (lf 3342701) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 837769598262853778) (lf 963883575726948376) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 8929206034056095482002) (lf 8855401038958056620110) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 136905641320661) (lf 11946262578) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 46732801155093) (lf 783718705078321192) (lf 46732801155093) (lf 46732801155093)) (node (lf 136902151184567) (lf 8855364982673246896156) (lf 136902151184567) (lf 136902151184567)) (node (lf 794649) (lf 1004418175557320724) (lf 794649) (lf 794649)) (node (lf 68727329235005) (lf 909828284765110320) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 8117288054694580748428) (lf 7822122127965194256400) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 96718788228421268288176160) (lf 819750796135940142) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 1925349) (lf 882806688410271800) (lf 1925349) (lf 1925349)) (lf 3195139))) (node (node (node (lf 7158066364012550996100) (lf 3342661) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 963862685005709336) (lf 12550791339) (lf 12550791339)) (node (lf 114912858300615) (lf 9150449851752004452406) (lf 114912858300615) (lf 114912858300615)) (node (lf 16175194343) (lf 127553281785876) (lf 16175194343) (lf 16175194343))) (node (node (lf 3154255887) (lf 3449251) (lf 3154255887) (lf 3154255887)) (node (lf 93091568025198314593337364) (lf 1117012562409111576) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 7852433429) (lf 1135023662652194900) (lf 7852433429) (lf 7852433429)) (node (lf 7986667575) (lf 108864805060676) (lf 7986667575) (lf 7986667575))) (node (node (lf 1677910023) (lf 100059182432291) (lf 1677910023) (lf 1677910023)) (node (lf 103916399648939) (lf 783718697629237288) (lf 103916399648939) (lf 103916399648939)) (node (lf 120410684874907) (lf 12819300408) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609606779068) (lf 1098986069003108400) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 1319063) (lf 7895990169053459496976) (lf 1319063) (lf 1319063)) (node (lf 1663171) (lf 9298023799943902789678) (lf 1663171) (lf 1663171)) (node (lf 7852630117) (lf 1004418178778546244) (lf 7852630117) (lf 7852630117)) (lf 3522833))) (node (node (node (lf 1630343) (lf 3227987) (lf 1630343) (lf 1630343)) (node (lf 26941189349415) (lf 100059182432280) (lf 26941189349415) (lf 26941189349415)) (node (lf 53331750412305) (lf 954865382027067450) (lf 53331750412305) (lf 53331750412305)) (node (lf 111225898279995991730552880) (lf 107763280150566) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 10035389081661512728588) (lf 3539327) (lf 10035389081661512728588) (lf 10035389081661512728588)) (node (lf 101717107957911) (lf 783712103512260636) (lf 101717107957911) (lf 101717107957911)) (node (lf 990909030104334484) (lf 105013293342740) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 113643749955258445950943288) (lf 13556875338) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 6107389979) (lf 1135020366734786638) (lf 6107389979) (lf 6107389979)) (node (lf 35738222026781) (lf 819747497601056808) (lf 35738222026781) (lf 35738222026781)) (node (lf 68725987057693) (lf 14094426194) (lf 68725987057693) (lf 68725987057693)) (node (lf 2105535) (lf 7748569360841078079544) (lf 2105535) (lf 2105535))) (node (node (lf 2214830097) (lf 9150404794865009737744) (lf 2214830097) (lf 2214830097)) (node (lf 1035945575865442498) (lf 1116988373153349678) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040911015) (lf 945866978798223434) (lf 16040911015) (lf 16040911015)) (lf 3522847))) (node (node (node (lf 5033271307) (lf 3473761) (lf 5033271307) (lf 5033271307)) (node (lf 62126769446959) (lf 1116992771199516696) (lf 62126769446959) (lf 62126769446959)) (node (lf 102158438020455122562727954) (lf 9298113881832055013440) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16443662515) (lf 13556596784) (lf 16443662515) (lf 16443662515))) (node (node (lf 10134659219) (lf 1134996725959720976) (lf 10134659219) (lf 10134659219)) (node (lf 31339772715033) (lf 819740900531290140) (lf 31339772715033) (lf 31339772715033)) (node (lf 712789) (lf 14966489108) (lf 712789) (lf 712789)) (node (lf 8389615675) (lf 16375513196) (lf 8389615675) (lf 8389615675))) (node (node (lf 85835946946058649289785356) (lf 756683904919994384) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139101174472861) (lf 9150548923247225389096) (lf 139101174472861) (lf 139101174472861)) (node (lf 1826911) (lf 936839988334166054) (lf 1826911) (lf 1826911)) (node (lf 8658067521) (lf 8560226106682844512324) (lf 8658067521) (lf 8658067521))) (node (node (lf 1368227) (lf 954842292282884112) (lf 1368227) (lf 1368227)) (node (lf 12175328519692063694914) (lf 981886979388424244) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 136904835899561) (lf 1044956066809110620) (lf 136904835899561) (lf 136904835899561)) (lf 3162419)))) (node (node (node (node (lf 155659) (lf 3375425) (lf 155659) (lf 155659)) (node (lf 31339370061863) (lf 981870486713761816) (lf 31339370061863) (lf 31339370061863)) (node (lf 14832771213) (lf 1080981565829988404) (lf 14832771213) (lf 14832771213)) (node (lf 13429788193594314408036) (lf 9002857861673805905932) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155211) (lf 3457393) (lf 1155211) (lf 1155211)) (node (lf 8929061901273685835922) (lf 963886874261880856) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 7852433491) (lf 1135020364117311566) (lf 7852433491) (lf 7852433491)) (node (lf 136905641205973) (lf 108863999754296) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 83418980840614172431630340) (lf 92369916264488) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 136352328261814) (lf 8855392004271011168284) (lf 136352328261814) (lf 136352328261814)) (node (lf 1794139) (lf 81371108990996) (lf 1794139) (lf 1794139)) (node (lf 114852675792889672658288700) (lf 1098979471933243440) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 8117414157133615890572) (lf 9297861653864642740240) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197728417) (lf 7896044228741662457902) (lf 141300197728417) (lf 141300197728417)) (node (lf 1925351) (lf 1004417078461595704) (lf 1925351) (lf 1925351)) (lf 3285391))) (node (node (node (lf 4630683653) (lf 3342663) (lf 4630683653) (lf 4630683653)) (node (lf 15772115115) (lf 95661001654296) (lf 15772115115) (lf 15772115115)) (node (lf 113813078204559) (lf 963870382258569270) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040943791) (lf 891794094777827348) (lf 16040943791) (lf 16040943791))) (node (node (lf 9731956871) (lf 3375485) (lf 9731956871) (lf 9731956871)) (node (lf 31339772796951) (lf 138546787385368) (lf 31339772796951) (lf 31339772796951)) (node (lf 64327135043605) (lf 1080981565830070358) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 134153572876356) (lf 16712130743) (lf 16712130743))) (node (node (lf 12282159251) (lf 100066497658934) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 8855220874082240544808) (lf 138001394393259) (lf 138001394393259)) (node (lf 9224371956933029675162) (lf 13154902084) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 1044956066809086000) (lf 1056887) (lf 1056887))) (node (node (lf 1269911) (lf 9150368766067990708240) (lf 1269911) (lf 1269911)) (node (lf 11953940565910645915652) (lf 7896161322331974303790) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638241477) (lf 1099000917779185732) (lf 15638241477) (lf 15638241477)) (lf 3326229))) (node (node (node (lf 13355901063) (lf 3211609) (lf 13355901063) (lf 13355901063)) (node (lf 96218744414351) (lf 116553870114840) (lf 96218744414351) (lf 96218744414351)) (node (lf 7583965201) (lf 1116994970223116346) (lf 7583965201) (lf 7583965201)) (node (lf 140753663541480) (lf 120957419880486) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10035389090458612408332) (lf 89619861766160) (lf 10035389090458612408332) (lf 10035389090458612408332)) (node (lf 7010591510958326464662) (lf 819740897712701468) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1098999269653250196) (lf 14966423564) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 141303956283625) (lf 127557308317776) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 14698127515) (lf 117660831187030) (lf 14698127515) (lf 14698127515)) (node (lf 68723570860061) (lf 7822284270745919422504) (lf 68723570860061) (lf 68723570860061)) (node (lf 12839492374438441861148) (lf 14967079004) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2056383) (lf 9002947957855609290808) (lf 2056383) (lf 2056383))) (node (node (lf 4362346521) (lf 9150422809263519252496) (lf 4362346521) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 9298276001523035996206) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9076870068535266164902) (lf 945870277333106768) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3326247))) (node (node (node (lf 13624254603) (lf 3162467) (lf 13624254603) (lf 13624254603)) (node (lf 62125695639569) (lf 102261024309272) (lf 62125695639569) (lf 62125695639569)) (node (lf 118211795902611) (lf 981890278326222912) (lf 118211795902611) (lf 118211795902611)) (node (lf 16846315699) (lf 15570108464) (lf 16846315699) (lf 16846315699))) (node (node (lf 12013723795) (lf 105564055535640) (lf 12013723795) (lf 12013723795)) (node (lf 35737953542169) (lf 837755299040804892) (lf 35737953542169) (lf 35737953542169)) (node (lf 8120967255) (lf 828743701672427540) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 7674674288259443916838) (lf 16980599003) (lf 16980599003))) (node (node (lf 85837127663781805736230924) (lf 837748699420622864) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 819750793317351470) (lf 516155) (lf 516155)) (node (lf 778319) (lf 107758515421232) (lf 778319) (lf 778319)) (node (lf 8657969249) (lf 990906274479308880) (lf 8657969249) (lf 8657969249))) (node (node (lf 30239724216359) (lf 8855401004873196158992) (lf 30239724216359) (lf 30239724216359)) (node (lf 99740291233317385788735498) (lf 963875879145439284) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1117020816129425576) (lf 666609713886167052) (lf 1117020816129425576) (lf 1117020816129425576)) (lf 3391797)))) (node (node (node (node (lf 1204357) (lf 3506497) (lf 1204357) (lf 1204357)) (node (lf 1333096279248805926) (lf 1134992876326060056) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 114362766885004) (lf 136347495694388) (lf 114362766885004) (lf 114362766885004)) (node (lf 1639378441600868452) (lf 101165002326036) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1187981) (lf 3178869) (lf 1187981) (lf 1187981)) (node (lf 33538661834773) (lf 1117009263874179096) (lf 33538661834773) (lf 33538661834773)) (node (lf 64327135158341) (lf 963886874932985940) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982863572) (lf 120958627840056) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 117108525670533) (lf 95662008336430) (lf 117108525670533) (lf 117108525670533)) (node (lf 33539064487979) (lf 8855401011470265925660) (lf 33539064487979) (lf 33539064487979)) (node (lf 104576584825608357357961242) (lf 11140849702) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067245757) (lf 990895278289027120) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 221207) (lf 7822176171160722800656) (lf 221207) (lf 221207)) (node (lf 1153027620231151776) (lf 9150422825756193669166) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 1990891) (lf 990895278490615868) (lf 1990891) (lf 1990891)) (lf 3195149))) (node (node (node (lf 10000375941) (lf 3260747) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695749628042) (lf 927837185984806936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 8781650092566125297806) (lf 1135007169977778230) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8855513644349823500462) (lf 7748515297854340235284) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 65424767508503) (lf 756690502795198492) (lf 65424767508503) (lf 65424767508503)) (node (lf 134704470319301) (lf 1080983764853325914) (lf 134704470319301) (lf 134704470319301)) (node (lf 16577781943) (lf 120959567364166) (lf 16577781943) (lf 16577781943))) (node (node (lf 14429905047) (lf 1080966176089964602) (lf 14429905047) (lf 14429905047)) (node (lf 138001260044443) (lf 954855485616848936) (lf 138001260044443) (lf 138001260044443)) (node (lf 53332555817045) (lf 13288333382) (lf 53332555817045) (lf 53332555817045)) (node (lf 974959) (lf 7674692309255023198258) (lf 974959) (lf 974959))) (node (node (lf 1237135) (lf 954842291477315600) (lf 1237135) (lf 1237135)) (node (lf 1630279) (lf 963865984212058158) (lf 1630279) (lf 1630279)) (node (lf 7047274567) (lf 1004417079401119814) (lf 7047274567) (lf 7047274567)) (lf 3391773))) (node (node (node (lf 92368641507460) (lf 3195229) (lf 92368641507460) (lf 92368641507460)) (node (lf 1071961176664260774) (lf 131948911951896) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 927847082797678656) (lf 132505178595473) (lf 132505178595473)) (node (lf 140753663492304) (lf 111062083518506) (lf 140753663492304) (lf 140753663492304))) (node (node (lf 14026940557) (lf 927831143100301328) (lf 14026940557) (lf 14026940557)) (node (lf 9076653868811560468630) (lf 954848888547082268) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 118211661586583) (lf 1004417075508805644) (lf 118211661586583) (lf 118211661586583)) (node (lf 1153058410315284712) (lf 127557442535506) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14698111115) (lf 119859854442586) (lf 14698111115) (lf 14698111115)) (node (lf 68723570810909) (lf 7896134297435675148328) (lf 68723570810909) (lf 68723570810909)) (node (lf 16980353243) (lf 1564780) (lf 16980353243) (lf 16980353243)) (node (lf 1958111) (lf 8560181066288524214332) (lf 1958111) (lf 1958111))) (node (node (lf 6510092321) (lf 8855301925681393827856) (lf 6510092321) (lf 6510092321)) (node (lf 663623) (lf 954863182198259764) (lf 663623) (lf 663623)) (node (lf 7584161833) (lf 1044949469739343952) (lf 7584161833) (lf 7584161833)) (lf 3309867))) (node (node (node (lf 13624500363) (lf 3309923) (lf 13624500363) (lf 13624500363)) (node (lf 32439284441139) (lf 954868679756480536) (lf 32439284441139) (lf 32439284441139)) (node (lf 133605361377491) (lf 1135012667535917120) (lf 133605361377491) (lf 133605361377491)) (node (lf 68727597867109) (lf 103366038880306) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 14161436819) (lf 117660831105048) (lf 14161436819) (lf 14161436819)) (node (lf 66524279119897) (lf 7896071240443822080028) (lf 66524279119897) (lf 66524279119897)) (node (lf 8120885273) (lf 1004410478975811604) (lf 8120885273) (lf 8120885273)) (node (lf 16846250203) (lf 936839989206581286) (lf 16846250203) (lf 16846250203))) (node (node (lf 121508719730843) (lf 981863889643962384) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564859) (lf 954858784151732270) (lf 1564859) (lf 1564859)) (node (lf 106390194929471084095471648) (lf 122609505796144) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17249050865) (lf 9003002015344788996178) (lf 17249050865) (lf 17249050865))) (node (node (lf 100617059377319) (lf 1116971880478933008) (lf 100617059377319) (lf 100617059377319)) (node (lf 15772377291) (lf 1116998268757737524) (lf 15772377291) (lf 15772377291)) (node (lf 7315742795) (lf 101164465455116) (lf 7315742795) (lf 7315742795)) (lf 3424567)))) (node (node (node (node (lf 1335431) (lf 3195205) (lf 1335431) (lf 1335431)) (node (lf 15637881001) (lf 837761893560287256) (lf 15637881001) (lf 15637881001)) (node (lf 1695823) (lf 7822284278442500816950) (lf 1695823) (lf 1695823)) (node (lf 7584210991) (lf 111060607123476) (lf 7584210991) (lf 7584210991))) (node (node (lf 1286285) (lf 3309941) (lf 1286285) (lf 1286285)) (node (lf 64325524332597) (lf 1117010363385823256) (lf 64325524332597) (lf 64325524332597)) (node (lf 7852499029) (lf 9150566961834990714964) (lf 7852499029) (lf 7852499029)) (node (lf 8121147507) (lf 114361826410556) (lf 8121147507) (lf 8121147507))) (node (node (lf 954848892909928580) (lf 107214061436974) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 94902964506261946789871642) (lf 1116978477548699676) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 121510733439131) (lf 1564720) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224522429) (lf 891820483057057840) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 778263) (lf 6715398548333900709904) (lf 778263) (lf 778263)) (node (lf 614467) (lf 8043645202929371578414) (lf 614467) (lf 614467)) (node (lf 8929278100447367282850) (lf 909834883244310596) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3326221))) (node (node (node (lf 4765048839) (lf 3490127) (lf 4765048839) (lf 4765048839)) (node (lf 1392780) (lf 95663954444312) (lf 1392780) (lf 1392780)) (node (lf 6510223439) (lf 864793389479493690) (lf 6510223439) (lf 6510223439)) (node (lf 62129722499121) (lf 9003001981259928535060) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1187857) (lf 3408255) (lf 1187857) (lf 1187857)) (node (lf 93696104730989123407855654) (lf 6862972507520915324956) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 121510330671253) (lf 1117024657037197408) (lf 121510330671253) (lf 121510330671253)) (node (lf 8121147497) (lf 114362765934666) (lf 8121147497) (lf 8121147497))) (node (node (lf 10330428900450345598996) (lf 981897979403911246) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 9224227824150619963546) (lf 1134999473396023336) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 51133398294557) (lf 14966931530) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105595) (lf 8560172056890246201400) (lf 2105595) (lf 2105595))) (node (node (lf 1826959) (lf 7084369458605781860368) (lf 1826959) (lf 1826959)) (node (lf 127008023109831) (lf 981880382721572910) (lf 127008023109831) (lf 127008023109831)) (node (lf 16577798375) (lf 1044943972181205062) (lf 16577798375) (lf 16577798375)) (lf 3522845))) (node (node (node (lf 11275468934) (lf 3318163) (lf 11275468934) (lf 11275468934)) (node (lf 35737416622121) (lf 954863182198259736) (lf 35737416622121) (lf 35737416622121)) (node (lf 50033618231379) (lf 8043735284817523802176) (lf 50033618231379) (lf 50033618231379)) (node (lf 7718199347) (lf 12348489776) (lf 7718199347) (lf 7718199347))) (node (node (lf 1204243) (lf 89619862126608) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 1080949679992504348) (lf 66524279136309) (lf 66524279136309)) (node (lf 1108007568553951382) (lf 76973062479884) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410315186360) (lf 14764834908) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537050976269) (lf 136350381572192) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 8043735271623384268840) (lf 16980091067) (lf 16980091067)) (node (lf 14832803997) (lf 16375513183) (lf 14832803997) (lf 14832803997)) (node (lf 2105473) (lf 990895279363031100) (lf 2105473) (lf 2105473))) (node (node (lf 105563922071696) (lf 927820694518611984) (lf 105563922071696) (lf 105563922071696)) (node (lf 7047094341) (lf 1135007169977434164) (lf 7047094341) (lf 7047094341)) (node (lf 132506789404841) (lf 990907373118521426) (lf 132506789404841) (lf 132506789404841)) (lf 3457327))) (node (node (node (lf 15944059559941) (lf 3178861) (lf 15944059559941) (lf 15944059559941)) (node (lf 102816619585683) (lf 1080969471201902616) (lf 102816619585683) (lf 102816619585683)) (node (lf 8929206034056162730178) (lf 8043735292514105196622) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 112434676557187077582389332) (lf 114361155321906) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 15944596496389) (lf 136350381572120) (lf 15944596496389) (lf 15944596496389)) (node (lf 66524279021593) (lf 9298023790048298139676) (lf 66524279021593) (lf 66524279021593)) (node (lf 991317) (lf 1004413777510744084) (lf 991317) (lf 991317)) (node (lf 2072701) (lf 7674692304856976687146) (lf 2072701) (lf 2072701))) (node (node (lf 121506572181645) (lf 1134986279256260624) (lf 121506572181645) (lf 121506572181645)) (node (lf 35738222010417) (lf 1080959575597154350) (lf 35738222010417) (lf 35738222010417)) (node (lf 942183) (lf 1004411580500721714) (lf 942183) (lf 942183)) (lf 17248952513)) (node (node (lf 100617059360903) (lf 9298275985030361579536) (lf 100617059360903) (lf 100617059360903)) (node (lf 8634058124478159274122) (lf 1080977167783411764) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040943787) (lf 115458116829196) (lf 16040943787) (lf 16040943787)) (lf 3326265))))) (node (node (node (node (node (lf 286725) (lf 3506491) (lf 286725) (lf 286725)) (node (lf 8486322021408760414342) (lf 864776894657298456) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 13624713357) (lf 1080980466318344244) (lf 13624713357) (lf 13624713357)) (node (lf 68727060930667) (lf 828739301008605196) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731940491) (lf 3285391) (lf 9731940491) (lf 9731940491)) (node (lf 1089973376620322978) (lf 113256140750872) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 1744981) (lf 981897974907617358) (lf 1744981) (lf 1744981)) (node (lf 139104664576213) (lf 134152364916786) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 46732801187861) (lf 92369915904040) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297257) (lf 7896161312436369653788) (lf 136901614297257) (lf 136901614297257)) (node (lf 8120967193) (lf 990873288258060308) (lf 8120967193) (lf 8120967193)) (node (lf 68726792364093) (lf 936849882931986480) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 8117414157133615939732) (lf 702640713149677584) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 96718788228421268019740704) (lf 8855256906177794457646) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1990885) (lf 1004410481391730744) (lf 1990885) (lf 1990885)) (lf 3219847))) (node (node (node (lf 1089541) (lf 3162439) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 92365419511832) (lf 11745452171) (lf 11745452171)) (node (lf 131405666967751) (lf 927841585239539766) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194319) (lf 9932996628) (lf 16175194319) (lf 16175194319))) (node (node (lf 5301739535) (lf 3539321) (lf 5301739535) (lf 5301739535)) (node (lf 11363716799950966136852) (lf 1135026961187029016) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 64327672045637) (lf 981902372954128470) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 114362363281476) (lf 16712130803) (lf 16712130803))) (node (node (lf 3691192343) (lf 100060054863924) (lf 3691192343) (lf 3691192343)) (node (lf 103916399648923) (lf 7084333443002902364200) (lf 103916399648923) (lf 103916399648923)) (node (lf 138003407855771) (lf 14966784056) (lf 138003407855771) (lf 138003407855771)) (node (lf 1139548161054572732) (lf 936857579513495600) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 1319055) (lf 8043564121643404345360) (lf 1319055) (lf 1319055)) (node (lf 1728707) (lf 927837187193028654) (lf 1728707) (lf 1728707)) (node (lf 7315693637) (lf 990899676537126980) (lf 7315693637) (lf 7315693637)) (lf 3178773))) (node (node (node (lf 11208351879) (lf 3277139) (lf 11208351879) (lf 11208351879)) (node (lf 91277957943850287122169870) (lf 102258474123288) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 62127843434513) (lf 9298113878533520130106) (lf 62127843434513) (lf 62127843434513)) (node (lf 132507192074449) (lf 111061815083046) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10035389090457605750796) (lf 89619861536784) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 135802102669491) (lf 8855220867485170778140) (lf 135802102669491) (lf 135802102669491)) (node (lf 1098999269653364884) (lf 107764958093380) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 136905775554793) (lf 134153975529546) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 10537361555) (lf 116559172075604) (lf 10537361555) (lf 10537361555)) (node (lf 68723839311931) (lf 9150404808059149271080) (lf 68723839311931) (lf 68723839311931)) (node (lf 68725718556701) (lf 14966997074) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056439) (lf 8117504242315940200504) (lf 2056439) (lf 2056439))) (node (node (lf 4362346525) (lf 7084387473004291375120) (lf 4362346525) (lf 4362346525)) (node (lf 963883583311200390) (lf 1135002771931267118) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16577781959) (lf 1004418179181199434) (lf 16577781959) (lf 16577781959)) (lf 3162407))) (node (node (node (lf 5033517067) (lf 3490145) (lf 5033517067) (lf 5033517067)) (node (lf 62125695688721) (lf 1135007169977434136) (lf 62125695688721) (lf 62125695688721)) (node (lf 102158438020456222074355730) (lf 963875879816708160) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16577880275) (lf 13959299120) (lf 16577880275) (lf 16577880275))) (node (node (lf 10403094675) (lf 95668450738200) (lf 10403094675) (lf 10403094675)) (node (lf 66524279136297) (lf 7084387479601361141788) (lf 66524279136297) (lf 66524279136297)) (node (lf 8120885333) (lf 81370236190740) (lf 8120885333) (lf 8120885333)) (node (lf 8255135803) (lf 828753594659766310) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 783705503086870544) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 16980091037) (lf 981877084186689576) (lf 16980091037) (lf 16980091037)) (node (lf 794719) (lf 91266713640998) (lf 794719) (lf 794719)) (node (lf 8658034801) (lf 8117513256112264724548) (lf 8658034801) (lf 8658034801))) (node (node (lf 1400995) (lf 8855391997673941401616) (lf 1400995) (lf 1400995)) (node (lf 12175256455500754599946) (lf 102261024309300) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 136905372803241) (lf 120953527591004) (lf 136905372803241) (lf 136905372803241)) (lf 3277107)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408193) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128487) (lf 85768349646872) (lf 57727649128487) (lf 57727649128487)) (node (lf 14832672909) (lf 119853210615860) (lf 14832672909) (lf 14832672909)) (node (lf 1639371844329750628) (lf 91269397528596) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 9731940485) (lf 3482023) (lf 9731940485) (lf 9731940485)) (node (lf 33538930286643) (lf 981901273039798296) (lf 33538930286643) (lf 33538930286643)) (node (lf 5704933397) (lf 9150666037728258162766) (lf 5704933397) (lf 5704933397)) (node (lf 139104664461525) (lf 111063023042616) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 83418980840616371454885892) (lf 1080956280485314600) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 136351858475176) (lf 9150539909450900865052) (lf 136351858475176) (lf 136351858475176)) (node (lf 51133398278219) (lf 122605479493652) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672121417788) (lf 882808885621522480) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 270363) (lf 6420223621556246741008) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 8043618181331607306286) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1990887) (lf 1004418177973239864) (lf 1990887) (lf 1990887)) (lf 3293443))) (node (node (node (lf 1155205) (lf 3162443) (lf 1155205) (lf 1155205)) (node (lf 15771984011) (lf 819750793317302296) (lf 15771984011) (lf 15771984011)) (node (lf 131405532684431) (lf 981884780768084022) (lf 131405532684431) (lf 131405532684431)) (node (lf 16040911055) (lf 990873288056373268) (lf 16040911055) (lf 16040911055))) (node (node (lf 11745239183) (lf 3391869) (lf 11745239183) (lf 11745239183)) (node (lf 65424767508531) (lf 1117024657037197336) (lf 65424767508531) (lf 65424767508531)) (node (lf 121510330785989) (lf 1117010363385905238) (lf 121510330785989) (lf 121510330785989)) (node (lf 16577880279) (lf 111063962566726) (lf 16577880279) (lf 16577880279))) (node (node (lf 14429642899) (lf 1080963977066709046) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 819747494782468136) (lf 102816351084699) (lf 102816351084699)) (node (lf 9224371956933029609626) (lf 13154115652) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056863) (lf 120953527566384) (lf 1056863) (lf 1056863))) (node (node (lf 1269903) (lf 9297942718657935556624) (lf 1269903) (lf 1269903)) (node (lf 15369674949) (lf 954858784957300782) (lf 15369674949) (lf 15369674949)) (node (lf 16443547845) (lf 1004413780866187334) (lf 16443547845) (lf 16443547845)) (lf 3408153))) (node (node (node (lf 13356032135) (lf 3359067) (lf 13356032135) (lf 13356032135)) (node (lf 131403384971431) (lf 117653515960344) (lf 131403384971431) (lf 131403384971431)) (node (lf 62128917192721) (lf 1135009369001033786) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507124957392) (lf 127554489745446) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 114908697059469) (lf 819744752043212816) (lf 114908697059469) (lf 114908697059469)) (node (lf 9076653869361651925158) (lf 837755296490618908) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1761367) (lf 882782499154460684) (lf 1761367) (lf 1761367)) (node (lf 141303956283577) (lf 13959528528) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 12550627475) (lf 1080981565829988387) (lf 12550627475) (lf 12550627475)) (node (lf 35738221977629) (lf 864783493874843688) (lf 35738221977629) (lf 35738221977629)) (node (lf 14832853205) (lf 15570821224) (lf 14832853205) (lf 14832853205)) (node (lf 2023663) (lf 1044936275868319800) (lf 2023663) (lf 2023663))) (node (node (lf 6509830169) (lf 7822284257551779889168) (lf 6509830169) (lf 6509830169)) (node (lf 5436399685) (lf 837769590141796404) (lf 5436399685) (lf 5436399685)) (node (lf 1908841) (lf 1004418179583852624) (lf 1908841) (lf 1908841)) (lf 3424553))) (node (node (node (lf 11476787339) (lf 3195235) (lf 11476787339) (lf 11476787339)) (node (lf 62126769446929) (lf 1080966172666970136) (lf 62126769446929) (lf 62126769446929)) (node (lf 133605361361107) (lf 8855419045659984740416) (lf 133605361361107) (lf 133605361361107)) (node (lf 16309182643) (lf 884784) (lf 16309182643) (lf 16309182643))) (node (node (lf 14161207443) (lf 116559171977240) (lf 14161207443) (lf 14161207443)) (node (lf 66524816023605) (lf 8855274910680699322396) (lf 66524816023605) (lf 66524816023605)) (node (lf 6510272537) (lf 1004403881905946644) (lf 6510272537) (lf 6510272537)) (node (lf 16980598971) (lf 7674692302657953431590) (lf 16980598971) (lf 16980598971))) (node (node (lf 86322065875085) (lf 864770297587499024) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 837765192095268910) (lf 516151) (lf 516151)) (node (lf 1827035) (lf 122608700391472) (lf 1827035) (lf 1827035)) (node (lf 8657969217) (lf 9003002014245277368400) (lf 8657969217) (lf 8657969217))) (node (node (lf 56628540203047) (lf 9150548910053085855760) (lf 56628540203047) (lf 56628540203047)) (node (lf 14698537163) (lf 981890277923356724) (lf 14698537163) (lf 14698537163)) (node (lf 1117024664621465768) (lf 91268860657676) (lf 1117024664621465768) (lf 1117024664621465768)) (lf 3424565)))) (node (node (node (node (lf 1335429) (lf 3522881) (lf 1335429) (lf 1335429)) (node (lf 12416524455) (lf 783718697226534936) (lf 12416524455) (lf 12416524455)) (node (lf 120960239353996) (lf 138546787385396) (lf 120960239353996) (lf 120960239353996)) (node (lf 1957999) (lf 103364025614356) (lf 1957999) (lf 1957999))) (node (node (lf 10537246853) (lf 3195253) (lf 10537246853) (lf 10537246853)) (node (lf 64325524299827) (lf 1135023662652096536) (lf 64325524299827) (lf 64325524299827)) (node (lf 46734814781461) (lf 8855401042256591503444) (lf 46734814781461) (lf 46734814781461)) (node (lf 1117027414004498644) (lf 127555697705016) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 85771907383428) (lf 95663954444323) (lf 85771907383428) (lf 85771907383428)) (node (lf 32439015923739) (lf 981870487116922908) (lf 32439015923739) (lf 32439015923739)) (node (lf 104576584825608357357895706) (lf 14966636582) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 139105067049149) (lf 1044938474622779440) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 221199) (lf 756683908678221840) (lf 221199) (lf 221199)) (node (lf 1153027620231119008) (lf 9297996778346138517550) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1925315) (lf 103361341546556) (lf 1925315) (lf 1925315)) (lf 3244301))) (node (node (node (lf 13221601413) (lf 3342667) (lf 13221601413) (lf 13221601413)) (node (lf 12684976269) (lf 954858784151683096) (lf 12684976269) (lf 12684976269)) (node (lf 8781650092566125265038) (lf 9150666024534118629430) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1974385) (lf 8117450179329202356244) (lf 1974385) (lf 1974385))) (node (node (lf 11745222791) (lf 3539325) (lf 11745222791) (lf 11745222791)) (node (lf 30239992635415) (lf 7822176177757792567324) (lf 30239992635415) (lf 30239992635415)) (node (lf 117112149942421) (lf 1117012562409160794) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577650871) (lf 127556637229126) (lf 16577650871) (lf 16577650871))) (node (node (lf 963870385950048390) (lf 105564055797824) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 7010609527555859234970) (lf 963862685005807656) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 68725987057755) (lf 14966898758) (lf 68725987057755) (lf 68725987057755)) (node (lf 974943) (lf 7674692312553558081592) (lf 974943) (lf 974943))) (node (node (lf 1564823) (lf 79171280076816) (lf 1564823) (lf 1564823)) (node (lf 5839118407) (lf 8855401021365870575662) (lf 5839118407) (lf 5839118407)) (node (lf 7047274535) (lf 1004418178912763974) (lf 7047274535) (lf 7047274535)) (lf 3440925))) (node (node (node (lf 9664774276) (lf 3244381) (lf 9664774276) (lf 9664774276)) (node (lf 1071961176664260750) (lf 136347495333912) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 16174948497) (lf 8855365002464456196160) (lf 16174948497) (lf 16174948497)) (node (lf 1990771) (lf 114360618450986) (lf 1990771) (lf 1990771))) (node (node (lf 114909770817677) (lf 954852740864573456) (lf 114909770817677) (lf 114909770817677)) (node (lf 1515577) (lf 963856087936040988) (lf 1515577) (lf 1515577)) (node (lf 135804116066455) (lf 1004418175020449804) (lf 135804116066455) (lf 135804116066455)) (node (lf 9445854497302812360888) (lf 14093746258) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698373275) (lf 1080983768276009050) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 927833888658145320) (lf 12953559227) (lf 12953559227)) (node (lf 14832853149) (lf 884831) (lf 14832853149) (lf 14832853149)) (node (lf 1958079) (lf 8117504244514963456060) (lf 1958079) (lf 1958079))) (node (node (lf 10805813393) (lf 9150449830861283524624) (lf 10805813393) (lf 10805813393)) (node (lf 7047094343) (lf 100062001020980) (lf 7047094343) (lf 7047094343)) (node (lf 8121032745) (lf 114356457824336) (lf 8121032745) (lf 8121032745)) (lf 3326251))) (node (node (node (lf 7453250302387237781643) (lf 3342691) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 32439150206995) (lf 963875879145439256) (lf 32439150206995) (lf 32439150206995)) (node (lf 120410953375891) (lf 9150666030031676768320) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727597867093) (lf 107764085456946) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 7748434236364146507923) (lf 10939531288) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953443865) (lf 864776896805077020) (lf 35737953443865) (lf 35737953443865)) (node (lf 794709) (lf 891794096455729172) (lf 794709) (lf 794709)) (node (lf 16846250171) (lf 9002947947960004640806) (lf 16846250171) (lf 16846250171))) (node (node (lf 88521223348365) (lf 79171279847440) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564855) (lf 963865983540690990) (lf 1564855) (lf 1564855)) (node (lf 876645) (lf 127550328922160) (lf 876645) (lf 876645)) (node (lf 17249050817) (lf 1044956067077619804) (lf 17249050817) (lf 17249050817))) (node (node (lf 96218610196615) (lf 1134986279256850448) (lf 96218610196615) (lf 96218610196615)) (node (lf 14698504331) (lf 1135012667535654964) (lf 14698504331) (lf 14698504331)) (node (lf 7315742763) (lf 108861046964236) (lf 7315742763) (lf 7315742763)) (lf 3506487)))) (node (node (node (node (lf 1204363) (lf 3227973) (lf 1204363) (lf 1204363)) (node (lf 127555698237606) (lf 864783491727163416) (lf 127555698237606) (lf 127555698237606)) (node (lf 44535523139655) (lf 8043645207327418089526) (lf 44535523139655) (lf 44535523139655)) (node (lf 7449927727) (lf 114359142055956) (lf 7449927727) (lf 7449927727))) (node (node (lf 1171471) (lf 3342709) (lf 1171471) (lf 1171471)) (node (lf 64325255864341) (lf 1135024762163740696) (lf 64325255864341) (lf 64325255864341)) (node (lf 6241820693) (lf 9298140914424935563348) (lf 6241820693) (lf 6241820693)) (node (lf 8121147495) (lf 127555966140476) (lf 8121147495) (lf 8121147495))) (node (node (lf 116558702747780) (lf 1080959575597105187) (lf 116558702747780) (lf 116558702747780)) (node (lf 94905178124558541550665770) (lf 1134992876326617116) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 138003542139083) (lf 1826864) (lf 138003542139083) (lf 138003542139083)) (node (lf 139104664395965) (lf 936856480001851440) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 778255) (lf 6862972500923845558288) (lf 778255) (lf 778255)) (node (lf 680003) (lf 864786792409727022) (lf 680003) (lf 680003)) (node (lf 7315726437) (lf 1004413780731969604) (lf 7315726437) (lf 7315726437)) (lf 3375377))) (node (node (node (lf 1171591) (lf 3539279) (lf 1171591) (lf 1171591)) (node (lf 12617859212) (lf 1080959575597105176) (lf 12617859212) (lf 12617859212)) (node (lf 7583965263) (lf 8855301948771138011194) (lf 7583965263) (lf 7583965263)) (node (lf 62129454063665) (lf 11140464678) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 26939175854093) (lf 3441023) (lf 26939175854093) (lf 26939175854093)) (node (lf 93696104730989123407855638) (lf 7084333436405832597532) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134705007206549) (lf 1135039055815114848) (lf 134705007206549) (lf 134705007206549)) (node (lf 8121131113) (lf 115462277578826) (lf 8121131113) (lf 8121131113))) (node (node (lf 3959660571) (lf 113260637192270) (lf 3959660571) (lf 3959660571)) (node (lf 9224227823600260169882) (lf 7084369471799921393704) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 68725718605853) (lf 13960208464) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105591) (lf 7674737348549831868472) (lf 2105591) (lf 2105591))) (node (node (lf 8191210140627507527822) (lf 7822239221555506102288) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 118211393151111) (lf 9150566940944269787182) (lf 118211393151111) (lf 118211393151111)) (node (lf 15638257863) (lf 108858899685446) (lf 15638257863) (lf 15638257863)) (lf 3359007))) (node (node (node (lf 11275468932) (lf 3375457) (lf 11275468932) (lf 11275468932)) (node (lf 26941189333009) (lf 963870381587218456) (lf 26941189333009) (lf 26941189333009)) (node (lf 102158438020456222141603906) (lf 954868680561950784) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16577896691) (lf 12616958000) (lf 16577896691) (lf 16577896691))) (node (node (lf 3422724115) (lf 107212048171024) (lf 3422724115) (lf 3422724115)) (node (lf 35737953558569) (lf 1134992876326256668) (lf 35737953558569) (lf 35737953558569)) (node (lf 1108007568553853078) (lf 122604942622732) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 1153058410180968632) (lf 134155183489116) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51129237020685) (lf 136352529055840) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 954855486422417448) (lf 139100906021021) (lf 139100906021021)) (node (lf 139103053717661) (lf 16376389748) (lf 139103053717661) (lf 139103053717661)) (node (lf 8658067577) (lf 1044938474891575356) (lf 8658067577) (lf 8658067577))) (node (node (lf 319523) (lf 8855364976076177129488) (lf 319523) (lf 319523)) (node (lf 860229) (lf 864793387331960884) (lf 860229) (lf 860229)) (node (lf 136904835915945) (lf 1044950569250971730) (lf 136904835915945) (lf 136904835915945)) (lf 3506479))) (node (node (node (lf 1206973497100812292) (lf 3244397) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 133603213631667) (lf 1116998268757737496) (lf 133603213631667) (lf 133603213631667)) (node (lf 8043744303020015894674) (lf 954876377143345230) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 112434528969722038816768052) (lf 115460666966066) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 29139004497941) (lf 136352529055768) (lf 29139004497941) (lf 29139004497941)) (node (lf 94300641405253634983526424) (lf 7822347314543632957468) (lf 94300641405253634983526424) (lf 94300641405253634983526424)) (node (lf 696345) (lf 936830092729516052) (lf 696345) (lf 696345)) (node (lf 68727732019293) (lf 936846584397054000) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 121508719730837) (lf 6420169578360718196752) (lf 121508719730837) (lf 121508719730837)) (node (lf 35737953509409) (lf 1135002771930906670) (lf 35737953509409) (lf 35737953509409)) (node (lf 942187) (lf 936846585403932722) (lf 942187) (lf 942187)) (lf 1157563659344281792)) (node (node (lf 127005875364007) (lf 756690501989793816) (lf 127005875364007) (lf 127005875364007)) (node (lf 14027415749) (lf 1135020364117164084) (lf 14027415749) (lf 14027415749)) (node (lf 16846250187) (lf 120955675049996) (lf 16846250187) (lf 16846250187)) (lf 3359035))))))
set_option maxRecDepth 524288 in
private def p29173 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3f5a7dec1e91f793e4e1b68fe09f1b15bc7f4411f86f2047a2acc5591f2509561bc825484b70de412d44398ae610e2294c56f0a510ff61d283fc8d3707a47c644338ae610ca218c573086110de2b98436859f0ddc16742d386ee0b4a16ac37705a911f61d3847c867f0dd419f433986ea0ce219bc375066d081e0f2820684070794101420983ca0822142c1e905090a260f48288890b0e9c242447f874e11fa100c1e504010f2e1d183ca89c315c427044df8ae2137a26ec57109b90b361bb82cc85a30ddc16840b381661a6a146c1e905190a1e0f48286851707a4145423583ce08d21e6c3a307990f261d183c8878b0e8c1e243c787460f1a241c3a7090513662b884d889b715c426d439186e60e421c9c37307250e3e1b9838e8a6315bc298452d8ade14b2295c56f0a5514be2b7852ea0b30e8c82c5041874e41021b2c1d906c93eee2b88fba831b07a40c64fc786ee3f1a832c8b1115e1c32831c5ab0d25418644a867e8f6322943d842578402081c2e2825680ab094c05b80af00a91eae42e87ab0219417e2c786928f9f22943e747f5914a1fd282ec6290c99416e0a58182a0b3013c2e583cca0af02dc0598024a0ab123425284a11c6912061d38480a0a70de4057811ea0a304fc0b3504f82aa413605581bea097072443581670f7b20643de43b380660eca7b4c5c10bd92cfe28084f909ce2a6250dc6250c461672451c8a511450b9e1738b3f143e0b8c50d4b3f85f60ba459f42e785fa0b9c17c8a5a9c7338e42478f68968f1cfc3a38720890319bc2404a65968e2992824c7750e45120607a8480984b0e94301859c86770dd419d4877808601523ebc5f700c61604111887710161f5a5a3cc2505ee0b845a34c2596a60b946124a6594ca28ac16f8a7ea08f03ac24150458b92410e0218206a08315bc2b8847c8b9317242e2875a84f7078c13d503f84ce2e8a81ec3a701d6120281dc6ef06753f7e3ba8fdea0730e9c2405037874616fc1e44fa983ca170410147d99f521f6281ac0a504910cf61ba833ca067052c0c450318ebe19e4386502f83ae024406d425986f20962816c37303b20e3a815c25517eb18c4316859c97b73e248158bf517a20bec5ed4bf585c20ba45fa502b9f12295c52282e3149140a63a3873d0db9409e3b0870ca04b00ac81050238d2a198c26250218b4e0eb2411c85d1045407e42e87aa9fbb0e640af8fbf1fba20943d6c80b0f5940762c285870df53e3e2e58f8ea0371ddc3925019889e074c05287a190ca223c3d080caa02f18741b88267014a091a80ac0af01b50d961b290138eee0e52808c7650705403e2b3876d089e15d2806c1db0729402e32d84a501be043413d87e50f4d40267fa87730eb5401e36586d30eb51f9645487e4a00b098413589a09d573aac2d28eaca00703d424242bf86de0afa800c1e103c63bea7ffc4ef152d31f6236847718f93ff62b88f97004a051c0df4ffb91761f627fcc8611fef22c43da4ff58dd61ba42ce4ff38bf618d2102c1e504093e3e0f28f8e872f0dcc3bd8305072d3fc61b983969fdf1bb42ac87249fdb187413086449fd718740f68248886b15cc05d84349fd31bc4237852c9fc7159c0ea8fe30aea3f9e40a886790d2219a7f2c77b0dd21a0c1b187229fc707541c34fe18dce05141904fdf8c461d6a0c6c66f01ea0a220c5c18b034606327e9c5811fa6184a7eec299095a037c0874fdb80e2164c2c8858d046a053c01246df8c52194236dc6df0e7e1b6a7ecc7010c253f5e2c4858307913f562c08fd390fa22a44364fd18c76183a340c70109561a027e7c6391f9b17d43074fcb8bee183a7e4c81f10ff228443f4fc78d6e04d4168482f905e22a440d4fc582be020a7e1c0190026015a7e0c0d500ad3efe2d4802d095a0eb27dec66d0df20a2a7ddc6b7026a13723d4c8870f513ee641788a90f253ede36386cd0eb53ed60af80849f6711447d8c6270ca118560d381a504b21d3c169411f8c52096208cc6ed0a59017e08f80150231017602f801100b9184630a85770c2119567d681168c9f193c3a086549f5f17d43094fad81ce03940df44358c6610d27d5c37904ad1ca62b9863308711c9e393873d0e513e0e0f48f828f9b15cc21a47918f221f327d4c8bb11113e9644a8827915220ba3c1c783104d39562058ece90f317dc2fa8e548fa322a43e848478bee3e923fec7910ff91e363c688468f0f1e1c43c47e78f1a1f9a414c78710513e9e41988a110893e9643e86129f47184c41788a910f93e863b086448f9322ac3e44f9f8b5616b4756425386f2094a3e3c8a90f8d3e761d083b29f3721947ccc88f0f413e5e097813300493e56098812d00490e561b983949f271bb40a6852c9f23029413180ca9f1f013c103438586d60e127c6c0e905113e2e028805300491a6e3a28741044e095a34ac69b0b0e1a527c4cf891f160bd416e8a5a9f173e2461282db14fd3e2617782d905da29927c2c4fb09f2138c54e4f4f8c7e18f47a74f8381d219941444f5f9ebe3e147c14f879d223a741478e7c9f0b3e147514f5f9ebe0a741478e869f0b0a4c73a4f839d123d7e74d82971ce53c66132826f133d3c5e78c863d0c723c5a78ccf190c7e3d7a025c047009606fa7c0c26504de26b27bfcf7f09f2139c6534f7f996e138c6544f7d806a04727bdc48b093638ea7bcc1d50705) (ReplayFast.packedGroup 6 0x44ce336852ca26300c402b512f825a0b3241dc83b10c940ce04e835b206544b632281eb0b9e087a0a3c14702260612895c2751f2544a613a8320a24704ac891512781d20a12892c13509bd4086810870ca24715ac1b686a504ea0afc3fc88bc9757029c0528baaa0571d8c815512184b207dc0fe830ea23f415c12c5115a22a11a43a3852ca23b1414520511b874e0e9429551198176096288bc6a5057d4456234852b09ba0fdc7cb51138062015c888c01b022d443e1f7910e9c7b19ec0838e3ca21f1cf43a0910d8a5e442e0d787cca2130c0c7f891078e7e1d0487b51058a9e4232881c7bb100d1f6e40087daa2031ef438647b58a8a1ed287fc2271f55145e191880b0a2d43f61b687ff0f1e0c84090827305a1202e4058806a1f706bc29750f980f208f287ac1f504aa094c3a790f4a1ef07d412c90f5836a0b4a879c4691f7543c62e5804f07951e2e1ab878aa1df0894830c0bb20c1003e00787d4a1db1bdc875c22d067943a6018900b0049439e2e383caa1231bb484850e589823e7283ac1d520e9430e074811aa17b052c110833c8fcf1eec40a478ba18608941ca81a3034e42f2092c14702923e2a091c125024609ec3f3878aa17704fc85d50e3828e052401250bb869a42ea870c0950481437e0ed9012a1bb05340c44c158baa305286dc73f0e8e1c9286cc61321af1e7444250d58d5e1d6a869c621084119a6334875aa1a31df41ca42478c42091a85fc14b217d433e0228056a19b180411a50cb88d214b43a384dca193217c7fd9017044208fa863c3530eca0e1230fc34d0c3d43162a287630ae9430e112873d0e820cf40d790a4a183089411d501984ce406285fc225217b42943a4833ca1771b9419150b98a62063419d50b78b5e3e7285ac89b101d42ce2388024a16305348484099813204540c250af87c61082856cffb0f3d42ae7ca82d28fcb02a421146a38df214c2047c08f010e009230fc6e5027e0db42a287630392159c42f88610ffe3fdc44d83230642059c0b4870f0e1a1f5c03185f70cb6037c307887d0fa21f943e2822304f61a8c30f8870a153113c1379074a0e7186c83948b78c3a099445b50a7815e42961128faa916f420444986428f7b1ef445b50a3828a1b9c19150a1828a145a84fc23504794276110823ca13702bc81750998086081284bc3ef0a5540ae8158574a12b17041025093828214fc3718516a1230fbc2975077839241da847c3ef086942361f7908b82ae1be429750898202059a843c74f09bd421604a80daa10707242ba5081838e41fe3b78384a0fb1e8c40a507b815e3eaa83cc771070941de8018ff902d141d63b883851fcf3f9c2ba5073814e1082838c88d0c8941be04a841aa0db186c1db84229127205c44947b38f662052835c867112141a63d280caa0cf02bc11286291f5541863198faaa09f170481d50458b5a16fc2f64c1581961e9432247b99f321ee252bca570a0a305281ac84120c114563718514a0571c3c810c89b10c11e863d09002a023024c0c2500b807e01040df5005801e1f0a7f5c1a110e91e963d288929fc7189c21b4fdf910e16027eec0a701953f6673085a91ce13ed631482549f2320244354f7981ea19bc14547d78e1a169438741e183c21f5a12bc1e504ad38e61bc902a94cb079482248c583c6402a461d0551c7123060148fb48d03169434048bf8b4a3f6245dc2611fd522c61b58fe2915f15bc82748ab8dd63f7a454c37120690b9e1738a64914b09b480248a186d64042447c399204121a60168fdc90bb1df43284615835218521c3c36b070d091e1b882468447078411143ed873a0fb2428c1d11f2115d62b3857485830dbc16041f383be07ca0f8c1df03e109261b8824887d30e741f442bd86de0af215dc36f05750c7e1b6831e84970dc4125481986d63de21c1c36b07050eb61cc83ac88c70e7c23143bb87360eea22fc39f08bd119e1cf846688c30e7c23045178ad2145a210c56d08411f0640c87c0902f206440b4809903220223fcc8190ff11f8640c87e08f4b20643d241a190d206823ddc8690f7520f6434883c901721a442847a390d21e8a3d9c8690f651f8e40587e28f3b202c3ce400f90ba003a3cdc85d0f35212642e8848911b223c446483b911e20ea3eec88f0fb91fbe45287ee913722c44574801916220023f6c8b10fd921c645d88708f1f22ec3c7484f9176213a41cc8bb10711ffe45d87fe8fe322ec3f84887910e226a42cc88710b1215e450885690672284419479791421e5a426c8ab10991fee45587fa8f8b22a43e2478191521e02420c8a910811cee460873a917b231439d48b9917a1cea43ac8c30e7521ce45f873a90e322e439d458190e61602437c8710b0121b643785808f8b21b42c047c390ea16020d0c7c303411f063e281a08f7f1f040d0478f8f7e0682007c78f001d1e2e3c5800e8f131e2400747858f0a003a3c0c781001d1ed60e485670aea218445887b5027e059c45786e50e1a217c45d87ff05320c82823c3fd2087109420d431d86da0c72190c36d06410c8e1b683228a2b15a428a44238ada108a1f3c39d07cd0fae1ce83ea87cb0e741f24465873e11927bdc4a31ef50ece1d083b2823315bc08c503b83ca410a612c1e7184940561ba903aa01f0e9c823500383a6403a7f4c1db20293f8633790029f7f0e647df4fd7808a)) (q (ReplayFast.packedGroup 6 0x169c2fb809d06d21bf43094b83805a208e411888f1aa91fa68fa889c8303122c0c08d4486fb33842568d5a8303121c1ba8373093635240c083690e3e356c2568ce101d63df213dccc904f60df43f4837506e6126c1b481811a910df61be8d208fd334843f4837d9a520a3c00382ab06ee0dcc5e8837d1a391fa6690800705560ddc1bc849b1a921c7c6ad8293046e2db49168d1884f709ec2d38d548f97143c232427b9a42001c1558cc906ee1f2c6708b8317aa34843e58cc919c22e0c69f82d70e8a0ddc3a983732442001c15584b91a8a1974071827b0fd2212427984629707001c155837506ee0de41b9828f052634a46ad817b06d208dc68c8d1d048a2e045c182ef0d162e2269fc00705560ddc52247cb9a42332469f8cc9000e0aac0178057000e3474106802d0076011469985b903e647d43e54d3f81aa347469f8d210522001c15587570e8a0ddc6aa86510c7a2f622afd22b0abe33228d2c02d06ea0dcc1d68825103e1eb443f810f0c2605841a9834d1a92469461c51ef800e077c2f9858d0b020f2c2dc8d328abf47bc696837506ee0de41b98285224e0a1c00f8ce10b2a199411a8d5b1a32157c91783690302486c6a487011aa948be6ad8d2d19c21bf490dcd550bee486c44186128abf0dd42ca8379046a34646ad8d451a5a338424b80071a520a842af922d848a34722afc37506f20dcc5ba8b6f16e2132c1a3834516fe157c55d522ba45616a4696522b86ea0ddc8f28d5aa43b0eb47e4cfc90c1d486e4118fbea4270dd41bb91e4a41f007c142520d86ea0ddc893520b86ea0de490651fb8bee22fa7d4c0650a1e0faa689c0830a7e3eba004c1390219001e7d48d4f1aaa001c2fb85f52439001e689837706f2010c104858f241e47ec664802919c2486c690802b1a5a160c6aa8d1d2416167c004800723ce21f43e2865b076613046ad51fb9f5247ea907cfa9241e47ee9098d1323f6353c6998d2d08160f5c69f520f9992355411e8fa91a9e483c9098d2d1f52353c68991fb1a66481c69c85f507ae34fc2048d4900ca167c30788830f3601fc04180bd02be3384914c0432261484e7d48d1323f6484a913c26704de28ca7d4cd1306ee0de410d8fa8a44b198c81c52238ca217a2910c6d917b5487e2638f9ca43b34649038d388f7f1fd43df521b86ea0ddc074828ca43309bc1338b98a42f208432d88870cfd11f628c847ca42b165434952139a9e0f4c69952118cc603ac25c9038a41f18ec68e520d80d608d2905c37706f216cc0218208a4131634104520786ea0de4902c60300ea08d28fec5a1053247f2901c4f50a0e27aa4f7c9ef12f613bc4fa52018ada02a40d051ff92d60b8c4b751fd8cb647ca8fdc37706f247e62e5804f041117e602283ca80cf019c2fc83eaa3ef019404151f590460eb27e0c0451f8147ce35f84a50cfd061e0c1840f030d47c63318690a3df0dd41bb91ed81ea19bc146509d80f242728f5cc7705d2308a8f4cbf304c62df28f3c59f1fa147963328286a3c70d145f451e1917e435c041417d82fa017a8efc01f023546e61ba83732372017a872c03921c947762d58696a3b700c48e751d982fa3df28ebcad1159e0d1c56f51d58af617628e9c65d01c6118a8e8c4b9239f03ac08d51cd94a6472e528853714b143962d790e4a3931d143a986d8a38f00e47ce51c58b5e0eca8e1c5ad07654706331900ea37f13dc59a51bd86ee0dcc18551bb8e8a0ddc3a9837306161b5a8dcc68b06d146de1bb8379236b010c10051398c3a44e27f1c4551fc546ce1a888a0a3630db43728870a35f0d1c09586a504ea0b6415f88a10fe220328d6c58f079246b212ac1e703ca09528d6c47909c146ae3bc85e70c9919a633686688e1f1b9438750ff804a415c87f51a99f56096411481f90b3946962ae8ae70ab646928d3c1ad0a61434e05490d2a34b31041aa8bdea3471cfc3a7864ca04314dc3718763039243141aa9020a343024c0eb8188a33f055c37c852ca33b1dcc34586d8a33702ac0568024a33341f41c35197827e46563728320a3271ad416a51918ec614dc2ba518f86c20e528c6c6a502560b028c5c1db23130c248c151878a8a05a28c2c7f51005460e3bd8ff0a30303cc012517f8a7e14f46524c8f8892323a582c449087a2c128bec2e9024e1a84160517b89ea140464a5179a2ea2aac8bbc4f1153145d62798509195d45ce28184f7152945c6282850314252a762828a9ca2df04d42704a158a6e285254ec50309d62a72079c0f301de06fa8b6c03300b545ae23484d8a2d3004c00c805aa2cf08642f651658bc6193a8b1c1cd06a21d941768382a2c30dd40a581bea2bf052c19e515d8efa3eca8adc14d07ea14ba8acc9d7088a31628abc55d0132051c0125155887e322a647c43d191d454e31980bb086d445e0959116a2a3449c7af514f86464536400880ea0f3075483c50a18dce42824f0c44b087a27828a5c3672293027412045f1829640522f7c5ef0b0617c27cdcf9b0191451e09586a503421fdc15f5145816e07f412c514388d2137205fc13f06da07148a28165017e450c3df51458f6e450e3d8813ca26744cc0a88284a23318cc88c514184a606d416a5133831a44cc143513f82ce44f60ca813ca27703fc0e18166a273099c321513784ce2b223d7c8010f5d440e8818166a26b0a2c7de866f0a59) (ReplayFast.packedGroup 6 0x4a1e334828a91eb15cc05881be91e723cc47a859ca50b071c0e881cd12c545de35d917522ed4a0e42b8844a503159c2b58caea4ff49fc9408beb01fe29d2940c1070202292293fca0715a20414579527d978a02944fa527b86860d1456d4f859f0a2aac7c284e9195d49e613a82a4a4ef029c93ac81524e71e8c06550df86c6437a938c62b0b3949be3a487cc9f37099c052844f1f36400a458c7711161327669f85f5083a3274307526d8e821d24390526b8ee61b52934c453016242160ed9084962b07641c94b019602110c58a5267828249960e48168a4c70b8c1708aaaa4c30a6469147cb81c21f2a92fc84108c5497626891d2a4b7198c24252598086015a929c26d019548ae3328692a407480c5855221999a057c6a650f99a460a546954c819902328422289e68f53143c3d48fa899eb15c42b98cf4a0b310f4609400981c2123c0044fd196d210f45ac4fc989de30022dac5710ae616d26e3c5711b8e48845294dc789da141c5274ca989a232a26d6c04322d9368e0bf805e8f671ecc1c14d9f997e10f46484d719b5a368a6b7c4b12439358e1ef8d3099d31c0433e4961854a1fbc401441f883e492487c494f81d2045a4a4cd5324820f6469b441f883e3562289c79d00fd107e6748513083e01e46af8daf0481107e2898ce912c234f425989490812107a4a4c5f500ca0e743aa87430c9a354c2cf85711a2636946b18d6f0cb218ec7e8887d104e1f141f5894908ba253a4b0cd530a2633a425e89610bea0f7c6cf49618a2633a425e84871aa6167c25989611b8e35c46cf839f0c763f2481249618ea219cc3a1851319d21b5425e87550c9a354c259839d07be167c6d28d631ade196435f8fd10c7621f44b087c49b7721f44138d3e883f354c2cf8d431f9e21f44138d3f083e36de9208d369b5f05fc2b784bf248936b61e983dd248236d2259c4b3243516d62db85b519eb345c82c8d3699d3144c6748dad19ea0f4c6a94dad8812354c1eb8d00993b18dc22c45138a2633f2587cb0f193933f667e8d52961f328c29c8b0e99fb0f64674d24119f1144e6748cfd1b5a36bc6dd8d530e861d4436a924b0a26143c1ec92411b6d36ee67e8ce91b5a36bc9258d530d7e15c42b78de30a1e140c2788ca69b5f354c1ec92411b5d358e2b885730b6e16d46b190591b3536b667e8ce91aa61d0c2b887510ae61b546898d9f1b5a1afc289850f1b4a0f646848d9b0b1e0f12289c5710ade32a465b84ef1549144628985111fd5344e1ef8d529a1f00c410b922c9a1315c42b7922a99fb354c92083d91b7533a66898d5319d2494c2d791c699d348746848cfd1a0a343c2cf85f51f52209c43e8ce89a2749646848cfd1a1e01942438d530b3e17d492d8d05096a33d401583ad1036209440f88270f3a21fc68983eaa4b717d46a98fa9104e21f42fa859f19d33f4467452598982494a92bc66524ab03a41454d1380ca344a929c079083135163328d44a2f7141c8bd5251905e223a927c5f50a1e0f92926c4b52439492e25b921a9a3334644124b118ade2c4464f8539194949262b78573248f01d430183fca48b1c7c2b152438cca0a2a920c5710ae6482a91fc09d030948f62b791cca46b15bc91a523b8ae215bc7f052398ae215bc2b983c5078e163400c83fca46f2ab452986791555283650692371542151455352378a7214fc5565235951e2a4429c8a08848f3fc47c440a98152091a3cbc7970ae948ce8388386a0d71db422790030f2f41ac32247898f2e1e22918cc83087e32b2642c43d190941c68388812a45f1aec2b8850722e948b6021805aa45703ac242522189ea302a90dc5710ade486a90ec6632081486e075847e9fc30e9c7f0520b808a0f1a901cb11240314dc58451f58bea47ce2d3921ca3df0d0c14c8f92942b079410f4a0d941a285450751d5896a0eca8dcc7790db9469690189eea2df16848f9500f807a07c27f7c8b91f83200419047a98afe11923ccc7a90f3118368ea860c9f47107469f4f7d80ca01fa6a2c325051534fe0328d3e8a1b143422f4d3f8bea0fa2694c7c90f0934663d6810c99c31adc8b74bd180ca17d47d183e897070dd41b9817f03dd21d62848b1c8abf140c52b427b8ee215d20f7c71f06d106069008874823b205c45340238abe34846968cc90046047467084a31a520a54696800706ea0de40c08d19062a07ba0c0cd29052a037c0c0411d8abe34b413d80231a4a348408e8d29052e356c696837706e60c3436883df1a9d04761ba80231a52157c6908d2d199209ec692811d1a320c54003837903df48b45b7411d806a482c2f985850b2a34740f787450cb619746ad8d45097203ac80786991fde04720f7cd550b4e34a41cc800703be0ddc1b981ef1ab60c343688d4f0b6e3f547e841ef800e077c3a6874506ee0de433987030e462dfc7e981ef17b9208e44388808c2700bc7e04181a41635542f985a72349008e2af8d2d04f634945c18cc90302008c670802d1992208c309402383020dd41bb8373006a05ec1b4802323720c32011c6fd1aaa169c6908d450cba1d343a986711ab60e640db874506ee1d4c1b984dd0616045c18680230042006c35d86d50cfa177c2f2888723de16725c1ccc90e9a0dd43a283731706338401a817b01d60da408e84b909661c825c1ccc903022e0c309c88306ea0dcc11b8d551a32))) (q (q (ReplayFast.packedGroup 6 0x29cc8958aa6a7670bec1778a5504ca28b28bccaa914f6099451e4a9d953a45e29a9d35d26a52bc61a1834f06a22bc29d8c23d04820d6c11a53af94f6070c57b535b8cca4d6a9bfc1e704791f9e3a487410aa21c920b6c34f26fe1f9c0b653ad847e0cec11a53ab8eae1d243aa874125464da49d4c5850c694e9e55d835316fd4e961a7835115954e8e65e8c7304ca2f129d0c0f1064e0a129cfc04907912dae13a911696cb2dac2758b64a73b13b4546539b941e041c5295399898603ac08b535ba6b61322651c5090a0a328a9cbc6250c4e4ab43a78a1b13be137c8cd81a501b54e5617a8b32a72706bc19f53918a9e14a29bcc1a526f14e3e2358a1aa6f71b8c29f814126f54e1e0ab9386a71b153c8cf5099a1320b529c5c041026d328e27f8ca2a71303fc0828ae2a70f153c7c6529f8aa64a7a8a0c1e703ca07a48a0538580ae00cc20a53838b7617aa9c0c01d07914dfe0e3834f07050916093927904ea09143f5537d8b1e165431a537b82ce1ef63de9030828f024c2ae80db2552051c0c2803123354de60da80daa6ef0fbc7f95375900e0c8205fc349017d4dce23584dca67f151c99f537183ae02c4049845301b54dbe01a8116a6db15740c5536b83ca07a41675103a32e0d3409f910299c34a4467053698b7617a29b3c303256d49c63179270a53f11bc94f536585da295a9b1c79301054d86235935f89ba136409983c8a6bb0e9c1d184d8a6b707a41d3866f0b39442618191090c2b07d430a5359805e016a9abc66f09914d560f381e525654d4e7cb84dea6a31c7c34a534f8aaa14ba9a6c4570c9d4d2e2848cb6a693142466053478a6206b427053458a0a4ca29a1c50509fe2eba9a0c6770cf2293299fc70d0f7a059a99dd33b17664cf633d8a56a67719e433b8b74863f1b9418f53398aba106a99bc50916d54cd61f18530a6671fd415f5289a5123b32998c50514651e263c48082a65f14144fa532d970a09d45c852e781fe4b9a995c50314814ca62848bc4848b1fc412253278a0e295a122c7ff0576091418f5325826a0b52991ca170a0a2caa973c35525cd4c861928286a63f140c51e4b0da63e2c3456e531f81fe04046034b0d820a2c32825d04b0ae94c76566810117a94c5671293151dc54c6e7688e1f053239f298cc50718254c5e0228432a62b0a64741531385f60b8461b52f7a5ee29ea988c50526054c3e09392a0a61b14bc294815120713f9e3b88fe710314c2e2838c30a6131db43da53078a06294a982caa90a062aba981c50314fd325e2778c96a60314142848cbca5ff3eb409b52fd8a12295a97dc43f18a94be619781bea5ef142463952f581e206fa979c74f0e821b72978c5b907754bbe0ab814f09054bb609a82d2a5d700cc92c52e9a54a4b9600d8056a01f16e4807517781e245da451c1c706a622820c7c0ff027905ae388816b031e05b2388c6790ec21edc3dd88a3116a40c4388873125c944fe0e28545218a218c43087b11fee44fa152c27305494b9e2a290c51ff205b2972c63b0d894b8e3b187b4a5c30f2405b8252a5574b3402792aa9c9f053c7c542138426083472752dfa5be4b844b482dd12d54b8617482f513614b7e4e28a5705b625ea96ed2dd05ea0b7453152dd986e0b6c5574f4f9e9e3d2c31d8f48a5b716ac36c85eea2eb2a748ba8aa89cf33aec70d82991cf14b667bc82d4a5af010427052d59526141465052d388da0092968c5550e414b3e5b4850514514b36027820498af315c21e8c70a59714244bc47ed8fda1fca964d2c9155213e454952c98a0e140465052c79826141c52a5177864e0a2a8b9c50522e538f66098b1b194238f465f51238dca448a59fcb3f153a45dc65152c58086010416a52c3864a0b52960ced1052639f295fc7410e9e1b62720ce531c1e0a6472052b9a57e18f495c52bf9dc218fc76752bd87a23ac295dc74f0e821b5295cc63b1d994ade0ed8ff0810b0f4475b4081810a000c04052b5808a40da959c0af04a54ac695892b305de0bb455752b394ae0bec52a52b198ee2fcc17a8a7ca55f093c31a52ad808a0f22955c6332521109e2139290821f043c0068082a513083c7245277889a49da87fc25521fd46a65fa91a8a28f15ac8a35121816e4482674c5a519d1461e0e49186916f1dbc45b4e3d8a8e38f23dac34b0f6929968db8a64918b0a644624f8581e24a2259fcb3f1f093e6e0e98f9aa4cf14e493347cb89261f2a8bfc02b07593f3e2cf8fcea17f14e48bf50a986b642fa04cc55d013141b621f906c9177074c85441fb86e222ea098c13103f547562d791d4a32f0d348cb515b8aae456a863c1c7218d43160e490c4a123155484850b18aae42c2812c399204920663b88818a38312e48e04fe381623f8a2acc56f0ab14aa60d181af01b54a9e03185f704454a96018811aa24b1adc89252a38b7616f43ad518f83b2463a950c6a1057d20ee2ba883b08454a7e0a6852ca53b00cc02b529b8e9e1d243388a1aa35b1bc48d65299809a0f1a94bc1ad034a06128d6c14d08ea155c29649df803604bc8d649dd93be2774220844d191127764ef89dd087e27ca94ac5fb07f9277e2258449087a277a949c21d00b94a462e183c8a51f01240df41fb83f60b4a946c4f70a0a25c2945d28b194a13fc556528b89ee141454b40ad83ae02b40df51bfa37e2ce2944c1b30362) (ReplayFast.packedGroup 6 0x27cc46e88df130e27dc4db81c301fe0d549bd82f509ea4d1c0b589eb0a8e2794046809b08d23e5c26e4aa5830203144f649e793ce273a0b5c35502d52a2e7a486bf1e99279e4f38265134527e65db89f493df2e945b8834b171527664f789d8818b140c06249bb86c6406a41cc507244d1ee64dd826f170d0316062807903021d24282897b27ca290481f86270f6e2a2c41c87b9156520e63a0918f1426295c3a4876306aa1ed48628a7110be21841ab88391fee0e441ca90d324ce0c0c0d183e321722a92491c21f005e49623dcc3630c9e103480d47b78876193a388cafb04c62b22152c3630ab6406a122cbcd04c631ea062c07903021d042dd8b9b1246463c1c88ff106820d5c0e081a513f2091431382a5018a1c442788a99255a421a388c18100f21d04491918f17360e441a083571fe207044fc82450c4e0a9428480c482cb142452940c594ae49f45558b1d189a322c07f813f088205943dc80c4854b140c12286270e822e6c491839106c60d5c8c781810a0a4f6a122c9f90e822e6c4918ff1034a068c0e0839106c60d5c1a0918f0b7601e40c0874f230e4f845db93d705ea1c445e18c4b163632fc09f80ff0cf21b940b282450f6e30c43f782a505a11c4617a874904ce2b145c88bc701fe04fc9bd8165268e1c4429993770a5d4f5e5bd82671825461e4fc87411736248c1c8836306ae0d048c7807927ae4fcc28287bd8ed24fd45088a6f156204fc2a286e50f7a461a9fac267089e280451887b514854fce28393ed945a099c52a53e784ce2e229ebc1810a0a4f924fcc7411736248c7f881c107220d8c8c78079030227e431393d727ce14244bb53e7830201e43a08923231e2e6c1c883631fe207044fc862727ce4f5e4bd8a5713ea262c4fe89e125cd27e60c089f893a33eec4e849f993f24f9c9f093d713e54fae074936ea7cf141c96549f9a7ca4f5c4fc53dd84ca25fa9dac2fb04c60bbc516538f81ea120a634cc69271e275c17a896ea71f0bb4177897a98d3295c4d982fb12d126ee4dd8c22924706047c08923259614246344f8183023e02997c267157d31e663c826717494bc601e92f0a3ff00bc02b499d937a26744e149238c4e178c2dd874f27d6328c54e850926ba4d7c491938ea3d347a48ff82fb05d226f28f4c9d712f60b844e24c69a65e25ea4ddc267170126364c6835106a626024c6c98d069e26ea49dc26303a21dac50083531485248e49d826312452e1e1318b86933b09944ce499b98d2266a8c0d1e904de099c5b84c69937209944d94bb7978a099c65e4b9b813a46024f7c9af04ca27ea4e8d1a513de4f842768972934b2e6c4e889a493db2edc4f64b9b9736099c1318c68a30316ec0c0874f27ba4fac18191810bc6189c54e935f26ba4ed41ab836327b6140c47b84fd143611ac54853db94262aac52b8a711566278497152cba7da25ea5dbd2cb04de4f9a5cdcb9b04de2eda4f6d3db13e527464e8826513d94fae0c093eb27da4fc628193ef94f6098c51e53ed8a0625da9f5d03f12f54f665e2826318e540fe53f826314813e0663b8f81207e140c965cc7104c62f0a81fc26f04ce140c5cf4f81a596140c9ed4c77a7b23e0463b826317913e067c0903ea7b34f644fc53e994c6099c51753e5955e2904133897aa44f4f94913896f04ca259a9f3c267173d4f9653e897904c628fa9f1c5f51fa54f8651e8aa904ce25da9efc54f090a13229eec5bb0e9e2a749ae91810bc6189c9af8509194611ac47e8a1aa7b726a413289d2a7b33e044eb53b58e8208ec1ca806b27694f5e2848505178a099c4fa5181953a4f5c181808d013646049dac74f034606941c484dd047606349da53d7953a06040ee808d013646063a7935d0b761d5c3aa93ab0bd2162c7cb935309ba0efc2179180977313bc5dc53cf8a0e13d45da531da7124c729ddcff1034a0b4a9d4c35705094e5e65e8cc30a8a2c829b3c9f513fa15144c5534793e232d41338bbca09b1d243a79346874309d488141818302025482683a507424c2622b8414a09b02549a6937f00a6191c2f1939715392a9e16b92b717b51ebe224843f150d06060298741012a2a9c806918f03b64adc9b38357043a08f482693a3036a4de400f93bb08760a140c08741201a0d5c86f918f0f5e28445578a55156229bc554875f0f691ebe3a0900d06ae437c8c787af260e174498a926926fa4ea434947af94ae2aac5098ab3261229c20c0d3010e8240341ab823d2746007c14281db209a048411092b705ae437c8c786170f5e1d9c283926926fa4ea434993cf15b62dec60b8bfb17ae06045f347af94ae141458e8c4d1982070c07f90bb0f5e04f29eac22b00ed41363ab875527464f448264e4f82a6393a9e9c2d1042e0b529e8c071274506060e18371027e1b94350856d03013dde31e8f7691fb257428288fca79f174498a53cda62a0f5c73c476b8ed60e0a9e5c05f01ed4f261328bae9eb7141c27a8cac9eb33d6c31d8f58a78f09945e353c59c4e0a6474253c38cca0a229e0c0b108654ed63a4823706764e8a9d9d3b327694c4e53182e314f947ae98991eaa77f11b426e53bd83aa07240e78a06a7771d5c3aa8654a74717f411a4aa7954e4e8c2849178954f14142818aa6a773449454e53b78b860f129daca5705da2a9e5538aaea753160c9d44aa794fe09945204a6794ce)) (q (ReplayFast.packedGroup 6 0x2ac6247849f1ee92a96252849d091a38ea537c03d2009284e5948b4d04ca2d824fec5c5040927d626a853093e7125c76c49e19e4a129471549d798e209845cf49d396d2099459544f196ca13c42818b6293a3274428185051455274699b8a26939b10ac7f949c58cde4e3a4cec5f700c6436403f498d8b4e3aaa4b0c9611e520f44791496187b20f7c78e47118e2225824c5c76f20e242024b0d3bd275d11fe079847e9277174432248b98e9e170c9af93b690e707540e688f68883498c22082fb14c120ee62b844925f520e68b98ca3152213f455548018ede0e1a27acc6709ea29ea3fcc4df15391fde3b786428fdf0fbc21947bd912641fa3dac73106451d7e9ce8a90810f089c043823c8e234ef40e681c7141d189604a84148aa343147c890ba8883498c6194245991e455465e419d8eae1d542fe823527a201bc0df419586da1a8416e8275117a1fe44048181a5420654190416b93e609bc63c41298aa21c8205fc0bf0e82463c0b5812927e240fa0b5c181259604a60c08741017e463c09440c586c6090205fc0bf018904a62848128818b03140c0823d1f864e8a05fc0bf06ba2672094c5050c4903060f38238817f067431380c503021d243a0816b0f6a02fc5558a5312ee283c5438aad246e28f455281c506aa15b41b8824506ae0e441ca81a30676030416b8128818310ec060916524563832122ca53155a283c1aa87490e82185c3a78a6d027e1b941228a6106063fc487e81a3034a22b416890311ef214cc2968a0c848b1b943af86a104ea22e4400919682530dc42b68a5306aa1d7c3a487410c2e0e441ca83030346069453086a102522a64122818d067629b409f86e504ea3fba122c74f09b904a65308a530e92185c094833b224629b2094ca610e92185c139818d222e451c3fb8141107a2a8499a8420817f06740b587b50f7a1fbc0628627154a14240e58627163a322c0948441017d04a652b80ff0e921d043a782d705b60e447f88c3306ae068c0d28c4d05a209cc7bc91030a6614fc2968cb6817f189c645856d0e82295c1aa80ff03961d3c388830307223fc41ab81a5189a0b4409f86e5017e09cc7bc83210252440c4038caf0a7e20f41228cb68e23189c645856d14ae03fc6198127017e1c4462647ef8c4e330458f8c17191a0bd42b687ef182e03fc17a87490e821d3c61a8127017e313c1ab83950346069419d818d09ea137465847ef991a15b458f8741182e03fc3a7830302620e447f88357034a313c16880bf1ef204a46708cb08f7b1ed40c0850913e91ed60b58505054e140c3b1819d0c4e03140c08a5713c2284c3da8a710e230d5c12042a78a062aca0b5c19d0c4e0604153816b27de06040ce8627054e05ac28493d8848b185c2118421076a0f8c826416b8302067431382a70c2e05ac1228afb0e224c0a3b5c03d03e51c469da82631276280451a8815088a219c86242458c2e06040ce8627054e141c0b5d3bd14ae40fc3888245175603fc1aa87630a8a05ac62c9159107644fc1da8bdb09de4494635416b8a8a1d8c1aa80ff05da05ac060913e854f31a43de89d313ea25dc4fb89b7130e4a144c6876b0cf203fc40887ef054d1ef663493bd25961ef428389d68f7b26343b88383102a219c283898b13fa27848624769a40a08f20cec1810e8206748c78c7713da1d048c78838833b06043a487410e9e06747c0830307223fc41a0835706c607040d181a505a209cc7bc89d110e64f949f693e10ed21ef49fa80c1142229bc3da8ab090e721cc4b08bcb04ce141c58d4961a26e2c82439c87312c24c6407f8507189632fc881937b0a6614b49a3496184ce31ec17a80ff0a0e2f1c5c8867912c2465a439ca57176e03fc4398c51170e330a439c2670eda113c5ca87b517991fce913850513d91fb62a39088833b060430b899d06823e041ab8363138a27343f693ed27d20dbc35082dd0fe628445378ab104ea1b943af819c8fe71d9c9fa93e08fdb1fb498582670a0e2e123f6c61706de0ba435087ed258e2e6c5918aef0ebe09d4372930f0fe61fd4400887303320c825cdcb9b0a0e312a5cdc0ff024e0ba45cd47ed84ce1fb45e5c50715891fb61338bcb18f6141c07f867905d22e4499692790fda4c3a63dc50727ad2f2e09382e916fe2e5c07f8b9b84ea04fc05f930f0e663f043f949cda7ca27349f38c36939b072c52b89cd04ce2c846288cc301fe09d45c3d3972205273609382db172a2b245e6827501fe465c05f88030e6e4cca4e2c61725be27144e6897912d6258c4b4896d12fa1d9c1b786a104ea1b940ced197100620043fa88b9033a4a824e6c509138b4f9452b89c5131627344fe81c301fe09d49b39102933b031412047b98f72267257ec34906962bf257dca4304c62a02552c0a7014a2e9a312d3d913e90316062809b011a189c31281810e9e47fc956801d13f34d4c54e491d86aa4dea0b6c355189d05ae07f816c818b027406281810e9227e40b58aa527c2247428082a52592256e1338bae923b4f843a48501054a279246fd21911be31820b5c181018a4f840b5809b011a072c0c080c513f21d3c9eb891d04ce25644ad8b1b197e4b247ad80ff06aa3e5c9bd9143196924762808919279e24745628bc7175e3e5c07f835522864dec9a349f398f2098c5e548df84c62ec20b5c181018a27e403c874f27c2) (ReplayFast.packedGroup 6 0x15b46438de5077a4a843a787410c4e4ddc95586d4a72f159c2b4843b094e15ac653856d190e37941de8d8512a6255495087cd26f613743578498a6f715a42b3895512a615ac653856d190e0ef42b281b709ae40249694de589b613640da874f086d36166ae85690ace32e46ef8d851bc94dde2b4856725a732dc2848aa09b0b129c2b485670ad6329c35584dd12a615b464389551b0a4b4c9bb8405098d4dde01c83f31f2d4b4e2b485670ad6329c2b68c87094e1aac26c83bd09ba06d4950843b0f9a1d04313912325571b6410e85ea9b0b159c2b483db094e15ac65386ab154213740998fbb185e13f4264803100ae016c8c5821d18da0b846c24ddf8ad2159c9bb44fd87c20f6c6d444a7a54235742b685690ad6159c21d8ca7190e377c1df83bd09a6129c0dd80b1016a10b44f8844d196a13f4955809b08294aae2b3856912a615ac65383a70aca009423c846d01d6167464d849d11564aac20a809d0ac513f62b3856912a615ac65383a700664b4c7ce44a78ada15a42b38c8708764dec3e6856b194e377c26983bd12a60e9c1f092a11aba15941f883f30b3a11ac33584791936129c9cb84fd196e1de42f3875b0e762d9c1bc8007185e07b45de44fd8ad2159c2b58ca708d613f464d53978ace15a465a85eb089a4e5c4f844a7894e10142508da8a72f159c2b489531f154dee2b485670ad6329c4a9856d190e0e9c950937aa71f13fc550538189fa32da6efc5670ad2254c2b68c870ad6329c1d392a10876377c21b937ba4e211ac9bbcaa1265b13fc64d4ddf8ace15a44a9856d190e15ac65392a1087606d48b284df0e9e1abc218849987e2167224ac4871bbe125424c932ca6e710c4219874f036a13829b3c43b221615ac2b3855519614d1e21893c10c4e27ac2268caca1f710c4219874921f5442e294852b0e92442a351c1570d4537966f28cb6a67b153c4a353378ad6159c4a5856d190615a4653894d0e9249c42379390a09b413421853358de21bd42ce4dbd8c4e1f321e7cdbd079e36a26f2c679181d12ae0588436894f379425384ab265b36a48e38d0aa63315a42b58567194d4c3e2b6856b0ace0fbc641530ba6d217a42df8436a6070bd460752fb816240ba976c5bd0d5e167296fc7750ca14b6601990cea5af00e425b8f9ca59b0f5c6cc52cb8062433a964c8590a954b1e01b8f9ca55f06b426e52ab894a341a950d2850b5a0f846a8526387ca498c2a441118ada15ac2b38c832502189c088529f82f64faa1f3c56d0ad20f9a2a4c5690ace1522942c3db1a5d01b603680248a931c042a4406980d201b43e643e58ada15a42fa83e4a50700cc10e805887cf01941f3527d82be49dc941854aa4f3057c2a552778ad215ac0708460a4cf0f9c931c82710a5496e3bb8390a4b317d41f552378a8a0d4c45d52198eda15d27f3c1d51fcd2226341868924e11cee1bb86ad0eb5190e3b6844f0ace1f7c7fd87dd10ce222439d90030dfe190a8ccc455015e047c8bdc04f22f5461e2f085db0b39460635586d68097012c104517b8b960f228b9d31507b239e28b2c6b309bd456e70c82991ced456633482869017202c85d46778cee4cf2333c66b0cce1d6a81bd0370b7e4e7c027811ea2ab198432f875aa27f044c08a90568dbf1de436f51378d521a9c2ce510383a2440a891c6ab0da9446e7be8fb91a7d44560e8826922074664065480184de200287ec77b256d3cce3a487771e651f663b9872083f7174c3b380a51fda1f640fd4b5188ae105a596c6ab09bd279e23d8530931f263c596899904c62d4246fc8df13cd436672e8e6d042238fa85cc5c70eb52c9e95185e893371da420c4993a302266a4c7c99304de09944c74993964e099c4c95089a1e2096431993b6a10f0954012905700860962838c5d11675096e0f2825aa0ab005c00e8058a07f133492d84c4a0630d2c1a88c38a00b07441c24ff383a21dbc93b838492771d9c49d4fef8b7e17a27e0c59327013e462c7939e9f03016401f8045086d3dd61b0900c9ed709ac30d843f0c893d963a4873d0c993d862ad87269eb704d48928fbb191e4b627a4c09d03153ba60f68ee89e273c5c7894f339e4a1932794c7490e7a1942792c5e10bb63fd271dc5dd0bc63fd2088c7790ca5042e0888005021538362df85ea8f2f1db40e4879698b30e8c62c4ce19cda399c1eb8e6293af0bdc16f8a6093a7275c4e94cc39e760f7c7a44aef8bfa2bba65ec6af26e51f96174930e8c4318843f249df8d5e277a657c6f1253d325e35b92ec991f172c96645f18dea456a1afc35f0be114462b4851098f7446c88a4c15889a3052091c127024531e602292d68b8b17149554c598b86167262bc6c10d863cca628c0150036016a3afd17b0ebd312e2dd85ad0bd527864f084a1094638c261ac40f04812f2e06a8240976f2edc7b083d91ec92ede1ef83d11ed52ec69448e669757005c00e805a9737011494849f387a20f7c1ed8f6a9187230c82a89f296432c846504b8798be2bcc29c8c5c96cb170c21592ac93fb010c4fe4857835a14b240fc857103d27ce4f98e2896c300b470f4b2b84ba09ac5d842038b8a080a590cb2115262ca62718a9a964313ec64b49d793ae09741358bc289eb13d463949d393a62d3a50bca29143e099450b47f78fee200257dc4e916c52bbe2e292ae956741fc3fbc8930fed)))) (q (q (q (ReplayFast.packedGroup 6 0x15ac6418569190e125425d8469076211d463d86b3035a450a08ecd951b2212a46784111a54210ec088811d074a125488787190a9e1a621e7c21b0bdd04762b38569079e04749818aa087bb076c1c7411d879e04442b4856707ba0fec65c87770eea31b408e8cb487f70f3c21588a7102e15a40c9856708260fec6364413822215a42b3877d196a113421643dd879e10ac08885690326159c20983dd196910b693489f088271dd43be8cb9082631b2215c4950ce61cdc39783e10d89104e453881707f746cc60743dd8ad2159c2b58ca7079e1aec24a843b0c6e11342e889f1016237a41ee85ab0bd1047624a86730e6e064c39786390c7a04721e7c11126320e943a085690ace10ec4aa8953196e1de465a92a1089a27c405883dd09321f321d2c3a5092a15a42b38aa1079e1a149a543cf8ad2159c99643a5892a198c08887410e7a10ec1f78431085a1f32088c4950876044420983a50cc6197c1e783fb24de13721fdc4950ad2159c64d868526ed0f3e24a83a50cc6104c2b2843b13ea10ac6f243a781fe30121d2d2a10876104c26983a5079e04442b28567267a0fea1d2c3a7074a0e8c82643fba4e214a46b693350b3a0fec3e681bb085e1d6a269c3cf0826044424a85690aca159c21d89551936254c25884bb1bca0ef427e92a124e2167426987470ea61aac7d88b2689a713740da81b70f9a17fc3ad43cf882612542b485650ace251c4aa895309a60f3c1de842b13ea4a8424c43cf8826125421d83cf0cc637921e7c413128e15a42b383cf09a6254c4aa843b24e210dc0da83f113d90f3e24a85af079d134e4a385690222159c64d849509a61a1496944d3928e2fb42b3856912a6255493884d297db125421d85af0821134e2b389470ad210ec26987cc928f104c08884950ace10ec1f7910b21f60e9c3318469077a251c5f6910d0dea42cc2084bed892a18ac62c90b3198d104e20981110ace15ac64a8569194e125421d83ef221612d4208494ba66a16741fd852e882715ac2b38111192a15a42a78ca68223044435d8487092a1a542b485670ad6104c6538495087615542b485670ad6329c376848707de4c34331910a8ab30da41f786a28a3b055c37c833a8223104c2b585671532104c94085690ace15ac65384950a3a2c4c6058105022232c42ac9211198a252a088c56b0ace104c24a9281181614745898569194e04441a58c4909231be485841118dfa15ac2b38413092a4a0460581050a3a2c4c2b48ca7090e044434c86612161044624a856b0ace10ec2d785ab022232b45f68dab1a1a365c908817f1bc212446f34bed8c7a18e46bb451d8ad6159c605856b0ace147463383730202056c24386730e6606640c9872f00be252c65883552201252e2b58567129625342b48ca70aca1bb4444873b0eb630b436482db19d91476080815b0ad6159c4a5894d0ad2329c24387330aca06640c9872f06f6147465886ed1112302c02f82ed198a33b4364875a8a3b19cc880835506a62fb2209c4130a3a15a42b384d3816227c42268fb3196904761c3811d0d8910be3a384d30859104e2438839085e10ec1f78431077a0e8c28e81bb0aca12548aa80b9016206d424386ab0eb61bd485984dd0a3647fc209442f8a3a06d43a7842f09bd44062a391010fd942ce2d78f9d002e16721e7c5ab079d0f7631783bd086d0f3e1e783dd259914762b48567271e10ec28e8d8493eb4554331865f036e137228ed2a1092a10ec4fa86630e9e4d74315862f0a3a1672663c5ab09f927d63a78de509ba10ac937451d8e9210ec28e81ad07de27d4219451d802e189c3ab874f090e159c21d84df09ba10ac7ce8959089a237466388f50a3a02542094cc78b36121c24a81a321221a62294c58f0b260ef46b644a782a2009224ac4a7254215b42b58567092a320c49f89412166331c9a383b30a9e11a43598475a66a11d42ce83f50a514d1e2b3856d092a42cc2b58c83094e45ac63f933789fe2a1a23ac475268d42ce2b3856d092a24fc2b58c83266e42ca9a3c6af26bd4cde25392a10d6616fc27e83b30066153c8a181ad18f542ce24a92aca0ab0fd49c84d6da4e210c421b83fb036a27b68b2859c892b125425390b308ea11a41d392a1087627b46638f9d07de005c9388430998f0f541ed8d9893db129c1f790b3092a129c23492a1076610ec21a90b3077a125426984a708d20e9c950856709fa0f6c8d387cd034e02c466385e90bd627b46b64cc7998e159441c87790bce1d6c82a933493db46244f651a78e82189c9c19369043a1b62859c4a707de469c85984fd255716fc2fc51a78ad6159c21d9346a167129c1f78495254210ec85990fb095e0eca859c4a707de15ac2b3894b092a4a8421d90b3079600440248f9d266e1f32859c3a70c5e0f043e680b5076600cc8594495894e0fbc2b58567234e129c9508d5d08764d9c24a8531035e1f3499b8c950cf6302a24ac43b094e442c2b58567234e252c4a683e1254235743a49335086216fc24a854f192949be0d681b524de14c28d3c4a708763794955874f0e9210ac8d384dca55710ec25392ab036a3612955c43b1bca129c26e8747085a36161f787cc885b06bc2168530894f4a842b685690ad6159c21d84a7194e321c6c28de525564dec9cb84dd01621cfc4f8844d0ca232d2955c5670ad210ec253856b194e) (ReplayFast.packedGroup 6 0x163402d916907fa10045e5823d198e481c1958955233d009e013805a8917323c06989d5091639124eac04522d9122e06a89d500ca02f403f879d104a0f7c245888f18c13f4622b80d293ab27546f74ec38a46132a069d241008a3f4406983730ef6076c02d9359072a00cc954937911ea4ad4761920b07924a4436a8b2b0b06163c3ad8715221e1a627e8c7790ca2243e3138b9a81a701144e9890f01a6016c01880331fa238342c285ab198e08f41208325229e112428283db14aa456e8ad8eaca29f4c6c2828f33143209ac52a4fd1808a323c02d803313a6453c7e883db1c89243e647809501b602c495a80db0162243c8a789d2a22f445c599514f97623f462828a16921f274c21e883b08922ea412e8fd0920b243c48282651215445e59d8265164931ee2a78c7aa0fb41f41ca50fba1f609b4135896ea21f12c420d42c985924be2514cb0d1422041c52a426984d228a2886c73d0ce141ee3b986dc9e2f161490a4233846618b483d49899312098c5634a6394c63c5c17082db17e5442e27d8cac84d325e41348a7ca1f7259450f826f145143560978b2aa1a3198c24150c98d564efa85ec6830d121672859c139141942be1b0902ca0ef113c9714c498ef631227acca81069629a278bca5505b229f2620c35518813b5678b8f58984704bc26e4a6397b2298c1768c229d87171c35583cc8917121c24584a31daa476c7124c619dc2083c7284b998ab61332595c6ab09b9268e5958b9904c2318212fc9a304be09744e749a3973209a44d14e459c8a083c7544e319d86083c7234e018b2a38c24eac20f1c01229645289d520ed41f60d3825893ab097c12e89d4a0ef26ac1348ba0a0d7390c1078e96a09b1dd43295049a7be1332811c629017d01ae120806b047529d60f68a74a0373de47e34fe5815e09627d9c0b10c4e11543e64f9b839214e42ba4f5ba4d6222434490089e6714145244f1b8eea4172774c6b726493b9e11686f7067d38c61148e389bcb0d2c13a912b230a445a6bbc4b11aed37860df80d900b93656212917a9b23163c2c385e89aef198c28c84829adb07d412c4d29a0fa031a3dfc1270f7e1f92678c34521011fde17082650fed05a609f834d02d133b631383bf086d331e009802f213d331613789b4996f408c3494ae789764d42557d1d715e22bf45734a83813a0622504c71f083123c61b183948193205441e84470c36029c85780a7088e20543d180c900f2105a477c57121a920162c785870bd90d961b083648fbb11a49c647b78cd20a3218ec13f06391c2609a86b71f8e0b540fa8310819b47ac55740c7818e06440664675893e127471846098cea18243844643868a420409f914e83f7189c228865283db2a443ee8a930c862a543bd81ed12e23ecc5418445198e20149498643152a1f745498a9103da25c43bd8fb3150611146638805149a0c1452e87b7144607ec50488ef11e232dc82e864d152e28dc101835504be3ba265bc77b1e663f9482486890fd51ede54887dd1526190c54a877b0bce0c241c887b7198d1f763ee8a908e631cc419047dd83f628240f68971038a113c6638cb7198a486403c90c9146e29343c58a6b03f628240f68971089e4b8c54b8349198e190c54a877b07221f74182827514b9331e0fd8a0906c60d5c54b8a4d25c629aa662c1ed12e2113c0fd8a09038a32dc90c8f9b10c228dc7fb878b14d604fc9328349149932de3218a950ef607ec5048545196e2a5a1fac3f5261932de2998539151e1bb439248058efa0e423eec1fb14122a440f689710fba14cc29c901b0dda2a3a3eec13f200641dc42f80790ffe08fc110831c8e6b0d8c92d46438d7620e215ed17b22490aee14c8e7083db07b411080950479092e3be92b683db07b40ed8397107107b60f690df152d07b652e81db03f6282441c877b231640347f88a23149a0d5c16b8a6b217609d440188050fea1f740f68095146e3fa421d8551152107b60f682bb057a066c39a824a83f707ec54a85d38ef6463a1c7c5830b1e1a620fdc36103f625c41b2c091048107ee0ec836121a22a4c35d8365152e07ec3c58a6b071e288c1368a4d0d2a4d041a58f1a871f442452e8a4d03030d2c0c041fb9522463c39e81d906c20e3c8688a930d760d9454b8a3706e2187413381fb0606293434a934114ba3c6c350834b0c8629ac85e901683f707641b090d1152628dc133861d1522463c39f844f1446174c0fd906b14ba14cc3af90331eb53166052861d115242b40654c49860a1ab436e45d184ba17425f6c5e70c9d29be2ef85e50b3927d697f81be93db164c2c585e892ab13540df49478b1a16142f4425b83ce096a4a0d125191e325a453c377025a4bd43f8c6ad05a11fae50d864c83e334a40f84737884a4ad238cc01f0026045a362cfad25491a460e681d112ed174616f81ed1dcd15960de81ab0ae6036c4ee452983be29ba290c09513b90fee2b8857307f513f63aa87430ca1134e10d8dac894f1d543a1864c89331a2c93544658cb2119216ec15101ed0a8e29385210989060616e82750dca19e40c087eb054512563be864c83031fc43ff8180885f323c05d917a86b30d6480a442d8d561362215c68d0d0a1672209c3790c621d6a1fdc5bf07890e9633184b50d2105560aa84a680db00bc0364111a50a4a841d98567022215b49508941127e)) (q (ReplayFast.packedGroup 6 0x4992095c13f2085032604e80c183b2437200bc8e703ca079c959801680ab389c1488e84802f239c12d80172682116200bc8e7032a005c9aa88d5063611149a088e0802f065402a88e7002e07a40f281e726aa09547da825311961d3c30b874911c2027c0d781a7036a450419f80c12312231c28388e281831db446981d511a2233c2b380c101920adc47288cd131e0b647f385370a8204aa15bc1d506de0d9c46688c905b209d409f8fe7228e150c29c88d90257235c8a188da81930dbc0f481e503ce3cd477e82b71ddd03061a080c12659005e064819500aa239c0f481e503ce095412987410e9206bc0d3833f002e24244858395120e463c1b1890125c6244200bc8e7032a032400b850511d9005e12a81e703ca094c0d38741072a462400b932711d1005e3a0859b03d200842c58017231e0d8c08b8693263503260ca81d3017a159c473825b03ca079c18c812b04de0c54992907901920954129874f0c2e027c8a082b912550c564738195063204ac13781e903ce3bfc18a8ef88257079c18d9341062e029c0e981e503ce0954129874f0c2e1d240d781b5228224bc09582e111f504ae3b8836b10323f9c40a8533107a108c21083b507c6137c297895112ae1a9409585108633239c0ca831903d207940f382551f6a094c3a4939312690c6e12d81e503ce3ed44a1431983a6096c0f4826f063241d483c80c9126246bc49e85390a6e240c1af8944819314cc13780c88633079c18bc34104750656473825b127e0154486934112b2186c2b681e903ca079c9aa825504a6237446a874f0e821d2404f81af034e450419f892d12660dbc15c8937072a46241a088f712ba24a40e58767032a09d477d831b0f7d0ae61b781e903ca079c137876f03a23bfc77c8eeb056f0c5c18c82b705723faa9a0c1e503ce3ed202ac8e7041607940f3801700a94cf6053910291ab239c12d933d11aa237299ec8e704b6113c223893ea66739f474882911c3d4cb646988d1068a2322992c8bb20ea235622188d4a623151483a5115868e401248cc2f72229096e05d863304b5239e48c850511cd030604e80c0a61b14fc950530783ce08ea398c1cb02790afe39882bea35f055c8d75303802e007402b52ff8612017281dc5c1043640ea97cc48f1cd14bde33a8e2e8d531aa42e65233834e06bc04b8184a30f162437986f7230d14f629e85470a8632e25fbc34d17ed46be0f481e70df20cfa4c7c8cf11a6233447288d1235e2362452c8a5131d43ee3b7923284d343ec13452f58b121a1434691a8a15b0c2439a5051843617aa827c7790bce4172294c5b901c214a27f6c851215a22a27b3c6ad05a53d8e40d8fbe9c6b0bec0e688009adb0bc417e8a56982b02bc6b645d58baa11247f6495f84da30524a6c34d20a123fe999880291e31ddc47848f9891e3d9a479c4891c6916661f08f628b2f090411e8357046916463b782650c8916262c892f50b11164627585898b12413c2c885050a12257a2c8d04f11f2140c47f4589929a16642c485970b22141447952f589e623e2966c6ad0db14a8637187650e1945368a69196a50b06cc3ad52818d5a0b3a578c7c70ed5119e2b5856908cd1c5e5788716a4df157426152658ef60e42929c4bf083148563a3873d0db11dae2dc876aa3c71d1c39150d9842643628edd15b1cf20f4c98a51b3a15e463c3bd830ea333072c929518383b24622852c1d92305187e86292e30c3d413e355935ca08f08842a85043820e19ec99f470f869a1c3a394c0bb0e5140769218f7901e204621cbc3050d5a0b440d283969bc3160c2c785db0fd52bc61a98aae8e2f2abc57891e2885f410c20c42c988a245ea013c2c92366243c8bd802708a21942013c027059246cc217890f214a011402e935923320904217902f0eea1df41b445278aba0da2164c02706f2490402282c90bde16fc95a8e0d12aa17e488c80bb0c6616142c385ad209e04d48b490a500ba4d6462891d704820a2c168900709ba149c47a8de103ae1f341b485230e2e411a293c52702b20d9c80e4f5b8dda126424147098e1238a414b8e128e130a541508e868b8b156c26543a3a2324a4412c42c9804e0de492083a323660794217917b21e2172c2e28f8f20c241ac09a805d09ba476c7ad82c903b61c248538f7885930de416490df0e110b261648f78a3b746cc8788f8f026a41ac26e917b00ba01149ac805b0066314401390610b8a172c21791db01b6075c3e6908f083635dc2b185b1197a3092887c75b0a46443a908c509260d476e229917aa3af076c1cb51b3804e011488c929104b202bc02e514f86d20902013c02700b944768fa8d38a21f199c241505ba40a10627e8c35b20b5331e83582d2804f009c9348027008a016c9ac83c90b1a09041ab8cc6804f009c7e8506b8b8e1adc2fc4fd193a23f440138c8f0622084a0a9c15327a940ae0e4853920953f4601385ef256a243c22a86510efa2744069825d18c33184718c503223931869948a3c81a74c4497b402781a6009c22992b4804f034c06a802718c20dcc3bd8e31047939162a281c9205531860138fd118c138c68b489551fa2034c06c8045084e49043ad848b072a318650b850513a525562e386ab0bf1122e300832d0469009e6478045004e122c4aa8e308427084c835495581a6035406880d9008a4904212920b0792) (ReplayFast.packedGroup 6 0x1a061cd85b91fa516ce6af852103be35642d986808a43196432d85211a8d16ce2b885730b6616e41e28d368d030e742fb8d5f0b4a1f0c3e28849112a1f2c3408d47247640422fbc5f50bee34f49248d1a956f48bc33f48698cae19646848d46894f097c2998d5f156e129c6988ccd083e03e443484cb0a4348ec69144a7894e357c55b8d530a4215cc04a84588a4315cc2908d70956f354c299874b0e8615bc2538ab708161c845838b0f1bb218ec3808cbf1976027429c8b22961f15cc2904b078ae635d46bc86390e02367a55bcd1f094e354c29981ab03662adc20f815f01f20614299874b0e861c846ac863b0e022c8a55bc5330e961d0c2b885730e42337c31d8701248232cc64883b719a12a0e32d86808d2f077c32d839b0b72169438093e288bb3efc0168d1884bf097c682845d0ae22a0c6c1805f19fa03fc33dcb071615097e33d856f1a0a11743a181ab0d2e3fc45c3825f156e2d742b885730bbe2a0c1e28d8305da361c1e88d888cf719ec8ee8cd68cf7341466b8b110d0619ec682845d0ade2c3a34bccd70da2363a12fcde30416335c2d58f7f09fa115c34b81eb037a1d5412c8d0508ba1d0c0d5856f1fe22e1c12f8d6b05d62a0a7bfcde303d6082c6828cd708ba1d540de8743035615bc2f786d115063fc412c8b8713460bac6b54de399ae16ac6f18da11a2d378e10584fd08ae017234bc6d10d2d363e2b88b3e8d2f1a5c66b86d11009360e682845d24692d768e28cd6956f341422e856f156d11162228c7e956f2adc5af853916b934162448cd7243a11746c18da50952017c6824d8399ae48742d7849f238e341266bc7430e9614cc3908b1188ba360c66b8b109b0715bc29e8d830a6a14ec58f4d838ade14f458c8541162d335e22e856f19ae48045854cd78ade151429f8c9a960f13ac5834a8388ba15bc6028c030a722b523afc3b7181519ee2b8875e89cf195c32c865b2082360a22ec45d0a6606ac0d9923e88bb2a0c1b3921b150605ec07c8fff0cf614ec82b845d182e0d8466b841f1efe363c2b88cb109ce127466086d11bc53dfe63a82ed155919ee82b8fff150614cc0d581b30ade02741b08367030a303c636867b05da2a8233dc56f181e32e433d921b01f23dfc2448d8f19ae378c368841e9eff15c42b78f7ea0af3ffc54185410a6a415c2b8856f06ce32aa82bc4e31fff15c42b78fff193641462758c929fff2a0c8289057210615c47ff8c98a1070d9c541505786ce3292828ca83068214cc2b881ab0a6e32548198361188a301462f90511bca30ac82b81eb19ea15c464a8573076e31fa834cd8309a235f282bc1b90ea20b541398f930ffe20348b18a90a0a30bb45484a838a6606ac0d98a8288bb15c42b78cb119721174652504b888e31fa81acd3d0a1e351a80acce5202349846af5009899a34242614ca98ae215bc2878ca89d87156c3458b468a3f147c7614445888a111c6504bb3a01228dc2838bb2a01313e427d8a409ffb0a4c81a91d29bab375409784da9feb2b6c29f8c0e9e4b113c7924ff38a0623da7cbc6ed25a13e5635586d88573050415c4e379ef638da7c5c3ef082d3cd63b68644908f019c41388469e4b099c0e98eff814a49d277ec8150f46214277dc2ed220538ee2ab814d1c753be62d586989ddf01349474eeb8eda420a727c9370309024e0eb80930aba2bf657e81849c77075c80845c98b9217044a44e399d460a6473a4e0181720092095c6e50255378638f866325de40526ebcc8f086a45ea3d0c44f03a61e826eac4d9224a1abc14440018002002c0864dd18e9e1d0436b4dcd88e2009249dc1cb20d224ea6e0c03901d612dc08d4db38c0216726d0c5c120a1362e2e190b88b13162485e4d7f8b1237826b9c589223d35962c48e0094df1624537442b8b1210aa036c58900d911d62c48474929716244a54d418b124cd267fc58925d91fae2c487ea82ab16240aa4ced8b12421a5fac589227d2bf62c490e29563162471d4a1b8b123c924f3c589226d263e2c490aa91131624444495d8b12393a092c589024925662c49270828f16240a349578b124a6a4a8c58921fd25162c4919a928716248d4493d8b12455a49cc58917e924de2c490e8811f162404749358b12286a499c5891c7124c62c49008925f16247fe492d8b123fd2495c5891f2924a62c48f96922316247c540258b1200922cec5890b3924362ae903292170d2c89542bf902220343fa87ff057d19ae335851b090924262c48fb70c0210aa483c7010c210aee15d8e5a920b47ec4118ce892070d6c08b49018cf6150438643198632105247dc7490ca523b60d892848a23161c28848e984de3fca473c765222923961a9930c8b2318742c8471786f61c5a18ac315120904a6376812888431a9c21048e3817233b2470c6ed269d1a460ea86909003074440048dd82a2279a46dc11119fd23660888d7291af04446d048d582223752469c1111ba123460888d64919f04446bf48cd8222362a465c1111a8123260888dd6918f04446e04873822237323f6c1111b651efe2c48243002e415a352c1c9209514462c7935a8247078c091442383861fb2210c58f26c10dae0e192e686bf1294558431b86862bf218cc41b0aae0ff218bc0b10f990c5600b825d04c224e215cc53f22750ade0f481e5060e4a0212dc873126e073c47641958612))) (q (q (ReplayFast.packedGroup 6 0x15c60be85ab0ca22c9a0a3c1d7028d159653d84e314ed139e273856516be13bc5ad456589f62bea273ca23144a138c51344b393ce1b620b7c17d02de1952123c17d1dde0f22002c00d000a01fa0f1c6590a5105f60be83d11b6d06f6021821b212906ae1a98fe682fb091c0d587550e8619440de8d4d048e05f420781ab0ac905f612381bd1a9a10140d5864b1bb637646e185a50bea078c0be8dce83c7192c12381ab1bb619640de8d4d081e33549208db509a212340f18d53238612f468080e1005217dc23141e3848e06ac92083d91b6905f60d592411b6a0e6c0be81bd1a9a12cc91d84af1a02139c6c091c303c6354c2da8fdf22dd091e0be85710ae6482c6cd82470e9713ac2828a4e8ca7163c2c385ea8c9715c454e864b0da2194a325c64b037a35346b78da502fa1d0c2b887510ae6371c52b86dd256a366c2688b07149d194e3d4864b837a06cc6a645f781c21964243817d109621043d68895156e04322d9c141205513f63f4867e84bf138c527424782fa15c42b9875f17f506e6628828a835706f42048d4c830f12f46d1417d84be06ac329818702fa16cc688848d048e13240dc42478ae633f495a8cf9037a353420483d51a0105f60be8247037a35342b8857302fe00c46d1894f097a35ec1e8920b1af9097e329817d048e06f46a6857304be05fc0188da3129e12f46bd9069256a344a12fc1ab030e15cc2d98cfd09a24ad467c41ab8ca6061c07c8d470356132412f84d11b6d097e3298d47091e06e62b88c950a0a2a320d5c1bd1a9a10246a183d51b6d061e0c38d53035606f46a685f7036712ec8e241ab9a26061e0be81bd1a9a1c7c12f81b882fb1d2c3e18d53037a35340be84bb1ac505f63a587c302fa194c6a384fd091e03e469581bd1a9a1d543a18571035606cc2b9840f030e36dc2048ccd09a2350c325815d1602325227ec5710ae6482c27e47c3837221243a5cd5f1a560a846728031054233941238d23037a35343a5855d129d1d2e1508ce5048e430c6914653837a353422d8d6f096616ca253c6d1062106e60dc8d26883f13ac54642478372091c14b82951abe349c0be86d1037a35342b88ce5097e2cfa0bec1bd1a9a33f420f84bf02fa3332123c273048e43e40dc8d27048e252407c8273037a129c6a6456f92ee25cc276897a848f09cc0dc81bd1a9a34ac1238cef19fa129e80a871f04bf1b442d58693043a2012123c1bd1a9a091c0bf8da3097a34c412f83cd80224442123c41f199a1d0c0de8d4d1b5e1d4436a8d530eaa15c468f840d1a86194c31f9174842325ac16c896e837306f46a682471ade06e425383cd0ae608446a98d4709a24ad469b44a783720bac17882d70e8615c40d58ff114ed0f366a384d119e906e60dc8247894e06f46a6824719ea0b5c3a187510db2363c25e88688373091c4a481bd1a9a35bc16b81b90ae21d441e682d30ade351c67a813909a2086c512456f92920b5c3a881b9079a0b4c2e0936b0b560b44332859d037a35343a581b319ca36bc8759256879b091c4a4903b1a2d091e16b8751037207ac1698247079a06f46a684a70e3e33941488d230cca0a2400d856f097634c43e5825f84be1f0a3e5c24719ca129c0de8d4d05ae0f3438f82911a4619942b784bb0f53344c698456f8e861d4434a8ef90db9129e6af829f19c9091e16b8751037207ac16984a70e861b6416b8751037207ac16982d70e8606ac12344a7837a35347c18daf1a460a3c69541bd837a129c3a185710ea21b7454e4521904e21043d443fb9fea151429b8ad8879b349c672829b1a55097e2b885730b7e0f32103c241047a08b41b441bd837a0fec3e58743094e097c3a886d9233a081c2908d8907a20f546c3840b1b1914863a181ab094e3fc404e84a70ea206e4169825f0a42130427e45218ade148227ec8691a6d081e27e82068a43283409c8cf90ade2834290850505da21de16d8c2089fb097c3a884a7233a1d0c36c8533035606cc2b78d3707a234c4260818521663392103c4a71a4d06f610d81bc840b179c54e41bd8b82079458784a704be1d0c3a885eb1ed21b6421584fd08ae21dc253825f0a661d540de81b90ae21d442b78011002a0ec41038205207e0b447d5823124ad13f62e08b0f09fa17aa587c5ab161d2c460188116961f097c29985870b5a4022583c505181514862b7923d0a4214147fa47598b8217aa290c5710ade283429085051961129e5838759162234c425381eb19ea2c8c6728d5f0a661d2c3a181ab03660f546a1840b0e4235640c292210e022b7a3acc4a70eb21d2c3a18b0e960f129c3ac874b0e862c445ae86730b9225247cf8b0696bb097c2998b23098e116c2d94b239a1e129a588c4a703d60f4467a4b0f8b9225242d58b078da2459a253d2411a6e129c434c3d11a611f0e1e88d36894f490469b84a7249a351c1ea83d91a86354c1ff86d10f8634f2424c6d10f9715c454e47c38ae215bc268850f1952140c653468185520a222fbc3d90ae215cc9058d9a8b6715bc2b890151fc2351a232d259001a1192290c57309d60edc64644a78a421d0c3a585330e42129c2b8856f1abe345c6ac8ce50e0216cc1fd8d3707a234c49258d47206a134465545b39abe356438088690b4a16cc91c8d368b6717dc0ef86808a43357c68b8d590b4a077c38085f70a4216cc69e92391a6e) (ReplayFast.packedGroup 6 0x121c95a846308ca3a6c25a8e9108163a3c07c8e8d1d2a32446fa8e991d26143c014806509a2344c9b1450d82be14849b14465897610247a64005a386255c10e800508ca38542608e9a88cb00144ab821b043a470c24392b50a1a15dc74785791c663bb479f84bd096e077c2dc8f471e8a11947a54579890e10247218e8d1c2a3a5474c81df0b7212dc2328e928aef0ffc748450d800a255c10e8463a56a07ce1ea8e8c800b470c0f984c1256a15dc0028ebb1d8e0ffc65d4005a56a470c0f984bd0aee00147608eb507fe0f547654005a56a470c24381f3096e15dc65880051d663abc360865907fe3ac475c863d19d2208c4834005a38607cc25b8577000a3afc1ff8cd0800b196495a91c3090e255c2bb85791962086c10586c109a20f5400283ff1d9e24146748e57112a491c420850c800b19647238df91d8a33a444a889d11321f1c420879b10fe403c2318005120d15e62058407199915de8e181f3096e130425e8cb1090e4ad42bb840b0af232ec75d45798816346420585791d723ac475986c10c7a17d42d287010cb233a4411860a8af3102c66886590a1e1b04268845f1082225467483d51ca915de8e181f3096e12f44ab821b090e4ad42bc85771bfe37bc6fe8df703be16e42328e028aef07cc2bc91c3096e12f465889570436082c24392b50b0215dc75c8eb30d8217d432c8ce91f4a3ea22bbc39d0aee3b5c72585f50b4a1c040ef85b9117e3f4c43e86570cb61f1c73f876b01d21a022bbc6590a1e019436084d10aee117c7fe884b108a21043c88833112a019c92c867d1cb2394474287050ed63a841548d168b030e7475a8ed31c9a3b74268865903be16e42fa85a50f8a21b42c08cdf0f261f243c6900f000a118a68ccecb07aa3ad268bc325224d15e68e184b7098212f465889570436082c24392b51d763b7c76c8e051ca6143c26885770af132ee1ea8ed08af338140328ee524b2344c2bc41f39962255c10d820b2386121c95a8cbb081610241ff8e231c36383c70e8deb1c4e0e6c01e85b90bea07cc71484b51c4213442878fa91a2615dc2bcc837106a1e4c43e87910f1a3f348078461000b099c00241f38bea077c2438701117e11942d28fd310fa388432b865b0f8e384c0f980f50d0115de28785770af23ea47d3845e9a27209c4209259001a1182625cc4b1a23179c4ee4d09864a08f2682c92909b5340654e85e723163d9c531883b17fa0bb43d74cbba56a32ea658d2b51962399c1ea8e629963255c10d92b5238610241ff8cb099fb1aac9af4cb19c2213042438e3f1c2212dc43785b91cc5312e02b8b55953a010426d44b3885612ca4abc95700b92d46311865092af45b400e91c319aa4ad40208ca9189600fc0218b63003216b404a908516aa32c45d4823d04822a743bc8651126a4e8c3428325270e255c94a84af16a132c666a916d003a470c0a392b518960f341ea8e2c96ab45b495a804119522d54625ccd500ba387c8b6801d238633540a383cc96c7047c62582589147196c7e943b799fa4ad48b680411952017466a92b5114613cc2758a87076e3ac2451d16d008600fc66a85cf1a022a645b18b131962320c6828c670eca0bdc4518813111a3dac656811f176a09747334d05807e4212680c5051416289454f85451a0229dc0ed80db081e3b2a680cfe720ea08361068e4899fb45b400e8cd52386051c02e4a85887a30b42758a84975320ec4e9825d04d610f45d44cf98cd20a2221fc43f16052ff65fe843f20b12ff65fe844917f533d655484f3195933be2798cb099cb17fc1fe47999d861952085c06502be00a404187990215231615588c499bf17d41ce85a50cb23f547e64cd599aa017266bc375230e15ca294c39b0a51174653d8a61144e174451e4c2d89e614145da8c2d16c617446334cd5a2da007401980430036115c6258d730b5a17ac2c6840b01b200645e5823d046a0dd4195875a90df39c47328e6f1c7e39ac73481df08cb16942fa839d0a1e1964437858110661e342324cd187aa3b22294c6590b4a019401485f50a51333675e83d51d5d32ee70f83d51c3532ce2b9872106ea0da2655cecb02be37ea648cdf51d2a057c70a499999221c82313c09526f101662d68627006626641ff8453087202e402c46278c4e4e0a654d165165a2c9a5aacca9087a28842798b549953289c2798b629923156c8e144d789ae439a5c3c4551f612da609680f696b338e470b499989563e024cbc999089210fc4cb84ab16ad26665b48999087a12ac5ac4b5d8c06079c39f874f0b7a279c9114b5b984a105259fc46920a92c9e2d685ec964709340df4b0f864a3de2583d193025a1212580c4bf23b12bee26e812f02352ade01885f694cb01c40df49f5814e186c4af496b849e4e8a4a4c45720dd24de1b983970e7619a46d9417d82fa3bba498c17d1b1524260be8e4e915705f448448a782fa4562434c17d221d21260be89f48f6f05f43db441382fa104a362c17d0d8920160be88a688ff05f423f47e982fa4a1a3e5c17d164d199e0be86668f8705f48aa404b82fa012a39dc17d0e7502b60be80ac8f5b05f4951466982fa19a23d4c17d22c103ce0be80f28ebf05f449b475b82fa402a3aac17d11551d460be8a648e8705f4803465582fa24c2325c17d1f6d17de0be86548b6b05f47d6457382fa1d6a0dfc17d037d)) (q (ReplayFast.packedGroup 6 0x15be8d2856e8a5f0554297462d8486005c318862d08564aea313c5ff0ae5182e36486cf0ae5173698a83df22b5172600f813689af0ba453d404d809a135a2ddc7450eae19322dcc5b91ea60f647a845b987a20f7c7aa45818b9a24b22b8cdd1235514960f58007037e24ac025450d8ee61c8a00dc01b19d9134e3408e1e89a301148bd83a2894f101c3e6446f826e06fa141c2830b39118e3bb907c87d7076c06d43b7853e3a8a1cfc5c904110e6e02291fe871b03a401242dd87b6399a154c03f262d08de11b82a912d2041c4b142a9820204144c0423792e226d407f8984825b490c143812d094d081614f8e7083e73504672410f9f86043a0f1c595050d05861718a568267484452b410982aa14b206ec1a90376036a033c9d705be0bac21e8bd2803b43f412585ee8013023420b800580ea08f2001c0030876007416b84d3256a16b40198005260601747e18d11021e27742ee803d0e9e27e2002c0dd0012000c21d91c3006602549bf8417000a014411e924700ea3732002c09526fe000c21d80330212007416b84d3000a4ad48b6846322d232a401f85bd131e421417385db00cd037600491c3000a03e42638003003a134c95a803301ba00fc099809518960172099c009000610ec26991c30b5a105c11e860b248e16ec8cf82592409037621d8109256a131c06e82d700b6340402b41098082189c02b40dd89b613640db873f0e8e1d3c36385708013000c21d92b5238600cc257840f0012136c0998580801300248e18005003a000c257840f040a10ec95a89dd26f2136c033c1390f5e2a6c2758cf48013103c9bf91c30976000c21d801d05ae134c95a803322da118c00c803f008216ec2de916516c6263c00485ef13ba1b643bd80bd107607cc4cb4009803a0b5c019916d0032134c207937f000610ec23185bd131e16ec2ed885d05cd000e00e82d709a600148e18487256a16b40198003081e102c203808d013a025408780dd096a002403382371f0e3b2c7248e9d1cfa05841558acc80cf3b2c7588ebd1d92395c73e850f24ba3e9c0334009a386103c2058407013a00cc2d682d7011a025408780dd0cca0254004828881bb03e42638ecb01ba08dc767818d0211043e981892b05a61da4085c73f0e9e1942084d0011c923ac476888791cfa16e41cd85a50e02228a06ec6810e4e3b3c74e81610e0e2b7a01ec5e910ba2f6a004c01b23fd000e00e82d709a616b4019823d04824dfc00183ff080a491c5ae8075131e00241929132801308f40019247080a4dfc269800501f2470c2d68033001212d4305919f0b76481412c8d73036a0b72004c00307fe16b411e8b5d248e470c00e82d7006601d4269937f131e481c301840504820d0400280f9098e11bc29284710a46309401285bb0f5a1d6c6b9838d240a0d741db8a6f17b5000e120823d003a134c00291c3090e4ad40f1841719aa082c00191d5161e002414f82911d0d00260048dff1c0637bc6fb8e051bf21a5c6f9400980123b040af803d113a39ec7638a831d8900f6014901f0f36043a004c10b00523a044118edf02722312001d1c303c603e48e18487098e000c14880091da637f47598e4b1d7e39fc0af8029073600f40ef8065064a1994041828b0f2603743c0400981c200246fc8dff1bde37dc6f984d10a1e0c943328461050e212c15487910ed50026070802900123b047238eaf1cf604e40af83250cca042414387a705522bc2004c02901c20e7c032850d1d6a3934740803d03be0c943328785050e1f24154876a8007470c24380031da637f40858ebe800703843e38df91bfe380c6fb850f09a217d42308d13108a1e9c419800900060faa3e3c8230f8e3ad40858eae9047391c726810b8272042a3e3c029104600f40ef802901c20e7c32b865d00121e9c3e387810ed6019415493211cf5208e070800909a2497c3d341e3897612bc2048dfb00523b446668ecf1c923ac4764839d03c51f160ac81be8ed3129c02080568d030a7c7684581a6f2015a066d1eb26260332253cf6705a616f42f441f3950a275a00ec1f3043a33548b6803f0b0242148e1801d028e02542698b63008200643b4821d094e0c2c188823d0d5a1b4c24589990d011da687085808e0b2ea44cb4681843a0c2c1b492c30479160694981f28af31c1c3828f728aef08f4195824088cb217418841f383e6082c66a92b51d1a0f547484463a38616b459385eb0ef22d4425941f388c607cc202840708ca19cc00280f923864dfc11e8075248e15dc4888471098d15de8e1800508ca07cc2038405047a491c33980f90aee14942634577a386118c0f983ff080e101411e92471d2216b4301937f1f1a16742ee89dc88c707cc1ff916d0aee3a4495a8041195216ec02e80bd132e176c27841f383e6119400280f908c63a3c74a8e91081637d46488e99005201942fa91e08a5301947e241f388ca134c00291c3256a12bc207840903e63bb47a18e0b1e7e3d2c2948f4483c701942fa85a503c5119626991c30b5a119420384051d3612d42bc8581047a182e0f392470c0630948cf842b1f1a48142f481af023d16068e184b5256a16f426c85df153915e68e184b5080a101c269916d003200fc5b185770b1a0ff48cf87688aef45b400e8019080a0ffc20391c30b5a2c9c2f587790ca24a5449a8f8d25520172232c0052386) (ReplayFast.packedGroup 6 0x335e0ce805c99a30c149dd412b869604aa480c763120131ce57b92f48fef1ba43fb4767839a1d9a631c4b11bc1095612a8d72967f16146b245118b2a14424a1caf7128524ce57b89328deb1bd459f405980b2000a5c3c44720e504be09790c891bb1bc446e4b5b9a7a4c0a57bd35526052ac62c3848283e3077c0f849fd838644024fcc8fd13f124761aa90428fef1d1c7ad47678c3a1fda36fc74f234d18261318fec85071d9c304414f829e0a0a302c5bb0b2a41222f0c19d260618122edc59516b5134e2698e908b7710541fe84658a9e106a22bc1c312390cc69628b4e841b2ac457b835106a62b6a0ced34d08ae08342dd8377033a06b40d28c7326f1067619885db0dbe06742dd820d02164262168c2d126d624aa198c09506610b3666881e505990cc622b819d26f2083408582d10b760b544fe8464833b115c0ce42c3847a092c11a419d83d208340ce87790ca2193c2f0893504fe188c36f85bb012a08f48b48234833b025422b819c849708f41928240833b067412585bb041a4de4085864f05a627f40de92df20ce426c8a7419d8b7608341bb82c3058a0c44829877d03b640341ab819d0662191c7c28d2a8663083416190530b760c443be81db201a0d5c1628d370c9906760ce823c8473314411c83310fd12bde5f8835515ed2ac658f8c75069e305a555c369128a40ba530c66f25de3de22ddc5bb269905960b28a568b7708742dd498fa6d6263a2ddc095041a4d342dd8d3093e70bd4631445585de0bb454a420d812a4d34106823d26fe177422a92ad08ae27cc08593790ff1115602980510bc617747d98fe308aa309403a83cb0216244423c8d5891fb23f42848ff289af294c5558a6d19ea2ab2220c44109ad0cfe115833e93e733fc106487790ee25264a48a5305b229824a4c2e105da2f5a19ec22f04790a0e98382830679189607881be841b025410644f193e6288a173cf7d21ae3f32106c625049608341738457269a13c43bc8b87121f4ad4333cd131a2106769bc819d0ca1146617b82df14b908369a6820d09e3000c5588d00841b08f49a6903b0c4a115c4a4930902164de43338d71256a491c28c84e1041a13c2333c23d269a40ec8299309240a180c22b862526fe1de42f08cd7121e199c6bacf3b07a23cfa6b8cfe3004e3972106c6670419346602d80451a3135be6b78d7117e20d2461e4d71a4f60d3c5f34d6f95ee49ec5764d5386120da2312cd530c4935b64ae8d409ad73294622834718bd358e5e38b85178a2dec0c08b909abf29ec2798c669627283c2798b129a8745a46a14c41941e13fc5854283845a0a0c19d4bf797ee2f7a18dc31b1881356649484dc8c0b24d43024d53843a4d326a6c053122224a407984e09a8f1dd46bf864d0c46162495d4d43a74608f26a0c071046934f604a937e8cd719ac2664625861e115c3124d37833a08f2312cbab156231448b4864f00061b442f086cb1a6e1d2449a80950c4a252494a8519061619c49d482409a6f1de43284ab18ef22e1a3aacab10ae516ee0fa90528ae3179c50a87750b76468c6bf85710eaa1622698c45726f206f408582d29a57036406881be918b23142b94d278ef235fa691ce7907a2456a68dcd1b1a450836748820d1ccd32c63e191dc96a31d2439247658e8e2d42333c3db07aa3ce22ffd299191e464c1e2451f8ae621a4333851f0bfd1c2e3b2870b216a458a5dbd123096a2caa295c1550a5501de0d6807712550ce619e814f19f20ce25a7c377125600940df80f105a92d162e481be968713bc53a4a97951e2a4429b8a96944f289c5a782e1168927ce5a682e1168511be3ad846e8b332edc4f983d50b310be60168dea85e735b417c82eb05e629fa17cc2f914ad0bf60978cb085f30bf417c8a4893fb18a44fe4cd793ce335a691cf2707a23c7a68fc375037d346e1ed83d51e392c6629a8b189a3345a44fc407380e605541fe46b9925224ac35c4d019a02000a2ffc5ff0df5345e01c8f9d097a105a689c3d507b63a92688d2bd1d4d34068228058966f4aec3264a2b966e13ac59c42bd857a3ba250fca19143e0bbc515466b8cd6132235cc5bd0d7104de355813699ff179c9a64cf58302298266fc02d1c2133561f08f22930f072c4c34cd18d020b42256c07508311176256845c999b3f1c8fc46058c0a167265dc027277132c623684da995328f49e78bc498e71d6c9ac498d8b52263477247cb8b561c543e54501947a14045e24c4b8f86199c2644ba98a0a13fc6024b63a57e3f9237bc6f30dee29ba5aec753036e137a5a8c60519fd2c9e3a981b70ff12c362758a7695e34c049824a85a63e2902541c7750c99172600c85c8923b03fc48e4a299f8e43c24d9c3f30f9923ee39e88fa93632c345148a929333406c7dd499782fa0f2a06bc1d70309033e06b80cf037d006e00c801a92af3b0c24c49079d3639cc14c8e14920b093416a48ef831a375243bcbf110ee29ea00dc0110035231647786b30b3922fe52982e917ad228e4d9896905c226c243ccea707c23aa2042c0851d4a0f64754408587be0212436c56510bb29d462d84ef18bd15962b284fb09d2319a26bcc2109ae31ca411ca570a0e30123e4ca5714b245f45ee47c793b6110c4f247a78ee63e5a3c2c519248d1dae07990388d6b156c20c46b1a2a6491a34bc93107911a0635a86b10b39))))) (q (q (q (q (ReplayFast.packedGroup 6 0xba478443fd99ea06e2102c2051cb90bc652b85d720e106e626481b904963de20dcc2bb026502b6216916b096210642fd83fc80cf0dcc1c483570f89007602e92a901ba02b40198db719ae019c056801d00ba4de40dc85bb062a18144ea805913a21ac459683af13ce126417846b193a22cb42b245bb8066275402c922d251110fe44492ba815b02b402e8fe903720fac055843e87af1414602425d84ba09ac1308b70815b335c0dc8067004e106c056828105ae0c5402e9379165a18148b485bb095618bc1f793710f5e4afa0dec7730dad02b60338027003a35d4188805d26f206e41858377015a1b2c36985fb00ce009c8928cd7037a45a42dd41bd804e454c1f981bc815b36bc033ce67003b017495480dd003a00cc6db805d003a275402c80ad00ce12ac3a787410dba34c2033c05d017a00740dc840500120f5c033801d0066275402c80ad19ae4bcc38243d7803a275402c80ad1a61019e00e89d500b202b402e83d700ce1ac425592f30501019e1eb805d26f24aa406e801d006602b46db803313aa016466b922d00cd0f5e00e89d500b202b41eb486986e62c440ec886920592cd611e824106ba4812382cc5119da1c12544cbeb149a0bdc59a44438522396a033c443050100760568067003a36bc0338a890d620172544c067015a335c02e90fd0bde017403380ad21fa335c5fe843d048a0bd46884067815a335c02e80671512009c25585990e9e1d0496d938295130f6c73047af885616242b1406780ba019c8b4802726f2335c3d78b2d0b3221742ddc5bb0ac91ebe66b8db48c0b180c11e45198a3208f2033c05d26f202b466b86051a36019c8bd8cc68c0b02b41ed8f00888743647b38442887f08f43018596815b10fc02e80ad175631444a2803306e64de495481db11ea45a43af81b919ae2ff4302877b060a1ebc4c885990da20f6c8ad47af92aa1eba302c839087f01740568bab18a22514019837326f24aa40ed88f522d21d7c66b8bfd087a026421f80ff1512009c6d98b2d0c0a1b442cc4a8987b638aa313d37d0f8517ee2fd862693230dcc67c82851b4a0a22060c361018121a60b889088d6302c41f5451f93222cec2278b38815b0c4418586ad19ae02b402e8bab22d2314442e92a926f20bcc28f80270d62454c0dec1bd1b451ac61858027224a01641888c5122d21b4430285648a3f02b428f80591a35147e02e81b9015a0c44368916906161ab45d58c5125524de417986d306ee1aec4ea92ab16ca2cac434841b0ab6147c12589e109e32ec46bf40ad86220c2c35681b9015a009c02e8c51255236bc202803300b64b1411e824b226a1ac490240ad86220c2c356837700ba2eac8b48c5125524de417984f10066016c9628d8b00ba4de4954803300b602b44ea8cd715124aec2554a8997fa10f421f80ff1c211ebe0229291241621a4595443d8f5e2a2421e8aa885e70ddc1794bb19a6e00b40158dec96fb16342cb4205840a38425b1c2a11ce12d4e0eb8fd0852f0a5c73e4a2794aa0984516425d97e609745be4a1f93aa0162033c83b00ce110a179cd0f144e0b52140c2f3143e0a04582c2fb26c90a069ca8b528373017406e84150372076c01992a91b3506e65d8841513aa016414081b885e3335c11e824116c6274a140c77304820a0420b871f0db64aec17842818e2a28820dcc05d26f22ec420a89d5165a016420b8b0503720c2c36d90d90976139a0dcc24126fe00cc9bc86ad05aa0a0412581b896c7426c555c22506d10a0616a827f05022aaa582cdad0829289681d830b16c5274e4e984eb0a0a28946bd8a76944f00c4582894e89e313c466a8f1e89e30f6c1ef8f2a8887298c2788443144d371e0758b109b871a2432a4db783b6366e3ad805a976336dc6cd8bb09b6f36b45d8ccd7176236d60138db38bde1662109c9d127720c3c1094daf804e16625d8cbb11b3636b45d8ccd70bde36bc4e88e6107b62ec26d7cdd70b3136963c5937c99a31dec3568cd09b470b0c16a4d9f84960a2a6cdc9d500b233d44e8830f21b1363e3d887309b1b18042fe860a9b17092c92142f18e760c2a175c2eb05e229d26bfcfd91afe0aee15d8e109b13362479e83d11e8136261ec83df1e71361e5ae88c49a0308a468045db8b1a16142ed42df85be0b921ebcf071e120f5c781485d8b1a16142f545658aca21724ebd35720911cde02e80bd1c0e3c04015873707a23c0a39bce071e164ad439b841d22363c124a0c04509a225041e3401d803a017216fc86d09ce275c17b82df09c6297a2b2c4870aca139c1358b299b0e2ca45544d8789d2442a6c1c5731fca122a509c58727052176590885d04d6139a4d1c9a314250be601582f89b030f4475c4335846a0dd42b983351a5535fe73083ad1ce2485c72d4d7d87b2398a5a5c045084d2d0673683df1cc128863a3873d0da925164a283ea8f0b1d3c3a4867112b1146620a8785083513c65108b4105c22d2a172c4f10a3230741728a748ba313dc27f85d0960b075c3af443f960a10fc58d431595ee0c526bdc25d147135e60f380f523da08ac0124d73a5f2384233ac67525ee12947984d71889e412a62bcc571e121afc7864d6592b210da69ec93904b134de70480291c5534c66d68d13a1b22742688cf0107be3c2212bd1b7008646d405782569a0307fc2ce4cff88a60c5a67ac9d52771) (ReplayFast.packedGroup 6 0x2eac8b48c51245a034406c82e90ebe2c4408d817302e2052c1ca873f0ef60c3c19892571ef2130a013c0ad006206e4013801d19ae0c5402d805922da01748b48c51245a0f3406c811b179613040b8875f2376084a02dc0ad00620074194922d00b6010466b85ef03720c5402e80d101b245a43298c5116221ea492a820f1ece046c0138b2d13a628943468d3c841f0c2c365833082eb18b47f240ad8372009c00e8cd7015a0164019916d245a017402080d902ea0dcc3ad8257047e0ecc2d782390ef6475c1ca93a1165a083a12bc0ad00ba05d4019922d0372009c02c90fd042508fe0ba801d015a017406c82390ef60e548b683730eb6475c9d080410372009c596803f22d22eac019922d00b2335c10785af0d0a1b2469e83571a860b92107d2bb1fca083c8b98a2a841f083c1788a2704c214145bd4239815a00cc9168239037105d605681b9004e01640ba83b30b0e16bc11f86db04ad08fe00e916d008231448b48bab00ba00cc9168311047e0c2a0bac0ad00ba335c8b681b9008200cc916802700b205d486c82571ece2cb49798fe5185a285a12bc033245a08e60138059042505d600e80ad00ba45b40dc8bcb01b200fc0208c5122d22eac019922d004e016418891bd06161d6c356823f09320cc4342866f02ea131a056c0ad003a017406881b919ae08e412b825d065240ec36686530da216ac5d592b71a7a104a12bc01d065e02b402e845b0372437c06c82390ef60e541ab8f7519ae09743298c510512009c12b8d23237e2ea45134257815a3144144801d00ba06e4013843b04ae088469182a3180a13fc529445b84ba335c197903b047202b402e81b906162894209c5d113450cbe12e8239015a007402e80d901a206e466b86db14424aec18583730ef61b543a886a70d563f943b588c309ce0bcc13081ed175e13bc5d6420fa62a083c720425d847202b402e81b9004e335c8eb91250ac908e641c80ad865e007402e80d10372335c05690fd062a08e412e868d0d0a0ca481d86cd0d8e4e0c8b48d3d08b60dd4172c23d1b062f2a12ec239065e017405690fd0372009c66b82e50826097222dc85d213d104e264818d1a450b9611c82e5065e02b402e90fd14490b9619780ad0db508e666b832f00ba02b400e80d901a20ddc40282e50d1a0ca43668da10bd64e0c94087ad0472490a194c1b9004e021211cc32904710b9602e832f19ae00740dc80ad01b2034440280270db64494329904882eb0c9c0ba8368815b0cbc02e81b9004e007466b846f06e6475c3bd845322d231444c880ad10ba1b443658413099a45ac2ae855b0b2e133429984c908b6007402e80d9065e1dec1ca91d70372009c21d825704420d5c1518d23181e305c56d8be70282202c28a42a38a0a348c52c8a030aa2291a056c05d065e11bc8eb81b90ef631448b48bab06e6009c056938b05ca0dcc15142e5a5760b92056c01d22d2114c3bd83730372009c35580ad224511be66b832f06160ddc0dc8027224a314404284138da219ac8248a130e85097612e911687bb3634215432f953a06e4013912518a20cbc00e8cd70bde017420983dd256e0d5c39f828522d61364229823d248e106425891db0265104e0dc8cd70bde0cbc01382811b110ff61b0818a866b132426680f30a9e1212197c30f197606e2179cb2916410a8e34586850d9e1b2411e82411b1a0e241ab842b0b2e104c31686fb0d520a8c59142f1982629542778c0c85cb312c82442df847a2aac12041b9a2d201740dc8bab18a20b7c17282e996220f740bf886885cb06e40188c510236016c02282df05ca0bc402c82e885e31b6c260896085cb0b7c0dc803100b6011466b85ef05023c241ec8f0285bf06e46288b11003a017406c803100b62eac16f83730eb605c41ca873f0ef6346216fc1b918a22c4400e805d0062016c0208bab06220c2c35682f302e22f2a0dcc1b913aa0164143cd7d1cd906e602e801d1756114c17282f10372034466b828721fa0cbc19a896110ba16ac36693830bd6163c77c83fd0c96361c16f8d6887fb1c4c3768ce508310cd695a8b40865f314466b83770d5a25044b085ab0d9a4e0c3258da10f860b3c77c86ef05150a1e02e801d08a60b9417881b901b21b3c368828706160dcc1ca8961008a109c7eb86970f861c5434c42e585e206e402e801d08a60cbc00e89e1066a43f436d82e50e6d0cd64f0832f18a21aec00e80d901a20c2c1b9877b072a0cd423793a109e10cd64f086bb07f90cbe8eb801d13c20cd4905832f040a2a2472e432f93c20ddc62886bb003a335c4b086d309e20b14695823d065e0a2c50987e887fb1aac36a92b509e20634216425784ae4aca1ebc3d714990a1e143833586ee04d47dd82bd14c234aa11fc0d901a20ddc35683311a5645dc145832f047d0bc60dc805d003a335c5d58c511682217417886d10b561b34363842b1b4238349c18fe508a60ff4268938b066a08f2268cd8b25010ff68b281b701590bc65a08c51090e06e435d805d003a114c27892b50a22275c892828885d339841e88e62850f482c4b041b9907206e414389d522da12d45aa4287850e0c3c66b85ef12c23e3c6894287803a335c2f7805d08a6258400e805d01a213444a092ad16fa0c42078c0f101da347c14341b999ae17bc0dc8033245a0ff4187820521b2295c1788a19165e)) (q (ReplayFast.packedGroup 6 0x114c11e82272756000c20c92b513da251c35a855d0a9e1bec38c828d0b562ae43bf8d86851b0a346918132980f4ee45ed4ab9a1be418a297c52f090519b63a4874d065a19b47f2928115712d463a08b5088c70d8c2314bf78c8e192c6584bf5833a4c0c6a343bd877a137a07bc1af01ed17fe64785fe8c7f1cfc88641cf839e294c0e68bf08c6b08f40ce824b0456089477386351b05084e31f8212939b422c2e1c5c31399073e0e781d514912fce355926a97b34ee41864bb9898e10242644bb18c7e3dda476c8ed18e92d8e5b18ca08ac313fc27b9178831315840c443eb864a2c32055c3eb0156165a5d6ced51e252eae38f8b6497533c441e88f0e96fb1b6c83d8698879724c41e54b75a60e16c41234a258e3a28925b2cb3508311436377850c94332fac50c8c0696c74f2462f4b5996b230124c6c98d1d552d662248c0696ab1ea42704b5385b20bbc61b416182c22f6233ecec3233916862d0867c968b16842cf8ee483c7092c0f182c28cfb1afc33e40f7836a03dc4a0470983861c2259fc01f08da3562477d12511dd2cee6028fc914992ca60fa9118838307040c28710964705c408b4b219c3e0a4473e4af58ace15ac2b68c82829f007c0a78234957308d46a0806f168927fe5458b1514ad039608d91cf01c91f1e55c84fb13fd14ee57a8349187514d63e38535182e14ec607416f836205ba58fd15105390ff604e83fc8bab1db42ea4b19897e4d42589c09116a524ee2c98d26926f2bdc59f438d83d20e32087c10f0c9d04b6332812c91571dec49b47658e9e1d923e5c71b0f9514960f2852482df068c0b7480b889a24ea385c3510e150ca6901832910151f1e4558c04888b32043e3844f0889045608a81130049039607284e08e0b073c38241fda28a07f43a7898e938f099c4e343b79626295a14ecb19053a0edc70b429d853a0a6c7144b199d123a6c1508e148f531cfc3d44b159d223b4414e8e9c95172a2c36086c31ee12c4e17a82fb14592c36013828492331dbc1c389191022066c6c747cd8f9a10cc31783ca95db19bc07a8aec960f09bc99740479f1e1ca40234aed928225643e64aaf9c3e00a46fd4aab861a3eec54e424f83ee093a54bc0eb1a092a5610e801c94ff080c2dc4a7382f205c43ad4a65802a4b92530c357029d07c603281f094bf250421b49b994be26e42258c1294bf113422489b68f7f089c3df49b3804a25044d94a2b92a215bc1339174944f170c2fc406d928201b42194a2587161dfa50cc26516e9276605d91f893ab29544b48267145917fe77485fe82d705ac4ec471793aa062a05dd0610e2d02de84480b701760f1a38bc71722f6160c97043fd8aba0ff24a8cca9265632a49e78bb88f8b280c2838ada8f7f1efc129424f849e25420b6c7c5069205b250bc61d16f5284e523850717cd208e41181ec94172a4c4b8826f14e9278633186650d0a4f2a4ebc58f1fc22c1a4eac11b01ce06224e9cbf104de304a329c1150ca5268e6038cc517d5022e04580970049265e8788fbb23f126465f58c3906922bca476d3c7197d1c5e830917b12663e441294183834e060a199c1eb000d0b1e16282c7066623b40df431b9eb20d0c1a88a7284072644557871706350806589850509d6282a023cc8f0402080c023843893231c5c5fb8aae92930ef48924941816a380212fc4fb04bd0a5e14b8e9c91f3004c8ef469ba24e1a6c336915e8ecf2fc45eb8b7b14a61d9c6094333837e0ccc23748f392560b52455cc090a6e300a434d03118ca0d0c62345358a6a150460848058e7e201242eca4714b20d1c524480b963e14ec58b48058e8e1d3c46247e985d221e23e2cb1f06962bb214bc2971da11ebe60b8adb069a2f9a3d4c7470e9e1d4c46240f181e20a22391cca5185632546228de519350bd65b88ba305ea28ca2f8c5f1235a16722d9c7710b65091e496872282fb05f40df8247016a00923b5c06f14c9189620d862508291d7e54a8a7505de29323acc3cb132e00640ac42118422228a3a8c02b23e51d0e8f4844b088101de0da80768e6f069c5fa81848e1307144bb470583a607244b146d39abe141458646cb92921d2c28284eb0d630b6452f46a98d0e1a3c2ce4681851a47b4611466b845a1672330cb39167a2ad42a88b308ca7044c4a842558c520952316c5ad238d18961f785628a6312fc298864a8c03180437d42d3a2f60b4a302c4c124a517ae2df84388baf079c4558564878b15cc3d6863485a7325c1e292990b8e0b4a2e8cd1708290b3e34082ce8b7716b43ac45818bfa180432545658d9a1b1c32a87c31df114c633087131df113b62768a588a2b16b470644ed8a0a305a268c2931cb511be013828a88b71dec58a4413992e0cc6144818d21a90cbe4ac8430865314f42a08b18864f2f9c1a38c16862b3dec18a849f11e50c567bd88f91c6d0a8e36787c3054508fe54b84ef047d0bc62828a4c85d30f7c76642e58fb249b42c042a38df6182a130c2c5064e06fa12ec70916b1095e53b84ed14fd08fe64c85371925007600e809500b905560aa853084731ab45a742138c723cba107c7530e8a1b520dcc0f31a0905ce1028c5714ad02b61bb8027225d016e2c1905e80b32d8c708402781da189200ec01d015a009c1b9805922da01745d5916918a20f3406c875f02e2090202cc02706e602b4018801d00ba) (ReplayFast.packedGroup 6 0x27b435582d3048a014c028809508764de400291c50766160c11e92ad09c203946bc93cc8157007410b82d3048a025421d937913da11b41d985830b0a4ab426f874f1fca02ac186446d93da0074029824511fa0144186843b012a4de44a2846d0a3123f604a843b26f23f0459688fc85a70074028809508764de44f682d30a33137426d85c707910b4e04a843b0a31091600e89f305a60c1c0ce82450a1210f24f9d12513db067421e84f32462112464249e18e320e324cbc0cb0f4a3cd21e0c62f08620f0418b91ff2709260e88c85cb22a5256e002928292973e344a549478486265a42ec45100050c6e18d885c921f2edc186490390f6221c2d04185835e069c0c248f792522d522f5d3690bd617a246ec95b1941224e57c8b0713050bd603c82f500451b56105801c85eb007417a88dd11261d143a9821d0da9237644991c905eb20e40db8753096e0bd2365c6cb0da5224e03c90e50045207e368830c8a2f482411a4333800a0ccc6954145828a145a199c33307f10b1e20482c72341202e8ff804307f112064778480900b128c24d8e2e8633027418c469b93ca41d44e7433782961a6c19b47db816e454a073c0e716451ef69cc8b9881e319a4078475f81d2240c89346fb8ef60c1496646df80f2090235cc80509b116ee10c85ba8d63035411e46a780061b7c86793030062299452f469184360072336c7db115118f635681bc8c6b001402e4177842e00720b7c3cd007e00440b781770eb5016602c8e5e88ab1b941a68e44876f09bc694880085eb137454e42ef876e0bd417782ed14810bee3af82fb08aa27ca17dca5705f62faa2f8c9392745091e98387730bbe179412343878d220e1a2e4c68314dd164639f91e28a4f1a0c3f5447f833a4c0c50d8f6488f70be41d64479903e0eb21fcc21f00390f163be905c858f049400e41738db605ca078c2c701e10dfe0c6919f22650cb688c9036856f07ac00381e51b8504de39d813684b7086c88c42398d5a43da0f9c26b05ee0e1a0e7c0a50c3a099c40541c1961e3ba20dcc5fb0789064618a867a827745348634005812a08f400e8053000a179409d800308a602c48e18051043a079c04a937903224aac21b8d650d0a4afa0c8c12f197a25644d9413b839e07040c8813b0c7a06e406c80d101aa10ec00e80050bca177c11e937f1796114c0f9840104720dd4112832d02a608b44888a6f01e60dfa11cc23d0442462c11c8a6918320b6c5ef42398a660d040ce8a632432217c3ff90a30472155460f8a7905b62fba11cc3690aba155c27b8c5c839f064400e80052316086c10e8c970da507060c8863d003a001410d821d003a462c0e786d2832304ec31e81b901b2034406a843b003a001410d85cf033a064412d88f7155208f45e582390682070451e425b832218f40ce82ed182618f41768191027606e406c80d101aa10ec00e80050436173c11e937f17960d040e08b7b0473462c0288053044e08e443b41c184ca1ef42c84191832206e406c80d1003a001410d805100a6173c12d82b7047214141fc81c109d628e411392b287f3067437d425b8322067412d85050df50e063588a4e84b7173c00e81b90276070400b845301a2035421d80050bca462c2ef821d047a2f2c0f985332432218444d825b128629bc11683810cfa149a1c0c4f70701096e00e81b901aa08f40c884f7002e114c00285e50bbe08742ca825b0b9201c41138d2b0e8a12cc1c0c505146d096e00e821d043606e406a823d000a064406c8bcb0b2a19b42ef85e503e61004299825b01a2244446e83811fca08d41bf837508e611fa1c0c4f70e824afc25986730b124a2c950905086ff00143538595037200745e580d5047a177c10d82c31ada08d433883750d9a18d20f9c05100a6106403a8c25248e24440f9847b0211070621d81c104b70d045e541918372114c00286ab003a086c10e8c970c7a06e406a843b2316173c95a887704b608f49bf8bcb03220d0448781c1145e0b64516425b803a462c2828876838309942c8889320f1064606c80d106f2089c6a6413b8c7a06e421d801d000a462c10d821d0b9e06740c88453038204ec0e6837f07022aa454386b90c8a224441e906d039e2a6209dc1c1003a00148c5863d027629ea0e7cc9710ed07060dc801d000a462c229825b0e22049406c80d101aa014c0ea86d3003a4ad459685df19fa03bc5ae825b0d564d4c38885e50be2073c4778947083207041fc847901c9251e2ae86c521a2348a487c19d14c51bee2758a9a8d73185c30e861b1fca114c51a463d8372114c00e821d256a3a341e88e8a88f3108453741b9921e0254058801d000a0874954937901ba036c0eb81b90c7a4afc00e80050372008425592ab0d7211e486a46b9862e0fc4537463d8042179436386cd0c7a0c5c3e185fb14dd18f601089e112b10a3611e806b04560da20dcc01d00a2014c0dc937f004906e61f98414800b06e414680890c7a001420a463d833a000c2d680b126150a360ce89ed003a014c02880250372086c10e8a9d1072325c17e92b524d22f6c72e8e991d2218f457841b9833a27b46c88947003a014402980d508a64ad411e81b900e601d49038d2b0d7227e20dcca9d003a114c95a80d901a206744f6805100a60a340128b2703710a3641c801f003a086c10e8c97033a364406a80d102a6))) (q (q (ReplayFast.packedGroup 6 0x15ac97843a7893a35721d0c0650ada15a493385690ace49e2129c82102be4b220f7c3e7105e45fa0dfc505083d06c64348beb17c60d1c6044189939226fc4f489e50a8a0e8206bd0230ca102de16b90ae815f19e407f8e2881232a441d38b0a8027004c00e408781ae297416c8a4c802706c445780af002e20e4009809103ae0014092805302ee06fc36d91c5010e24a405b808481af0bb41708bd4812322bc0098839114e0dec0bb8091000a11ec36d4091812a0b7a009c839115e229c1bd8017002602bc12982251fca18c43a48937012212641b490e0812302bc1298fe5012a001495d81ef0481004e45780af04a608947f2874f0026229c00b81d70122049481786c5037e014c47a80d7087624a40c48533094e0b5c7f38c051c761c8a253c0af1fca129c12948f580a2014c5a748af946e14145d748a7914e22bc462d18b003922be6518a74914f317c452c50514e90d7e1af8aa51c5121d6975821e90af3e4c190813f16110cd607f8e16800f001c19a4849800e29ca3b5c0070ed51ae600386b88373001c0dc43cb800e0f2a078c00701e109860038260903f001c5fb43eb800e0faa1eec00707b91fe60038b0c8eb3001c3ac417d800e05f2151c00705451596003856488df001c23745d7800e175a2c0c0070b01009e00380268fe7001c6c645fb800e17ea313c0070c4d1f2e0038d2a8f87001c46247bf800e1f2a3dcc0071895033e00380ce8d2f001c34b460b800e182a3ccc0070f311ede0038ab68f6b001c49847ad800e24223adc007114d1d5e00388488eab001c3db46c5800e1b123a9c0070f85012e003804a8e9b001c47a4745800e1eb2334c0070cd103ce00380f28de7001c45746df800e1d6a32ac0070ca9192e003892e8bef001c32545b5800e17da2c5c0070b6915ce0038572837f001c0df44e589ca13fc2798c9489cb2a642728a908a7b450c234885686530ca485f853d193e151464d45318a8a07248628ff902d112ce0e580ca87330fbc394401380260e62253c19d0c662bbc002821e8583204440687f50ffe1ed4160437390c23fdc42f87ff06e605a223dc6890d060392056c0af15ee43d40fa80ad044e24421dcc6dd0bca12ca1ccc01f0f7d0df626991e5266506ae2a281aa86f31aac8a1437786061cd21bad1a3000e1dd43aa864c85a3005413e82d086e7427485d4333a74e2dc20f7c22503dd0a6e25084a31c510a3e0748b00847f0ebc261420f880e09020a7d3070b3a08d4379814e837700e44a741b7851e0a6c70941b18682438206ece271c2218ec712408fa2e221d450740238dfa41d42a0823e800f008c00381eb0eae06ec00e808f01ba06c410f92d90352000a0d8c0dd011e00741b980230eae06ec1bb830d23564b6422c81a987fe10e206ec08f08a61d4c0db81a9003a0144047802301aa001401980dd0e9a0dd41b987f90812083c236937f0482130404983688353023c0db81b10666008c002837301ba1d141bb890f2415023e00e80dd037606a43a9837900a2036c002837d0156374c1ec8db11f82482c48c808e86fb008c3ab81bb094d0de668e837306f21d5c3a286510fe5037600e837d00460ecc2c58585238a1d341ba87570e8a1d4c1bc8373012a438406e823d081208d465988f9145d0df601183b30b0a47141b983790e9a0dd43ab87450ea63f0c11a823d0476103c04e8cb285eb087450f402380460f7c696402385ea1b7c01142f59a9e0bd468e802300f200141ba837706f20dcc11e9205073222943dc837d242608741dc437d800a263423d837d1a5911ee0118079082a34b423d881b1aaa34e44138fa308b10e6666b863706f20dd40118079047a4814696802b0bce0e6429884870d2a0df2298d11d1aa90e6631b837906ea008c03c823d240a34b40158a091aaa34e41be91f485eb353c68e82f5073214cc1ba837913350ee60038d21055634921ccc2f5199234b4298920d05ea0e6400381df06ea0de41b9898d1a9205fc1b4823d0dfa48146ad8d211aaa34e432d85f517a23f4c20e83b9256a34ca298d20d0eae14c46a48d2d004600ac17a837706e62c64690881f000e34941558d2d06ea0ddc1bc8373000a1ee431b8d55047a47d49028d389633126c6964b11813a4ce2576c00500ad2ae658888f902fe130a517c091024a035a4ffd023092927ce4a0843293db1ea46ac4945a0d60b52124c61d04910516373814482df0bd40b745f183ce17c20f9c1cd03e5246600a8b3e8a632e0c29846b3860e00721dec6b307791c260e48708821f067408748fd84d624622b2c5ab0ac9019e1b08066825b16ac0964769800a1da2036c02f00d90ce61ba83389157079c45546af83d22bb22f5c1e71ad9175e2d585d68a6314c458c45b983ce34022c4c1a701322502060c557013a0302270c3ef19fd12662c487d888db1a2c3ec436785ae04f20c4c1d7012204941b3818888434c1c163439f8b5a217400183ff0bd50cfe36d89fe85a7079c8cf92050a55097600285b8848b471436d4147a2f60fe2055c0ab05a6091400e8051012a10ec9bc80dd13da00141fc917b028e137c3558838828f0ebc26f873f0e8e1abc1cf80e5815e250a055c2d3048a0074029819d012a10ec9bc92a913da001447e80ab0d562ff40728147025e10845db89110512045c24c873d0d9e0cfc6a9825c81cb067400e80ab17fa) (ReplayFast.packedGroup 6 0x222a015c5690ace04642b68c8701de332c1d0802b02221ce43978451196a19043288d3a823303bc665802d0ce60444399856d0332064c0cf872f0ace046429984010a9e15540f786a3035a054463f8ca504a63114229845102ba279438688b5115a1e8c3ff83230442418446e80ca835b07bc08c854f01de10040c08ccb074200ac2b38b0b035a119c24b8dc483df04642a780ef080206041d0856703de11f458541ef805a04642aa854f01de10042998ccb074200ac33981110e721ccc397856702a218c465284511942094c0ae870d1166223469d865103de168c320425381ce332c1d0802b19f61944686415181ce338c25183a08233046431b818101ce03bc1d08ccb0ada15a42b5856708a22c0c249815104a640943a8881b0afe210422f8d0302be3772129c1510ada159c0c0811901de1144581849302c618dc07383a1005a19cc399819903261cbc1298c8d267e151c24b8ddc84a7467c2b68567005a1bf43088bfb203a21f40838ceb1082038c681415187420ea408c856d01de11442b38181160610640b18af501ce00b4291863108d204740a88c8d0eea0d745fd8f79103e310c0838ceb20ba342c13a83a5184e33dc35b813527a617fa0a8c56d0ace060458187330332064c39784748233126c05e818101de332c1d0802b075215b42b384531606322454384930832169c1fb849d191a267486f8c5504a615b42b38181160624fc399919f0232310c0a8864304d624445ab449d8ada159c0c08b0302c6039c1d083a9005a19cc39981990e5e27f431884c518fd126e077845907420ea41f7841882c7039c665815d02c6341a249c0e7199634340af8de6830303bc0ad83a10ad2159c0c084010aae157464d847d894606b60738ccb074200ac2338cfa830303bc0c080e707420ea42b48567252e106421283ef09262cb49694181830215a42b3856d190e2bd407380ef07420ea420081ad08d213120d6c5670ada039c0c080ef08020e8463f81ad0936341a0d6c5670ada31fc543810517f506062b485670ada321c1d083a908f9039e0c080e707420ea40d6805f08fb155c20c4475923a2fea0d6c0e70c0a00b20c0c0e7005a18146ef40e78ace06042b680e718fe15b42b39336830300b40c083ef23810606077842508fa124c07385690ace136421684db0e8e06b429693811935039e23e80ef005a15a42b384b90926039c212842d09b2136c3a381ad0a5a4b4a073c47d005a12e42498fbb0ada15a42b38c27190e24fc8cf86f51886060435c87a9093a03bc01684b908ea124c2b68567127e32242b48c871f76309c1d08d95117211642538c5503b60e5401880e718f5129e2b68567150e0b8425382651fca2e9a253c1110e72064c1ef90fa88eb11d4249d30f263111d60ce9303005a12e423e80ef0ada15a42b38451190e1bd424985ab08ea16fc35c44938ace15b40778451005a12e423e8569190e467c62186f51f76309c0ce930303021ea47b2853c830300b42b685670d1a1a3c5fd8c8b0302323223ec40101dd094e27f863081df03bc46d83a107be0f4446a87ed000a4b2a077cccb074200ac2b48567119203bc46984a904a6223a077c3a101de0f9e1ef88d4874b0f4c1d040ef8742128c01685ab074a21cc2588ccb074223242d386630ada15a40f788c71aee11f401080ef18fa0fc43d4859d0b7e137a1f2c3df07410e9666583a1092e49dc3c68821204a23221d0cccb005a34bc87283a50742236c8e2802d0ad2159c24384bb096a234c93e8872874300b4872840907fe35448e291d5090e0f9c1d083e51a190f9e2b485671b9233ec93e8dc487430f9c2fa8835104e1e3443e91e719ce0e8493b8ddc87cb379c1d08dca874b00b469783e50b5e439466583ff080a236c46c88d31192057c24984a7074a17a42f785bf0b82082c3f688d1083e20b43c8879d201e099c04044a7805a15a42b585670d761b44466849f0272152c285884d10a9124e1ff88c9080a234c31b83a517da287a1d2c02d0b5e15a42b383a50a96153424384930dfa47c443943a5805a16bc42988591082220423d861110e61bf41d243e59a5e332c69d802d21ca0f9446d8409094d0f96016856d0a9210241f28487096a0e846ee9277108a20cc69f8de68a9300b48e2802d090e12ec1d088d28a5300a429444a799c6352c24f83a0893b1cf429e447b892649da233c3e71f7247da071c65d01c6119a1f2d1c5005b1274016847b07ca33744658d5d08120ffc66c926319a51276016847b07ca232c6ae8409093a33621f2c02d0816232a1d3c3e51b3900b625388cb08f635740168ccf1b56369c1d3926308f3100c6ce43a7805a129c1d38da6805b357425084a71a9621a42a48d5d005a11e441788a71bd21a446b3802f11ea36fc20f87831ec523d641790ce914f00bc6ae802d08f20f4c8678dbe8a9320bc6ae8d5719c61524898922910a6011468a8783083e34d2434c47b199520be417809508f600141ef8cda88f316a423c8548905f232c23d80d5199d1c8e0ce801304862d8a328d25107c9129e465847b081a332a23dc8cb1aba355c23d84a7005616941d6882110b2152432884011a9519462d281ef1a75129e2538d2f07fe34ea318c56d0ace2bd42348c7e894f11ec6ae8d571a5e10242b68d3f106a21642a48d4a88f70e9c6a58d5d09421024697441f8ada)) (q (ReplayFast.packedGroup 6 0x2d2c06a80d11d8a096470183e7073a00a403280f123160c1c0a48e85278a037c8fe8767112a22742828781203e00020a4c18d177103c64ad8ee125b20f8476783e701a203645a586bf00660fb444f91fd1d0a07a4013802514ae0a840788ea107160c34162826107561f2c379858f197a05243ac43ed92b63b841f08ecf07fe3b1496c80d51c06019401480bd0a25038e21480e287cf0ecc96c8583255a0f0e22983e11d9d084e1098f2c8757098423743a783ae2bf21cdc5ed006a17a21a9d303006629941a941ef83de45d4137856e86a716b450f8003006a2504985432d805e090217ec1af0e6d0be60e9899685bb0d4c988425585ba3a6c1ff91c5090e102c8ea840904aa3a4a16ec67307fe3a642048e9b0816385474a8e8f0e0216947d788830f3614a46fa415f8052057c1d342559c2a038474a8df519223a3c01483a68323058c02d417d881609020aecf6d0e063dba0acc0350c9d051e37b9028823b114c0a3410f821e046601a8634821f043c3bc8b36821f0674981893b081a3d943bc864d0c4612648d1808d01360274205810f087610ac00e8119023a0b5c9a9805f14ca489494586d3032206ac272411d803a06744914119833a0c244914111900a127c715410f833a0e6a085c7470d560f2a06bc5c707862464012403d807e10e201ac03d0436179c06b8035153a20e4085810f05fa09541f38116821f179c01e80d7006a2a7410d85e30bba067419683e70222174422883cd0791042e018803c806b00f401a85e7033a4c0c54e809d011a24a40858451021e0f3428c410f807a0274075936e8217027441c8a9d033a4c0c085891926dd035e01e85dd0bce18b425b8039153a035c205810b0231035e2f3803d0bc618b42ee885d05b900f6087815d007a0ec42f3811d01ae1df40858f290bc617740ce9303153a246408c84af08d611a4004859d13f224a416e8407013a17840ee822d02b205f201ec10f0bce047406b877d02ba408c2f185dd05f2105454e823d184a11ac2888fbb007a04cc186933307b63a2a17cc5e7023a042c0ae85dd033a4c0c54e8919011a026c01289f911c64ab208ec85d021e114410e86370bce17742f1902302ba19243dc819d260616742f98a65255a0be408e802f23fe100c2668fc3153a27e437a8765013a08b41d5815903ba1b7a08ec11d08310be6243840d07da0be48f98d8087db386474593b9074239dc1488132821f179c41c821d021d0b7654e810b07620464257846b082e0476612823c8233067498183ec821f046408782dd1cc1046673785e30bba067498185e70c92191c08c859d0be6121c31b810f1cc204748f943eda6be35641f9935f09ba06d46de43e7848208f41ad817f20b50cf6046833c821f178c2f3819d043a086c42e8003006639740878e6722ba1d0a1f2c24b06d10f4e067922a822320e411e8c25022232f208cc75302310eee7dd868087571cd465b43a78a421e4c8fb43a5806244c442481168743092c3aa432398f247fa147cb0727b909ae07f834f1c2d03d604a80cf048103b600f827d0469033e33291770e3e1c6c38a81e9051e11b434483230e7624d44ac8939070203d47dd88b906ba0d8c92b828b002a03b47ce8315047a09ac067801305e621b41328d1a81eb03d47bc8481139a120a1c0c665064a351400f85f0851f0a3c191c35d23c90a3e54e8fbb06ba3de2135c35d0cca29941454257833a4c0c49a425390da21dc176808709c60e0200bc243002e24e20f7c4f504ae13bc2838c6a8017002c7f541ad801646c20d0c00b0341067e005878e8333002c3e04193801622f20c0c00b10e1058e38d87150ae505762f3883882a32d2c4b0411d99be398208cc20502650446020913081b7036c05880aa81df1b6c41c40e38a320f1a016c7790d1206749818526805728a44ec400b81c600b41f3802b0c26002a071c02b005e0014867800b801634d2016c00b005603bc015802d0c26235a016c0e30056102c015840f11a615b4203802d1192231c9278fa708f503be6cc840b0fd9038e005802b01c633dc1cd80e311b6035401540e78b563fba071c8cb001600ac06a92cb1a69002e00580e707a2038c41888290221039e00583d111ad038e0158403074e36aa005c00b005b00b42d7802b258e102c25a887280170f44015800b0912123c077811901c6039c205840d1b4d002e0058119908a20cc421882907a200ac2b681110816103c46488d3080e493c4634111883e35841ec86911b51002e1e8802b005a15b42b4856b24ee118422f800d001615fc2be83bb105620cc1f680ef21ca11e446b40ef805633cc20588da81cf00ac01688cf051e234a015c0e70742332c016856d0ad2159c0c08119162e00ac1d5848701de044492285630dfa04740ae8cfb17a2343208ec56d1b2e2f446c9411181de0e841d4841881df04642b485670056060458b80ef02022a82077c02b023215a42b383a101de100407383a903022c5c0b1811d0ada321c1f8842508a627c40c9819f0e721cbc2288cb512be2d9c2438953005a33dc68383d30652342c2e487be805715a42b3811903022c5c0738ccb005604440af8ce28057039c0158ce2822303bc2b485670ada04646438425074210041e88db8805715a42b3818102322c5c665815d02be326c1d083a9005a19cc399872f07ca1ad40158cb920ca) (ReplayFast.packedGroup 6 0x74470a839305aa04843984393a27a465216ac27304ea30ac3568215860e0b545af81eb042902ee96a89e5019e317c15f8c451616301405d8c2b1522017c17680ff1c2a0c1c5af844d078102ee05d8a90860b22240b142bfa5aa033c62f89e508e60afc4578c05014a11343b78efb15210afe4f280cf08e606268778088819f174c15f867b0ba60dec53a84f503120afc272805f019e03fc7e440cfa5aa127c1bd8a751c2a033c27784e705d63002067ce1506f629d406788af22120e4a067ce1506f629d418287df019e0e4e2778c2905b63002182c0a504ce113c93940cf8df6099c30e877b115207ac7b39281034a0e4c06785e518910afe2e9805f03120dec53a84f525aa143c5858c0501fe127c70a82eb05b62d7c6158c97221207ac45788dd089a31620c4c37b14ea174c27a89e5130a14444f4805f046e26d415f8e170a26278c1ab8189060a2662289c37b1685144685686d51329143e1bd88a4857f26141aa89b4824f017c4d88e148187029406140bb827e0bb40e3834f024e09d415f83830e561cb447f817c817302ec2cc40b58172061405a811480c301842828cee8a17080c03443cb808a0f2a162c6fd05890cd61aa833489eb1c24382898689bf017c11b8e1489bb111c7ee44dba6be2a72088c80502223c82218c407081610c213dc1c70a7209ea147c893051e2622131cf191726098c4e544d98062430a26bc505095513462ca827f046901fe38a807e899f133c225844d1551133e4bc844912ed133609f86e500150e9653283a489772a7439f86b7154d12e60ce8af0896b27147dd4497a5823a42149c9070526125a257c8bf14ad0dd601a902306e912ae5298a030a8a2962254c01f152d05ee11d817b04791096212841889372a841708c2e81ef1efc07b43c185ee126a0bec34902f90ae621d83c083fb0d5415c4011802207f2032c68b00c90b4600f82d0894f00cc57641f38ede07ca010c0211231127e04792fe893b156c3de42e5968e0b9209bc1370ae5126e0e688fc87bb079c1ee4499953609bc53b429385260a7c70944979c523a1c1488906808f011c88c432f865e201a249c3cd00622782247c08f256d12262518e14856f0a7c71341bd856e06f2241c9c10892270a0b0cb5302c1022622c8088890328a4940447d9cba1344738447b836a241223ccd9f0b2a0b0a23ac809107d11ce650826f18bd11be633826f195911b61378c5a88d31c8c282826088cf252c81f44618682090222fc03500b911469e0930313e510f61f88438886748541fb902888534aec315862f0855107e1f08e6c87ef177c2b242139762084a0d4d303035211621e0c4ab01550dce2b990290bae1b621b2c6ad131d0cbe433919082171dcc878810b056e4602191c58b12210b1e02d83ec854f15741d941c38dca09d41a58320811f231400e8323058e0a9c047830306ca14246198b1d024e070c07f8355012a09041ab8c4d0dca05f440187b106cd0c8e46292fd054d0b1e15388c5011e437c9a442a7918a023c15382a986060072153c09504820d5c86f84d6811f2314099850521be231404782a9033a49a421e92e3054d0aa604a824106ae14142818a70811f0254462824106c2023a06dc43b012a036a0ebc449039343142a281c906e505f609f912881ef364483140e9862e02aa044c9dd1ccd01a6044806917963a72034c069015502260348003011205f474e40898876193c4ee406d90ea0172034c17d03ae4c1c120806901ee0ebc0198407081e2564154806d098e11cc23589410f9901b620382a90e9e00cc25b8785011203a4513806c81ef0904019840705520b1a034c24103ae00cc98390e523aa16bc25d8407055203dc1e085f901121d3c03440899ab202241914069a60e01a44d98d5913da04bc86d8f16858f33fc02b420f8156277207bc32f0866198c33280f683af05f48e18c3503ae2eb4327820f1c2e105c04e89b083af017c04e801d260e0fdc163937907ee4c1c09282c703ae1d340558e9c87ef00cc97443ed8b560e6a1f3ce171d120a4473a403d808a00f20d4c9410351033e33280cf0d310f1e2d68039000a1a9a1e1c5bf07350eae2e583f88733017c93f8e14867b330c1ed83e11e790b1634a86771c510a860f28043003a086c150825521ca1b6c1d788388543095487286db003a4b5c89880d901a204742c58a9d12220cf435c426184c22a4c1328a7484c3004c50541e98b820e6a0efc39908b1052611b927f04de26c2094c05f1c2d02b630a80ac81e3098c8024081936e2dec60b8c1314a602947d087a5096501fe3a2839a80cb1dcc0944061953e13ac55640019be2018496c82f5000239b473380ab083a0fcc7328dbb1f9d018696c84531fae0ecc20480011cd614cc243801d042e0bd47368e3f0b6e01840148e11098212dc43783ff07e602ac7334061817a018403f8793104e08f4299804500e201d420b8e6508a61f2c2fa83c709aa3ea47344001a5b20bd40008ee5238a13048ea84870976389c76b8edd01c201940558ecf1caa0ffc701815f1d8901961e18ee08003011400082f525b2389c0328ecf07c23b82032c0bd008a00cc1ff80d501b203442048ec51c063b7422983c71fae133c96b83b31dae121c32c850f08be212c3ce808102b616d2000c673003a085c72881df12b63b8496c819d01f212941f08ecf07fe)))) (q (q (q (ReplayFast.packedGroup 6 0x3f5c510842d0fb21b4c272806100460d443a5401f803a01cc00383ff0812079c028805301a2036400280f3003e3e7441c8587144214ba00fc0d5003a001c2048073002603640f380d101e624440008177011e01440298005075e12dc1d3801f05ca0a3200fc08f17b1004e0038073000a004c07784b702e5004e00283f9023a001c20481e700e6007402880530db62a74077823f1a0a2a749dc86b90b1a08cc1044007800e0014042400781aa09040f38007045e2d2c00e8073000a16c4229920b01b2034406a805300a201dc00f840102a61dac26a80130f860f242c7804d0776067438e811d011e289435d8d5315721574461846909e1004e00e807300a600145108839177249bc08b400780260354003848b0481001e06c80d103ce00740298051004a03cc22980070e7e009c6ac920a804f0364068801d00a6014403981e7004a0c8c0798bb90125001e00e805108a61a5c247800501b2034406a805300e601dc0f3802501e60c8c003822d004e17142ae914e804f123c06c80d103ce00740298051004a03cc0138323002601cc002819d1186348c50c89608127007402981e701b20344028802501e6341403983231186009c6918b3a800f01cc229800501b2034406a801d00a6014403b85b10026079c0128323004e03cc2008155012617ac11a88f7275a2c4c1ae80070ac5024e0ce858f0b2a4df431f814f046a2c4c1ae87b90ac5004e00e8073000a16c422981e700a2014c06880d90486089c07280250646009c07989df0c7e024c338874f0f72004a049c07301a200143a3874904b205dc36b8a9c80ef114c0f384190212491c378852305a616c40724073803a014402980d501a2036407a807701261a5402d8f17031e09740f286b1063e114c20c807500e624f416f8524863f1ac412e817703ca063c07a8077003a014402980d501a2036495b873d0213114c20c8075248e0094079810884bb035411e8093031e03d434a8077003a014402980d501b2079c12e8afd095a045212ec0d101b21edc0f3800507f2023c049830d01ea3c5c00e805100a60354120828d05be0f9401285eb01e62da20c7c31f01ea024c34a855d031e007402980d5000a0fe4047830d06d20a349bf825c863f03d404986950aba063c02d801d00a6035406880d903ca0c7c0bb80f50126016c229869509624adc39f84da863f0da414682df12ba149212ec95d12561f2a0c7c0d508c203d4049805b08a64ab403b825c812703d4049838f00ee00142298163a55a0212049c01d00a61ac40f3800502c61a343428c250856014406a86050126114c956918b01ea01dc116836914fd058e0b1845301ea01dc002920b0109058e35881e701ea01dc00e80d5025e244403a818f0b96058c216418f800a0fe435881e7003a014402980d5000a05dc0ba8241031e0d6c90286050125063e06a80f500ee007435882d702ee00140ba82410682014c02883dd1fb61f2c09081e7231619cc06880d908761edc1468025125203cc262854f031d058e258841881eb007402980f50d1642dc341868901a203544a18bab048103d60b1817701ea437c1868ee917961c6c38a83cb2771058e41c868f0d0e034406c914b0f6e007406a8005033a114c2ad8943048208f410f8b6515de095425d816286232f6c12a40d7833a45e203bc31f003a014c2d78f9d01aa035c03b83dd047901de00e80530b5e114c06a80d702ee023c1ff819d24561a4c186877f0b36197c47993d300ee089c31340d7863e035c00e85af08a647540028a1506221ae467e8f16862300740298051081243940028a15179647541ff852b0ce60c4454e431f81ae007402985af23aa0ffc20490e50ce6014406a858d0b261ae4295805b04820c4600e918b00a6035402880d915fa0ffc068843b06820da44ae81530f9624ac090831105ae063e38882010da6018445081ab1022203c3d8889b11ca303c0c78aa0862300748c586cb04a9035e00e80530b5e3e74229920b1f8201441e480d701aa102406c90e515fa0ffc068815300b6462c17cc3690a15098e1318b8b138e098c61f41f1873a07c202ac0551d310bae54482eb14460bb45a642d98db62a2c24b8a568103304c50b808085ab2a5493242bf8e96139214cc6d50cc10926102929f08f9088e1e9925b2455085610a8ad114060b845664215842a281c16c8a04842b0bb416d8ae0838706843ef824882db177c36386cd00d6079c2c083b882bf222432a41058c3a029422782f8820313dc27240f782da1eba03fd39b0202041456d406b8da216ac1cd807f0b7e16f4120806b013627e203fc6d101ee1b442d5803506220e2c03f82c6828703840af40c38bb608f2009c8c3002502ee0ce9303143617da041c083229602ea041ca910106033c62f82bf194a31144f2847325aa113407c8c0511ce20343ff83c116be030c0cb80a5014e070c4578c7f165230aa061c8e7102a1e8c0e880ca810730140678c5f13ca11cc15f8c45194a239c40687ff102a1e8c6b580bb03a24b5404e82d5010647bc14c8c9b232a155c0cb80cb08763e2c6b8408385aa040c17688e7101e226c40687ff102a1e8c40887cf0dca056c3b781d10e161c343038533252e08548ca831f1f26050c2a5885310b61f443ce82230106030a10ac27304ea30ac35682150fe10b5617688e7101a1ffc40887cf0f62) (ReplayFast.packedGroup 6 0x25d2064c5530191045e3bc87ea821315c41ba4101a55643c410f401f808a000400f40f580024b62074c045018b00048984087818a021c20680ac810f335c01a8a83006a021c3ba81fb204605642058b9b12c1021e087802d11f61f62039c30d00b900160438a75183a0b6c5f54001800a01cc000841e81b72aac18681c11539035620a81b3082d02f62d38837110a02f2068cbad25a903362728101037d01760ce805d006a468c8dc80cd033a017401a806d0c9e27fc0a88494819b067402e8035043e193c164819d00ba00d40368c071b1102c6039805c815b067422f864e815705341bc8c7b034a026204ac61903c1002e052819300161f8415888a880a7120c225844d186101461f381b71c2a0a54739402383c608f4115920e8003067400080ad213601cc04a80051fd20074120805300a202ac1a091190c66260c830843522a61f6c06880d502ee093c11083e309c2036c058841b0a6603a419e80cd004604bc31240e988923d3c07481450935036e95c8af9187e31c46378539028902c60568073000202ac00e911902ee0354002909b0162036a074c4491e9e29b41708c1a81b7000406d84491e9e2b941708a0e81b706745088505163502c6056800100e602540558435080a18cc270801d00a6418488c824f02ee03543ed915313063fa400280b108923d3c5d884410936255409781bd217d02c6056800100e602ac00e805320c2446412781770fb6001425c812f048902b604a824101d201cc0008095003a01440299379000a4dfc05592fb0162036c07a8109062e26cc59a812f015a1014085c3db10f102b6039800507c202b476d4109a6fe10a207acd850fde0de451340db812a01cc06d937f0002007405580b125f64aa407a8d850fde4244513828d0ab211dc48840f580020254002807301d24dfc05592fb00be03d459a843f062d03d604a800125f601cc002819d0ac6189419491c504264b5427b8e3c81d303a407a81090002025400e80bf01b601cc002810b0b3202ac1f983f1075617e410f82c31999042e0008005003a01cc9bc819d043e08f4902860306b60c949588127075e0b348fc82b881d3000400e80bf01d201ca07ac001012a007405f80db26f205dc11e80730002067407a9205062e083a07ac0f500e504260008005257103d6192830d128a0ae206dc1db01b601ca079c22506b6052c8548337030503be206908a81db0d8c11d40bd80023272039c09500023b3c00280011d9a00040768ea701de10140388aaf000a02f42cf8dfb1d7a01cc17340ef80023b2c00080ed00e21b54753800500e600046fd80bd1c3e23043ce88850f2a1e1c655800501de167c019819d1f964b3c3078e5700a215ec0f383a70bb2142450840ef80023b32076c00500020ba2072c17f048103669d2833281af0d7428640d58c663052069c05f1c2a024603f809081a318cc85340ad8402018450685450a7e13cc653409381da367a038c0711d4e1b548728093067e43941e34093812643940688487097a12dc0348a95015a034c77b8ef51de63bc435f85a50cb2168444b88990f0e21fc733863b0c19034e87280d1097a121c25b8069152a399c76880ad1d9a16dc5a286bf1d924ae432c89030bb1034601c90e51072370408d90c321aa0a5c15f40ad8af20572049cd0f21ca03448728b150126295a038cea70daa02b403840938d76024c54540ad815a343c87280d1878e1b6a056d0e50072024c05680d1096e2a747dd875f05b1034604990e501dd02b610b89d0812716b40f440718daa3a9c72480ad1b823b2432c848d1d9e024c35f90e5168a16dc0388e67257217640c3887b1d96221c67440ada1ca3b42049c0711d99023e0b78077812a47fa039d2b91ccd01c600283a480c743342b9404d89a219ac145400f80c6003c953402784b64ad2011c10b02c1007e196805680270a6c70c84a51d59001e05282670f41000635880070002036400e81e701a203cc488840900e603540028013003e008c51087d90519008e0f380070002007c00e80d901a203cc488801307fe03540a9876b00e2014c17c88e11b8e008c0138485026a0c34188402788d62a72011cab11f39007e204801d00a2014c06a80d91b822bf2009c00707fe00740f380d901a20004079891101aa054c039808f231242bc6e38f79052604ca000c07301a2036400280130db6000485787b7177220e2000c073000a004c36d800701a20364000914b08121edc1af8bb905f60952000c073000a004c36d8007003a079c06880d9000202b41138323003e0952000c073000a004c36d80070002067401183f927660a82011c01300e6001436d80d2803f06743bf8aa68027001c20483ff003a014c0f380510a560004229807301aa034406c843b000a067416b808f02ee004c8a5812508422bf43e5834101f21b142c581211556288495d8307004e05d409b83eb076a1d74819801f0a0a23b40118c2117e22e7c62a8c6d187a188423a890a80470b5c0e687b306cd007e0ce80d7003e3f9c40c91cb101a1ffc53385371546099451d401f94922a045348a7914b609d429b8e808027023c03980070812000406880d9033a1edc1af8bb908d10006003840907fe007402981e700a2007c2958013011e01cc22980d501a203640028023098e0c8c00080711556009e21683070ead008e21d8f9d1072)) (q (ReplayFast.packedGroup 6 0x1c4416180830eda045c05483851dfe05ca054c3410a7242044c588b7102a20342cf883d1ff604a40ba90d3108e02a2094cefd2101045e34586830d12095c452808281771a2c04386830d12005c12b826525aa22bc11f80bb0586020c003832481771a2c341868904ae4b5400b88af047e021c8a580bb02e62bcc57f81d10ede111c58580d1a03215d205dc68b010e1a0c344801704ae4b54457823f016a0d3c0b78c53088e02ec04140b581221a2c04386830d12452c3b98ad517d602d41a0834517c60424392853301a1042639d8573067208b414640d1980a076c11f801704ae2ff445792d50177406477540b58d16021c5f5914b15aa071c0ed80910d061a243b986fd180a02ec96a82d916b222ec84085330a72205440688130e4a300c41e8ffb111a03442b980b50c2e005c5fc8ab31e6a22bc5c3859f108e405a068c6ab07ea0a3205dc6830d12095c05d811681231a2c0488c050d16021c0488beb22962b543778be3068a1bb460181db0a7222ec23f92d481231bbc34580872296024417a899081231a2c8a5871502521a2c043914b01a21ffc40686ef0e2a02440b5881920f20b5c17581090291034638a868b010e452c06882fe83f74e2452e4087810e033a068c6ed0dde1c54370868b2296017c0b582f503f6385c11b833310ae0a440688f37089e4b5414a88fa81a3452c34586ef0e2a05ac17a81fb0e9201ac82680d082d7017c0b541fb8876452c345805f277a1bb437787150dc21dc417a8e1706020ccc16b82c510ae0e0c139881510ce07ec13d826b151d07ee34481fb0d16452c33d8ae312920af2180c05f1c2e0ccc42b82c506024c7452e433394d603fc574430184e63f1c06642ff98be2c2c02f826b15210bd61a1834f15d10b160be912b16110afe82692d4856702242ae84248557274c0e64239860e08e2082c2670209057e344815e836b121c1624049836a012200cc0030db9005600a835e8023006400840bf817e0072129c0691751094624c814482ef11bc0bb40e38e920cf2024c04901c5088e0d78332816308f4058802283870dc415982b5038506ee26181bb098d0846756829f1c3104d615f821105da0b6c09a41ef8d56093a0a9c253000a097c43b4147853a2c7c0188011071904e631d8e9e825b140c0a9411987fe1ca40f440b18ff209443ad40ad82322fd201ec01d007a003403580031d4e082c10d8b61015a030c35d8e911c3e3b3c7248e7d0272128c155888f05fe1fec40e40ad801a00f473380ad000602c4061c3ed0b7e199a058c665043616ac03580030d8e0a6c36685fb082a00bc3b486650b560a6c2c089330bbe01ac096825d2786051c530403d801a16ac03593330cca02c410d803d2556104c1e1403d8162086c006806b266616ac01e822319a20bec9e1403d801a01ac99980b111de199401e8e67015a07ba01ec21b00060a6c17d823501860a240178364801b2a540018ea71d22134c76884a10b521b041d48b61007a0eb441287fd05ea387c09c85a916c20eb440d88270752117400686570afe199c95a841d07d23af41f8829b01610bd605685ef079e082c7338e1f0cce04e495a830122320dec122403d8b5213f2001ca1f000616b417a91c301ea129c19b803f0bbe0e74342803d07fe4afc21b403d866e470c07a84a7007e16b40018a1f0bbe0e7434282f5257e00f21cec1bd047e10f219bc323007e0e7c19b439b94f609bc0a7419986e202940cc4305a38a1062147c24d128505ae93f89911c2d02be12a828f02d609740578244817341840f480b8822f2d6c08b410996b6042205acb5b060902ae5ad80aa80db2d6c05a4001800201b2026cb5b00990846000821082bf2d6c0af408180020202131c00104c507be00081ee8727000427a40838002020a0c4c00103110e1e00084de819f0004067437580020e921b3c001099d0d7e5ad84a881130004044435396b60fda029c00100a50cfe5ad8466867b2d6c21941a9800206a20a3cb5b028d0526000814885fb2d6c17e41df8002077a19bc00106a5022e5ad808a86672d6c2c4432996b627b2147c001051d0c96000869a8647000494e431f8002202a18bcb5b11e50c460008386822b2d6c08a42cf96b60b3a17dc00114c90be600089b882d700040b542e980022752173c00114550b965ad8a5e85b300044d142d380021c12166cb5b0d510b26000851e8587000422242bf8002228a15cc00122250ac65ad8798846f000411b42a196b61eb2134c00104d10a6e5ad8a6e852f2d6c215429596b6286a146cb5b13cd099600088de84bb00044c9425b800231a212cc001134909560009226849f2d6c9a94245800231da11fcb5b12b108d60008fc284670004946422f96b624f2109cb5b18f508065ad864a83f72d6c49641e9800211620eec00103b9079e000897083cb00044bc41e38002267a0edc0011369073600089b6838300044b440578002015a012cb5b004906fe000896c837b2d6c2ce41b78002269a0cec00112fd063e00089ae830f00044d04183800226a20bfc00112f905de00089ea82eb00044ed4173800226120b7c001139d058600089e282bb00044b241558002259a0a9c001135905460008980829f00044bb4145800225ca09bc00112f504d600089bc825f00044b14127800227ea092c00113550486000896e823b00044fb411b8002) (ReplayFast.packedGroup 6 0x3972071c01d03ca038c0308b7a81c707340a481fb00f607942848a5700ca00740e5861d10a218243cf8f9903d63fec4098f67202e41fc0d2822106820834193890d01c6457a0e2c3130dfa2b6c07b813f0845070e0e284cc80171874052826706e2070c00542319c4a0a7c77141bd96f628f416d8b84824f023c01e8ecd024e3a9c1ec80f51d61049e1d4803d0b32011403b4093812608f208ed061021d03e620c807587de045a030cb29021d006e282914b00c233042e98c7500360bb460b4061824e112c22680748037452c00d85050239006e8a5801b0a0a01d200dd14b00361db43b785d318e9006e0e58e67021e452c28285d318ea0c4488183b7102220340cd80a500f24a2c03087b10ffe04f45e3855d015603e48308cb903164a5c1108341165a0ef465e90a30036313c1d782310379040e0818788824f049c224811c83772ccc0dd82dd1569006e00d82b280ff006c03f40af803602ba08cc01b023102e600d80b88103006c040422f8036098a067c01b019d020e00d80828313006c0c440538036014a0d4c01b035108b600d89b083bf006c0ef40e78036039a107c01b1b2107ee00d82f883d3006c2e141e580360aaa0edc01b05d1071e00d82e68377006c16441b980361efa0d7c01b0ed1067e00d8a628333006c1344185803609920bdc01b04b905e600d917482ef006c12c4175803609520b9c01b048905c600d92dc82df006c107416b803607920b0c01b15b9057e00d8ba082b3006c51f4153803629520a4c01b1825051e00d8bc8824f006c09341258036049208fc01b1725044e00d8bc281d7006c56340e580362482044c01b123d01d600d8cbe802b0ae404e824102f205c40bd8015022612fc260841900ea0a8200ac089013a0052044d14b0d2a1b2400e80312306474457d808900360bcc00d80e502ee13a41cd40e5803613ec27182508113006c96a808304c213bc2368160802b0394872801b019a02242178014806f043c046811f080e102c01b814701d64b5c25b8451004a161c1df903c828f102c203811f028e03a421892bb1539051e0749372823f006c2058147006e101c2078f9d098e052435782bb023d052600d840b041e399a0a3c01b081e19d42058e67075e4b5473686391cdd04a61f7810e82472d0454a8204823f0be47334117803607a2088c01b06cd043e00d80888213006c9eb81cc81b7006c0a440a3856e3b92039c48901a501be05180ca8037006c00e4035828e3d7a00dc1590036043c54e801b006a468c0ac805d805e08d4309824e8037036c8278629006a0f148d1801b0212017410b8fb5023e06bc0d3806f045e0314039818508f6155c25a8a9c8213036c01a83c51e360b7a06dc05d0212090410b823d235600d424a80da821308f41208623021208d419193a30b2e4ec419581dd0dbd042601a815916960212077c40301dd005600a92a481a73a2c001800081770d6c28e40b5860e07d41fc40ad837a09fc16740a980ca157a03dcf3317e1003e2a2900310c2226c7fb885f0ffe21ac227876306da1c3c8cb813f02d21b942a8807b0e1a196c0918199001e067a043c0050ee64b42032c00500ca021c5f980cc810f2a540434065810e452c002877300ca156c4ab8ec3015a1c8493686e90dd60a6c18580a907620ebc2dd8515056244944eb81bb098e1c6418b40a9800a452c24e80311731003e051800e810f00143b98f950cfa033203fc01d22960014183863d16520ae40f4803c805b00143d34019803a00142c8824724d5005e37689ba800b01fc34186890ee600b43a78749047e005c12b800525e600640dc81e90821001603f802d0d061a2412b8017000a1a2c8a5805f093e021c2b08110810f1a2434583b2805b1a2434583b322961a2c043802d00be001403f860b05f61fdc18a40878d160d4c00e402d863e00b4344868b2052021c1d985990d121a0c3458b7d051a01fc0f483f10609021e3b987b5255a25540af407f810e1c7c345914b00be385c002914b09ee01fa048d0ad0039021e00284ff010e001427b8a52810f02a41a7914b01221c443418689010e095c00b823f0a6620ec05d80b514f902ee27f8004816b29ec0908a330eda0342054d14b0d16001405484f7141d02a627d8c4081231a0c34480870e9e1c7c002868b22960b545be830901221b543e340918692021c38f82d518921a0c344874f0d162df4184800501220cc405a86d5015102d663192af06b102a650e84fb16910246043871f05aa1a0c344874f0d162df418486d509cd021e38f87130c16021c3b98390810f021c8a5868b0e261dcc2b986ab0c161cec002809104be034a048c68b02a5021e34487130ee615cc355871f000a452c0438343069e04240488aea810f1c4c3b985730d56182c39d871f000a1a24345914b0212021c29d409189c635ba043c399042a0d242748a68800b1a24345914b0ee6021c04880b50152045c38f8005017604244c84005822e14cc048877301521a2c04385f70c161cec8a580050732034c1c38fe7117610ec15f411781221dcc054868b010e1cec00280910152182c3b9857322961a2c04380b50e761aac392834100be0e64069867b1c2a206407f81fb10222a343fa8b6b06ba0cca05dc10905e902a63448683047e02443b980bb0a661c941a0868b010e005c12b826525aa22bc30b914b0dfa))) (q (q (ReplayFast.packedGroup 6 0x4522030c017001e05ec03d800b03a602043b681fb117641fc40a88130f46223432286c314ae2144016801700162dfc516853709de2de4023c0ab16ed00b600b800f00f6002c05280810eda22bc0168c09246e3c9456a80f1068206c400385330a6a3d2426c80ba805b002c2af800f00f60294040800b0032452c1a08ad5005a22ea007c047001e13b2023c0910265003e00e8017001602043b681fb008e295c2e9819506820d5c0308913122a28b455d8b6f0a8a04fc00780fb0d4901860238a570612174c37e800b01021db40fd806110ce135c801406184ce18743ef8891225a22a2023c00b0a0e018485786fd002e02040fd800b145a076c2558a030c3a39bc801879710be1af402340618dfa005c040800b0606020c0ed8a451cde1a84023885f200612ac06091ca808f020400b8a2d0c3a0dc400581d30eda07ec0c086ff01a1005e030801706c6011c299809509ae002a00bc04700c214cc04a80170016025c39a9265264e12aa00bc533014a002c56a85390a8a300c00b8c08812f01840238533012a025c5a884ab25fa08ec110878b03f6065414c409780c2011c29980950016025c04884d6812f018411d8229008e14cc04f80970e4e118c18781ff0599027e52b80470a66018404a800b0a0e12aa04ac5d3231e42bc1b080e30e8244843298f4880c3018403ec0a900150186040807b04de39bc02384ed0e0e01841fd807d05bd01ce1f183ef00e501f60fd8e6701de0da472f406180f6002c040826f00c2011c29980a5012a0bc4657809d05fa250c1d7812908310186040807b04de011c299800b03a61db4099807d02b648dc29c806500c230444fa8bff211a423c1b4801f03bd01f6099806500fa011c04ac00b0a0a473203ec07d00161414501407d826601f405580ec80fb02941eb402d814a020400592370a7230240168c0280c3002c0dd8b3c808f00740238081221201ec1378060808f02940238bd500fa2f7404a80910e6a0c3c04bc3632026069c1528f610dd21a3c4a14095808e002c040900310d6205c03e8bdd22962b3403d826f117633c41a090c1179d01f600580812006011c493886b102e218444d8ff710be090c0e9876d03f6291403e8a571c6a01ec3c58bcf0dca0a0c04b8acd012a05a438785510d3e1a740f04097814a2f54857918f0e8202cc890811507f901f600580812006011c03e886b102e025c566918300f609bc04e80f311ce2f3a04bc00b0102400c023807d124e24944308ff703a648dc03d878b032a2f3c1a0894d01f6003a03ec86b102e21947cc800b03a602040fd8b2f04da2914283919903e6295c7ee809f00f62f4c3c585d30c662f3c7d590471599011e005808103f6011c03d826f117622c41a082e105c6295c00c83410476089418d4047812e01f40238091061e1cd2023c00b0102400c4328f9903a62cf4136804709ba2ffa023c0810f162fa4005900310be213c02383e321420fbc608407d812e46cc3c5800b0102400c42f884f10ca074c03e8acf014e2b4c02383e307de428456c40a7956a09b47cc84dc80fb025c3c5800b0102400c4328f9910be213c12180a503f601f459880cf17c2029c8cc8a46819f011c1f183ef21262f9203ed00310c2226c7fb885f0ffe074c3b686e502d21c3c4a68551232e0d343eb902700fa037c95382790faa1f4c80f8887021a141c33f40978016020480188630fea04240e9885f10c23fdc44d80f7012e295c05280cf061246240d3877b18e63e54076400fa00621847fb81d3001e03f44a640ed8e96002a04bc1f700161a8428388eb01da07641b090af231e08ec16b8241016609348c680970402293a076c08103f6029435d88230f16284c0fc824300161f1404a87c906c61ddc39a80ed043208a41668727186a2dd204ac7ff0eda05a437291970e1e06b41a685510506409c32d809481ef002c040900310be07ec07b810f14ad03de1b780f70015043e88c810e821307ec0f591190212043e2e98309043e045c15c803c821307ac1b7800b0102400c42f8a5701ef1a8428391190f16029400580810eda291c0f68a4b0c3606b40c08a590dce0d8c23187e714a1038e04e81d906c23d240188716816f14140e040a589ee002a040c08102a5020e283800a81031414005407382a205845c38ad2801701cc16b8081014a020c5fd807302920734529801d0016295c2579109039e2dea005c14900e60b5c39a8c170ec202dc56d80a5039a46240ca877b034e0d5c5f386e5027e038c5eb800b16f6418411090bb100e1eec0e28c0518e63e542798c0a81c705240e69109072e33445bd810904e607ac30e866d232d02de05b8072814b07340e58a528107073405381490c36107403982d7014a2f9c07190af15b61cd460b80f70ec2043c5eb91090105043e372813f06da043c15a82af03424dd2087c6e506da064c0e18809055a465a071c1cd0292107459c826d021d029620e878b010704240874073803a01cc052808303c902960a481fb039a038c03d876f10020edc99e910300f22fec0cb819b014a2dec0c49119023a2ca45f381eb048208845eb83410581038e039808386120592040c0e314a501ce099807305720dd4529845b01c501ce09980d307be01cc04181fb14a6007407184f30ef6302c3558f950dba46742d5868502da086c49981090101038e0f280e310ee) (ReplayFast.packedGroup 6 0x60c03e88e9174e2b1413781d120fe20543dd807f220a2ef40fe8a3c81032b1403e818304de07441bd8065000e4e9483f880d0ffe01fc36a93230dca05f409d8b8504e60c1c7e38bb509e628f203fc37b00ca2f1a03ec0810225017e02f807b8a0a290a02fc08b00be01ec092808901ca024a03dc087011601ec03e807f157d01f691b807c80f7022c0eb819c80bf01ec040808b00be22bc2a08083068e22ea041c05f115e150480188611136022c3728087000e27bc480405f80be1b54991844f012a074c043808b0156001c1a58097010622ec29b85051475025e1838998812b13ac2828a38810f022c043809480bf140c02f4095812a290c5428159001a174c51e807f1401025651e80911c61021e0438505178e021c282809501161b549918bc506ee0d8c5c2914b000e08ec13a8ac504421f941a491850639025636a9323215a2f1a043c6fd0daa4c8c04381d9012e42bc8c48094812f076436a93232312005a043c393010e14145624087810e005c99440958daa4c8c1818d62810f022c04a87610daa4c8c0439189000e069409580ff115e1dec36a9323061213cc5da8b2b1f2a0de44cc91c1037a3852043c1c9089e021a04ac6d52646049404480e50226005c18490af012703ac225861e8117022c5ca85031721022e0498b970116001a049c6d5264642b4032408b823e078c5c8844f01162e2c117923706a241d455e85410a6e22bc5c780ab09d62e32045c6d526460c2404590a51579022e5c886d52646078c08f844f0a8a3bac43091891fee28c40d281fd171e022c2778b8c81170de49a1408397022e2c5ce832f1215017e5e68017825a1b5499181d300be140c0a3844f002e076452090af06c20c0c0038b8909f622bc0648bbf2322217c3ff890b121a2e5200bc9511766140c5208ba302e6051c227805f002e2efc29b8b0511610206282815880bf017c56485071401017e02f80810106057c22582dc8107020491b850317450206003805f0a8a0204801907710c23fdc0418b9506ae29040fe8335177e124c28e4083889e0d542a285070cf2408404184f9147622bc1ab854f1e29017e02f80818102051a02fc0070a8a113c801907710c23fdc0e3805f0cf24cec5ca87dd177e07f4520405fa042017c5df85071475017e2818b950fba017a043c4490249017e02f88ae8107003483b8a308103141c0ac407f889e072203ec5051401014e08882db00a5013e0d482e4805700ac02785cb09020a3c1044011a53e001c124809b011a02bc03e801104fa009203ec0071f12063470a84cb01b501ee282800c80e7027455f407188ca153c07c405f800e017c08381b480db109408b406b92aa0212030c11702de134a023c00706ea0bec023924300a9011e0518e98805b0a4c003401b82de01c2007c29d000d00360a7800d025e003c09080070036046c016817f02220d3c0d59021053e16ca016c00d025e003c0908007069e011c01681111fce41d409a807f02e9011e0078121005a0034097800704b60d3c0a781111fcd003e016800f029e006c08d81e7008e05fc371816b0ec20034097814105a6247400340478122053c27c8136805b006c08d800d025e14e40a7400f829e00b400d811b001a05ac3b6878b02aa0d5c09781111f36219444685d502ba0654007402d829e06fc006812f005a05fc08881c8805b0034097816b06c6156c0038f6106923d7439a8f1500d604e200dc111029e0034097802d02fe001c1aa801b00c207240df815706ae43b437c833b008e079c2a2854f270e422c7ab837f0806024a030c00d025e04840ba82dc808f121c016817f001a04bc003823700be0d549718e1706ae06fa00dc01b02fe00b60a786ed010e003a00dc14f02220034097802d05ba006c090402d801a04bc00d8121033206ac16b800704b604d497186ad016a07d488381bf0db216ac2ef89370159006e006812f218a21847fb885f0ffe151416982430f1606fc29884550aa225348cb92a70faa006c971802901be1eaa00dc16b0ec20034097812b000d005e0a685532196069404c8212801b053c2818137001a1dec8c7800d829e04848a5817f04660034088814f000e0d442819075003604da006c14f0466053c0038017024204448a5817f06a2140c09b819902ea00347f3801b89d614dc0a280ab0235003616b8135002243d405a8b2902da031408b800c802f053c2e9800f8a0604da005c6ef0549001e00580b7000e003c03e40078102002c007807b000e48dc2764007802e003c0bd800b010201b40308e6f005a011c039800705021c1c35d801b14b100b6030806d001e01ec00b8a2d005a0bdc59240738102005c007817b00f6002c0e98f2520fd01b600b800f00f6002c040876d03f62aec56f8f2501e2080c00387070a660fec89c908b112220f40394061802e0184023802d1575011e040800f00f6200440a87a303f62142016c017001e05ec03d81fb001622c40168b7f145a14dc28384ef16f2011c52b4061805a005c007807b0016020416b80610c2e186c30e8b7305de2dfc55d8a2d05c22db4356813100da22ec1a0834716de0b44045814b26da088c08a83f327a901b60168017001614cc29b8b79029a425c04e90b107de11c40368fbd090210e2030c02d002e003c005808100c22aec56f8a03042a13bc0038ad721e60fea030c0610682)) (q (ReplayFast.packedGroup 6 0x27e2005c009000a0004107821d005a10340058001013a0874007802d000600141ab835d0021002e17d828a801300140008009002e0902004c001043a0014107802d05f6367a000c00d0002004c09380f507c20f5475b4001801a002c00992b900024754002824115ce16bc11e803300120354301832902f10006003800d002a0004006c00d0027004c20580130c260212009c013001600cc00282fb01ea06a40388094802b090407a804122e5004e00a80851696004c10b8241000a0bec0108d8b061a3ba483581910bf1004e0058085008a005410b8007047a090400985cd013e2c3c264804900de01e200ac001063e087c003800b000a090411e8019010a04046ca841900364d4425889471f76013c8f2801500a9006e11883df042100560508170801b042c3f4400b801639b47088b4123aa06cc7348d731cd60f8473383ff081639940a18df08017001c005820b042e39b471f85b7024600cc7088059057600dc11e8b0f1cd203846f88029046a0bec02b80f5012600ec67081f107fe3992005c007040a397404d831f05f6362a002c01d001608740058005002a4aec006808505f6006a006c0e9000b002c10e80050016001c184830705f608d401980f5064607bc01f800d216e01f4143806909e601b2006d173031a0a14144824b0b0e103c90f4005810a002c0038309042e0bec11a804512aa009403b832d047a003436787f3000a007c039804f011601e45cd8697063248cc024851b0545007e03d8573084e020420a400d80621732005c00b01a600341e88375003e3a32006c00b001a034c2ef800707b60f4410d8e911d1a2d2c30992ab004e08f464b80230bae0a4a006c0190017002c003802b00ca014c0ca803d0016001c015806500a606541ab9189034e1dec048918306f6082c1fc82fb000208d41ba831f008e0a1404c800d164201ac4b5807d0ae61d4c300807501360284138822d0fc638646f580bd1c3900ae005802b0d22002c01585e50bbe000c0ca83572312068c3bd800719a2014c17d823506ea0df41428117005a1b1c01a823d081a017419f80cc806b019c1b9402b832a0d5c1fc823500860c7c03f823d0b1a16142fe88ab0111002e0158039000e012c11d805f0536016c0058241006a199404780508073012c003802b0072067c09a844d007b1a44039811706ea00f201cc5e50072018c041809725020dd41c08060809700ac2f285df0b9e0bec11a821b009604d40cf810510ed012e0d79281005e013411e402b80560c7c120402b800e0fe417d8375063e08f40158039009e067c142804701ba0284221402b863e08f41ba83f9008608d400082fb0146012c11e804306b6021c044858d0b0a1654026802b0109028e1ae80050c7a0222025c1dd07f20da410383e50aee00b4051838f0096120404240a3852e172c042401980323a5a050c0dd0c760a44741409f84820e2c1c48357055202c204dc4431c21002e860800a806b00d400540998172002a04bc2390015025608c800a809b090c0264027804e002a049c24308f1022e16f800a8113090c28b408784864ec2041cb290015008e12180228103090c0f4407f8486165a03ecc73001501ee121848a80f30e8c005404b8486012a039d119001501c612180be80df090c0c2406d848605da034c24302e9019e12193a280cb44240054063a1ea002a02fc2290015016e113800a809f0894005403983ea002a00dc039075206a4027801a80830bec11a8323008200fc6cf85870cde0ecc26382a70ab6153c03383e480631acc6848284804308d41b1805b1e2e165c88c816280330f7c069401783720b1a006c23d12d616c401683a10cd216e416580628017002c00693310042002c36a93230032005c0ca800b003209040068a33000e00340c3815f089e01e41b580728033002c0068031174a006471840318daa4c8c0ca8c60801700c400588af001a2e7c36a9323032a1402018c00d173e00861ab8086801700345cf8087001624340068b9f010e0d5c36a932300160e5439f88f1178e001c0ca823b045628f45628335079a00c44a880210049002e0068b9f010e002c0068b9f03b22b1436a9323010e0d5c0ca805f147a001c5e38457177a1f744a8400d801a4d140068a8480bf38c45e2400d80fa01a40ea844900de017c90c886b102e001c1a891631176003202fc06900de150445785370a6601948a5805f06b6001c038806d036d01c6037835100d214dc032914b00be01f428288e91476124451a406f80ca01a48a5807a80cb01a4032806f00e201fc29b8539159501fe034806500de01c403f8acb1586150445787dd09d62b0203fc06900ca01bc038807f00fa48dc2a18bc1115e1f742758bba80ff063c2a2819c80e301a4032806f00fa11240ea921910d6205c038818f000e458c006407180d201f4032806f06f6036445d406f800a035a032c06906f6019402f406da33e02740c584b700e101a603e8183089a020403e818304de01fc48d8917147a01bc045835b268602742ae800706a201a4129806d162101be0ad807d04de0744372834711ce204440a880d0f621e8c3ff84b3018e01bc0cb819b01420c8400382ed04ee040c09e408180fa060c13781d106f6019400393a520fe20543d187bb00fe2b142268081115e041c2a38167032e032a040c08101160dec0328007274a) (q (ReplayFast.packedGroup 1 0xe1ba8001800a00040018009018600240008003001a001c26983db0015003610e800080170844069400980020014004800b07da039c01785bd011a) (ReplayFast.packedGroup 0 0x3a000c120808f0001)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29173 : (runProg 6 (evenMask 217) (s29173,get4 s29173 0) p29173).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z584 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2037 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2148 := (m.upC 41 0 [43, 45, 57] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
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
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4313 := (m.poolC true [22, 25] [16] 0 0 (by decide))
  have Z4315 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4369 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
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
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6171 := (m.poolC false [17, 18] [46] 0 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6527 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  intro h18 h36 h44 h68 h76 h82 h86 h88 h90 h100 h102 h112 h118
  have u18 := negOk (f:=f) (i:=18) (fun eq => h18 ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u38 := (R u102 Z1924 102)
  have u108 := (R u44 Z2242 44)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s29173 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3591,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z964,(R Z4906 u76 76),Z964,Z964⟩,⟨(R u102 Z1952 102),(R Z5566 u90 90),(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u113 Z2744 113),(R (R Z6914 u18 18) u82 82),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z3814,(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨Z1277,(R Z5011 u76 76),Z1277,Z1277⟩,⟨Z2133,Z5820,Z2133,Z2133⟩,⟨Z2990,(R (R Z7223 u18 18) u82 82),Z2990,Z2990⟩⟩,⟨⟨Z472,Z4122,Z472,Z472⟩,⟨Z1420,Z5166,Z1420,Z1420⟩,⟨(R u44 Z2258 44),Z6144,(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3194,(R Z7502 u88 88),Z3194,Z3194⟩⟩,⟨⟨Z717,(R Z4754 u90 90),Z717,Z717⟩,⟨Z1625,Z5432,Z1625,Z1625⟩,⟨(R u49 Z2524 49),Z6424,(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3317⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3637,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1023,(R Z4929 u76 76),Z1023,Z1023⟩,⟨Z2001,(R Z5604 u112 112),Z2001,Z2001⟩,⟨(R u63 Z2826 63),(R (R Z7047 u18 18) u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u15 Z302 15),Z3854,(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1307,(R (R Z5047 u76 76) u112 112),Z1307,Z1307⟩,⟨(R u44 Z2150 44),(R Z5847 u112 112),(R u44 Z2150 44),(R u44 Z2150 44)⟩,⟨(R u63 Z3025 63),(R (R (R Z7246 u18 18) u82 82) u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z512,Z4359,Z512,Z512⟩,⟨Z1470,Z5190,Z1470,Z1470⟩,⟨Z2331,(R (R Z6182 u18 18) u82 82),Z2331,Z2331⟩,⟨(R Z3224 u118 118),(R Z7527 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨(R u15 Z741 15),Z4802,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5461,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2543 49),Z6543,(R u49 Z2543 49),(R u49 Z2543 49)⟩,Z3395⟩⟩,⟨⟨⟨(R u68 (R u65 Z116 65) 68),Z3697,(R u68 (R u65 Z116 65) 68),(R u68 (R u65 Z116 65) 68)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R Z4964 u76 76),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R u36 Z2037 36),Z5662,(R u36 Z2037 36),(R u36 Z2037 36)⟩,⟨Z2880,(R (R Z7175 u18 18) u82 82),Z2880,Z2880⟩⟩,⟨⟨Z369,Z3884,Z369,Z369⟩,⟨Z1366,Z5096,Z1366,Z1366⟩,⟨Z2182,(R Z5871 u112 112),Z2182,Z2182⟩,⟨(R u44 Z3087 44),(R (R Z7268 u18 18) u82 82),(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4636 u112 112),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1500,Z5239,Z1500,Z1500⟩,⟨Z2360,(R (R Z6207 u18 18) u82 82),Z2360,Z2360⟩,⟨(R u127 Z3250 127),Z7657,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z758,(R Z4834 u112 112),Z758,Z758⟩,⟨Z1810,Z5502,Z1810,Z1810⟩,⟨(R u113 Z2624 113),Z6603,(R u113 Z2624 113),(R u113 Z2624 113)⟩,Z3463⟩⟩,⟨⟨⟨Z194,Z3759,Z194,Z194⟩,⟨Z1189,(R (R Z4987 u76 76) u112 112),Z1189,Z1189⟩,⟨Z2105,Z5735,Z2105,Z2105⟩,⟨(R u113 Z2943 113),(R (R (R Z7205 u18 18) u82 82) u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u1 Z415 1),Z4038,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1400,Z5116,Z1400,Z1400⟩,⟨Z2241,(R (R Z6102 u18 18) u82 82),Z2241,Z2241⟩,⟨Z3124,(R (R (R Z7290 u18 18) u82 82) u118 118),Z3124,Z3124⟩⟩,⟨⟨Z690,Z4721,Z690,Z690⟩,⟨(R u86 Z1540 86),Z5295,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u102 Z2394 102),Z6255,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3266 63),Z7734,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z4881,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u44 (R u36 Z1835 36) 44),(R Z5524 u90 90),(R u44 (R u36 Z1835 36) 44),(R u44 (R u36 Z1835 36) 44)⟩,⟨Z2684,(R Z6667 u118 118),Z2684,Z2684⟩,Z3543⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3596,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z969,(R Z4914 u76 76),Z969,Z969⟩,⟨(R u102 Z1961 102),(R Z5571 u90 90),(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2764,(R Z6949 u88 88),Z2764,Z2764⟩⟩,⟨⟨(R u102 Z277 102),Z3826,(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R Z1285 u90 90),(R Z5033 u76 76),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨(R u44 Z2137 44),(R Z5832 u112 112),(R u44 Z2137 44),(R u44 Z2137 44)⟩,⟨Z3002,(R (R Z7227 u18 18) u82 82),Z3002,Z3002⟩⟩,⟨⟨Z481,Z4206,Z481,Z481⟩,⟨Z1438,Z5173,Z1438,Z1438⟩,⟨(R u44 (R u36 Z2262 36) 44),Z6156,(R u44 (R u36 Z2262 36) 44),(R u44 (R u36 Z2262 36) 44)⟩,⟨Z3198,(R Z7509 u88 88),Z3198,Z3198⟩⟩,⟨⟨Z721,Z4765,Z721,Z721⟩,⟨Z1644,Z5441,Z1644,Z1644⟩,⟨(R u113 Z2528 113),Z6460,(R u113 Z2528 113),(R u113 Z2528 113)⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3644,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u86 Z1053 86),(R Z4934 u76 76),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2010,Z5632,Z2010,Z2010⟩,⟨(R u127 Z2841 127),(R (R Z7052 u18 18) u82 82),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u15 Z320 15),Z3866,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1341,(R (R Z5051 u76 76) u112 112),Z1341,Z1341⟩,⟨Z2154,Z5855,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R Z7254 u18 18) u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4406 u90 90) u112 112),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1480,Z5215,Z1480,Z1480⟩,⟨Z2342,(R (R Z6190 u18 18) u82 82),Z2342,Z2342⟩,⟨(R Z3229 u118 118),(R Z7536 u88 88),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4809 u112 112),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1712,Z5485,Z1712,Z1712⟩,⟨(R u49 Z2549 49),Z6559,(R u49 Z2549 49),(R u49 Z2549 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3704,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1154,(R (R Z4968 u76 76) u90 90),Z1154,Z1154⟩,⟨(R u36 Z2047 36),(R Z5694 u112 112),(R u36 Z2047 36),(R u36 Z2047 36)⟩,⟨Z2902,(R (R Z7181 u18 18) u82 82),Z2902,Z2902⟩⟩,⟨⟨Z377,Z3978,Z377,Z377⟩,⟨Z1381,Z5100,Z1381,Z1381⟩,⟨(R Z2186 u108 108),(R (R Z6034 u18 18) u82 82),(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3101,(R (R Z7272 u18 18) u82 82),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z646 79),Z4661,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1506,(R Z5254 u112 112),Z1506,Z1506⟩,⟨(R Z2369 u38 38),(R (R Z6218 u18 18) u82 82),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3254 127),Z7670,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u15 Z762 15),Z4842,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z5506,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2635 113),Z6615,(R u113 Z2635 113),(R u113 Z2635 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1199,(R Z4991 u76 76),Z1199,Z1199⟩,⟨Z2110,Z5740,Z2110,Z2110⟩,⟨(R u113 Z2953 113),(R (R (R Z7209 u18 18) u82 82) u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4066 u76 76) u90 90),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1404,Z5131,Z1404,Z1404⟩,⟨(R u44 Z2246 44),(R Z6116 u88 88),(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨(R u127 Z3151 127),(R Z7309 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,(R (R Z4737 u76 76) u90 90),Z695,Z695⟩,⟨(R Z1549 u90 90),(R Z5307 u112 112),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6354 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3270 63),Z7758,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),Z4888,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),(R Z5531 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R Z2694 u100 100),(R Z6703 u118 118),(R Z2694 u100 100),(R Z2694 u100 100)⟩,Z3560⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3616,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z979,(R Z4918 u76 76),Z979,Z979⟩,⟨(R (R u102 Z1971 102) u118 118),(R Z5580 u90 90),(R (R u102 Z1971 102) u118 118),(R (R u102 Z1971 102) u118 118)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R (R Z7039 u18 18) u82 82) u88 88),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z287 86),Z3831,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1291,(R (R Z5038 u76 76) u112 112),Z1291,Z1291⟩,⟨Z2141,Z5836,Z2141,Z2141⟩,⟨Z3012,(R (R Z7231 u18 18) u82 82),Z3012,Z3012⟩⟩,⟨⟨Z485,Z4250,Z485,Z485⟩,⟨(R (R Z1446 u76 76) u90 90),Z5177,(R (R Z1446 u76 76) u90 90),(R (R Z1446 u76 76) u90 90)⟩,⟨Z2303,Z6168,Z2303,Z2303⟩,⟨Z3203,(R Z7513 u88 88),Z3203,Z3203⟩⟩,⟨⟨(R u15 Z728 15),(R Z4770 u90 90),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1654 u88 88),(R Z5450 u112 112),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u113 Z2532 113),Z6495,(R u113 Z2532 113),(R u113 Z2532 113)⟩,Z3328⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),Z3663,(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨Z1064,(R Z4954 u76 76),Z1064,Z1064⟩,⟨Z2024,(R Z5647 u112 112),Z2024,Z2024⟩,⟨(R u127 Z2850 127),(R Z7094 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3875,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1349,(R Z5055 u76 76),Z1349,Z1349⟩,⟨Z2168,(R Z5859 u112 112),Z2168,Z2168⟩,⟨(R u127 Z3057 127),(R (R Z7258 u18 18) u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z555 79),Z4482,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,(R Z5223 u90 90),Z1491,Z1491⟩,⟨Z2347,(R (R Z6196 u18 18) u82 82),Z2347,Z2347⟩,⟨(R u63 Z3237 63),(R Z7563 u88 88),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z749 79),(R Z4813 u90 90),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u102 Z1756 102),Z5491,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6574,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,Z3434⟩⟩,⟨⟨⟨(R u68 Z173 68),Z3739,(R u68 Z173 68),(R u68 Z173 68)⟩,⟨Z1171,(R (R Z4974 u76 76) u90 90),Z1171,Z1171⟩,⟨(R u102 Z2059 102),Z5705,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R (R Z2909 u88 88) u118 118),(R (R (R Z7186 u18 18) u82 82) u118 118),(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩⟩,⟨⟨(R u68 Z386 68),Z4002,(R u68 Z386 68),(R u68 Z386 68)⟩,⟨Z1390,(R Z5104 u90 90),Z1390,Z1390⟩,⟨(R u44 Z2191 44),Z6068,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3112,(R (R Z7277 u18 18) u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z657 79),Z4682,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1513,Z5265,Z1513,Z1513⟩,⟨Z2380,(R (R Z6223 u18 18) u82 82),Z2380,Z2380⟩,⟨(R u127 Z3258 127),Z7688,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z766 15),Z4853,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u44 (R u36 Z1820 36) 44),(R Z5510 u90 90),(R u44 (R u36 Z1820 36) 44),(R u44 (R u36 Z1820 36) 44)⟩,⟨(R u36 Z2664 36),Z6639,(R u36 Z2664 36),(R u36 Z2664 36)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z237 65),Z3769,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1204 u22 22),(R Z5000 u76 76),(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨Z2116,(R Z5747 u112 112),Z2116,Z2116⟩,⟨Z2961,(R (R (R Z7214 u18 18) u82 82) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z449 65),(R Z4096 u76 76),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1408,Z5137,Z1408,Z1408⟩,⟨(R u44 (R u36 Z2250 36) 44),Z6127,(R u44 (R u36 Z2250 36) 44),(R u44 (R u36 Z2250 36) 44)⟩,⟨(R u127 Z3162 127),Z7377,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z703,(R Z4744 u76 76),Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5420 u90 90),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6372 u88 88),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3274 63),Z7831,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z940,(R Z4894 u112 112),Z940,Z940⟩,⟨(R u102 Z1900 102),(R (R Z5538 u90 90) u112 112),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2699 u100 100),(R (R (R Z6903 u18 18) u82 82) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,Z3572⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3620,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1005,(R (R Z4923 u76 76) u90 90),Z1005,Z1005⟩,⟨(R (R u102 Z1975 102) u118 118),Z5587,(R (R u102 Z1975 102) u118 118),(R (R u102 Z1975 102) u118 118)⟩,⟨(R u63 Z2811 63),(R (R Z7043 u18 18) u82 82),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u102 Z291 102),Z3845,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨Z1298,(R (R Z5043 u76 76) u112 112),Z1298,Z1298⟩,⟨Z2146,Z5842,Z2146,Z2146⟩,⟨(R Z3016 u90 90),(R (R (R Z7236 u18 18) u82 82) u118 118),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),(R Z4354 u112 112),(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨Z1465,Z5186,Z1465,Z1465⟩,⟨Z2326,(R (R Z6174 u18 18) u82 82),Z2326,Z2326⟩,⟨Z3215,(R (R Z7520 u88 88) u118 118),Z3215,Z3215⟩⟩,⟨⟨(R u15 Z734 15),Z4781,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5457,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2537 113),Z6535,(R u113 Z2537 113),(R u113 Z2537 113)⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3680,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),(R Z4960 u76 76),(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2029,Z5656,Z2029,Z2029⟩,⟨Z2871,Z7136,Z2871,Z2871⟩⟩,⟨⟨(R u79 Z344 79),Z3880,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1356,(R Z5069 u112 112),Z1356,Z1356⟩,⟨Z2172,(R Z5865 u112 112),Z2172,Z2172⟩,⟨Z3068,(R (R (R Z7263 u18 18) u82 82) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u44 Z581 44),Z4542,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1495,(R (R Z5231 u90 90) u112 112),Z1495,Z1495⟩,⟨Z2352,(R (R Z6202 u18 18) u82 82),Z2352,Z2352⟩,⟨(R u63 Z3244 63),Z7643,(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z753 79),(R Z4823 u90 90),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u36 Z1771 36),Z5497,(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2610 49),Z6587,(R u49 Z2610 49),(R u49 Z2610 49)⟩,Z3455⟩⟩,⟨⟨⟨(R (R u68 Z190 68) u100 100),Z3746,(R (R u68 Z190 68) u100 100),(R (R u68 Z190 68) u100 100)⟩,⟨(R Z1180 u88 88),(R (R Z4978 u76 76) u90 90),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5730,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u49 Z2920 49),(R (R (R Z7200 u18 18) u82 82) u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u68 Z397 68),Z4026,(R u68 Z397 68),(R u68 Z397 68)⟩,⟨Z1395,(R Z5110 u90 90),Z1395,Z1395⟩,⟨(R Z2236 u108 108),Z6087,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3120 u108 108),(R (R Z7282 u18 18) u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z669,(R Z4710 u112 112),Z669,Z669⟩,⟨Z1530,Z5289,Z1530,Z1530⟩,⟨Z2384,(R (R (R Z6228 u18 18) u82 82) u118 118),Z2384,Z2384⟩,⟨(R u127 Z3262 127),Z7715,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨(R u79 Z787 79),Z4858,(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u44 (R u36 Z1826 36) 44),(R Z5518 u90 90),(R u44 (R u36 Z1826 36) 44),(R u44 (R u36 Z1826 36) 44)⟩,⟨Z2669,(R Z6648 u118 118),Z2669,Z2669⟩,Z3536⟩⟩,⟨⟨⟨Z247,Z3794,Z247,Z247⟩,⟨Z1248,(R Z5007 u76 76),Z1248,Z1248⟩,⟨Z2125,Z5751,Z2125,Z2125⟩,⟨Z2978,(R (R Z7218 u18 18) u82 82),Z2978,Z2978⟩⟩,⟨⟨Z459,(R (R Z4108 u76 76) u112 112),Z459,Z459⟩,⟨Z1412,Z5145,Z1412,Z1412⟩,⟨(R u44 Z2254 44),Z6136,(R u44 Z2254 44),(R u44 Z2254 44)⟩,⟨(R u127 Z3166 127),(R Z7404 u88 88),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z709,(R Z4748 u76 76),Z709,Z709⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5426 u90 90),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2511 49),(R (R Z6396 u88 88) u118 118),(R u49 Z2511 49),(R u49 Z2511 49)⟩,(R u127 Z3295 127)⟩,⟨⟨Z950,Z4901,Z950,Z950⟩,⟨(R u102 Z1907 102),(R Z5559 u90 90),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u49 Z2719 49),(R (R Z6909 u18 18) u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3593,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z965,(R (R Z4907 u76 76) u90 90),Z965,Z965⟩,⟨(R u102 Z1954 102),(R Z5567 u90 90),(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u113 Z2745 113),(R (R (R Z6915 u18 18) u82 82) u118 118),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z3816,(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨Z1280,(R Z5029 u76 76),Z1280,Z1280⟩,⟨Z2134,(R Z5824 u112 112),Z2134,Z2134⟩,⟨Z2992,(R (R Z7224 u18 18) u82 82),Z2992,Z2992⟩⟩,⟨⟨Z473,Z4158,Z473,Z473⟩,⟨Z1425,(R Z5168 u112 112),Z1425,Z1425⟩,⟨(R u44 (R u36 Z2259 36) 44),Z6147,(R u44 (R u36 Z2259 36) 44),(R u44 (R u36 Z2259 36) 44)⟩,⟨Z3195,(R Z7503 u88 88),Z3195,Z3195⟩⟩,⟨⟨Z718,Z4757,Z718,Z718⟩,⟨Z1629,Z5436,Z1629,Z1629⟩,⟨(R u113 Z2525 113),Z6428,(R u113 Z2525 113),(R u113 Z2525 113)⟩,Z3318⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3639,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1046 u22 22),(R Z4930 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2002,Z5605,Z2002,Z2002⟩,⟨(R u127 Z2834 127),(R (R Z7049 u18 18) u82 82),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u15 Z305 15),Z3860,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R Z1310 u18 18),(R Z5048 u76 76),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R u44 Z2151 44),(R Z5848 u112 112),(R u44 Z2151 44),(R u44 Z2151 44)⟩,⟨(R u63 Z3036 63),(R (R Z7247 u18 18) u82 82),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u15 Z513 15),Z4362,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1471,Z5191,Z1471,Z1471⟩,⟨Z2338,(R (R Z6184 u18 18) u82 82),Z2338,Z2338⟩,⟨(R Z3225 u118 118),(R Z7528 u88 88),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u79 Z742 79),Z4806,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5462,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2544 49),Z6544,(R u49 Z2544 49),(R u49 Z2544 49)⟩,Z3397⟩⟩,⟨⟨⟨(R u68 (R u65 Z117 65) 68),Z3699,(R u68 (R u65 Z117 65) 68),(R u68 (R u65 Z117 65) 68)⟩,⟨Z1129,(R Z4965 u76 76),Z1129,Z1129⟩,⟨Z2038,(R Z5683 u112 112),Z2038,Z2038⟩,⟨Z2883,(R (R Z7176 u18 18) u82 82),Z2883,Z2883⟩⟩,⟨⟨(R Z374 u4 4),Z3885,(R Z374 u4 4),(R Z374 u4 4)⟩,⟨Z1369,Z5097,Z1369,Z1369⟩,⟨(R Z2183 u108 108),Z5872,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u44 Z3091 44),(R (R Z7269 u18 18) u82 82),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨(R u15 Z632 15),Z4638,(R u15 Z632 15),(R u15 Z632 15)⟩,⟨Z1501,Z5240,Z1501,Z1501⟩,⟨Z2361,(R (R Z6208 u18 18) u82 82),Z2361,Z2361⟩,⟨(R u127 Z3251 127),Z7660,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u15 Z759 15),Z4835,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1811,(R Z5503 u112 112),Z1811,Z1811⟩,⟨(R u113 Z2632 113),Z6604,(R u113 Z2632 113),(R u113 Z2632 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3760,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1190,(R Z4988 u76 76),Z1190,Z1190⟩,⟨Z2107,Z5736,Z2107,Z2107⟩,⟨(R u113 Z2946 113),(R (R (R Z7206 u18 18) u82 82) u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u1 Z426 1),Z4042,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1401,Z5120,Z1401,Z1401⟩,⟨(R u44 Z2243 44),(R (R Z6103 u18 18) u82 82),(R u44 Z2243 44),(R u44 Z2243 44)⟩,⟨(R u63 Z3127 63),(R (R Z7291 u18 18) u82 82),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,(R Z4733 u76 76),Z691,Z691⟩,⟨(R u86 Z1541 86),(R Z5299 u112 112),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R Z2397 u112 112),Z6256,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨(R u63 Z3267 63),Z7738,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4883,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1871,(R Z5525 u90 90),Z1871,Z1871⟩,⟨Z2686,Z6672,Z2686,Z2686⟩,Z3551⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3613,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z970,(R Z4915 u76 76),Z970,Z970⟩,⟨(R u102 Z1963 102),(R (R Z5573 u90 90) u112 112),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R Z2774 u38 38),Z6975,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u86 Z281 86),Z3827,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨(R Z1286 u90 90),(R Z5034 u76 76),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨(R u44 Z2138 44),(R Z5833 u112 112),(R u44 Z2138 44),(R u44 Z2138 44)⟩,⟨Z3003,(R (R Z7228 u18 18) u82 82),Z3003,Z3003⟩⟩,⟨⟨Z482,Z4210,Z482,Z482⟩,⟨(R (R Z1441 u76 76) u90 90),(R Z5174 u112 112),(R (R Z1441 u76 76) u90 90),(R (R Z1441 u76 76) u90 90)⟩,⟨(R u44 Z2265 44),Z6159,(R u44 Z2265 44),(R u44 Z2265 44)⟩,⟨Z3199,(R (R Z7510 u88 88) u118 118),Z3199,Z3199⟩⟩,⟨⟨Z722,Z4766,Z722,Z722⟩,⟨Z1645,Z5443,Z1645,Z1645⟩,⟨(R u113 Z2529 113),Z6467,(R u113 Z2529 113),(R u113 Z2529 113)⟩,Z3323⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3645,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u86 Z1057 86),(R Z4935 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2015,(R Z5634 u112 112),Z2015,Z2015⟩,⟨(R u127 Z2846 127),(R Z7085 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z328 79),Z3868,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1343,(R (R Z5052 u76 76) u112 112),Z1343,Z1343⟩,⟨Z2155,Z5856,Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R (R (R Z7255 u18 18) u82 82) u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4438,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,(R Z5218 u112 112),Z1481,Z1481⟩,⟨Z2343,(R (R Z6192 u18 18) u82 82),Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z7549 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u79 Z746 79),Z4810,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u36 Z1726 36),Z5486,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2569 113),(R Z6563 u118 118),(R u113 Z2569 113),(R u113 Z2569 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3706,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1155,(R (R Z4971 u76 76) u90 90),Z1155,Z1155⟩,⟨(R u36 Z2048 36),(R Z5702 u112 112),(R u36 Z2048 36),(R u36 Z2048 36)⟩,⟨(R Z2906 u118 118),(R (R Z7182 u18 18) u82 82),(R Z2906 u118 118),(R Z2906 u118 118)⟩⟩,⟨⟨(R Z378 u4 4),Z3982,(R Z378 u4 4),(R Z378 u4 4)⟩,⟨Z1382,Z5101,Z1382,Z1382⟩,⟨Z2187,(R (R Z6035 u18 18) u82 82),Z2187,Z2187⟩,⟨Z3106,(R (R Z7274 u18 18) u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z647 79),(R Z4678 u112 112),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1507,Z5260,Z1507,Z1507⟩,⟨(R Z2370 u38 38),(R (R Z6219 u18 18) u82 82),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3255 127),(R Z7671 u118 118),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨(R u15 Z763 15),Z4846,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),Z5507,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2636 113),(R Z6623 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z226 65),Z3764,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1200,(R Z4995 u76 76),Z1200,Z1200⟩,⟨Z2112,Z5741,Z2112,Z2112⟩,⟨(R u113 Z2955 113),(R (R (R Z7211 u18 18) u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z441 65),(R (R Z4067 u76 76) u90 90),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1405,Z5132,Z1405,Z1405⟩,⟨(R u44 (R u36 Z2247 36) 44),Z6119,(R u44 (R u36 Z2247 36) 44),(R u44 (R u36 Z2247 36) 44)⟩,⟨(R u127 Z3152 127),(R Z7313 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z696,(R Z4738 u76 76),Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5308 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6356 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3271 63),Z7779,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z917,(R Z4890 u112 112),Z917,Z917⟩,⟨(R Z1896 u38 38),(R Z5535 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R Z2696 u100 100),(R (R Z6884 u18 18) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3617,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z988,(R Z4919 u76 76),Z988,Z988⟩,⟨(R u102 Z1972 102),(R (R Z5581 u90 90) u112 112),(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨(R (R Z2778 u22 22) u38 38),(R (R Z7040 u18 18) u82 82),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u102 Z288 102),Z3832,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨Z1292,(R Z5039 u76 76),Z1292,Z1292⟩,⟨Z2143,Z5838,Z2143,Z2143⟩,⟨(R Z3013 u90 90),(R (R Z7232 u18 18) u82 82),(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z492,(R Z4313 u90 90),Z492,Z492⟩,⟨Z1447,(R Z5179 u112 112),Z1447,Z1447⟩,⟨Z2304,(R (R Z6170 u18 18) u82 82),Z2304,Z2304⟩,⟨Z3209,(R Z7515 u88 88),Z3209,Z3209⟩⟩,⟨⟨(R u15 Z730 15),Z4773,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1655,Z5451,Z1655,Z1655⟩,⟨(R u113 Z2533 113),Z6503,(R u113 Z2533 113),(R u113 Z2533 113)⟩,Z3372⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),Z3665,(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨Z1065,(R Z4955 u76 76),Z1065,Z1065⟩,⟨Z2025,(R Z5648 u112 112),Z2025,Z2025⟩,⟨(R u127 Z2852 127),Z7111,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3877,(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1350,(R Z5056 u76 76),Z1350,Z1350⟩,⟨Z2169,Z5861,Z2169,Z2169⟩,⟨(R u127 Z3061 127),(R (R Z7259 u18 18) u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4498 u112 112),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z5224 u90 90),Z1492,Z1492⟩,⟨Z2348,(R (R Z6198 u18 18) u82 82),Z2348,Z2348⟩,⟨(R u63 Z3239 63),(R Z7565 u88 88),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z750 79),(R Z4815 u90 90),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1762 u100 100),Z5492,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2594,Z6575,Z2594,Z2594⟩,Z3437⟩⟩,⟨⟨⟨(R u68 Z179 68),Z3742,(R u68 Z179 68),(R u68 Z179 68)⟩,⟨(R Z1176 u88 88),(R (R (R Z4975 u76 76) u90 90) u112 112),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u102 Z2060 102),Z5725,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R Z2910 u88 88),(R (R Z7187 u18 18) u82 82),(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u68 Z390 68),Z4006,(R u68 Z390 68),(R u68 Z390 68)⟩,⟨Z1392,(R Z5107 u90 90),Z1392,Z1392⟩,⟨Z2229,Z6071,Z2229,Z2229⟩,⟨Z3115,(R (R Z7279 u18 18) u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z658 79),(R Z4694 u112 112),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1516,Z5266,Z1516,Z1516⟩,⟨Z2381,(R (R Z6224 u18 18) u82 82),Z2381,Z2381⟩,⟨(R u127 Z3259 127),Z7694,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z767 15),(R Z4855 u112 112),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R u36 Z1821 36),(R Z5513 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2665,Z6642,Z2665,Z2665⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z238 65),Z3771,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1235,(R Z5001 u76 76),Z1235,Z1235⟩,⟨Z2119,(R Z5748 u112 112),Z2119,Z2119⟩,⟨Z2965,(R (R Z7215 u18 18) u82 82),Z2965,Z2965⟩⟩,⟨⟨(R u65 Z450 65),(R Z4098 u76 76),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1409,Z5141,Z1409,Z1409⟩,⟨(R u44 (R u36 Z2251 36) 44),Z6131,(R u44 (R u36 Z2251 36) 44),(R u44 (R u36 Z2251 36) 44)⟩,⟨(R u127 Z3163 127),Z7380,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z704,(R Z4745 u76 76),Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5423 u90 90),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6375 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3291 127),(R Z7832 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z941,(R Z4898 u112 112),Z941,Z941⟩,⟨(R u102 Z1901 102),(R Z5539 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2700,(R (R Z6904 u18 18) u82 82),Z2700,Z2700⟩,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3632,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u68 Z1006 68),(R Z4924 u76 76),(R u68 Z1006 68),(R u68 Z1006 68)⟩,⟨(R (R u102 Z1976 102) u118 118),(R Z5594 u112 112),(R (R u102 Z1976 102) u118 118),(R (R u102 Z1976 102) u118 118)⟩,⟨(R u63 Z2814 63),(R (R Z7044 u18 18) u82 82),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z3847,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨Z1300,(R Z5044 u76 76),Z1300,Z1300⟩,⟨(R u44 Z2147 44),(R Z5843 u112 112),(R u44 Z2147 44),(R u44 Z2147 44)⟩,⟨(R Z3017 u90 90),(R (R Z7237 u18 18) u82 82),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),(R Z4355 u112 112),(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨Z1467,(R Z5187 u112 112),Z1467,Z1467⟩,⟨Z2327,(R (R Z6176 u18 18) u82 82),Z2327,Z2327⟩,⟨Z3216,(R Z7521 u88 88),Z3216,Z3216⟩⟩,⟨⟨(R u15 Z735 15),(R Z4799 u90 90),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5458,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2538 113),Z6536,(R u113 Z2538 113),(R u113 Z2538 113)⟩,Z3378⟩⟩,⟨⟨⟨Z88,Z3684,Z88,Z88⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R Z4961 u76 76),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2030,Z5657,Z2030,Z2030⟩,⟨Z2872,Z7159,Z2872,Z2872⟩⟩,⟨⟨(R u79 Z346 79),Z3881,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1362,(R Z5088 u90 90),Z1362,Z1362⟩,⟨Z2179,Z5867,Z2179,Z2179⟩,⟨Z3071,(R (R Z7264 u18 18) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R u44 Z584 44),Z4546,(R u44 Z584 44),(R u44 Z584 44)⟩,⟨Z1496,(R Z5232 u90 90),Z1496,Z1496⟩,⟨Z2354,(R (R Z6203 u18 18) u82 82),Z2354,Z2354⟩,⟨(R u63 Z3247 63),Z7645,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z754 79),(R Z4825 u90 90),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1791,Z5498,Z1791,Z1791⟩,⟨(R u113 Z2621 113),Z6588,(R u113 Z2621 113),(R u113 Z2621 113)⟩,Z3456⟩⟩,⟨⟨⟨(R (R (R u68 Z191 68) u76 76) u100 100),Z3749,(R (R (R u68 Z191 68) u76 76) u100 100),(R (R (R u68 Z191 68) u76 76) u100 100)⟩,⟨Z1181,(R Z4980 u76 76),Z1181,Z1181⟩,⟨Z2083,Z5732,Z2083,Z2083⟩,⟨(R u49 Z2921 49),(R (R (R Z7202 u18 18) u82 82) u88 88),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z403 u88 88),Z4030,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1397,(R (R Z5111 u90 90) u112 112),Z1397,Z1397⟩,⟨(R Z2237 u108 108),Z6091,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3121 u108 108),(R (R Z7287 u18 18) u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z671,(R Z4712 u112 112),Z671,Z671⟩,⟨(R u86 Z1534 86),Z5292,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u102 Z2391 102),(R (R Z6230 u18 18) u82 82),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u127 Z3263 127),(R Z7716 u118 118),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u79 Z792 79),Z4876,(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u44 (R u36 Z1829 36) 44),(R Z5519 u90 90),(R u44 (R u36 Z1829 36) 44),(R u44 (R u36 Z1829 36) 44)⟩,⟨Z2678,Z6652,Z2678,Z2678⟩,Z3538⟩⟩,⟨⟨⟨Z249,Z3797,Z249,Z249⟩,⟨Z1259,(R (R Z5008 u76 76) u112 112),Z1259,Z1259⟩,⟨Z2128,Z5752,Z2128,Z2128⟩,⟨Z2984,(R (R Z7219 u18 18) u82 82),Z2984,Z2984⟩⟩,⟨⟨Z460,(R Z4110 u76 76),Z460,Z460⟩,⟨Z1413,Z5146,Z1413,Z1413⟩,⟨(R u44 Z2255 44),Z6139,(R u44 Z2255 44),(R u44 Z2255 44)⟩,⟨Z3175,Z7416,Z3175,Z3175⟩⟩,⟨⟨Z714,(R Z4749 u76 76),Z714,Z714⟩,⟨Z1606,(R (R Z5427 u90 90) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2514 49),Z6412,(R u49 Z2514 49),(R u49 Z2514 49)⟩,(R u127 Z3297 127)⟩,⟨⟨Z951,Z4902,Z951,Z951⟩,⟨Z1911,(R (R Z5562 u90 90) u112 112),Z1911,Z1911⟩,⟨(R u113 Z2738 113),(R (R Z6910 u18 18) u82 82),(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3594,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z966,(R Z4908 u76 76),Z966,Z966⟩,⟨(R u102 Z1955 102),(R (R Z5568 u90 90) u112 112),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2750 u118 118),(R (R Z6916 u18 18) u82 82),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z3817,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R Z1282 u90 90),(R Z5030 u76 76),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2135,Z5825,Z2135,Z2135⟩,⟨Z2994,(R (R (R Z7225 u18 18) u82 82) u118 118),Z2994,Z2994⟩⟩,⟨⟨Z475,Z4194,Z475,Z475⟩,⟨Z1427,Z5169,Z1427,Z1427⟩,⟨(R u44 (R u36 Z2260 36) 44),Z6148,(R u44 (R u36 Z2260 36) 44),(R u44 (R u36 Z2260 36) 44)⟩,⟨Z3196,(R Z7504 u88 88),Z3196,Z3196⟩⟩,⟨⟨Z719,Z4761,Z719,Z719⟩,⟨Z1630,(R Z5439 u112 112),Z1630,Z1630⟩,⟨(R u113 Z2526 113),Z6455,(R u113 Z2526 113),(R u113 Z2526 113)⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3641,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),(R Z4931 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2004,Z5606,Z2004,Z2004⟩,⟨(R u127 Z2837 127),(R (R Z7050 u18 18) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u15 Z308 15),Z3861,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1311,(R Z5049 u76 76),Z1311,Z1311⟩,⟨(R u44 Z2152 44),(R Z5849 u112 112),(R u44 Z2152 44),(R u44 Z2152 44)⟩,⟨(R u63 Z3037 63),(R (R Z7248 u18 18) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z517 15),(R Z4369 u90 90),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1478,(R Z5208 u90 90),Z1478,Z1478⟩,⟨Z2339,(R (R Z6186 u18 18) u82 82),Z2339,Z2339⟩,⟨(R Z3227 u118 118),(R Z7530 u88 88),(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u79 Z743 79),Z4807,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5463,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2546 49),Z6548,(R u49 Z2546 49),(R u49 Z2546 49)⟩,Z3399⟩⟩,⟨⟨⟨(R u68 (R u65 Z118 65) 68),Z3701,(R u68 (R u65 Z118 65) 68),(R u68 (R u65 Z118 65) 68)⟩,⟨Z1130,(R (R Z4966 u76 76) u90 90),Z1130,Z1130⟩,⟨Z2039,(R Z5689 u112 112),Z2039,Z2039⟩,⟨Z2884,(R (R Z7178 u18 18) u82 82),Z2884,Z2884⟩⟩,⟨⟨(R Z375 u4 4),Z3886,(R Z375 u4 4),(R Z375 u4 4)⟩,⟨Z1370,(R Z5098 u112 112),Z1370,Z1370⟩,⟨(R Z2184 u108 108),Z5883,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3093,(R (R (R Z7270 u18 18) u82 82) u118 118),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z634 15),Z4646,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1503,(R Z5243 u112 112),Z1503,Z1503⟩,⟨Z2364,(R (R Z6210 u18 18) u82 82),Z2364,Z2364⟩,⟨(R u127 Z3252 127),Z7667,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4836,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z5504 u112 112),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2633 113),Z6607,(R u113 Z2633 113),(R u113 Z2633 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3761,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1191,(R Z4989 u76 76),Z1191,Z1191⟩,⟨Z2108,Z5737,Z2108,Z2108⟩,⟨(R u113 Z2947 113),(R (R (R Z7207 u18 18) u82 82) u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z434 65),Z4046,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1402,(R Z5123 u112 112),Z1402,Z1402⟩,⟨(R u44 (R u36 Z2244 36) 44),(R (R Z6104 u18 18) u82 82),(R u44 (R u36 Z2244 36) 44),(R u44 (R u36 Z2244 36) 44)⟩,⟨(R u63 Z3128 63),(R (R (R Z7292 u18 18) u82 82) u118 118),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z692,(R Z4734 u76 76),Z692,Z692⟩,⟨Z1542,Z5301,Z1542,Z1542⟩,⟨Z2401,Z6267,Z2401,Z2401⟩,⟨(R u63 Z3268 63),Z7751,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z4885 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1892 u38 38),(R Z5527 u90 90),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨Z2688,Z6691,Z2688,Z2688⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3614,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z975,(R Z4916 u76 76),Z975,Z975⟩,⟨(R u102 Z1965 102),(R Z5574 u90 90),(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R Z2775 u22 22),Z6991,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z3829,(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1287,(R Z5036 u76 76),Z1287,Z1287⟩,⟨(R u44 Z2139 44),(R Z5834 u112 112),(R u44 Z2139 44),(R u44 Z2139 44)⟩,⟨Z3005,(R (R Z7229 u18 18) u82 82),Z3005,Z3005⟩⟩,⟨⟨Z483,(R Z4238 u112 112),Z483,Z483⟩,⟨(R (R Z1443 u76 76) u90 90),Z5175,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2295,(R Z6163 u118 118),Z2295,Z2295⟩,⟨Z3200,(R Z7511 u88 88),Z3200,Z3200⟩⟩,⟨⟨Z723,Z4767,Z723,Z723⟩,⟨Z1648,Z5448,Z1648,Z1648⟩,⟨(R u113 Z2530 113),Z6468,(R u113 Z2530 113),(R u113 Z2530 113)⟩,Z3324⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3651,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u86 Z1058 86),(R (R Z4952 u76 76) u90 90),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2016,(R Z5639 u112 112),Z2016,Z2016⟩,⟨(R u127 Z2847 127),(R Z7086 u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z331 79),Z3873,(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1344,(R (R Z5053 u76 76) u112 112),Z1344,Z1344⟩,⟨Z2156,(R Z5857 u112 112),Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R (R Z7256 u18 18) u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z550 79),(R Z4454 u112 112),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,Z5219,Z1482,Z1482⟩,⟨Z2344,(R (R Z6194 u18 18) u82 82),Z2344,Z2344⟩,⟨(R u63 Z3233 63),(R Z7561 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4811,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1737 u38 38),Z5488,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2570 113),Z6568,(R u113 Z2570 113),(R u113 Z2570 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3726,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,(R (R Z4972 u76 76) u90 90),Z1167,Z1167⟩,⟨(R u36 Z2049 36),(R Z5703 u112 112),(R u36 Z2049 36),(R u36 Z2049 36)⟩,⟨(R (R Z2907 u88 88) u118 118),(R (R Z7184 u18 18) u82 82),(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R Z379 u4 4),(R Z3994 u90 90),(R Z379 u4 4),(R Z379 u4 4)⟩,⟨Z1388,(R Z5102 u90 90),Z1388,Z1388⟩,⟨(R Z2188 u108 108),(R (R Z6036 u18 18) u82 82),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3108,(R (R Z7275 u18 18) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z648 79),(R Z4680 u112 112),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1510,Z5261,Z1510,Z1510⟩,⟨(R Z2372 u38 38),(R (R Z6220 u18 18) u82 82),(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3256 127),Z7672,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u15 Z764 15),Z4847,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1817,Z5508,Z1817,Z1817⟩,⟨Z2645,Z6631,Z2645,Z2645⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3765,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1201,(R (R Z4998 u76 76) u112 112),Z1201,Z1201⟩,⟨Z2113,(R Z5743 u112 112),Z2113,Z2113⟩,⟨(R u113 Z2956 113),(R (R (R Z7212 u18 18) u82 82) u88 88),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4078 u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1406,(R Z5134 u112 112),Z1406,Z1406⟩,⟨(R u44 Z2248 44),Z6123,(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3153 127),Z7336,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z697,(R Z4739 u76 76),Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5418 u90 90),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z6363 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3272 63),(R Z7828 u118 118),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z922,Z4891,Z922,Z922⟩,⟨Z1897,(R Z5536 u90 90),Z1897,Z1897⟩,⟨(R Z2697 u100 100),(R Z6887 u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3618,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z991 u4 4) u18 18),(R Z4920 u76 76),(R (R Z991 u4 4) u18 18),(R (R Z991 u4 4) u18 18)⟩,⟨(R (R u102 Z1973 102) u118 118),(R (R Z5582 u90 90) u112 112),(R (R u102 Z1973 102) u118 118),(R (R u102 Z1973 102) u118 118)⟩,⟨(R (R Z2779 u22 22) u38 38),(R (R Z7041 u18 18) u82 82),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z3842,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1294,(R Z5040 u76 76),Z1294,Z1294⟩,⟨Z2144,(R Z5839 u112 112),Z2144,Z2144⟩,⟨(R Z3014 u90 90),(R (R Z7234 u18 18) u82 82),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z503,(R Z4315 u90 90),Z503,Z503⟩,⟨Z1452,Z5180,Z1452,Z1452⟩,⟨Z2318,(R (R Z6171 u18 18) u82 82),Z2318,Z2318⟩,⟨Z3210,(R Z7518 u88 88),Z3210,Z3210⟩⟩,⟨⟨(R u15 Z731 15),Z4777,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R Z1656 u88 88),Z5452,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2534 113),Z6519,(R u113 Z2534 113),(R u113 Z2534 113)⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3666,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1075,(R Z4958 u76 76),Z1075,Z1075⟩,⟨Z2027,(R Z5649 u112 112),Z2027,Z2027⟩,⟨Z2855,Z7131,Z2855,Z2855⟩⟩,⟨⟨(R u79 Z341 79),Z3878,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1351,(R Z5059 u90 90),Z1351,Z1351⟩,⟨Z2170,(R Z5863 u112 112),Z2170,Z2170⟩,⟨(R u127 Z3062 127),(R (R Z7261 u18 18) u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z557 79),Z4502,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1493,(R Z5228 u90 90),Z1493,Z1493⟩,⟨Z2349,(R (R Z6199 u18 18) u82 82),Z2349,Z2349⟩,⟨(R u63 Z3241 63),Z7581,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z751 79),(R Z4819 u90 90),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1765,(R Z5495 u112 112),Z1765,Z1765⟩,⟨(R u49 Z2597 49),Z6576,(R u49 Z2597 49),(R u49 Z2597 49)⟩,Z3452⟩⟩,⟨⟨⟨(R (R u68 Z188 68) u76 76),Z3743,(R (R u68 Z188 68) u76 76),(R (R u68 Z188 68) u76 76)⟩,⟨(R Z1177 u88 88),(R (R Z4976 u76 76) u90 90),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2066,(R Z5728 u112 112),Z2066,Z2066⟩,⟨(R (R Z2911 u88 88) u118 118),(R (R Z7194 u18 18) u82 82),(R (R Z2911 u88 88) u118 118),(R (R Z2911 u88 88) u118 118)⟩⟩,⟨⟨(R u68 Z392 68),Z4018,(R u68 Z392 68),(R u68 Z392 68)⟩,⟨Z1393,(R Z5108 u90 90),Z1393,Z1393⟩,⟨Z2230,Z6076,Z2230,Z2230⟩,⟨(R Z3118 u108 108),(R (R Z7280 u18 18) u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4696 u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1519,Z5286,Z1519,Z1519⟩,⟨(R u102 Z2382 102),(R (R (R Z6226 u18 18) u82 82) u118 118),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u127 Z3260 127),Z7702,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z768 15),Z4856,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u44 (R u36 Z1823 36) 44),(R Z5514 u90 90),(R u44 (R u36 Z1823 36) 44),(R u44 (R u36 Z1823 36) 44)⟩,⟨(R u36 Z2666 36),Z6643,(R u36 Z2666 36),(R u36 Z2666 36)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z239 65),Z3773,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1236,(R Z5005 u76 76),Z1236,Z1236⟩,⟨Z2121,(R Z5749 u112 112),Z2121,Z2121⟩,⟨Z2976,(R (R Z7216 u18 18) u82 82),Z2976,Z2976⟩⟩,⟨⟨(R u65 Z452 65),(R Z4100 u76 76),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1410,Z5142,Z1410,Z1410⟩,⟨(R u44 Z2252 44),Z6132,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3164 127),(R Z7381 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z707,(R Z4746 u76 76),Z707,Z707⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5424 u90 90),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2478,(R Z6376 u88 88),Z2478,Z2478⟩,⟨(R u127 Z3292 127),Z7839,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z948,(R Z4899 u112 112),Z948,Z948⟩,⟨(R u102 Z1905 102),(R Z5540 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u49 Z2706 49),(R (R Z6905 u18 18) u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3633,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u68 Z1016 68),(R Z4925 u76 76),(R u68 Z1016 68),(R u68 Z1016 68)⟩,⟨Z1977,Z5601,Z1977,Z1977⟩,⟨(R u63 Z2815 63),(R (R Z7045 u18 18) u82 82),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z3848,(R u102 (R u86 Z293 86) 102),(R u102 (R u86 Z293 86) 102)⟩,⟨Z1301,(R Z5045 u76 76),Z1301,Z1301⟩,⟨(R u44 Z2148 44),Z5845,(R u44 Z2148 44),(R u44 Z2148 44)⟩,⟨(R u63 Z3019 63),(R (R Z7241 u18 18) u82 82),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R Z510 u90 90),(R Z4356 u112 112),(R Z510 u90 90),(R Z510 u90 90)⟩,⟨Z1468,(R Z5188 u112 112),Z1468,Z1468⟩,⟨Z2328,(R (R (R Z6178 u18 18) u82 82) u88 88),Z2328,Z2328⟩,⟨Z3219,(R Z7522 u88 88),Z3219,Z3219⟩⟩,⟨⟨(R u15 Z737 15),Z4800,(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5459,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2540 113),Z6539,(R u113 Z2540 113),(R u113 Z2540 113)⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3686,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R Z4962 u76 76) u112 112),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨(R u36 Z2035 36),(R Z5659 u112 112),(R u36 Z2035 36),(R u36 Z2035 36)⟩,⟨Z2875,Z7169,Z2875,Z2875⟩⟩,⟨⟨Z353,Z3882,Z353,Z353⟩,⟨Z1363,Z5090,Z1363,Z1363⟩,⟨Z2180,(R Z5869 u112 112),Z2180,Z2180⟩,⟨(R u44 Z3079 44),(R (R Z7265 u18 18) u82 82),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨(R Z586 u4 4),Z4630,(R Z586 u4 4),(R Z586 u4 4)⟩,⟨Z1497,(R Z5234 u90 90),Z1497,Z1497⟩,⟨Z2355,(R (R Z6204 u18 18) u82 82),Z2355,Z2355⟩,⟨(R u127 Z3248 127),Z7649,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4827,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1808,(R Z5499 u112 112),Z1808,Z1808⟩,⟨(R u113 Z2622 113),Z6591,(R u113 Z2622 113),(R u113 Z2622 113)⟩,Z3458⟩⟩,⟨⟨⟨(R (R (R u68 Z192 68) u76 76) u100 100),Z3756,(R (R (R u68 Z192 68) u76 76) u100 100),(R (R (R u68 Z192 68) u76 76) u100 100)⟩,⟨Z1187,(R Z4984 u76 76),Z1187,Z1187⟩,⟨Z2084,Z5733,Z2084,Z2084⟩,⟨(R u49 Z2932 49),(R (R (R Z7203 u18 18) u82 82) u88 88),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨Z406,(R Z4034 u112 112),Z406,Z406⟩,⟨Z1398,(R Z5112 u90 90),Z1398,Z1398⟩,⟨(R Z2238 u108 108),(R Z6095 u118 118),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3122 u108 108),(R (R (R Z7288 u18 18) u82 82) u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z688,(R Z4714 u112 112),Z688,Z688⟩,⟨(R u86 Z1535 86),Z5293,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u102 Z2392 102),(R (R Z6231 u18 18) u82 82),(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨Z3264,(R Z7728 u118 118),Z3264,Z3264⟩⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z4879 u112 112),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u36 Z1830 36),(R Z5520 u90 90),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2680,Z6659,Z2680,Z2680⟩,Z3540⟩⟩,⟨⟨⟨Z258,Z3810,Z258,Z258⟩,⟨Z1273,(R Z5009 u76 76),Z1273,Z1273⟩,⟨Z2130,Z5818,Z2130,Z2130⟩,⟨Z2986,(R (R Z7220 u18 18) u82 82),Z2986,Z2986⟩⟩,⟨⟨Z470,(R Z4114 u76 76),Z470,Z470⟩,⟨Z1414,Z5147,Z1414,Z1414⟩,⟨(R u44 (R u36 Z2256 36) 44),Z6140,(R u44 (R u36 Z2256 36) 44),(R u44 (R u36 Z2256 36) 44)⟩,⟨Z3177,Z7437,Z3177,Z3177⟩⟩,⟨⟨Z715,(R Z4750 u76 76),Z715,Z715⟩,⟨Z1617,(R Z5428 u90 90),Z1617,Z1617⟩,⟨(R u49 Z2515 49),Z6416,(R u49 Z2515 49),(R u49 Z2515 49)⟩,(R u127 Z3299 127)⟩,⟨⟨Z960,Z4903,Z960,Z960⟩,⟨Z1923,(R Z5563 u90 90),Z1923,Z1923⟩,⟨(R u113 Z2739 113),(R (R Z6911 u18 18) u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3595,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z967,(R Z4910 u76 76),Z967,Z967⟩,⟨(R u102 Z1957 102),(R Z5569 u90 90),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2755,(R Z6947 u88 88),Z2755,Z2755⟩⟩,⟨⟨(R u86 Z276 86),Z3823,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R Z1283 u90 90),(R (R Z5032 u76 76) u112 112),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2136,(R Z5828 u112 112),Z2136,Z2136⟩,⟨Z2997,(R (R Z7226 u18 18) u82 82),Z2997,Z2997⟩⟩,⟨⟨Z478,(R Z4198 u90 90),Z478,Z478⟩,⟨Z1429,Z5172,Z1429,Z1429⟩,⟨(R u44 Z2261 44),Z6155,(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3197,(R Z7505 u88 88),Z3197,Z3197⟩⟩,⟨⟨Z720,(R Z4764 u112 112),Z720,Z720⟩,⟨Z1631,Z5440,Z1631,Z1631⟩,⟨(R u113 Z2527 113),Z6456,(R u113 Z2527 113),(R u113 Z2527 113)⟩,Z3320⟩⟩,⟨⟨⟨Z35,Z3642,Z35,Z35⟩,⟨(R u86 Z1052 86),(R (R Z4933 u76 76) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2009,(R Z5628 u112 112),Z2009,Z2009⟩,⟨(R u127 Z2840 127),(R (R (R Z7051 u18 18) u82 82) u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u15 Z309 15),Z3864,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨(R Z1314 u18 18),(R Z5050 u76 76),(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨Z2153,(R Z5853 u112 112),Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z7250 u18 18) u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4371 u90 90),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1479,Z5211,Z1479,Z1479⟩,⟨Z2340,(R (R Z6188 u18 18) u82 82),Z2340,Z2340⟩,⟨(R Z3228 u118 118),(R Z7532 u88 88),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u79 Z744 79),Z4808,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5484 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2547 49),Z6555,(R u49 Z2547 49),(R u49 Z2547 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3703,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1153,(R (R Z4967 u76 76) u90 90),Z1153,Z1153⟩,⟨Z2040,Z5692,Z2040,Z2040⟩,⟨Z2891,(R (R Z7180 u18 18) u82 82),Z2891,Z2891⟩⟩,⟨⟨(R Z376 u4 4),(R Z3974 u76 76),(R Z376 u4 4),(R Z376 u4 4)⟩,⟨Z1371,Z5099,Z1371,Z1371⟩,⟨(R Z2185 u108 108),Z5915,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3099,(R (R Z7271 u18 18) u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z645 79),(R Z4658 u112 112),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1504,Z5245,Z1504,Z1504⟩,⟨Z2367,(R (R Z6212 u18 18) u82 82),Z2367,Z2367⟩,⟨(R u127 Z3253 127),Z7669,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u15 Z761 15),Z4838,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R Z5505 u112 112),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2634 113),Z6608,(R u113 Z2634 113),(R u113 Z2634 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3762,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1192,(R Z4990 u76 76),Z1192,Z1192⟩,⟨Z2109,(R Z5739 u112 112),Z2109,Z2109⟩,⟨(R u113 Z2952 113),(R (R (R Z7208 u18 18) u82 82) u88 88),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4062 u76 76),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1403,Z5127,Z1403,Z1403⟩,⟨(R u44 Z2245 44),(R Z6115 u88 88),(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨(R u63 Z3140 63),(R Z7308 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,(R Z4736 u76 76),Z694,Z694⟩,⟨(R u86 Z1546 86),(R Z5303 u112 112),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z6287 u118 118),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3269 63),Z7755,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4886,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),(R (R Z5528 u90 90) u112 112),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨Z2691,(R Z6695 u118 118),Z2691,Z2691⟩,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3615,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z977,(R (R Z4917 u76 76) u112 112),Z977,Z977⟩,⟨(R u102 Z1968 102),(R (R Z5577 u90 90) u112 112),(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R Z7037 u18 18) u82 82),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R u86 Z285 86),Z3830,(R u86 Z285 86),(R u86 Z285 86)⟩,⟨Z1289,(R Z5037 u76 76),Z1289,Z1289⟩,⟨(R u44 Z2140 44),Z5835,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3008,(R (R Z7230 u18 18) u82 82),Z3008,Z3008⟩⟩,⟨⟨Z484,Z4242,Z484,Z484⟩,⟨(R (R Z1444 u76 76) u90 90),Z5176,(R (R Z1444 u76 76) u90 90),(R (R Z1444 u76 76) u90 90)⟩,⟨Z2300,(R Z6164 u118 118),Z2300,Z2300⟩,⟨Z3201,(R Z7512 u88 88),Z3201,Z3201⟩⟩,⟨⟨(R u15 Z726 15),Z4769,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),Z5449,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u113 Z2531 113),Z6472,(R u113 Z2531 113),(R u113 Z2531 113)⟩,Z3325⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z3661,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u86 Z1059 86),(R Z4953 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2022,(R Z5643 u112 112),Z2022,Z2022⟩,⟨(R u127 Z2849 127),(R Z7091 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3874,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1345,(R Z5054 u76 76),Z1345,Z1345⟩,⟨Z2167,(R Z5858 u112 112),Z2167,Z2167⟩,⟨(R u127 Z3056 127),(R (R Z7257 u18 18) u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z551 79),Z4458,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,(R Z5222 u90 90),Z1490,Z1490⟩,⟨Z2345,(R (R Z6195 u18 18) u82 82),Z2345,Z2345⟩,⟨(R u63 Z3235 63),(R (R Z7562 u88 88) u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4812,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u102 Z1755 102),(R Z5490 u112 112),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2575 113),Z6572,(R u113 Z2575 113),(R u113 Z2575 113)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3733,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,(R (R Z4973 u76 76) u90 90),Z1168,Z1168⟩,⟨Z2050,(R Z5704 u112 112),Z2050,Z2050⟩,⟨(R (R Z2908 u88 88) u118 118),(R (R Z7185 u18 18) u82 82),(R (R Z2908 u88 88) u118 118),(R (R Z2908 u88 88) u118 118)⟩⟩,⟨⟨Z383,Z3998,Z383,Z383⟩,⟨Z1389,(R Z5103 u90 90),Z1389,Z1389⟩,⟨Z2189,Z6063,Z2189,Z2189⟩,⟨Z3110,(R (R (R Z7276 u18 18) u82 82) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z656 79),Z4681,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1512,(R Z5264 u112 112),Z1512,Z1512⟩,⟨(R u102 Z2379 102),(R (R Z6222 u18 18) u82 82),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3257 127),(R Z7685 u118 118),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z765 15),Z4852,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u36 Z1819 36),(R Z5509 u90 90),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨Z2647,Z6632,Z2647,Z2647⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z232 65),Z3767,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1202,(R Z4999 u76 76),Z1202,Z1202⟩,⟨Z2115,Z5744,Z2115,Z2115⟩,⟨(R u113 Z2958 113),(R (R (R (R Z7213 u18 18) u82 82) u88 88) u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4094 u76 76),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1407,Z5135,Z1407,Z1407⟩,⟨(R u44 Z2249 44),Z6124,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3154 127),Z7346,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z702,(R Z4740 u76 76),Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5419 u90 90),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6364 u88 88),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3273 63),Z7829,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z935,Z4892,Z935,Z935⟩,⟨(R u102 Z1899 102),(R Z5537 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R Z2698 u100 100),(R (R Z6901 u18 18) u82 82),(R Z2698 u100 100),(R Z2698 u100 100)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3619,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u68 Z1004 68),(R Z4922 u76 76),(R u68 Z1004 68),(R u68 Z1004 68)⟩,⟨(R (R u102 Z1974 102) u118 118),(R (R Z5583 u90 90) u112 112),(R (R u102 Z1974 102) u118 118),(R (R u102 Z1974 102) u118 118)⟩,⟨Z2806,(R (R Z7042 u18 18) u82 82),Z2806,Z2806⟩⟩,⟨⟨(R u86 Z290 86),Z3843,(R u86 Z290 86),(R u86 Z290 86)⟩,⟨Z1295,(R Z5041 u76 76),Z1295,Z1295⟩,⟨Z2145,Z5840,Z2145,Z2145⟩,⟨(R Z3015 u90 90),(R (R Z7235 u18 18) u82 82),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),(R Z4353 u112 112),(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨Z1464,(R Z5183 u112 112),Z1464,Z1464⟩,⟨Z2319,(R (R Z6172 u18 18) u82 82),Z2319,Z2319⟩,⟨Z3213,(R Z7519 u88 88),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z732 15),(R Z4780 u112 112),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1657 u88 88),Z5453,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u113 Z2535 113),(R Z6527 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3670,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u86 Z1110 86),(R Z4959 u76 76),(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2028,Z5650,Z2028,Z2028⟩,⟨Z2859,Z7133,Z2859,Z2859⟩⟩,⟨⟨(R u79 Z343 79),Z3879,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1355,Z5066,Z1355,Z1355⟩,⟨Z2171,(R Z5864 u112 112),Z2171,Z2171⟩,⟨(R u127 Z3063 127),(R (R Z7262 u18 18) u82 82),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R Z562 u76 76),(R Z4538 u112 112),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1494,(R Z5229 u90 90),Z1494,Z1494⟩,⟨Z2351,(R (R Z6200 u18 18) u82 82),Z2351,Z2351⟩,⟨(R u63 Z3242 63),Z7636,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4822 u90 90) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R u36 Z1770 36),Z5496,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2598 49),Z6580,(R u49 Z2598 49),(R u49 Z2598 49)⟩,Z3454⟩⟩,⟨⟨⟨(R (R (R u68 Z189 68) u76 76) u100 100),Z3745,(R (R (R u68 Z189 68) u76 76) u100 100),(R (R (R u68 Z189 68) u76 76) u100 100)⟩,⟨(R Z1179 u88 88),(R (R Z4977 u76 76) u90 90),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2072 102),Z5729,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨Z2912,(R (R Z7195 u18 18) u82 82),Z2912,Z2912⟩⟩,⟨⟨Z394,Z4022,Z394,Z394⟩,⟨Z1394,(R Z5109 u90 90),Z1394,Z1394⟩,⟨Z2235,Z6080,Z2235,Z2235⟩,⟨Z3119,(R (R (R Z7281 u18 18) u82 82) u118 118),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z660 79),Z4698,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u86 Z1528 86),(R Z5288 u112 112),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u102 Z2383 102),(R (R (R Z6227 u18 18) u82 82) u118 118),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u127 Z3261 127),Z7714,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z786 79),Z4857,(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u36 Z1824 36),(R (R Z5517 u90 90) u112 112),(R u36 Z1824 36),(R u36 Z1824 36)⟩,⟨(R u36 Z2667 36),(R Z6647 u118 118),(R u36 Z2667 36),(R u36 Z2667 36)⟩,Z3525⟩⟩,⟨⟨⟨Z244,Z3774,Z244,Z244⟩,⟨Z1241,(R Z5006 u76 76),Z1241,Z1241⟩,⟨Z2122,Z5750,Z2122,Z2122⟩,⟨Z2977,(R (R Z7217 u18 18) u82 82),Z2977,Z2977⟩⟩,⟨⟨Z455,(R (R Z4106 u76 76) u112 112),Z455,Z455⟩,⟨Z1411,(R Z5144 u112 112),Z1411,Z1411⟩,⟨(R u44 (R u36 Z2253 36) 44),Z6135,(R u44 (R u36 Z2253 36) 44),(R u44 (R u36 Z2253 36) 44)⟩,⟨(R u127 Z3165 127),Z7382,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z708,(R (R Z4747 u76 76) u112 112),Z708,Z708⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5425 u90 90),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2510 49),(R Z6391 u88 88),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3294 127),(R Z7849 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z949,(R Z4900 u112 112),Z949,Z949⟩,⟨(R u102 Z1906 102),(R Z5541 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u49 Z2707 49),(R (R Z6908 u18 18) u82 82),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3578⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3635,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1018 u82 82) u88 88),(R Z4926 u76 76),(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨Z1978,Z5603,Z1978,Z1978⟩,⟨(R u63 Z2824 63),(R (R Z7046 u18 18) u82 82),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨Z300,Z3849,Z300,Z300⟩,⟨Z1304,(R Z5046 u76 76),Z1304,Z1304⟩,⟨(R u44 Z2149 44),Z5846,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨(R u63 Z3023 63),(R (R Z7245 u18 18) u82 82),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),Z4357,(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1469,(R Z5189 u112 112),Z1469,Z1469⟩,⟨Z2329,(R (R (R Z6180 u18 18) u82 82) u88 88),Z2329,Z2329⟩,⟨Z3222,(R Z7524 u88 88),Z3222,Z3222⟩⟩,⟨⟨(R u15 Z739 15),Z4801,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5460 u112 112),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2542 49),Z6540,(R u49 Z2542 49),(R u49 Z2542 49)⟩,Z3392⟩⟩,⟨⟨⟨(R u68 (R u65 Z115 65) 68),Z3688,(R u68 (R u65 Z115 65) 68),(R u68 (R u65 Z115 65) 68)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),(R Z4963 u76 76),(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R u36 Z2036 36),Z5660,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨Z2878,(R (R (R Z7174 u18 18) u82 82) u88 88),Z2878,Z2878⟩⟩,⟨⟨Z356,Z3883,Z356,Z356⟩,⟨Z1364,Z5091,Z1364,Z1364⟩,⟨Z2181,(R Z5870 u112 112),Z2181,Z2181⟩,⟨(R u44 Z3085 44),(R (R Z7266 u18 18) u82 82),(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4634 u112 112),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1499,Z5236,Z1499,Z1499⟩,⟨Z2358,(R (R Z6206 u18 18) u82 82),Z2358,Z2358⟩,⟨(R u127 Z3249 127),Z7653,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4831,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1809,Z5501,Z1809,Z1809⟩,⟨(R u113 Z2623 113),(R Z6595 u118 118),(R u113 Z2623 113),(R u113 Z2623 113)⟩,Z3460⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u100 100),Z3758,(R (R (R u68 Z193 68) u76 76) u100 100),(R (R (R u68 Z193 68) u76 76) u100 100)⟩,⟨Z1188,(R Z4985 u76 76),Z1188,Z1188⟩,⟨Z2104,(R Z5734 u112 112),Z2104,Z2104⟩,⟨(R u113 Z2940 113),(R (R (R Z7204 u18 18) u82 82) u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4036 u112 112),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1399,(R Z5114 u90 90),Z1399,Z1399⟩,⟨(R Z2240 u108 108),(R Z6096 u118 118),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R Z3123 u108 108),(R (R Z7289 u18 18) u82 82),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z689,(R Z4716 u112 112),Z689,Z689⟩,⟨Z1536,(R Z5294 u112 112),Z1536,Z1536⟩,⟨Z2393,(R (R Z6232 u18 18) u82 82),Z2393,Z2393⟩,⟨(R u63 Z3265 63),(R Z7730 u118 118),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z4880,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u44 (R u36 Z1832 36) 44),(R Z5521 u90 90),(R u44 (R u36 Z1832 36) 44),(R u44 (R u36 Z1832 36) 44)⟩,⟨Z2682,Z6663,Z2682,Z2682⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z270 u22 22) u38 38),Z3813,(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨Z1274,(R Z5010 u76 76),Z1274,Z1274⟩,⟨Z2131,(R Z5819 u112 112),Z2131,Z2131⟩,⟨Z2989,(R (R Z7221 u18 18) u82 82),Z2989,Z2989⟩⟩,⟨⟨Z471,(R Z4116 u76 76),Z471,Z471⟩,⟨Z1418,Z5165,Z1418,Z1418⟩,⟨(R u44 (R u36 Z2257 36) 44),Z6143,(R u44 (R u36 Z2257 36) 44),(R u44 (R u36 Z2257 36) 44)⟩,⟨Z3185,(R Z7494 u88 88),Z3185,Z3185⟩⟩,⟨⟨Z716,Z4753,Z716,Z716⟩,⟨Z1623,(R Z5430 u90 90),Z1623,Z1623⟩,⟨(R u49 Z2518 49),Z6423,(R u49 Z2518 49),(R u49 Z2518 49)⟩,(R Z3316 u112 112)⟩,⟨⟨Z961,(R Z4904 u76 76),Z961,Z961⟩,⟨(R u102 Z1951 102),(R Z5565 u90 90),(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u113 Z2743 113),(R (R Z6913 u18 18) u82 82),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3589⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29173 ok29173)
