import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s30430 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3440987) (lf 972885283597484082) (lf 90117)) (node (lf 30239724216359) (lf 7822203205952626606120) (lf 30239724216359) (lf 30239724216359)) (node (lf 15839346884) (lf 1098983322371915796) (lf 15839346884) (lf 15839346884)) (node (lf 140753663541484) (lf 1099005861554978824) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2885787659) (lf 123156242333724) (lf 1062960569982255178) (lf 2885787659)) (node (lf 846771849111306380) (lf 1080977171810222158) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1098995421161226388) (lf 122610043404330) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 17249018101) (lf 7305712375291212873748) (lf 17249018101) (lf 17249018101))) (node (node (lf 14161207443) (lf 131956429316208) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 7896134310629814681664) (lf 65424633258023) (lf 65424633258023)) (node (lf 827459) (lf 107758515617860) (lf 827459) (lf 827459)) (node (lf 2023615) (lf 127554355068964) (lf 2023615) (lf 2023615))) (node (node (lf 85837127663781805736280076) (lf 783720903631814684) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 516143) (lf 860278797419986952) (lf 516143) (lf 516143)) (node (lf 1117024664621449384) (lf 15570034780) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3162407) (lf 7453367404769078444074) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1597579) (lf 3309933) (lf 9003074055346641010738) (lf 1597579)) (node (lf 8486322024707295297670) (lf 9298023796645367906344) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 8781650092016033906830) (lf 891802892548751396) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846315699) (lf 76971183046668) (lf 16846315699) (lf 16846315699))) (node (node (lf 1206980094170578948) (lf 117659288232022) (lf 118761349414994) (lf 1206980094170578948)) (node (lf 1071961176664260774) (lf 136354475638904) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 9076798002144061472918) (lf 14497079344) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599003) (lf 7453367392674450538516) (lf 16980599003) (lf 16980599003))) (node (node (lf 10537312389) (lf 95669054717976) (lf 10537312389) (lf 10537312389)) (node (lf 136352328237224) (lf 9150666030031676768320) (lf 136352328237224) (lf 136352328237224)) (node (lf 1925315) (lf 127556637941830) (lf 1925315) (lf 1925315)) (node (lf 17249018097) (lf 7305793448880598712356) (lf 17249018097) (lf 17249018097))) (node (node (lf 778263) (lf 1008901984511967260) (lf 778263) (lf 778263)) (node (lf 581699) (lf 1098953083654496264) (lf 581699) (lf 581699)) (node (lf 13429788193594314408036) (lf 1044912088490803208) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3359031) (lf 127555294609456) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3424633) (lf 1062968271932588092) (lf 13221568645)) (node (lf 15637749897) (lf 954858790057574446) (lf 15637749897) (lf 15637749897)) (node (lf 133605361377491) (lf 1062954526426628132) (lf 133605361377491) (lf 133605361377491)) (node (lf 16980582645) (lf 118756651794444) (lf 16980582645) (lf 16980582645))) (node (node (lf 10537246853) (lf 981880387217866798) (lf 10537246853) (lf 10537246853)) (node (lf 12550856883) (lf 1008922876441165870) (lf 12550856883) (lf 12550856883)) (node (lf 104576584825608357357895706) (lf 118759201955890) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 68726792364093) (lf 1062930883168305172) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 1261025489527685140) (lf 981886979388424216) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9224227824150619963546) (lf 1117015866715603022) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 15638241445) (lf 115461539381328) (lf 15638241445) (lf 15638241445)) (node (lf 3244301) (lf 127557845680164) (lf 3244301) (lf 3244301))) (node (node (lf 8191210140627507527822) (lf 9150449837458353291292) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 127558315245580) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16980484325) (lf 972868788104249352) (lf 16980484325) (lf 16980484325)) (node (lf 3178821) (lf 1062957271447273520) (lf 3178821) (lf 3178821)))) (node (node (node (lf 11208351879) (lf 15033983011) (lf 1044950575424880708) (lf 11208351879)) (node (lf 129205167022219) (lf 123157785968698) (lf 129205167022219) (lf 129205167022219)) (node (lf 51132995510293) (lf 945860936248999974) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880279) (lf 765693305882492948) (lf 16577880279) (lf 16577880279))) (node (node (lf 87970460827784) (lf 123158390112320) (lf 87970460827784) (lf 87970460827784)) (node (lf 12013838485) (lf 7822284280641524072506) (lf 12013838485) (lf 12013838485)) (node (lf 1826911) (lf 1062972120223285308) (lf 1826911) (lf 1826911)) (node (lf 1056863) (lf 747687703466000420) (lf 1056863) (lf 1056863))) (node (node (lf 14698111123) (lf 1135023662652096536) (lf 14698111123) (lf 14698111123)) (node (lf 139100906021037) (lf 1080987070501879898) (lf 139100906021037) (lf 139100906021037)) (node (lf 16040911047) (lf 1062964968028889170) (lf 16040911047) (lf 16040911047)) (node (lf 3375389) (lf 882796791798988838) (lf 3375389) (lf 3375389))) (node (node (lf 1351843) (lf 9298239962830412316700) (lf 1351843) (lf 1351843)) (node (lf 1663051) (lf 1004411578487455764) (lf 1663051) (lf 1663051)) (node (lf 16040911055) (lf 882780299124572168) (lf 16040911055) (lf 16040911055)) (node (lf 3457359) (lf 118761349333040) (lf 3457359) (lf 3457359))))) (node (node (node (node (lf 155659) (lf 3244381) (lf 9002902918560800620594) (lf 155659)) (node (lf 56628540137479) (lf 9297942731852075089960) (lf 56628540137479) (lf 56628540137479)) (node (lf 129755929673868) (lf 1004393987374891044) (lf 129755929673868) (lf 129755929673868)) (node (lf 7852679251) (lf 7231790286609372577804) (lf 7852679251) (lf 7852679251))) (node (node (lf 2885902347) (lf 107213927809064) (lf 127557442355280) (lf 2885902347)) (node (lf 8707709974640019669132) (lf 123159530799188) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 12618104422856248672278) (lf 1062972119015325738) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 141303956185305) (lf 972875385979420692) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 7748434236364146507923) (lf 138553499082876) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282388631) (lf 9298086860234290741312) (lf 12282388631) (lf 12282388631)) (node (lf 876611) (lf 127558315704388) (lf 876611) (lf 876611)) (node (lf 9445859000902036996286) (lf 801730898994544676) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 720662262378037388) (lf 927836091707932700) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 1564847) (lf 1004410478170505224) (lf 1564847) (lf 1564847)) (node (lf 7315742763) (lf 129757338239068) (lf 7315742763) (lf 7315742763)) (node (lf 3195179) (lf 909820588586516522) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1409359877) (lf 3457393) (lf 891816085681651772) (lf 1409359877)) (node (lf 26940786663433) (lf 8855392010868080934952) (lf 26940786663433) (lf 26940786663433)) (node (lf 50033618214931) (lf 1004413778584485924) (lf 50033618214931) (lf 50033618214931)) (node (lf 68727597867123) (lf 7231925394598193938444) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1206980094170578948) (lf 15033794627) (lf 15571026012) (lf 1206980094170578948)) (node (lf 62125695688745) (lf 1135043457082949752) (lf 62125695688745) (lf 62125695688745)) (node (lf 136904298930391) (lf 6376095792) (lf 136904298930391) (lf 136904298930391)) (node (lf 16846250203) (lf 882786896999645204) (lf 16846250203) (lf 16846250203))) (node (node (lf 954848892909928580) (lf 113261241024536) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 67623924949035) (lf 8043735292514105196622) (lf 67623924949035) (lf 67623924949035)) (node (lf 1597603) (lf 1062972120894373958) (lf 1597603) (lf 1597603)) (node (lf 17248821441) (lf 8707745998485074772004) (lf 17248821441) (lf 17248821441))) (node (node (lf 1319055) (lf 7084369465202851627036) (lf 1319055) (lf 1319055)) (node (lf 1630403) (lf 860278797688422412) (lf 1630403) (lf 1630403)) (node (lf 1639378441600868452) (lf 7305577260705321746440) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359035) (lf 103359462211632) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3539321) (lf 1099005865044639804) (lf 11074183301)) (node (lf 10994520702000933650442) (lf 1080959579624177710) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 8043744303020015894674) (lf 1098968476817285156) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549845) (lf 7231862348601457147924) (lf 16980549845) (lf 16980549845))) (node (node (lf 5301985295) (lf 1116988376039227438) (lf 5301985295) (lf 5301985295)) (node (lf 16308986035) (lf 1008926174976098350) (lf 16308986035) (lf 16308986035)) (node (lf 1126021967331868874) (lf 1062972119552196658) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 139105067245805) (lf 1044950572203655188) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1269787) (lf 954868679756480536) (lf 1269787) (lf 1269787)) (node (lf 68723839311931) (lf 1008926177526235220) (lf 68723839311931) (lf 68723839311931)) (node (lf 16443547845) (lf 12818546768) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 1062977066414997540) (lf 3178773) (lf 3178773))) (node (node (lf 4362346521) (lf 9150512887853136592924) (lf 4362346521) (lf 4362346521)) (node (lf 1035945575865442498) (lf 1004392886789505044) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 9298240007368016167084) (lf 846751500763267080) (lf 9298240007368016167084) (lf 9298240007368016167084)) (node (lf 3293509) (lf 118760543928368) (lf 3293509) (lf 3293509)))) (node (node (node (lf 13356032135) (lf 113260637044760) (lf 1062968272469459012) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 927847087897952320) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 134704738771155) (lf 105014501277734) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577650871) (lf 801722100888240148) (lf 16577650871) (lf 16577650871))) (node (node (lf 10738581640) (lf 981897979403911246) (lf 10738581640) (lf 10738581640)) (node (lf 1548437) (lf 9298023806540972556346) (lf 1548437) (lf 1548437)) (node (lf 1843423) (lf 909834889686761540) (lf 1843423) (lf 1843423)) (node (lf 115457138689183988937637950) (lf 9002758795676143108132) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 8043618171440365453450) (lf 1117012562409111576) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 16980123837) (lf 1117024664016584816) (lf 16980123837) (lf 16980123837)) (node (lf 15503777959) (lf 14497079388) (lf 15503777959) (lf 15503777959)) (node (lf 3522845) (lf 1044943976341749798) (lf 3522845) (lf 3522845))) (node (node (lf 1351717) (lf 837764099965665320) (lf 1351717) (lf 1351717)) (node (lf 12175328519691862294538) (lf 945837291984273428) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 1974385) (lf 891787498379329544) (lf 1974385) (lf 1974385)) (node (lf 3293521) (lf 14496268336) (lf 3293521) (lf 3293521))))) (node (node (node (node (lf 1204357) (lf 3514795) (lf 1044950574216921138) (lf 1204357)) (node (lf 96218610196615) (lf 7084387486198430908456) (lf 96218610196615) (lf 96218610196615)) (node (lf 100949364644900102929432590) (lf 860285396368900132) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 7718199347) (lf 666609716838957068) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 981877088682983464) (lf 129756868477008) (lf 11476770955)) (node (lf 26941189316623) (lf 981902378054402134) (lf 26941189316623) (lf 26941189316623)) (node (lf 119311441748119) (lf 103360468844592) (lf 119311441748119) (lf 119311441748119)) (node (lf 9445854497302812360920) (lf 7231970434992514236436) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 15944596496389) (lf 927827290380009496) (lf 15944596496389) (lf 15944596496389)) (node (lf 1581239) (lf 9298113881832055013440) (lf 1581239) (lf 1581239)) (node (lf 1990885) (lf 1098986074036666436) (lf 1990885) (lf 1990885)) (node (lf 8658067521) (lf 9002812838871671652388) (lf 8658067521) (lf 8658067521))) (node (node (lf 846764701413179532) (lf 123156846313500) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 11806492703664705601568) (lf 118760074706952) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 15906726091) (lf 129757942898796) (lf 15906726091) (lf 15906726091)) (node (lf 3359023) (lf 127554757984298) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483134469) (lf 3178869) (lf 945859281344397372) (lf 2483134469)) (node (lf 11342766245) (lf 1080987067146436648) (lf 11342766245) (lf 11342766245)) (node (lf 102158438020455122562727954) (lf 1004418176631062564) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681444) (lf 1044938477038698508) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 1155211) (lf 138550009159804) (lf 129757942218844) (lf 1155211)) (node (lf 11216124835161333678120) (lf 9297996778346138517550) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 1117015867454570708) (lf 129749620613168) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 2072701) (lf 972886381095862292) (lf 2072701) (lf 2072701))) (node (node (lf 5838921751) (lf 15033794584) (lf 5838921751) (lf 5838921751)) (node (lf 103916399583387) (lf 8043744299713359953998) (lf 103916399583387) (lf 103916399583387)) (node (lf 7315693637) (lf 118760812568650) (lf 7315693637) (lf 7315693637)) (node (lf 3227907) (lf 945846087204864036) (lf 3227907) (lf 3227907))) (node (node (lf 1269903) (lf 1008908581581832220) (lf 1269903) (lf 1269903)) (node (lf 5704818693) (lf 882782499154460684) (lf 5704818693) (lf 5704818693)) (node (lf 16980484331) (lf 9002677715489687502856) (lf 16980484331) (lf 16980484331)) (node (lf 3350935) (lf 127555965780016) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617319431) (lf 3416479) (lf 8707755023276515573828) (lf 2617319431)) (node (lf 102816082665643) (lf 927841590339813430) (lf 102816082665643) (lf 102816082665643)) (node (lf 1744981) (lf 860285396503117862) (lf 1744981) (lf 1744981)) (node (lf 8121147479) (lf 6567788569145960087572) (lf 8121147479) (lf 8121147479))) (node (node (lf 1695887) (lf 981884785264377910) (lf 1695887) (lf 1695887)) (node (lf 133603213598867) (lf 9298239972726016966702) (lf 133603213598867) (lf 133603213598867)) (node (lf 9224371956382669815962) (lf 1004411581171810364) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 139104664527037) (lf 1062968269248233492) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 6107127827) (lf 954876376337989656) (lf 6107127827) (lf 6107127827)) (node (lf 1423205656265465914) (lf 1135030265627770964) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 1892455) (lf 134153237332048) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 846767993437683750) (lf 3293461) (lf 3293461))) (node (node (lf 1581217) (lf 8043744272225569259548) (lf 1581217) (lf 1581217)) (node (lf 8486466157489704943750) (lf 1004396185324437524) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584210991) (lf 118756382998536) (lf 7584210991) (lf 7584210991)) (node (lf 3424585) (lf 127556905418800) (lf 3424585) (lf 3424585)))) (node (node (node (lf 1677795333) (lf 756694358065217564) (lf 1062977068562481220) (lf 1677795333)) (node (lf 130303739125925) (lf 123158188621888) (lf 130303739125925) (lf 130303739125925)) (node (lf 134704470319253) (lf 1062972118746890278) (lf 134704470319253) (lf 134704470319253)) (node (lf 206716307161204) (lf 81369229557780) (lf 206716307161204) (lf 206716307161204))) (node (node (lf 5570207763) (lf 1117005968225271886) (lf 5570207763) (lf 5570207763)) (node (lf 2007189) (lf 9298113878533520130106) (lf 2007189) (lf 2007189)) (node (lf 141302345441441) (lf 107758515519556) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105567) (lf 801730896981262372) (lf 2105567) (lf 2105567))) (node (node (lf 18143888187405) (lf 1135039055815114776) (lf 18143888187405) (lf 18143888187405)) (node (lf 16980091053) (lf 107764958093380) (lf 16980091053) (lf 16980091053)) (node (lf 132506789388457) (lf 15571083480) (lf 132506789388457) (lf 132506789388457)) (node (lf 3490079) (lf 127557845696550) (lf 3490079) (lf 3490079))) (node (node (lf 10773348921001831055364) (lf 963864889532268584) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13893197963) (lf 122610043224084) (lf 13893197963) (lf 13893197963)) (node (lf 13577380161132323242064) (lf 127552476282888) (lf 13577380161132323242064) (lf 13577380161132323242064)) (node (lf 3277139) (lf 15570010160) (lf 3277139) (lf 3277139))))) (node (node (node (node (lf 1204359) (lf 3342691) (lf 127555294953522) (lf 1204359)) (node (lf 6715398561535624495238) (lf 7822284270745919422504) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 1071978770998051014) (lf 882810541331480612) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16443662515) (lf 1044925282898968588) (lf 16443662515) (lf 16443662515))) (node (node (lf 13624369291) (lf 102266125443130) (lf 134148203970640) (lf 13624369291)) (node (lf 91277957943850287122137102) (lf 1135024765385277526) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 118211661586583) (lf 111057050353712) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615675) (lf 972880883537641492) (lf 8389615675) (lf 8389615675))) (node (node (lf 10182981046450943836164) (lf 837761893560287256) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1581225) (lf 9150566950839874437184) (lf 1581225) (lf 1581225)) (node (lf 1990887) (lf 118760544133190) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 846766896073637924) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 6862972507520915324956) (lf 221207) (lf 221207)) (node (lf 17248559293) (lf 122604674056200) (lf 17248559293) (lf 17248559293)) (node (lf 16846250155) (lf 134155988795487) (lf 16846250155) (lf 16846250155)) (node (lf 3195187) (lf 846774590507466800) (lf 3195187) (lf 3195187)))) (node (node (node (lf 4630814725) (lf 3342709) (lf 1062952873400860732) (lf 4630814725)) (node (lf 128104447402121) (lf 819750801236213806) (lf 128104447402121) (lf 128104447402121)) (node (lf 118211795902611) (lf 105014367060004) (lf 118211795902611) (lf 118211795902611)) (node (lf 16712114419) (lf 9002893890470824935436) (lf 16712114419) (lf 16712114419))) (node (node (lf 1155205) (lf 864786790463569966) (lf 1155205) (lf 1155205)) (node (lf 11289668611578869858322) (lf 9150449847353957941294) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1794139) (lf 1004406082942500914) (lf 1794139) (lf 1794139)) (node (lf 70926889492541) (lf 909808494763917332) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 14429642887) (lf 954858784151683096) (lf 14429642887) (lf 14429642887)) (node (lf 138001260044443) (lf 1008926177123582030) (lf 138001260044443) (lf 138001260044443)) (node (lf 6778560549) (lf 127556905590858) (lf 6778560549) (lf 6778560549)) (node (lf 3326211) (lf 1062939679261327396) (lf 3326211) (lf 3326211))) (node (node (lf 1564823) (lf 7822284264148849655836) (lf 1564823) (lf 1564823)) (node (lf 1026937276495052932) (lf 105012756447244) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507057823917) (lf 1044925282630533128) (lf 132507057823917) (lf 132507057823917)) (node (lf 3473729) (lf 945863679390810160) (lf 3473729) (lf 3473729)))) (node (node (node (lf 9597689991) (lf 3441023) (lf 1062957271447371844) (lf 9597689991)) (node (lf 129205167038635) (lf 1116992774689718326) (lf 129205167038635) (lf 129205167038635)) (node (lf 64327135158341) (lf 882810541465698342) (lf 64327135158341) (lf 64327135158341)) (node (lf 16712130803) (lf 6567806583544469602324) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892706439) (lf 123158390063162) (lf 13892706439) (lf 13892706439)) (node (lf 1466517) (lf 1008919578443104310) (lf 1466517) (lf 1466517)) (node (lf 68725718556701) (lf 122610043551804) (lf 68725718556701) (lf 68725718556701)) (node (lf 1153060609606910140) (lf 1062977065341255700) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 10537361547) (lf 1117005965339246616) (lf 10537361547) (lf 10537361547)) (node (lf 12685107373) (lf 1080987070233444438) (lf 12685107373) (lf 12685107373)) (node (lf 16040927463) (lf 122610043732050) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 9002812839971183280166) (lf 3424537) (lf 3424537))) (node (node (lf 303139) (lf 8855419025868775440412) (lf 303139) (lf 303139)) (node (lf 5436383241) (lf 882810540257738772) (lf 5436383241) (lf 5436383241)) (node (lf 16175194319) (lf 7231970428395444469768) (lf 16175194319) (lf 16175194319)) (node (lf 3244363) (lf 6174670896) (lf 3244363) (lf 3244363)))) (node (node (node (lf 11342520453) (lf 864780749122306076) (lf 127556637032518) (lf 11342520453)) (node (lf 103915460010125) (lf 954876382243618894) (lf 103915460010125) (lf 103915460010125)) (node (lf 134704470204565) (lf 882810541734133802) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905775456473) (lf 127553281327124) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 10403094675) (lf 123159665205334) (lf 10403094675) (lf 10403094675)) (node (lf 16443023509) (lf 1135030263882940474) (lf 16443023509) (lf 16443023509)) (node (lf 1153045214564909216) (lf 1004418178778546244) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 2056415) (lf 90165322580004) (lf 2056415) (lf 2056415))) (node (node (lf 51131384569877) (lf 7084306414808068325404) (lf 51131384569877) (lf 51131384569877)) (node (lf 1564735) (lf 15570821215) (lf 1564735) (lf 1564735)) (node (lf 9150666052579048063144) (lf 134154915668084) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3227941) (lf 118758664699946) (lf 3227941) (lf 3227941))) (node (node (lf 15369314469) (lf 1135001675372658728) (lf 15369314469) (lf 15369314469)) (node (lf 15906463941) (lf 127553281712148) (lf 15906463941) (lf 15906463941)) (node (lf 141303419347177) (lf 127557845450760) (lf 141303419347177) (lf 141303419347177)) (node (lf 3424599) (lf 1099008059235991600) (lf 3424599) (lf 3424599)))))) (node (node (node (node (node (lf 155653) (lf 3490139) (lf 1044942877635412018) (lf 155653)) (node (lf 30239724199943) (lf 7895990182247599030312) (lf 30239724199943) (lf 30239724199943)) (node (lf 13557596300) (lf 1098959680724262932) (lf 13557596300) (lf 13557596300)) (node (lf 140753663541480) (lf 6051198665889813790732) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 5033271307) (lf 123158389817372) (lf 1044950575827533898) (lf 5033271307)) (node (lf 1062952877763674276) (lf 1117005968829251662) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 1098997070629994644) (lf 105014769713194) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 136905641238745) (lf 7453286327881157722132) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 12013756563) (lf 136354475565176) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 8043708263219759530048) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 876647) (lf 122608700588100) (lf 876647) (lf 876647)) (node (lf 1958111) (lf 1062939679261065252) (lf 1958111) (lf 1958111))) (node (node (lf 86322065875085) (lf 819749700650844188) (lf 86322065875085) (lf 86322065875085)) (node (lf 1581247) (lf 105012487651336) (lf 1581247) (lf 1581247)) (node (lf 1925227) (lf 15571083356) (lf 1925227) (lf 1925227)) (node (lf 3211559) (lf 972885283060613162) (lf 3211559) (lf 3211559)))) (node (node (node (lf 7158066364012550996100) (lf 3342701) (lf 7305793462074738245692) (lf 7158066364012550996100)) (node (lf 1384489) (lf 8043708250025619996712) (lf 1384489) (lf 1384489)) (node (lf 7583965263) (lf 1004411579561197604) (lf 7583965263) (lf 7583965263)) (node (lf 16309182643) (lf 118756651433996) (lf 16309182643) (lf 16309182643))) (node (node (lf 1206980094170578948) (lf 119858311487578) (lf 1098997070428012626) (lf 1206980094170578948)) (node (lf 1071961176664260750) (lf 138553498894460) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 9076798001593970114710) (lf 14496292912) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980598971) (lf 882786896194338836) (lf 16980598971) (lf 16980598971))) (node (node (lf 117108525670533) (lf 100067101294616) (lf 117108525670533) (lf 117108525670533)) (node (lf 1531963) (lf 9298239982621621616704) (lf 1531963) (lf 1531963)) (node (lf 1925283) (lf 127556637155398) (lf 1925283) (lf 1925283)) (node (lf 17249018081) (lf 7748515306650433257508) (lf 17249018081) (lf 17249018081))) (node (node (lf 86441664369572614215221262) (lf 8855220867485170778140) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 614467) (lf 860268902083624972) (lf 614467) (lf 614467)) (node (lf 1639371844329750628) (lf 6567707497755597504520) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3424567) (lf 1098976173398310960) (lf 3424567) (lf 3424567)))) (node (node (node (lf 10000375941) (lf 3449251) (lf 1098997068951617596) (lf 10000375941)) (node (lf 1044928033423917192) (lf 963865989312331822) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 120410953375891) (lf 1062939679261450276) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114405) (lf 127552744816652) (lf 16712114405) (lf 16712114405))) (node (node (lf 11611119757) (lf 123156980588590) (lf 11611119757) (lf 11611119757)) (node (lf 12282388627) (lf 8855392014166615818286) (lf 12282388627) (lf 12282388627)) (node (lf 138003407855819) (lf 122610043469874) (lf 138003407855819) (lf 138003407855819)) (node (lf 114852675792889672658419772) (lf 1098959680724140052) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 1261021641035644936) (lf 1116994970222805016) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9224227823600260169882) (lf 1135030265225117774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 16443613413) (lf 122609640030288) (lf 16443613413) (lf 16443613413)) (node (lf 3260685) (lf 1062968270321975332) (lf 3260685) (lf 3260685))) (node (node (lf 1318945) (lf 9298023790048298139676) (lf 1318945) (lf 1318945)) (node (lf 127008023109831) (lf 1098955282677751820) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104127590573) (lf 1044926382142177288) (lf 139104127590573) (lf 139104127590573)) (node (lf 3195205) (lf 1098986069003108400) (lf 3195205) (lf 3195205)))) (node (node (node (lf 13355835527) (lf 11544059928) (lf 9002956971651933814852) (lf 13355835527)) (node (lf 6862972516324592599178) (lf 1080966176693944378) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 64327672045589) (lf 1004418176765280294) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880247) (lf 972870987932844052) (lf 16577880247) (lf 16577880247))) (node (node (lf 87970460827784) (lf 1080969474624847936) (lf 87970460827784) (lf 87970460827784)) (node (lf 16443138213) (lf 1008911882130030650) (lf 16443138213) (lf 16443138213)) (node (lf 778331) (lf 1099000917242314812) (lf 778331) (lf 778331)) (node (lf 1007711) (lf 972868789983297572) (lf 1007711) (lf 1007711))) (node (node (lf 12550627467) (lf 981902372551442456) (lf 12550627467) (lf 12550627467)) (node (lf 139100906021021) (lf 1117015867520909402) (lf 139100906021021) (lf 139100906021021)) (node (lf 16040911015) (lf 1062972121699680338) (lf 16040911015) (lf 16040911015)) (node (lf 3391773) (lf 972885282792177702) (lf 3391773) (lf 3391773))) (node (node (lf 1368227) (lf 9298275991627431346204) (lf 1368227) (lf 1368227)) (node (lf 12175328519692063694914) (lf 1004413777510744084) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040911023) (lf 972885280778911752) (lf 16040911023) (lf 16040911023)) (node (lf 3490127) (lf 115454895603760) (lf 3490127) (lf 3490127))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277149) (lf 9002920932959310135346) (lf 77978150488493595035746308)) (node (lf 88859811120685952419553314) (lf 7084369471799921393704) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15839297676) (lf 860280998322323492) (lf 15839297676) (lf 15839297676)) (node (lf 7852679219) (lf 666609716033650700) (lf 7852679219) (lf 7852679219))) (node (node (lf 5033517067) (lf 783718705078321192) (lf 1062964968028782672) (lf 5033517067)) (node (lf 1062952877763625100) (lf 1080980470345105492) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 12618104422856248573974) (lf 1099000916034355242) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249018089) (lf 801722103706828820) (lf 17249018089) (lf 17249018089))) (node (node (lf 1220629) (lf 1117024659922944112) (lf 1220629) (lf 1220629)) (node (lf 12282290327) (lf 1008922877649125440) (lf 12282290327) (lf 12282290327)) (node (lf 106994141370981130044981282) (lf 1062957277017636932) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2105473) (lf 972875387053162532) (lf 2105473) (lf 2105473))) (node (node (lf 846764701413228692) (lf 954857689472204828) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1581121) (lf 891787499385962504) (lf 1581121) (lf 1581121)) (node (lf 7181262891) (lf 134153237332060) (lf 7181262891) (lf 7181262891)) (node (lf 3244331) (lf 972888581595545642) (lf 3244331) (lf 3244331)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 1044943977818144828) (lf 2483101701)) (node (lf 26940786647049) (lf 8043744278822639026216) (lf 26940786647049) (lf 26940786647049)) (node (lf 102158438020456222141603906) (lf 105014366961700) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867109) (lf 9002812825677532119052) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 147336437276676) (lf 15033983148) (lf 129756868477020) (lf 147336437276676)) (node (lf 62126769446959) (lf 7822239238048180518958) (lf 62126769446959) (lf 62126769446959)) (node (lf 136904298930389) (lf 14966030384) (lf 136904298930389) (lf 136904298930389)) (node (lf 16846250171) (lf 1044942875622146068) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237015) (lf 116559775957016) (lf 1237015) (lf 1237015)) (node (lf 94905178124558541550665754) (lf 1008922878588649550) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8929278100447367282850) (lf 1098987168514957382) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 9482761497348356702400) (lf 9002893903664964468772) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 1564833) (lf 9297978754052024352796) (lf 1564833) (lf 1564833)) (node (lf 1663171) (lf 860285394758287372) (lf 1663171) (lf 1663171)) (node (lf 139104396091627) (lf 666607517010395144) (lf 139104396091627) (lf 139104396091627)) (node (lf 3391803) (lf 945859281344233520) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3187075) (lf 891820483728162884) (lf 13221666949)) (node (lf 10994736881380318601250) (lf 1116988376643207214) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8929188018558074372242) (lf 1099000915631702052) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443547861) (lf 738671708118220820) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171595) (lf 1135002774548742190) (lf 1171595) (lf 1171595)) (node (lf 16308920467) (lf 1080987067549089838) (lf 16308920467) (lf 16308920467)) (node (lf 999919527894007962) (lf 1099000916571226162) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 139105067180221) (lf 9002956945263654748180) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1946378259) (lf 981890277923356696) (lf 1946378259) (lf 1946378259)) (node (lf 68723570860061) (lf 9150566961834990714964) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443547813) (lf 14966030416) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 1099005863434027044) (lf 3195157) (lf 3195157))) (node (node (lf 1319069) (lf 9298086840443081441308) (lf 1319069) (lf 1319069)) (node (lf 963883583311200390) (lf 860278798225293332) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 1957999) (lf 882780298319101960) (lf 1957999) (lf 1957999)) (node (lf 3342661) (lf 127556636950576) (lf 3342661) (lf 3342661)))) (node (node (node (lf 7305658333200028598407) (lf 116559171977240) (lf 1098997069488488516) (lf 7305658333200028598407)) (node (lf 8633913991695749628042) (lf 954868685662224448) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 119311307530389) (lf 127556167974950) (lf 119311307530389) (lf 119311307530389)) (node (lf 2039929) (lf 846758097833033748) (lf 2039929) (lf 2039929))) (node (node (lf 10738565256) (lf 981897981551394894) (lf 10738565256) (lf 10738565256)) (node (lf 2007229) (lf 7822347331036307374138) (lf 2007229) (lf 2007229)) (node (lf 1827035) (lf 909834883244310596) (lf 1827035) (lf 1827035)) (node (lf 2105595) (lf 765702099828031524) (lf 2105595) (lf 2105595))) (node (node (lf 1286173) (lf 1135026961187029016) (lf 1286173) (lf 1286173)) (node (lf 139101174472877) (lf 1135039062526099568) (lf 139101174472877) (lf 139101174472877)) (node (lf 9076870068535266164902) (lf 14496292956) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3359007) (lf 118758396526630) (lf 3359007) (lf 3359007))) (node (node (lf 1315073083908046852) (lf 864785697729937448) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 99740291233317385788735498) (lf 1004418175557320724) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 70926084186193) (lf 972886380290555912) (lf 70926084186193) (lf 70926084186193)) (node (lf 3162451) (lf 15571025968) (lf 3162451) (lf 3162451))))) (node (node (node (node (lf 1335429) (lf 3162467) (lf 9002956961756329164850) (lf 1335429)) (node (lf 127005338443943) (lf 1008908582387138600) (lf 127005338443943) (lf 127005338443943)) (node (lf 131405532717255) (lf 1004400584444756004) (lf 131405532717255) (lf 131405532717255)) (node (lf 16577896691) (lf 1044916486805815308) (lf 16577896691) (lf 16577896691))) (node (node (lf 13624254603) (lf 1080956280485314600) (lf 134154915053648) (lf 13624254603)) (node (lf 61026184060967) (lf 123159665016918) (lf 61026184060967) (lf 61026184060967)) (node (lf 135804250415303) (lf 107764957872176) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 7305757411287486660628) (lf 2056315) (lf 2056315))) (node (node (lf 46731190542357) (lf 123155771523096) (lf 46731190542357) (lf 46731190542357)) (node (lf 1499305) (lf 8043744292016778559552) (lf 1499305) (lf 1499305)) (node (lf 1876163) (lf 1098986069003329604) (lf 1876163) (lf 1876163)) (node (lf 8658034801) (lf 7231970443788607258660) (lf 8658034801) (lf 8658034801))) (node (node (lf 270359) (lf 1080958479038808092) (lf 270359) (lf 270359)) (node (lf 96718788228421268288176160) (lf 118756383383560) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15906726059) (lf 129757942218847) (lf 15906726059) (lf 15906726059)) (node (lf 3211569) (lf 1062942977796210730) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630618117) (lf 3228021) (lf 118759872921660) (lf 4630618117)) (node (lf 92919941079177) (lf 1117015864165466152) (lf 92919941079177) (lf 92919941079177)) (node (lf 102158438020456222074355730) (lf 118760074936356) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724918087124272316500) (lf 882782498147827724) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 11610988683) (lf 819750800632234030) (lf 134155988795484) (lf 11610988683)) (node (lf 1466419) (lf 7822284274044454305838) (lf 1466419) (lf 1466419)) (node (lf 136354006221012) (lf 129757338239024) (lf 136354006221012) (lf 136354006221012)) (node (lf 68727732084845) (lf 8707754996888236507156) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 131952938975256) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393259) (lf 1008923978100293710) (lf 138001394393259) (lf 138001394393259)) (node (lf 7315693605) (lf 122610043666506) (lf 7315693605) (lf 7315693605)) (node (lf 3285391) (lf 118758262308900) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 8855274910680699322396) (lf 1564827) (lf 1564827)) (node (lf 11953940565910645915652) (lf 118760074739724) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15906726061) (lf 6936714436824497684488) (lf 15906726061) (lf 15906726061)) (node (lf 3375425) (lf 1098981670956531760) (lf 3375425) (lf 3375425)))) (node (node (node (lf 4764803079) (lf 3539325) (lf 9002920942854914785348) (lf 4764803079)) (node (lf 96218878664843) (lf 963870387358842934) (lf 96218878664843) (lf 96218878664843)) (node (lf 51132995625029) (lf 1004400584578973734) (lf 51132995625029) (lf 51132995625029)) (node (lf 8121147447) (lf 6936723450620822208532) (lf 8121147447) (lf 8121147447))) (node (node (lf 11745222795) (lf 123157517459510) (lf 11745222795) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 7822284278442500816950) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 68725718605909) (lf 909832140706365500) (lf 68725718605909) (lf 68725718605909)) (node (lf 1153060609606975724) (lf 1098997066267262996) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 6107389979) (lf 963883575726948376) (lf 6107389979) (lf 6107389979)) (node (lf 1423205656064114716) (lf 1008926177660452950) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7449927719) (lf 134155384815696) (lf 7449927719) (lf 7449927719)) (node (lf 3326229) (lf 91264834207782) (lf 3326229) (lf 3326229))) (node (node (lf 1843361) (lf 1008923974744850460) (lf 1843361) (lf 1843361)) (node (lf 5436399685) (lf 105013292957716) (lf 5436399685) (lf 5436399685)) (node (lf 7449731119) (lf 127552476020744) (lf 7449731119) (lf 7449731119)) (node (lf 3490121) (lf 1098989367538040880) (lf 3490121) (lf 3490121)))) (node (node (node (lf 2751668233) (lf 94568940011548) (lf 1099005865581510724) (lf 2751668233)) (node (lf 103915460059277) (lf 1080969475228827712) (lf 103915460059277) (lf 103915460059277)) (node (lf 134704738771141) (lf 1098983323579875366) (lf 134704738771141) (lf 134704738771141)) (node (lf 206716776947830) (lf 945837291111579668) (lf 206716776947830) (lf 206716776947830))) (node (node (lf 3422773267) (lf 123159530725460) (lf 3422773267) (lf 3422773267)) (node (lf 12684927125) (lf 8043744288718243676218) (lf 12684927125) (lf 12684927125)) (node (lf 140752589668568) (lf 122608700489796) (lf 140752589668568) (lf 140752589668568)) (node (lf 2105535) (lf 846766893926055972) (lf 2105535) (lf 2105535))) (node (node (lf 33537319477269) (lf 774711505353768988) (lf 33537319477269) (lf 33537319477269)) (node (lf 16980091037) (lf 14497079391) (lf 16980091037) (lf 16980091037)) (node (lf 136904835899561) (lf 129756869156972) (lf 136904835899561) (lf 136904835899561)) (node (lf 3522847) (lf 1062977066549215270) (lf 3522847) (lf 3522847))) (node (node (lf 1315106069256880132) (lf 123156846411816) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772377291) (lf 105013293318164) (lf 15772377291) (lf 15772377291)) (node (lf 13577380161132323242032) (lf 1062924286098538504) (lf 13577380161132323242032) (lf 13577380161132323242032)) (node (lf 3293523) (lf 134148203970608) (lf 3293523) (lf 3293523))))) (node (node (node (node (lf 1335431) (lf 3178861) (lf 1098976173398655026) (lf 1335431)) (node (lf 8486322024707362447522) (lf 7896071247040891846696) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 999912930287337614) (lf 882795693293994020) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16577880275) (lf 1044926382410612748) (lf 16577880275) (lf 16577880275))) (node (node (lf 13624500363) (lf 105564660326464) (lf 129757942218832) (lf 13624500363)) (node (lf 96218744414351) (lf 123159933452378) (lf 96218744414351) (lf 96218744414351)) (node (lf 9076798002144061571270) (lf 12818448432) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8255135803) (lf 846758099980615700) (lf 8255135803) (lf 8255135803))) (node (node (lf 10537312403) (lf 864783491727163416) (lf 10537312403) (lf 10537312403)) (node (lf 2040001) (lf 1080987068757049408) (lf 2040001) (lf 2040001)) (node (lf 1892547) (lf 122610043633734) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 1044938478649311268) (lf 17249050865) (lf 17249050865))) (node (node (lf 221199) (lf 7084333436405832597532) (lf 221199) (lf 221199)) (node (lf 1153027620231151776) (lf 127556167729160) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 15772246187) (lf 134155989672052) (lf 15772246187) (lf 15772246187)) (node (lf 3227955) (lf 882803388063301680) (lf 3227955) (lf 3227955)))) (node (node (node (lf 9463472261) (lf 3252619) (lf 1098981670956695612) (lf 9463472261)) (node (lf 11342749833) (lf 837765199745728558) (lf 11342749833) (lf 11342749833)) (node (lf 133605361361107) (lf 127556167958564) (lf 133605361361107) (lf 133605361361107)) (node (lf 16980549875) (lf 76971988615180) (lf 16980549875) (lf 16980549875))) (node (node (lf 11611119757) (lf 927837191689322542) (lf 11611119757) (lf 11611119757)) (node (lf 11289920815357227327522) (lf 9298023799943902789678) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 51133398278219) (lf 882810542271004722) (lf 51133398278219) (lf 51133398278219)) (node (lf 68727329366109) (lf 118757188567060) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 14429905047) (lf 123156979630104) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 9150566958536455831630) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 15906709733) (lf 127558315753546) (lf 15906709733) (lf 15906709733)) (node (lf 3211529) (lf 1098968476817162276) (lf 3211529) (lf 3211529))) (node (node (lf 1826967) (lf 8043645193033766928412) (lf 1826967) (lf 1826967)) (node (lf 1630279) (lf 122604942491660) (lf 1630279) (lf 1630279)) (node (lf 16980517101) (lf 8707601867903835865096) (lf 16980517101) (lf 16980517101)) (node (lf 3506497) (lf 118760409694256) (lf 3506497) (lf 3506497)))) (node (node (node (lf 10134560903) (lf 3506559) (lf 1098986069003206724) (lf 10134560903)) (node (lf 129204227498123) (lf 864793394579767354) (lf 129204227498123) (lf 129204227498123)) (node (lf 46734814781461) (lf 882796792805621798) (lf 46734814781461) (lf 46734814781461)) (node (lf 16712130791) (lf 6936741465019331723284) (lf 16712130791) (lf 16712130791))) (node (node (lf 13892968591) (lf 927847087293972544) (lf 13892968591) (lf 13892968591)) (node (lf 2007219) (lf 1008922876978036790) (lf 2007219) (lf 2007219)) (node (lf 1567320846287716436) (lf 105015977672764) (lf 1567320846287716436) (lf 1567320846287716436)) (node (lf 1139548161054703804) (lf 1099005862360285204) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 12550643867) (lf 1135020364117164056) (lf 12550643867) (lf 12550643867)) (node (lf 12685107357) (lf 1117015867252473942) (lf 12685107357) (lf 12685107357)) (node (lf 16577798375) (lf 115455097012306) (lf 16577798375) (lf 16577798375)) (node (lf 3490073) (lf 972880884745601062) (lf 3490073) (lf 3490073))) (node (node (lf 319523) (lf 9150566931048665137180) (lf 319523) (lf 319523)) (node (lf 180324605132808) (lf 882786897200971796) (lf 180324605132808) (lf 180324605132808)) (node (lf 16175194287) (lf 7305757404690416893960) (lf 16175194287) (lf 16175194287)) (node (lf 3293515) (lf 15569911856) (lf 3293515) (lf 3293515)))) (node (node (node (lf 92368171745412) (lf 954852741669879836) (lf 127557845958726) (lf 92368171745412)) (node (lf 130304812884133) (lf 963883581498376270) (lf 130304812884133) (lf 130304812884133)) (node (lf 1098997070630109380) (lf 1004410480452206634) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 16712130793) (lf 1098959680723877908) (lf 16712130793) (lf 16712130793))) (node (node (lf 12013707411) (lf 1080981569252753494) (lf 12013707411) (lf 12013707411)) (node (lf 1098981675118133396) (lf 9298239979323086733370) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 843877) (lf 118760409915460) (lf 843877) (lf 843877)) (node (lf 2056383) (lf 945846087204601892) (lf 2056383) (lf 2056383))) (node (node (lf 51131384569869) (lf 1008898685977034780) (lf 51131384569869) (lf 51131384569869)) (node (lf 532543) (lf 666607518017028104) (lf 532543) (lf 532543)) (node (lf 1080992019110461608) (lf 134154915053663) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3260709) (lf 127554757722154) (lf 3260709) (lf 3260709))) (node (node (lf 15369347237) (lf 6862972514117985091624) (lf 15369347237) (lf 15369347237)) (node (lf 13624713357) (lf 127558315311124) (lf 13624713357) (lf 13624713357)) (node (lf 1153054011731837160) (lf 1062968268442927112) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3473751) (lf 972880885550907442) (lf 3473751) (lf 3473751)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 8707746006181656166450) (lf 286725)) (node (lf 56628540203047) (lf 1008901985317273640) (lf 56628540203047) (lf 56628540203047)) (node (lf 129755929673868) (lf 1099000914557960212) (lf 129755929673868) (lf 129755929673868)) (node (lf 140753663525096) (lf 666609713886167052) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 2885804043) (lf 1080953531236483100) (lf 118760812544074) (lf 2885804043)) (node (lf 1062944631225090188) (lf 1135020367338766414) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1761367) (lf 127556168007722) (lf 1761367) (lf 1761367)) (node (lf 16712114409) (lf 801722102901522452) (lf 16712114409) (lf 16712114409))) (node (node (lf 14161240211) (lf 136354475827320) (lf 14161240211) (lf 14161240211)) (node (lf 11437512784544503480342) (lf 1008919579114192960) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 942183) (lf 127556503724100) (lf 942183) (lf 942183)) (node (lf 1958079) (lf 1098968476816900132) (lf 1958079) (lf 1958079))) (node (node (lf 88521223348365) (lf 837764099160358940) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564859) (lf 882810539452432392) (lf 1564859) (lf 1564859)) (node (lf 8255283307) (lf 129755190755420) (lf 8255283307) (lf 8255283307)) (node (lf 3424553) (lf 1044942877098541098) (lf 3424553) (lf 3424553)))) (node (node (node (lf 1089541) (lf 3285391) (lf 882808886426894396) (lf 1089541)) (node (lf 26940786663461) (lf 1008919577503580200) (lf 26940786663461) (lf 26940786663461)) (node (lf 184725470322766) (lf 909832139095752740) (lf 184725470322766) (lf 184725470322766)) (node (lf 9224480056519836713138) (lf 76971988353036) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 147335430619140) (lf 15033794595) (lf 1098993765584699474) (lf 147335430619140)) (node (lf 1071961176664227982) (lf 1117024660526923888) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 123709622509781) (lf 14967046192) (lf 123709622509781) (lf 123709622509781)) (node (lf 16846315739) (lf 7748515297854340235284) (lf 16846315739) (lf 16846315739))) (node (node (lf 14295474325) (lf 102266124582936) (lf 14295474325) (lf 14295474325)) (node (lf 33539064487979) (lf 9298276011418640646208) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990851) (lf 127558315720774) (lf 1990851) (lf 1990851)) (node (lf 17248952545) (lf 972885282657959972) (lf 17248952545) (lf 17248952545))) (node (node (lf 1319067) (lf 9297942725255005323292) (lf 1319067) (lf 1319067)) (node (lf 680003) (lf 860277698176778252) (lf 680003) (lf 680003)) (node (lf 1639378441600868458) (lf 6936642379230459625480) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3506487) (lf 882808885621522480) (lf 3506487) (lf 3506487)))) (node (node (node (lf 11074117765) (lf 3473785) (lf 127555966042172) (lf 11074117765)) (node (lf 1400875) (lf 981880387821846574) (lf 1400875) (lf 1400875)) (node (lf 133605092909203) (lf 1062972118612672548) (lf 133605092909203) (lf 133605092909203)) (node (lf 16712114389) (lf 1062977064804384780) (lf 16712114389) (lf 16712114389))) (node (node (lf 5301723147) (lf 123158389964846) (lf 5301723147) (lf 5301723147)) (node (lf 16308953267) (lf 9150539919346505515054) (lf 16308953267) (lf 16308953267)) (node (lf 120410684874907) (lf 105015306584114) (lf 120410684874907) (lf 120410684874907)) (node (lf 114852675792889672658288700) (lf 972892978165727252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1261025489527685128) (lf 1135009369000722456) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1548349) (lf 9298276019115222040654) (lf 1548349) (lf 1548349)) (node (lf 15906676933) (lf 14497079376) (lf 15906676933) (lf 15906676933)) (node (lf 3293453) (lf 1098997067341004836) (lf 3293453) (lf 3293453))) (node (node (lf 2214830105) (lf 8043708243428550230044) (lf 2214830105) (lf 2214830105)) (node (lf 118211393151111) (lf 860277698713649172) (lf 118211393151111) (lf 118211393151111)) (node (lf 15906676909) (lf 7453250292487068925960) (lf 15906676909) (lf 15906676909)) (node (lf 3227973) (lf 108857020432432) (lf 3227973) (lf 3227973)))) (node (node (node (lf 11208417415) (lf 13087637528) (lf 118760409890884) (lf 11208417415)) (node (lf 8633913991695816810658) (lf 1116994973712973882) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 64327135043605) (lf 118760074952742) (lf 64327135043605) (lf 64327135043605)) (node (lf 16577781975) (lf 765693306687799316) (lf 16577781975) (lf 16577781975))) (node (node (lf 9530605704) (lf 1080969471201927232) (lf 9530605704) (lf 9530605704)) (node (lf 16443138197) (lf 8855301948771138011194) (lf 16443138197) (lf 16443138197)) (node (lf 778327) (lf 891820484734795844) (lf 778327) (lf 778327)) (node (lf 974959) (lf 1044926384021225508) (lf 974959) (lf 974959))) (node (node (lf 14698111115) (lf 123159932780568) (lf 14698111115) (lf 14698111115)) (node (lf 12953559213) (lf 1135030266030424154) (lf 12953559213) (lf 12953559213)) (node (lf 16577781959) (lf 1098993770618060882) (lf 16577781959) (lf 16577781959)) (node (lf 3440925) (lf 1044942876830105638) (lf 3440925) (lf 3440925))) (node (node (lf 1400995) (lf 783720904437121064) (lf 1400995) (lf 1400995)) (node (lf 12175256455500754599946) (lf 105013293219860) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040714415) (lf 1044942874816839688) (lf 16040714415) (lf 16040714415)) (node (lf 3211601) (lf 127557442355248) (lf 3211601) (lf 3211601))))) (node (node (node (node (lf 1106053) (lf 3293533) (lf 127555294855218) (lf 1106053)) (node (lf 88859811084653856798556166) (lf 1008906383363850280) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 1004396186398179364) (lf 1695823) (lf 1695823)) (node (lf 7986896947) (lf 7748299120674179547148) (lf 7986896947) (lf 7986896947))) (node (node (lf 9597722763) (lf 819747502097350696) (lf 14496268368) (lf 9597722763)) (node (lf 1433647) (lf 1117009267364134996) (lf 1433647) (lf 1433647)) (node (lf 119311441748167) (lf 105015306240048) (lf 119311441748167) (lf 119311441748167)) (node (lf 17249018073) (lf 1044932980017348628) (lf 17249018073) (lf 17249018073))) (node (node (lf 15944596496403) (lf 1135039058432458864) (lf 15944596496403) (lf 15944596496403)) (node (lf 16577388711) (lf 8855392024062220468288) (lf 16577388711) (lf 16577388711)) (node (lf 1892581) (lf 1062957271447494724) (lf 1892581) (lf 1892581)) (node (lf 8658067577) (lf 1044932981091090468) (lf 8658067577) (lf 8658067577))) (node (node (lf 846764701413228684) (lf 963864888726962204) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 11806208975238779502624) (lf 122604673957896) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040960235) (lf 134148203995228) (lf 16040960235) (lf 16040960235)) (node (lf 3309867) (lf 1044946175633473578) (lf 3309867) (lf 3309867)))) (node (node (node (lf 4630585349) (lf 3506545) (lf 972888582803505212) (lf 4630585349)) (node (lf 1333091880732508168) (lf 1008923975550156840) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 102157552558725185994768402) (lf 945860936114782244) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 846753701128798220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10537246859) (lf 131952939393136) (lf 134154915053660) (lf 10537246859)) (node (lf 62126769446953) (lf 1008906383766503470) (lf 62126769446953) (lf 62126769446953)) (node (lf 1117015867454570708) (lf 15570821168) (lf 1117015867454570708) (lf 1117015867454570708)) (node (lf 16846119099) (lf 9002893894868871446548) (lf 16846119099) (lf 16846119099))) (node (node (lf 3691192343) (lf 117659287601176) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550600218) (lf 9150539936938691559502) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 1099000917913403462) (lf 1876069) (lf 1876069)) (node (lf 3162371) (lf 1044943976207532068) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 7084387479601361141788) (lf 1826977) (lf 1826977)) (node (lf 1728707) (lf 860290892316508172) (lf 1728707) (lf 1728707)) (node (lf 16175177963) (lf 1044916486537379848) (lf 16175177963) (lf 16175177963)) (node (lf 3522875) (lf 118759872757808) (lf 3522875) (lf 3522875)))) (node (node (node (lf 13221798021) (lf 3219847) (lf 972886384317087812) (lf 13221798021)) (node (lf 10994736874783047434250) (lf 1135002775152721966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8929206032956583854226) (lf 860280998456541222) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 9298276040563618513108) (lf 972867689397911572) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1171591) (lf 864791194952532022) (lf 1171591) (lf 1171591)) (node (lf 102816619585683) (lf 1117015864568119342) (lf 102816619585683) (lf 102816619585683)) (node (lf 1126021967331868826) (lf 882810542942093372) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 141304224719085) (lf 118757188665364) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3959660571) (lf 123158187737112) (lf 3959660571) (lf 3959660571)) (node (lf 68723839311901) (lf 1080987070099226708) (lf 68723839311901) (lf 68723839311901)) (node (lf 15369543845) (lf 15570821200) (lf 15369543845) (lf 15369543845)) (node (lf 3227925) (lf 9003074047650059616292) (lf 3227925) (lf 3227925))) (node (node (lf 12953329821) (lf 1008922875233206300) (lf 12953329821) (lf 12953329821)) (node (lf 1035941177349128326) (lf 1004393986301149204) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7584211047) (lf 891787497708060680) (lf 7584211047) (lf 7584211047)) (node (lf 3162439) (lf 111056043720752) (lf 3162439) (lf 3162439)))) (node (node (node (lf 1122313) (lf 15033983000) (lf 127556502913092) (lf 1122313)) (node (lf 103915460059301) (lf 963875884916981824) (lf 103915460059301) (lf 103915460059301)) (node (lf 134704470319301) (lf 127554489671718) (lf 134704470319301) (lf 134704470319301)) (node (lf 1693423836756623476) (lf 882786895388868628) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1204243) (lf 123159128072270) (lf 1204243) (lf 1204243)) (node (lf 1351829) (lf 7896134307331279798330) (lf 1351829) (lf 1351829)) (node (lf 1827031) (lf 1004413780731969604) (lf 1827031) (lf 1827031)) (node (lf 2105591) (lf 765702101975515172) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 131956428636184) (lf 15944730714125) (lf 15944730714125)) (node (lf 139101174472861) (lf 9298276037806919712880) (lf 139101174472861) (lf 139101174472861)) (node (lf 136905372803303) (lf 15571026111) (lf 136905372803303) (lf 136905372803303)) (node (lf 3408159) (lf 127554489548838) (lf 3408159) (lf 3408159))) (node (node (lf 1315106069458231330) (lf 927836092513239080) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 14698537163) (lf 118760074805268) (lf 14698537163) (lf 14698537163)) (node (lf 70926084186161) (lf 1044943974328483848) (lf 70926084186161) (lf 70926084186161)) (node (lf 3195219) (lf 129756868476976) (lf 3195219) (lf 3195219))))) (node (node (node (node (lf 1597573) (lf 3228003) (lf 127557845794866) (lf 1597573)) (node (lf 100617059360903) (lf 9297996775047603634216) (lf 100617059360903) (lf 100617059360903)) (node (lf 113813078204559) (lf 860290893927120932) (lf 113813078204559) (lf 113813078204559)) (node (lf 16846332147) (lf 738667307924226060) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476787339) (lf 95669055676462) (lf 15570010192) (lf 11476787339)) (node (lf 25841409253391) (lf 1080981569856733270) (lf 25841409253391) (lf 25841409253391)) (node (lf 119311441649815) (lf 107758515421232) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615723) (lf 7453331363877431509012) (lf 8389615723) (lf 8389615723))) (node (node (lf 10182728842672787832836) (lf 94569274605592) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 2039991) (lf 1008923977160769600) (lf 2039991) (lf 2039991)) (node (lf 1876131) (lf 1099000917779185732) (lf 1876131) (lf 1876131)) (node (lf 8658034753) (lf 846766895268331556) (lf 8658034753) (lf 8658034753))) (node (node (lf 270351) (lf 1116987276057837596) (lf 270351) (lf 270351)) (node (lf 11806492703664705503264) (lf 122610043125768) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040943819) (lf 129757943160940) (lf 16040943819) (lf 16040943819)) (node (lf 3244337) (lf 118758665060394) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483200005) (lf 3277173) (lf 103360267681852) (lf 2483200005)) (node (lf 11342766217) (lf 1135030262674980904) (lf 11342766217) (lf 11342766217)) (node (lf 120410953392339) (lf 118758262431780) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724936101522781798484) (lf 1044942875085275148) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 10537246853) (lf 837765199141748782) (lf 1099008067020685420) (lf 10537246853)) (node (lf 32439284424723) (lf 1008911881324724270) (lf 32439284424723) (lf 32439284424723)) (node (lf 136354476007638) (lf 134153237332016) (lf 136354476007638) (lf 136354476007638)) (node (lf 68727732019261) (lf 9002902902068126203924) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 14429642899) (lf 136350985551896) (lf 14429642899) (lf 14429642899)) (node (lf 102816351084699) (lf 9150548944137946316878) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852564549) (lf 122609103241290) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 90166128148516) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 9150422815860589019164) (lf 1826971) (lf 1826971)) (node (lf 15369674949) (lf 118756651819020) (lf 15369674949) (lf 15369674949)) (node (lf 139104396091621) (lf 738665111048454152) (lf 139104396091621) (lf 139104396091621)) (node (lf 3408193) (lf 891820483057057840) (lf 3408193) (lf 3408193)))) (node (node (node (lf 2617368583) (lf 3359103) (lf 118760409792580) (lf 2617368583)) (node (lf 129204361732267) (lf 123157517533238) (lf 129204361732267) (lf 129204361732267)) (node (lf 64327672045651) (lf 860290894061338662) (lf 64327672045651) (lf 64327672045651)) (node (lf 7986798647) (lf 972868788909555732) (lf 7986798647) (lf 7986798647))) (node (node (lf 13892706443) (lf 123158390030390) (lf 13892706443) (lf 13892706443)) (node (lf 1548467) (lf 1008911881861595190) (lf 1548467) (lf 1548467)) (node (lf 51133398294557) (lf 1004413780195098684) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513900345131196) (lf 127553281687572) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 85232590957988797898440714) (lf 981897974504865816) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 12953559227) (lf 9150566962934502342742) (lf 12953559227) (lf 12953559227)) (node (lf 7986798631) (lf 118761350226002) (lf 7986798631) (lf 7986798631)) (node (lf 3375385) (lf 118758396264486) (lf 3375385) (lf 3375385))) (node (node (lf 15101075617) (lf 9298122869240100470812) (lf 15101075617) (lf 15101075617)) (node (lf 4765294601) (lf 860285395295158292) (lf 4765294601) (lf 4765294601)) (node (lf 16175194347) (lf 1044932979212042248) (lf 16175194347) (lf 16175194347)) (node (lf 3539273) (lf 115454224498736) (lf 3539273) (lf 3539273)))) (node (node (node (lf 9740061028098481635332) (lf 783715955829489692) (lf 9003074065242245660740) (lf 9740061028098481635332)) (node (lf 130304812884139) (lf 1116998272247857216) (lf 130304812884139) (lf 130304812884139)) (node (lf 119311307415701) (lf 1099000915765919782) (lf 119311307415701) (lf 119311307415701)) (node (lf 206716776947828) (lf 118757188304916) (lf 206716776947828) (lf 206716776947828))) (node (node (lf 5570453523) (lf 123159530987604) (lf 5570453523) (lf 5570453523)) (node (lf 16443220133) (lf 1008923976758116410) (lf 16443220133) (lf 16443220133)) (node (lf 123709958062240) (lf 945863686705791044) (lf 123709958062240) (lf 123709958062240)) (node (lf 2056439) (lf 882795691481890852) (lf 2056439) (lf 2056439))) (node (node (lf 33537050976269) (lf 6420223628153316507676) (lf 33537050976269) (lf 33537050976269)) (node (lf 139100905906333) (lf 12818571356) (lf 139100905906333) (lf 139100905906333)) (node (lf 136905372803241) (lf 129756868477023) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178789) (lf 846770192460939306) (lf 3178789) (lf 3178789))) (node (node (lf 11611218085) (lf 1080958479844114472) (lf 11611218085) (lf 11611218085)) (node (lf 14698504331) (lf 81370236551188) (lf 14698504331) (lf 14698504331)) (node (lf 13577380161132323012656) (lf 1098953083654373384) (lf 13577380161132323012656) (lf 13577380161132323012656)) (node (lf 3342675) (lf 129757942218800) (lf 3342675) (lf 3342675))))) (node (node (node (node (lf 1597575) (lf 3244397) (lf 1062977067354521650) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1008911880922071080) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1071978770998050958) (lf 1004410480049553444) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16577880243) (lf 846753699786522636) (lf 16577880243) (lf 16577880243))) (node (node (lf 7453250302387237781643) (lf 107215270019136) (lf 134155988795472) (lf 7453250302387237781643)) (node (lf 131403384971431) (lf 1080983768879988826) (lf 131403384971431) (lf 131403384971431)) (node (lf 8191327264458147414166) (lf 115461539381296) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 16980599027) (lf 1044938477575569428) (lf 16980599027) (lf 16980599027))) (node (node (lf 117108525670547) (lf 123156576927768) (lf 117108525670547) (lf 117108525670547)) (node (lf 2039977) (lf 1117015865776078912) (lf 2039977) (lf 2039977)) (node (lf 1892515) (lf 108858027245638) (lf 1892515) (lf 1892515)) (node (lf 17249050849) (lf 8707709969688055742500) (lf 17249050849) (lf 17249050849))) (node (node (lf 778267) (lf 7822203199355556839452) (lf 778267) (lf 778267)) (node (lf 1597507) (lf 127552476405768) (lf 1597507) (lf 1597507)) (node (lf 1941613) (lf 1099008059235991647) (lf 1941613) (lf 1941613)) (node (lf 3309875) (lf 97861903990832) (lf 3309875) (lf 3309875)))) (node (node (node (lf 10000343173) (lf 3375481) (lf 118759873019964) (lf 10000343173)) (node (lf 15637749925) (lf 864786797510000686) (lf 15637749925) (lf 15637749925)) (node (lf 120410819158163) (lf 127554355453988) (lf 120410819158163) (lf 120410819158163)) (node (lf 16443662549) (lf 127552744718348) (lf 16443662549) (lf 16443662549))) (node (node (lf 1286285) (lf 954858789453594670) (lf 1286285) (lf 1286285)) (node (lf 11289920813158002606098) (lf 7822347324439237607470) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 67626072694859) (lf 1004411580500721714) (lf 67626072694859) (lf 67626072694859)) (node (lf 68727329366077) (lf 81370035126292) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 18143619751945) (lf 1080959575597105176) (lf 18143619751945) (lf 18143619751945)) (node (lf 9224227824150620029098) (lf 9298140911126400680014) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16443580645) (lf 1098989367538212938) (lf 16443580645) (lf 16443580645)) (node (lf 3178765) (lf 1044950573277397028) (lf 3178765) (lf 3178765))) (node (node (lf 1564815) (lf 1008911880116764700) (lf 1564815) (lf 1564815)) (node (lf 5839118407) (lf 127556167761932) (lf 5839118407) (lf 5839118407)) (node (lf 139104396091565) (lf 9002749773083725561864) (lf 139104396091565) (lf 139104396091565)) (node (lf 3522881) (lf 107758314094640) (lf 3522881) (lf 3522881)))) (node (node (node (lf 11208302727) (lf 3539327) (lf 972892981386952772) (lf 11208302727)) (node (lf 102816082649227) (lf 927843789363068986) (lf 102816082649227) (lf 102816082649227)) (node (lf 64327135158293) (lf 1004410480183771174) (lf 64327135158293) (lf 64327135158293)) (node (lf 16712130775) (lf 7231889370199221420052) (lf 16712130775) (lf 16712130775))) (node (node (lf 9597722761) (lf 954868685058244672) (lf 9597722761) (lf 9597722761)) (node (lf 12685041813) (lf 1008926175512969270) (lf 12685041813) (lf 12685041813)) (node (lf 1567303803656110108) (lf 127558315638844) (lf 1567303803656110108) (lf 1567303803656110108)) (node (lf 1153060609204256956) (lf 6936723459416915230756) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 14698127515) (lf 981901273039798296) (lf 14698127515) (lf 14698127515)) (node (lf 16980091067) (lf 1135030265761988694) (lf 16980091067) (lf 16980091067)) (node (lf 15638257863) (lf 127557442461778) (lf 15638257863) (lf 15638257863)) (node (lf 3522841) (lf 846767995585265702) (lf 3522841) (lf 3522841))) (node (node (lf 352291) (lf 1080987066341130268) (lf 352291) (lf 352291)) (node (lf 180325276237832) (lf 1004410478975811604) (lf 180325276237832) (lf 180325276237832)) (node (lf 16040943823) (lf 846751502105542664) (lf 16040943823) (lf 16040943823)) (node (lf 3342667) (lf 129749620490288) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1138699) (lf 963859940924637212) (lf 1099005865715728454) (lf 1138699)) (node (lf 130303739076749) (lf 981897980007891022) (lf 130303739076749) (lf 130303739076749)) (node (lf 972894631594852500) (lf 118760074985514) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 16712130777) (lf 6936777493816350752788) (lf 16712130777) (lf 16712130777))) (node (node (lf 14161191059) (lf 123159933378650) (lf 14161191059) (lf 14161191059)) (node (lf 1499191) (lf 9298276008120105762874) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 122610043617348) (lf 876645) (lf 876645)) (node (lf 2023663) (lf 118758262046756) (lf 2023663) (lf 2023663))) (node (node (lf 85835946946058649289785356) (lf 8855193845887406506012) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 516155) (lf 860277697908342792) (lf 516155) (lf 516155)) (node (lf 1117020816129425576) (lf 134155385634932) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3309861) (lf 1098971775351783466) (lf 3309861) (lf 3309861))) (node (node (lf 8412490009117514285188) (lf 7084333443002902364200) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 15906463885) (lf 1062954525352886292) (lf 15906463885) (lf 15906463885)) (node (lf 1153054011731837160) (lf 127552476381192) (lf 1153054011731837160) (lf 1153054011731837160)) (node (lf 3490135) (lf 1044938479588835378) (lf 3490135) (lf 3490135)))))) (node (node (node (node (node (lf 90119) (lf 3178845) (lf 9002893911361545863218) (lf 90119)) (node (lf 56628003266567) (lf 9150368779262130241576) (lf 56628003266567) (lf 56628003266567)) (node (lf 15839346828) (lf 860278799299035172) (lf 15839346828) (lf 15839346828)) (node (lf 1990771) (lf 6567707499954620760076) (lf 1990771) (lf 1990771))) (node (node (lf 5033287691) (lf 94569275613224) (lf 127556905566282) (lf 5033287691)) (node (lf 1062952877763674252) (lf 963886880033259604) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 12617996332616565440534) (lf 127558315491370) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 16712114393) (lf 7748434233061047418900) (lf 16712114393) (lf 16712114393))) (node (node (lf 14161436819) (lf 138553498820732) (lf 14161436819) (lf 14161436819)) (node (lf 12282388647) (lf 9150512907644345892928) (lf 12282388647) (lf 12282388647)) (node (lf 942187) (lf 127556502937668) (lf 942187) (lf 942187)) (node (lf 1827007) (lf 7231925407792333471780) (lf 1827007) (lf 1827007))) (node (node (lf 6936696433977169445004) (lf 864785696924631068) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1564855) (lf 882780300131205128) (lf 1564855) (lf 1564855)) (node (lf 7315742795) (lf 129749620613212) (lf 7315742795) (lf 7315742795)) (node (lf 3162411) (lf 7453376411968333201450) (lf 3162411) (lf 3162411)))) (node (node (node (lf 872488965) (lf 3441009) (lf 1044942878306500668) (lf 872488965)) (node (lf 22542605918217) (lf 1008922876038512680) (lf 22542605918217) (lf 22542605918217)) (node (lf 1728595) (lf 909817291058266148) (lf 1728595) (lf 1728595)) (node (lf 2007157) (lf 127552744456204) (lf 2007157) (lf 2007157))) (node (node (lf 147336437276682) (lf 15033794723) (lf 1099005866521034834) (lf 147336437276682)) (node (lf 35737416622121) (lf 1135039059036438640) (lf 35737416622121) (lf 35737416622121)) (node (lf 136903762043093) (lf 12818546736) (lf 136903762043093) (lf 136903762043093)) (node (lf 16846315707) (lf 972885281584218132) (lf 16846315707) (lf 16846315707))) (node (node (lf 14295408773) (lf 105564659515416) (lf 14295408773) (lf 14295408773)) (node (lf 32439015923739) (lf 7896161339924160348238) (lf 32439015923739) (lf 32439015923739)) (node (lf 1990819) (lf 1062958370959122502) (lf 1990819) (lf 1990819)) (node (lf 17248952513) (lf 1044942876695887908) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319063) (lf 6863008536317934354460) (lf 1319063) (lf 1319063)) (node (lf 1614019) (lf 738667311078342668) (lf 1614019) (lf 1614019)) (node (lf 1639378441399517284) (lf 7231790284410349322248) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3522871) (lf 909830483788398640) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3506553) (lf 1062977068025610300) (lf 13221601413)) (node (lf 58827831894059) (lf 123156980662318) (lf 58827831894059) (lf 58827831894059)) (node (lf 8929206034056162730178) (lf 1098983323445657636) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 16980549861) (lf 738671705970737172) (lf 16980549861) (lf 16980549861))) (node (node (lf 5301723143) (lf 1080959579020197934) (lf 5301723143) (lf 5301723143)) (node (lf 12550824083) (lf 9298113871936450363438) (lf 12550824083) (lf 12550824083)) (node (lf 138003407855771) (lf 127558315556914) (lf 138003407855771) (lf 138003407855771)) (node (lf 114852675792889672121417788) (lf 945837291782946836) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1261025489527668744) (lf 927847081589604376) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 35738222026781) (lf 1008923978502946900) (lf 35738222026781) (lf 35738222026781)) (node (lf 15906676901) (lf 14967046224) (lf 15906676901) (lf 15906676901)) (node (lf 3326221) (lf 127554355429412) (lf 3326221) (lf 3326221))) (node (node (lf 4362346525) (lf 1008919576698273820) (lf 4362346525) (lf 4362346525)) (node (lf 127008023044231) (lf 738671709124853780) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484269) (lf 972870987127537672) (lf 16980484269) (lf 16980484269)) (node (lf 3260741) (lf 945864778902454320) (lf 3260741) (lf 3260741)))) (node (node (node (lf 13355901063) (lf 95668450738200) (lf 127557845942340) (lf 13355901063)) (node (lf 8633859947400709554314) (lf 1135009372222488634) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 119311307530437) (lf 122610043371558) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577781943) (lf 1044928581970771988) (lf 16577781943) (lf 16577781943))) (node (node (lf 10738581644) (lf 1116998271643877440) (lf 10738581644) (lf 10738581644)) (node (lf 1548453) (lf 9150449853951027707962) (lf 1548453) (lf 1548453)) (node (lf 778319) (lf 1004411581708681284) (lf 778319) (lf 778319)) (node (lf 974943) (lf 8707610890496253411364) (lf 974943) (lf 974943))) (node (node (lf 14698373275) (lf 1080983764853276696) (lf 14698373275) (lf 14698373275)) (node (lf 12953559197) (lf 9298276025712291807322) (lf 12953559197) (lf 12953559197)) (node (lf 16577781927) (lf 1098993765584724050) (lf 16577781927) (lf 16577781927)) (node (lf 3490077) (lf 8707745999584586399782) (lf 3490077) (lf 3490077))) (node (node (lf 1466531) (lf 819749701456150568) (lf 1466531) (lf 1466531)) (node (lf 12175328513094792527882) (lf 945860935041040404) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 8855513644349823500462) (lf 8707745983091911983112) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3260753) (lf 1098993765584617520) (lf 3260753) (lf 3260753))))) (node (node (node (node (lf 1138821) (lf 3318163) (lf 1098976173398556722) (lf 1138821)) (node (lf 100617059377319) (lf 9297978760649094119464) (lf 100617059377319) (lf 100617059377319)) (node (lf 44535523139655) (lf 105014366699556) (lf 44535523139655) (lf 44535523139655)) (node (lf 8255332403) (lf 972858892767887372) (lf 8255332403) (lf 8255332403))) (node (node (lf 10403029131) (lf 864783498371137576) (lf 15571026000) (lf 10403029131)) (node (lf 26941189349415) (lf 1135023665873649748) (lf 26941189349415) (lf 26941189349415)) (node (lf 135804250415315) (lf 105015977410608) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712016089) (lf 9002812830075578630164) (lf 16712016089) (lf 16712016089))) (node (node (lf 46730922074131) (lf 94568469200920) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653868811560468630) (lf 9150539929242110165056) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1925349) (lf 1062972120760156228) (lf 1925349) (lf 1925349)) (node (lf 8658067569) (lf 8707664933691781955620) (lf 8658067569) (lf 8658067569))) (node (node (lf 846763051944411276) (lf 981879287236476956) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 11806492703664705601584) (lf 945830694914506760) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 16846266603) (lf 134155384815708) (lf 16846266603) (lf 16846266603)) (node (lf 3326251) (lf 93464663031850) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1409392645) (lf 3539313) (lf 1044946176841433148) (lf 1409392645)) (node (lf 1333091880732491784) (lf 1008926174573445160) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 102158438002440724053245970) (lf 945846088077295652) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 112434676557187077582389332) (lf 972880883000770572) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 11610988683) (lf 136350985904248) (lf 129757943103596) (lf 11610988683)) (node (lf 1369129474381430824) (lf 7822257252446690033710) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 123159866687700) (lf 15570034736) (lf 123159866687700) (lf 123159866687700)) (node (lf 9298289549712696230074) (lf 891794095449096212) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 5838675991) (lf 119858310889496) (lf 5838675991) (lf 5838675991)) (node (lf 103916399648939) (lf 9298113889528636407886) (lf 103916399648939) (lf 103916399648939)) (node (lf 7852630117) (lf 118760813355082) (lf 7852630117) (lf 7852630117)) (node (lf 3187075) (lf 909817290051633188) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 7822257242551085383708) (lf 1269911) (lf 1269911)) (node (lf 1613893) (lf 882810539720867852) (lf 1613893) (lf 1613893)) (node (lf 132507057873069) (lf 8707529810309797806088) (lf 132507057873069) (lf 132507057873069)) (node (lf 3277117) (lf 103360267518000) (lf 3277117) (lf 3277117)))) (node (node (node (lf 1105927) (lf 3391869) (lf 1044943978355015748) (lf 1105927)) (node (lf 10994736881380117200906) (lf 864791195556511798) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8929206034056095482002) (lf 105014500917286) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2023543) (lf 8707601874500905631764) (lf 2023543) (lf 2023543))) (node (node (lf 1433743) (lf 954863187500105782) (lf 1433743) (lf 1433743)) (node (lf 133603213631667) (lf 1135030263077634094) (lf 133603213631667) (lf 133603213631667)) (node (lf 1126021967331803290) (lf 882808887433527356) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 141304224653501) (lf 127557845549076) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 6107144219) (lf 1080969471201902616) (lf 6107144219) (lf 6107144219)) (node (lf 1423172670715281436) (lf 1117015867118256212) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 9003074085041038983332) (lf 129755190755408) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3277077) (lf 6936741474914936373286) (lf 3277077) (lf 3277077))) (node (node (lf 15100813469) (lf 9298113862040845713436) (lf 15100813469) (lf 15100813469)) (node (lf 1035945575395639430) (lf 860280997248581652) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7584211023) (lf 74772159791112) (lf 7584211023) (lf 7584211023)) (node (lf 3375433) (lf 118760812396592) (lf 3375433) (lf 3375433)))) (node (node (node (lf 22541666164743) (lf 131952334995480) (lf 1098986069003305028) (lf 22541666164743)) (node (lf 95119232770189) (lf 981890283426496576) (lf 95119232770189) (lf 95119232770189)) (node (lf 117112149942421) (lf 1062954526560845862) (lf 117112149942421) (lf 117112149942421)) (node (lf 1693423836756623476) (lf 909808493555744788) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 3422724115) (lf 123159128334414) (lf 3422724115) (lf 3422724115)) (node (lf 2007205) (lf 1008919578711539770) (lf 2007205) (lf 2007205)) (node (lf 1827023) (lf 107764957970500) (lf 1827023) (lf 1827023)) (node (lf 2105583) (lf 1044928583044513828) (lf 2105583) (lf 2105583))) (node (node (lf 51129237069845) (lf 138553498501144) (lf 51129237069845) (lf 51129237069845)) (node (lf 12684992669) (lf 105014367084580) (lf 12684992669) (lf 12684992669)) (node (lf 136905372803301) (lf 15571026015) (lf 136905372803301) (lf 136905372803301)) (node (lf 3440927) (lf 118758396624934) (lf 3440927) (lf 3440927))) (node (node (lf 10773348921001831055364) (lf 954857690277511208) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15772278987) (lf 118757188689940) (lf 15772278987) (lf 15772278987)) (node (lf 62129722499121) (lf 118756383260680) (lf 62129722499121) (lf 62129722499121)) (node (lf 3227987) (lf 134154915053616) (lf 3227987) (lf 3227987))))) (node (node (node (node (lf 1138823) (lf 3260771) (lf 1098997068280528946) (lf 1138823)) (node (lf 127005875364007) (lf 7600923341861002149928) (lf 127005875364007) (lf 127005875364007)) (node (lf 131405532684431) (lf 882795691482013732) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662547) (lf 7231862344203410636812) (lf 16443662547) (lf 16443662547))) (node (node (lf 11476885643) (lf 100067102187574) (lf 129749620588624) (lf 11476885643)) (node (lf 61026049810471) (lf 1117010366875762774) (lf 61026049810471) (lf 61026049810471)) (node (lf 135804116164807) (lf 108864469516336) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615707) (lf 846758099175309332) (lf 8389615707) (lf 8389615707))) (node (node (lf 10182981044251920580612) (lf 783718697226534936) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 16711688375) (lf 1008926176184057920) (lf 16711688375) (lf 16711688375)) (node (lf 1925351) (lf 118760544919622) (lf 1925351) (lf 1925351)) (node (lf 8657969217) (lf 972880884611383332) (lf 8657969217) (lf 8657969217))) (node (node (lf 778273) (lf 1135001674567352348) (lf 778273) (lf 778273)) (node (lf 12953559201) (lf 74773166784520) (lf 12953559201) (lf 12953559201)) (node (lf 16040943787) (lf 134155989409908) (lf 16040943787) (lf 16040943787)) (node (lf 3162419) (lf 1062977066817650730) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630683653) (lf 3309941) (lf 127555965943868) (lf 4630683653)) (node (lf 15637749927) (lf 9298239969427482083368) (lf 15637749927) (lf 15637749927)) (node (lf 133605092925651) (lf 122610043355172) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936103172250566740) (lf 8707745985290935238668) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 11610988677) (lf 864786796906020910) (lf 11610988677) (lf 11610988677)) (node (lf 63225878470707) (lf 8855301942174068244526) (lf 63225878470707) (lf 63225878470707)) (node (lf 136354476007636) (lf 134148203995184) (lf 136354476007636) (lf 136354476007636)) (node (lf 70926889558125) (lf 909808493958610964) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 12282159239) (lf 138550008840216) (lf 12282159239) (lf 12282159239)) (node (lf 138001260109995) (lf 9298122896727891165262) (lf 138001260109995) (lf 138001260109995)) (node (lf 7852564517) (lf 127556906377290) (lf 7852564517) (lf 7852564517)) (node (lf 3318163) (lf 127554355331108) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 7600923335263932383260) (lf 1237135) (lf 1237135)) (node (lf 14295801989) (lf 122610043158540) (lf 14295801989) (lf 14295801989)) (node (lf 16175177957) (lf 972867688592605192) (lf 16175177957) (lf 16175177957)) (node (lf 3440961) (lf 107757508788272) (lf 3440961) (lf 3440961)))) (node (node (node (lf 4765048839) (lf 3383707) (lf 127556502814788) (lf 4765048839)) (node (lf 102815948431499) (lf 1080963977670688822) (lf 102815948431499) (lf 102815948431499)) (node (lf 51132995624981) (lf 1004406082137194534) (lf 51132995624981) (lf 51132995624981)) (node (lf 7986667575) (lf 765693303735009300) (lf 7986667575) (lf 7986667575))) (node (node (lf 11745222791) (lf 1080963977066709046) (lf 11745222791) (lf 11745222791)) (node (lf 1466533) (lf 8855301946572114755638) (lf 1466533) (lf 1466533)) (node (lf 68725718605853) (lf 118760075132988) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153060609606975676) (lf 1098959680724238356) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 10537361555) (lf 123159127375896) (lf 10537361555) (lf 10537361555)) (node (lf 139101174472891) (lf 9298140915524447191126) (lf 139101174472891) (lf 139101174472891)) (node (lf 6912794663) (lf 118761349439570) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 127554489286694) (lf 3408153) (lf 3408153))) (node (node (lf 1335331) (lf 1008926173768138780) (lf 1335331) (lf 1335331)) (node (lf 5436399625) (lf 860290892853379092) (lf 5436399625) (lf 5436399625)) (node (lf 16175194343) (lf 9002812823478508863496) (lf 16175194343) (lf 16175194343)) (node (lf 3162443) (lf 14496170032) (lf 3162443) (lf 3162443)))) (node (node (node (lf 11342520455) (lf 819744752848519196) (lf 118760544010310) (lf 11342520455)) (node (lf 130303739125901) (lf 1135012670757371968) (lf 130303739125901) (lf 130303739125901)) (node (lf 134704738771093) (lf 860290894329774122) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712130805) (lf 81370034864148) (lf 16712130805) (lf 16712130805))) (node (node (lf 10134659219) (lf 123159664943190) (lf 10134659219) (lf 10134659219)) (node (lf 16443220117) (lf 1008926175781404730) (lf 16443220117) (lf 16443220117)) (node (lf 140752589668512) (lf 945863680263340100) (lf 140752589668512) (lf 140752589668512)) (node (lf 2056431) (lf 909817289648767012) (lf 2056431) (lf 2056431))) (node (node (lf 51129237020685) (lf 6862945485923151052828) (lf 51129237020685) (lf 51129237020685)) (node (lf 9298023808194401632412) (lf 15571083327) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 1117024664621465828) (lf 129757339123820) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3195173) (lf 93463857463338) (lf 3195173) (lf 3195173))) (node (node (lf 11342749829) (lf 1116987276863143976) (lf 11342749829) (lf 11342749829)) (node (lf 8634058124478159274122) (lf 127556167827476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507192107241) (lf 118756383358984) (lf 132507192107241) (lf 132507192107241)) (node (lf 3359063) (lf 134155988795440) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1204363) (lf 3260781) (lf 1099005864373551154) (lf 1204363)) (node (lf 8486322021408760414342) (lf 8855301938875533361192) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 1071978770998018190) (lf 891817740586237988) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315731) (lf 882782497342357516) (lf 16846315731) (lf 16846315731))) (node (node (lf 1155085) (lf 113261241720910) (lf 1099008059235991632) (lf 1155085)) (node (lf 855780147877691534) (lf 131956429127792) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 9076798002144061571222) (lf 115455096930352) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980599019) (lf 7305793440084505690132) (lf 16980599019) (lf 16980599019))) (node (node (lf 14295408787) (lf 1080956277062172696) (lf 14295408787) (lf 14295408787)) (node (lf 16711688361) (lf 1135030264285593664) (lf 16711688361) (lf 16711688361)) (node (lf 1990891) (lf 122608834805830) (lf 1990891) (lf 1990891)) (node (lf 17249050817) (lf 9002857874867945439268) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 8043564128240474112028) (lf 188431) (lf 188431)) (node (lf 565315) (lf 1062924286098661384) (lf 565315) (lf 565315)) (node (lf 13429788193594314408036) (lf 1099008066416705644) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3326259) (lf 118759201587248) (lf 3326259) (lf 3326259)))) (node (node (node (lf 11074084997) (lf 3408249) (lf 127557845876796) (lf 11074084997)) (node (lf 128104447385737) (lf 927837192293302318) (lf 128104447385737) (lf 128104447385737)) (node (lf 133604958691475) (lf 127558315442212) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028053) (lf 1044950571666784268) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1417357) (lf 963865988708352046) (lf 1417357) (lf 1417357)) (node (lf 11289920815357025861650) (lf 1008919577906233390) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 104576584825608357357961242) (lf 118760075051058) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 68727329235005) (lf 127553281589268) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 10330320810210796666888) (lf 864793387331960856) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 9224227824150620029082) (lf 1080987069696573518) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15638241477) (lf 1099000918181838922) (lf 15638241477) (lf 15638241477)) (node (lf 3195149) (lf 118758262407204) (lf 3195149) (lf 3195149))) (node (node (lf 1826959) (lf 8855301932278463594524) (lf 1826959) (lf 1826959)) (node (lf 47834057990151) (lf 127552744841228) (lf 47834057990151) (lf 47834057990151)) (node (lf 16175177901) (lf 747672310303211528) (lf 16175177901) (lf 16175177901)) (node (lf 3547567) (lf 127556502716464) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13355786375) (lf 95668450910254) (lf 945863680062013508) (lf 13355786375)) (node (lf 129205167055019) (lf 954865387127341114) (lf 129205167055019) (lf 129205167055019)) (node (lf 64327672045637) (lf 909832139229970470) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130743) (lf 7453250299084138692628) (lf 16712130743) (lf 16712130743))) (node (node (lf 10805682313) (lf 123158188548160) (lf 10805682313) (lf 10805682313)) (node (lf 16443220147) (lf 1080987068085960758) (lf 16443220147) (lf 16443220147)) (node (lf 1567320846287667228) (lf 1062954528037240892) (lf 1567320846287667228) (lf 1567320846287667228)) (node (lf 1056887) (lf 7231871364596804927524) (lf 1056887) (lf 1056887))) (node (node (lf 12550627475) (lf 123159530078232) (lf 12550627475) (lf 12550627475)) (node (lf 103916399599773) (lf 9298239994716249522262) (lf 103916399599773) (lf 103916399599773)) (node (lf 15638257831) (lf 127558315819090) (lf 15638257831) (lf 15638257831)) (node (lf 3277083) (lf 7305793449980110340134) (lf 3277083) (lf 3277083))) (node (node (lf 417827) (lf 1135030261869674524) (lf 417827) (lf 417827)) (node (lf 180325276221448) (lf 891794096455729172) (lf 180325276221448) (lf 180325276221448)) (node (lf 16040943791) (lf 1044938476770263048) (lf 16040943791) (lf 16040943791)) (node (lf 3440975) (lf 134148203872304) (lf 3440975) (lf 3440975)))) (node (node (node (lf 1006739467) (lf 981874339434151964) (lf 127556905467978) (lf 1006739467)) (node (lf 130304812884109) (lf 123159128145998) (lf 130304812884109) (lf 130304812884109)) (node (lf 1098997070630109332) (lf 118758665084970) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303956283609) (lf 7231925398996240449556) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 12013723795) (lf 123159933640794) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 7822347334334842257472) (lf 30239992635415) (lf 30239992635415)) (node (lf 942181) (lf 107764958068804) (lf 942181) (lf 942181)) (node (lf 2023647) (lf 90166127886372) (lf 2023647) (lf 2023647))) (node (node (lf 85837127663781805736280084) (lf 9297915703657241051164) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 516151) (lf 738665112055087112) (lf 516151) (lf 516151)) (node (lf 1117024664621465768) (lf 15570821212) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3326245) (lf 972880885014036522) (lf 3326245) (lf 3326245))) (node (node (lf 1368103) (lf 7600842277067709333544) (lf 1368103) (lf 1368103)) (node (lf 15906414733) (lf 1062972117538930708) (lf 15906414733) (lf 15906414733)) (node (lf 132507124990184) (lf 1062977064535949320) (lf 132507124990184) (lf 132507124990184)) (node (lf 3539287) (lf 7453367409167124955186) (lf 3539287) (lf 3539287)))))))
set_option maxRecDepth 524288 in
private def p30430 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x122a208c4e708210f961d183e487d30e8c1f443e387460f8a218c3a5086146961c291a487730e9c1dc50e989d643a28c5c1e32315466e0f2919aa3070e148c15179817a45e28c9c3ad232544ee2b4913aa2c3162c8b051c383a2455289fc623227d44161cf9104a22714cc88951c1839e439a894c4eb225143be1c490eea37f14fc86650e3870a438a870c54d21c11f6e2a087da85430e24150442189de1082131c1e504c5099e0f2826684cb079413244c989d613221fbc3ab07ed106e277841a883313bc20c441f89de107a187c387061d111e1d6844686870e141a1433d870a0cf219dc3850675087e0f1821e8437078c10d422183c60882134c1e504d1113e1d6844e88930eb4224421983c608621e7c3a9079d128e27684a2894313b4250449f89da127a169c1e705a509ae0f2826a879b0ea41e643c987520f221e5c3a9079511361d6844c893713b424d449d89da12728ccc5d9217d134627584d0899b13ac26644cb89d6132a267c4eb099d13d627484f489e713a427944f789d213da1e8c3a907a1465e2a39198a3130eb48c4517383ca45ca294c529232d43f627690fc8b53078c2d451bd8bb6180a8ddc0e900c208723acc8430eb10a8e10c821f0ac60a8a8dcc0cf053d1db63b681a28f0b210c3c251b78f4a1ff640887fc8f47210c3d151b5a36a18ca2fec5db0bf946d63e48836a36707341cd51b18ea220da1e8c0690ad20f4234ec1e70d461a7416951af81ae034c0114e259cee3ebc0ba8e249d8b3b1422e84591d4d3b16762846520b9112e1d6844aa35b0e2406790eea35714340fe505f88ba417a830c46508ba41828d4c0cb0381469e29d857c8ed31efc3b451a58d460cf28d1c25f06790ee602083b8a153157c2be4ecfa0ce3b3c23090a8a343175c2ea852a9083210c4204da19bbe36840ba8daca2bb157c2bc50a58a9a4572837ced720de116c852519f8dda1bd4369444b8c46112a532ca65132916f638d85bd0da946767e18e7b08b63f9a225c1070895466e1d5859b0a55299653a834714c94666022827d03f9465e28d801d043d0cfe1c2833ea32b1624040850b049a20643c7c7b10f1d464e07e844ca323461c8c5518f89da13a4258518d85a6008c12e81630681462e02e821ea31313ac2768446a30f159c2b18708857b077c15e5185875a03f422551838d460cfa8c0c3ad089545fe01e807aa2fb0ea42ae83cca2f7078c2af821aa2f3072c1b1917486830e141a05177870a1a8c1a0517582b606328b9c59b013609a28b8c1cb0176039a152c389054945be150916d8bc6177c295516b83ba02041275169a0ce0f5483d51678e1e1b1239bc3a30b161cdc8b051658066457a8b1c3850c2a186419e516183ba022c127515f8a620eca3e4c80f0f911d4640787508ea71ec43a9515d809a07f28adc5170a321aba860c5692181107627480d10839456639484f6a2af1ca40ea839aa2ab033c07351538e3e0e6a8a8c7110721453e0e8839aa1b314bc86c514d8a6616240ee8081222609348a5d0db0ee9452607587488d3f1a7c38c8708a28f074c89644f98e5213e28a2c67b0d161c223cbc08b049903ae425879681cb03ac0d480e489f313a40ea84f8a28703440715141a28214dc2999074a2833ca42978f2aa27f041c227430386fe0c0a89ec54103f944ee18390c0a273150489bc26f226b01140fe513389da4314011815703811e4642b8790a26306ac0de80e28ec721443b1469f8d3e1a74295512f83a244b606780e89ea73be47a982271b9d07f60f081fc843b078c10e50c183c64302895c14f0981434e27780db21a544a6352843b0999449e06780e4a24b13ac1c286ad0e1118fe31f86d68323033c0e880e0831f063c0d28190a22f142c88b85a6a247119407781188e77213439d51218bb618020f8c1d90eea07c288fc6a30e11447640e8778a2371fdc42b8754a2331aec2d351179036212c40951158d76118c31a511383b200c40f9511183b207ca887c5890b45443635e85a4a2171f1440ec83b1039442635e8634a20f05ac09447338e6620d431a51058a6a00dc23283b2a20717e42fb8708a20311740788118a1ff14dc0f950fd8cd204ec24f50fb82321dec3a7c8250e9d43e6097865121ef051487ac67321e71d6c4088846a1e3176430050ef8bb60a92876c37f025a194c182867321d71e8442b883ca1d31a8426650e789d213e2302c6790d121c222d4c55f046e0c2c032821e8b4b16a427e85a48bff17fc3778604a1cb161c2d350e38d560cf207bc0f901ee0702870c53f0a8a3d2286fc797109620c2869c5e508391b761c482a28db71b6c37586dc8faf13bc20e4787a1a61e1a3e6c84b0fad1cbe39787cca1bb0ffc79c50db90961e1a002c0050002162412650d98d7a169a3f8c7330fe11e663ec883b0fdd1e0e3c1884d0f311cde1f387370f19435e2d390d58fae434e425881aa1a321343c150cf8a8215342a390708fb714f429f8f2a853f0e2414f47378e6e1f6a3c4c783109a1e22724ce4905d23c4a866c47521951e064258780a1970e9c1dc50c98f361e2e41d878aa18f072c05a8188a18b04d409c8022826f04dc099802287370e0c1cd50c38c0214ec30150c180d2087a85fc4eb07da10721c9c37b072542f603b8079004507be0ec81eea1771bcc375815b067d42e682385ef1f6142de03080650381) (ReplayFast.packedGroup 6 0x464a963c38707124b1602e821886fb0df434c8812a5871e843d946e98f7a1ba2960c519079a188295fc1e503c60a82310c44509451876310861ca57b00d40f552bb8e4a1d8a95cc6dd054a0954109852aa56f1bb425052b583a61c9487352b3835e1342958c0bd255f072c0c652ad82ce1ab426652ab8196033401151c18e464702421c71d09ed0cae0a68699065507560ea8842a553199c18752a78cae04c4182528f8696298a294c0cf0a524a3c8974489825e194424452a59f960f547df52a38566189c17d528b9fea37fc1158f488a530c4418c91c30122079406781d125160e6c37586ef054a14a4897803b00ba462c0118517254609a40af82c7067d4a8e05f91c2a54311a4251528b8632470c04880cf06aa0d9490b82690a2e4a2a94fc4d709aa2d4294ec12d0ca60c1294dc93121da295294cc17902f6383a94bc13b09450416096812f14a50406082810103814a56020807aa52710d424d5291801e005c03d528f8dba0a7c2f183190622462a946c36922a54a2e8c5912ea51308dc2be528782b60d02942c72721e14a0e37586a70d56430c29540c181820474011524d84ce1774926528188462d0293fc0bd01c949f62f280db083d49ee048923b8b26099a2c0c363247515fe2bf850d0b0149e621a849ea4d7179493552778b3209a293ac6970d8d04760ab811d031149ce09d84a08f4f1e9c37452718422485a937d1af054949a693484350dea1332936c3ad0756132a935c0db054949a621a84cb093e0fd48625267a1a645cc8c8526587da4992091c1230fbd499637586ef24c7133c930c1b10fad497e3b48180a4bb1da4362525b8362133a92cc43521f9495e2b48069079d464606d9190a4ab1d1c3e55143817a450a909d2130729494e01e9151004549460d880e8a49f1d643db8394a49b166c3eb524b88f2432a924c15d03190e4e1c98181248f1d9c3dd52458e3a1d5a921c215059a008a920c727229d48fe0ab8159217944ce05a9132a4570534915523d82ae0564011522b869648aa8a9c1d122a548ee0ad9176a4731984384461d8c3a1c2291bc1cd0e4e0e6a91ac72d24671dd48885231869a1c441c943dd8fa20f72917c6f7068148b60a6922b8d320cb2914c59304c9489e2a490caa44b1c943ab52238e22487a910c7270c05487e1c986c7243b20943da521b8fa612fa8e6c71b2399048e3fc848a818303040918188a4331c743b15217853e0a942ef8268a42b0e44909d1c5028948460648410a41f1ab4268520d82260502905c0b7015e008a904c3bd240f195c098848aa40b16fc2ff45cd81d61dc415e86550b9a204a901c0cd01d1480606782510db947fe3ac81408ed31da442951fd83a647ee06880e8a3f309ac14251f780ba08728fac5d901a243c407383fd0fad47ce2af821c8eaf073c27b413f8eae04fa8f8c15d099d47be0d880e2a3db053c26b91eb8d2e13028f4c09b0805479e29991e5a22644742d351e3817a072c8e951e181a2477e05e80e6a3bb0fb48edc1670d5a133a8ecc11302fd475e05f80e6a3ab1c5c1c951d381a2039a8e8c0cf0db9473e0bb8e78a39b16ec87851cb829e06028cac0cf232946660689198a39302fc20551c78b9e0ef4208482f8f7a20ba3b1c1d309ed1d5e3b18756a38b1d6c3dd51a3877a0f728cac5db0db946462f286dc8533174c14c518d8abe462a8b7c53f0aba15f28afc7f10f8d456605e8188a2a3016402d81c0a257068c40b51238bb2107a88cc53b22b9204634b8810a22b3bd429a8f04a1ff1164736485d8bb60a8242dc6c50a5e1b1a42cc1e72319215e0ee91948547078c1514855871245ba428c1e32321213e2979114909b14bc88c484b8712468a39bc08b0e6d210e274915890770dec8a84835873e457a3cbc58b0f2d20ae39386009023138c895480f806a43fa401c53722211efe01b91228c7f1c6431f42b983be0ae20f5c1d903d50e561bd839484970774125424f83ba093a126c1dd04990fae1d183ea860b0dfc182420b83b6082a106c1db04190a661c0829887cf0e8c1f341ed83b207b2124c1dd04910afe0ef82be8577077c15d439186f60e421c7c37b071d0e361bd838c87670e7c1d9442f874a10ba1e0c3a1078110ae1d2842a88670e94219442d874a10b2260c4e309811dae3df876a8f7b1efc3de47ad8f7e1eb23d3c7bf0f4d1d763df875c834720440d1476790221d9a3f1c8110fc51f4e40888028f6320443e9475b90221d6a005c7b100151dfe3d8877e8e8f1ec43a3479f8f621e7a39ac80f0e692036407880c8fd3203c3f44745901e1d123f9c80f0fe520a641588288fc320ac3f047f990861fe23e8c8430fa12096428884e8f5721443d5481390ae204a39cc8570e711fde42b87f68f53215c3d447a190ae1e820aac82502a9206641288349017209440547af904a1eba404c83b10111f6641d87d88f2b20ec3ca474190761d023f2c84d0fc91e4e42687928ee3212c3b8472d90961cb23f5c84b0fd51ba642e86e8902f216c374481590b21ba2409c8550dd1142e40b850a8ee7205428547719026142a3b7c8190a15068e3b881a28ed71dcc0d1475f8ede068a39cc76b034505563af815480171ce400547358e6a002a398c73100151cb6396800a83e7076429781f286570df4195432d86fa0cb225fc4e3097d12262728488890f1394243448b89ca)) (q (ReplayFast.packedGroup 6 0x18d435e932585aa3052991d10926434c5c41b4d9784de313a64ec7810419321631991b102312f9e0438be70a6a0b5c60c4be7810e0b6c16b8c46810f021c29c85371909021e04382d9135a2f9c64e8d9726420894656532180724c826cbc2db1b2d3276991866b00724bc44d6932508ca44143e587c70efe20640f78633044a182464e532580724bc44d6932507661f2c3bf82db03de089465a532588b635543418d64a6474bc4991845b08ca0b6c6b251ab807246aa991c38707060c8401c822323552f9e9788be705b6300422c8bd3007226b411291aaa62703b498945af8e0a1bcc29585770b5e1802990c1ef0efa4c5e3e49104810f0b6497889ad16e233d45ec8035190a021c0f784c1844a324a043c60908ba03c41d289ad03b60de43ba877d0ef61fac3a88819085e10c488081170c6618d4328812f0d2e135c0a781c50e1a19cc87c884700a21f4c0d1872d010e1302677c5ef19dd442622e860922114b8e1c2838925c546ae0f793050ef9353663c8d37851e324a690c3850712164c9714c8585b6344261dc08309760fa25e5c1ed177b44742d14b9b837a06ac07349ad98764c5c4d68b9b258e088c6568bbd1b2214cc69b81ed0ef2207499085a2977b2f2c61d9317007200c468283ff17792f2e4d68b9b258e088c98b8bcb1a4230ec0f58c85177a0ffc68283d31a99321698b91ab190a020461d931f806231aa8d5c9ad070e0e245cd805d0442145c98b92c7044630ec1c28b8104d609dc03e8bbd00624b9a5cdd31723562e6a98ecc6b03dd46ae98b89ad17964c746904d378b12161c6428c6f1a6d30ee8d5931f18754c862f78d4ca63f08c44d64c3ba62e30ea8d5d317235630ea98ec3d71a9946ae8d589ad258e44c298dc2e7050d46ae4d680bf23554c1e3609306a6330e141c4930ca62f26b41c38389046e45ea98ac6830aed4c4e0788385070e4bc416986191ac94c4607780f118224bc4616530f8102020c63c8c6f19d14c3614582810b2609aa8d5c387071208640068387071246ac10d4b81870a0e1c1c482651702098a985c27115d14c263f087faa5e70e141c380fb05a54bae8798140a5d31f1c30588190c654b8e048826aa1af02040524c6f870a0e24634c59b013609aa630c7fd102d317e418884e98b3162c1f34c558ffa122a626c4e70192068a603c7f30ef92f2e1c38389175315a403482209703145c00b8220935b4ba462c89ad180e4bac0188ba907fe31bc29992e318aa435c9748c59135a301c975803117520ffc63792e303661bec1fd84cf18be00ac5c0800118d231345e583e90976318423791930a220ee2975d2e918b24bcc63783ff07f22ea462f808318d631349758bcaa5e74ba462c89ad180e4bcc5d483fb18be3154983c533222244748724c5598d231345e586bb18a94bce97189ad180e14cc6348c4d1796444c3bc881d0b4e213462ac6c118a94ba66348c4d17964bcc22f92e8a5e726b460392ed807214e4966c3b30f9631ce3bf911098ab315417b8c72989b4bb46268c7308c631a2626d2ed08a24bcc4d68c07006a1bec37981ab03663134634846118b215241dc92cd0efa1d4408a817709aa2ea41fd84cf09ee2592981c48d25f3017c1e74c658116162c1f44c4d989a3192628c083015131361758c5505b63144976811308a226b460386fb0de60e1c1c186870642088c95e877b0f5e31a4230845718b231842a486170c9a1ac436c8353064a31342e38ae8a5db4bb463452f58c0e0afa976c9ad180e076497a8c73101e4bd463992ed135a301c29b92f3006a1df43bd875110320464427863525f231ba97ad2f3135a301c01a9303259a1df43a892f502314b365c089ad180e4b3495e5303935a301c01a930318b214e4983877d22214c1e4d68c070a7200d4982c7c907654c0e2a483b908e6319297ac17925e94be635892f8a60305ac3588376a5ff1e943ad8140a5fb1df43a280a8a5f719ac19052f982d60e141c1817702f22ea462a827f06ed4bde30b864ca5eb0bac62a52ed8c164bb462852f381e203bc6308c5125e30e141c392ef820e188c16952ed870a0e1c303860905a6041c63051bf809646fa971c58925c63132975c9ad180e444429b92e985e231ca973c1eb18d74b7c0524c4f870a0e2496d49c3809a153486549ad935a06f40d582e705de0b5c1768c5518e631445e589c31752313c62c90a504760382627c1750c1603bc1cf84650f7e1d243a780eb0f8e0afc8b2832518de2ba462649c3837a06ac4e1823b01d12ba61c283892451270e02289ad227a31aa4d6c6fb070a1bcc1c4838303ea07ec4d69137232e09e46278c4d18de315417782d718e61b5462886bd064a285455882a715d126b662782ed17962ea40fa86fb070a06ac0d9838907060b9c17782d718aa061c6398c5102ea4b9c4bc89ad13360c941548c4d137e09c42de89c318dd4b9e62a81f5070a0e249738271189a0c944bb82a713314b9e6398c550df61bcc1c48c6f0daa1af44d282a712fd270e35e89c2a5cb020405452e3870a0e242c1858704d6026c62f52e1864a45ae2c4916aa5bf1d043bc524b8096492a96ec53f219546de8db92a6a5b702441315185891a461296cc61101ea10ba96bc54908e60ee2925c54924954b56888863325a720643bd52d18096432a967c60b0c654b361158c4ea59714fc1dc52c98c2e) (ReplayFast.packedGroup 6 0x13fc1a98d0b0b5e00d40438cbb01de2ebc1a88c7922221df43a88119022e07143bc87950ef620643ba80eb0b120d145b889ad03b60de41c483830c160afc31a884f064e0ca435b81730302324c14888b90ec208942e682b086a703bc4d6827f05d6344430584c106a513fe29b85ae849732ec4d68bd9041603bc01a8ccd0b42444427e84ff0a66342c6908c79064a4af415f82010f361e2c12545a1999a32ec5ec80ef006a1682105c9ad098200d41058ccd03d603bc2d0c4510efa1d4408c817919fd082e01a80ef135a1ae41054089811216843068bd88ecb14dc30581ef057a14160758774841714143ba81ef09fe13ec15e8783041514163c080eb0a091836042860d0b5e118c67f46b986a23532306cbaf0d72021c65d89ad175e18341a88c7901de0d140ed838507120e0c5578ab305d60adc688876504fe0dbc1b8880f1a1626745638775038e1aec07581728ecb0e2452046b986a231e469b89ac86a700d429b835303dd18361a88c79135a0e1c1c48d37155516be1758d108b43022404292ed0b4211842d745a1a5da16845f945af88be0bac60045a188ca0bac6c54393838e0e4a1a9c38507061df43bd875110320464980863486a309cc6274173857e0c9c0c0924710750556420876481e703d43088430811302140448ccd175a00e429c80f30efa1f240b98cdf106a05545eb42b9989a205a0b9c0390a7203cc3ba8d2118ee436c4d681db191e0a3c3cb83fd19a505562308cda81e726b40f78225191d0226042808701122ebc5d58ba3007214e4888877d0ea203bc079811908c22ee2079c17917710226042808702aa2f6401a8cbb16e20bec1a883531a1614cc88887750efa1dec3bc90db01d61d4440e808918f24b8c287851f0c9a1a1468240898f5e03bc4d68379064a16240b982bf0572092c12786b90d6a183417f828f052e0a540448817127e068c0e280f286a734842a18c79064a324c07789ad070a0e24112828f257a27ec3ba831d01d64bd4326435197b226b41c281ab03660e2435883511a16348463c8cff03160c940bc8d3713310d4601a8b710a6644443ba877b0ef2436c07587af103a05cc63c932125c505ce07789ad06f20c942c4824b049e0afc1a883530572168414b829501121834307871702e60bfc895415585f605545ea85af0f1e1184662478f97aa26b40d581b3071233140c58179133a0a3c64645af807214e4888877d0f9216bc1d94155807214e48888779103a1dd407590db25da1e3c0aa8bcf1a424b8c5fe85830a1e147c2d386b117ee1a143264155864a055412582490a0e0d3e00482be82ab2f4c4d640f3864a1ebc1a781c90e220e543dd87b30346204c07980890d2e05523c7c0390a7244443bc881d0ef61ebc3be87510eea03ac86d89ad070a0de407784610b5e0c9415c82bf05fe0c0428386070c1e092c1278201051e0a5c14a8089128624643c7864d0a7a251435c893f02260d3c0e483950f762de40d1493f870a0e0c08a834d127d25161a98113128924661c2837907060c743208687142a284448c8b730d7207248954943982a250c3438ca09287250c3264c158a8636124a1c6b106a6044c0b98b75128516be01c853922221de440e8c151a424b8c2c1850f0a3e30946b98687189e348497185210a3e143c28b81e50b5e3642612c5a70d62193434386851ad930562308c8297a70a3c5e94c1180724b32605c5890b4d2f9e3478576978b1c545d2c66f072a2dbe3de8848810b021c60c8ba5010a30546088b6f178a0bc462385350c164c945f38c0b1a424b8c6208583264d307e40c881e97cf0bc462393250c1614d460a8be700064c1435f8c3897cf0c9430582bf0f3603ac3c588310c6a1af4620916107fa30925b7cc11035606cc08582fb03162dba3cfc2bf0f3e1dba5b7cb6f08a2116c6168c330d0e12cc2468c1f18550a464d6837905220a4c8954943935a0e141bc838305fe068c3dd893f12861c541ca4a67869a299a5b7c0ef182a26b41c2838916de302c1928c0f051e2f9c4cc4b6f9a42310429892f2810b021c60c808518211e3e35885a6810b4cb41c2838305d20bac5e28c4701de00dc30580850f1e20dc3a8811902d64cbc1bb478f8a6a00dc1c283830c6a1ac41bb816b02321d3c3e383b2810b182c29a8037068a0e7c5d28b6f135a09fc1398c411816303c2c4828f010a213c3c787cb07651e3e07789ad06f21d4c3c7879f00aa046408b824b057a05340e2812d2661021601b8084a6631ce43b08180a65f311c3058535006e1ac4982c635010b4c1441b405583b6021402a800aa65b0ba41758bc508ca311a995c0fd02514c9622f8c38a647147c32653218b06169a98bc4bb0861307e1e98c1ea623157498145058416141415e42dda60a1e72043c08705ae0b7416d8c46a5e700dc1d987cb0ea604645f3c17918710b760438be705ae2e949788c2d18320b749798bc52622302c62782731a4230549918c40a623021c16b8c1917ce2e9416e92f3178a0e141c382d301da4bc461684590c124c8498b8c4122124c9216ed2f1185a1164304851f25c6302c16e8c4126224c5a994c72d0e914c5e1fe8c39184a022c2c584bb08621e641f45311a6220b645e242dd8a3e4b8c605858925e230b422c8609262e2f1416e8c15264f1af431a8833103a436298bd2f1185a11643049317106e))) (q (q (ReplayFast.packedGroup 6 0x45961cf91648f2f07743cb480f83b2203a964c03f264149ee13b927a88e311c4964512381a2448a9a0c31906ed4cfe0f181e5267b3e441478f6ca67706940d880e6a673226c1538886a66f056c1a14c118a7211846085335810216241265333a42e098a998c3f101aa106a939c66924e54cbe2ac855b0e110c0e3298302a65b10d498b53278bfe4c961ff80e4a64308fc89e531782ba1332982c1cf09e94c0637e86f70c4a4682826c3f7080137ae28d85130aed378e6f183d907ae41326f1cdeb07a6378a960c019026a4b022cac59507ed4bee2c6853b0a554bd62b083cca5e7018c0e052d3839603340e0504f88be119476a4deda09e37b46f2504fa5a6413a971c315063a086a827d04f20ad4b4e1ec92d2a0fb41f41e9909ca5a70f5483c504f87ae413a6f6cdf107a637b2966c2d905aa062a5c1c9ad044e08945c1529789de03440e0524783920502916d297027611a4250480990121fba5adc4e516b50dae1b59152a43f1774295521d87da47be93284f7034a06a426786f70fad475e0488268a36f1bbc37b86d2a3631c64348518f83a6039a8c4c0d1229307448eb51438396450a69fc7030de21802645cd3f12de322a15ec60b057944fe0789316a1f700d487d81eea23f1fdc41e493f897624fc61d5109847601ea868c1d9101e452c3cb4d9b88ae35626cac4691871121e8db84869b1f00fc03d4ba381d6077c3b882bf0b062e8a6c1c0410f5d34de2398d369ae34b4c0f74d5f83ba0a3c3cb4d3b8122099a692c68708ee463a684c05d2529331e6cf8d8f0d82338a643c09f037e06b40734c8382f602a2317c6bb0c5d31061928af8987f0c945fdc6bf15f12f06183821896ef03d415f44498b2609a2214c4ed09d6119c22443bf88520efc396480589da13bc63383d11a35200601e87af846a311a3d6c4ed09d631023b5c05f22fd1d3e2a290ca8c1f114c2588cfc897f164c2e4416f813e100a08ac6c121c9031e063874f1ae213a42768645096903ce3048cc52201031e6cd86f90de213a427580c71a1203cc6b88d830e9e119c6af83fb07fe34ec6ca86d309761aec5b240f3818e34246cd80f31ae234846928bc109d213b40d681b509d613bc257846708ea360c6af8bfb031205dc08a8d3b097627141de89d0822b13a427684af08ea2fec2338d5f1b0625bc1fc8c871b2a16243d740f3837e06b407140c79b3603cc22880c681e703cc01b803917f60bb461f40f39b3614d41d987c7103203cc304863309d213b43358c8281e703cc6cd853507661f1c40c87c101d61f2c08a8b7709da13842758d5f075a44fc663816f17f643446b8416f8c161d4c29a839f0f7e03bc31a8633038a053c30782bf057a135c25f834b025a200440287a30f5a1dac94e8055245903ce6cd853507661f1c40c87cb0ea61f04075839f022a2ddc27684eb01e6357c1d6913f198e077c3058d831ae243445fd87bf01de18cc0e2816f057a13a427684e109d613bc5a98b390262122406287f90ebd43462358c2c9b17182c31a40f39b3614d41d987c10fd6182421880f117f603cc16c8cc69b0b161c3f787f10fb21f1c1f480011069031e2328459018e2fea224c4492312004428890ca9a9b11b461c4d378d0e463a690c4ed09de3052399c7330f8d337e2378c2c99bb119c1dc4cdb89d22d424b7c4eb09de258604d859b07ed141601b850522091d3e6b884b189d213b425740c7985a357a062c0c5018e1cb208ac1151b0613a427584b112de06b40da874f05e2062a3a7c2eb022b04545fd8d9b1b0613a427584b112de04941748c2d19ba357c35f845512c104566cd8d8309d213ac258896f02d606b40da810b08c6062c16a82e706ce331c61f80ef0c1600d429b81150e921d3c3a880eb0ef620dc15e81ef0c660bf411192fa99a713b42758c24991f13b427584ef07920f2c28b801707ed12c66c186f90de2323c66984b10dad334e35882d50da20ba41738cc71b362fec61f80ef0c16118c29b8035022e33168d88634991f1be43788c8d8db20bac369496f9226259426b896e896313a427686490c8212c46b84c83896a35c2282c5050f951cc63a0873098ef2ccc2118b5898d748743624c4780ba01ea620c0fd089d30b627684eb185930e630b9188985b03f42244c25875a44fa60ac05f079530063288715072a2ff63db88410ce52fde356816706812fce3888697243d183e3078699057d2f5e1ae918297ab11b41dc4bd38e36447a5e7c0ef0c16045c8a482be977304042349180975b06948f74bab8e461d8a5d1c32304d1251602b820c92871a3c2be493f8a0e10c248cd1131173020c635474382321d3c3a1484d81e205dc25d92e508621fac39e47f383b21dfc40747af909a207c40c8609109d1e7637b84c88f371fcc3ce478f8d4213223c5c6bf139d1e0e0ba90fb22211d86133851704391ae6142828b06b209aa306c0830149173625b85af0e421c222d7c4b70cba12ba1f3c0830b0e0f9a2d0d10902ea20dc3a8910085ff0bfc0f745058ea6045a27fc42f0c66121433584b28983191c36a43538cd24a5a1a8c0f5057e14148884301844a07ba17fd0d10eed0ac601c853907650a4622883b284170afc3df834b0c6905ce1478ca0811302140b9820b0111092e1c88b6f0cdd082e22892ec82e702242288085010e26b465d8baf17b2082c17f83010496) (ReplayFast.packedGroup 6 0x5fa825c36723653d9e0a6869926e5379e335857e80a7412c2f78de71ece014c828539188ca4bb2825d04b1ec23784029c0530aae08329c7c3cd01ae0a7a9afcf3900d24d7a9c6c50f0a1a1f6e8aa87daa717057c85e53898846285a9c3c71524294e16287850d23861f6e3ed80e6a7070c7425b5381876a153a9bfc05b09454df625b922d096936de6db8f3307b23c929bdc069062608829b1c16706853ce6034821c861701941854ee39b6e08a47714eef81a63ce26ddc715039236ea6dec5950801152e0338495079d0c261848ebe872f3aac8278eda861317bc76c40ab839602f418440a7814e02ac1cb854b06320d14539831d154a01b4499871503920e443db8759028a04b41898a568a970e5c053854b01564d8c2bf80ab0a96029c1cb8dbd0a1e14342948a4923ee3b941478eef26f34a4413353758e1a4dce329812d22554d8e18d8dbd93ea29cc1538a491b7a15fc3478a9f0dde13ca2d4c5a9038136f66de86fd06420bac16a854f00824b0e03d8e4f80ba016c1874dbd819e1bdc38186ef05d60c542a78851008236f40e98a9e872f02ac72783971b29393e05380ab068a29cc9618e4ea6a703941fd841aa5870c741898aa514ae43864998f4d8e2a194c787c1c91dcf2ff41c84e4f814e152c727857f13ea1a3c49980731b6d393e05389f50a9624cc0398db89b2b143c2868d949c970df441e47898f1208326dec07b0e0a1c0c00b91510fbf1f7c8dc430b8616087a3efc331242d0f761ee87de8f9f1fdc3e74dbba53a4b0c1c8474b8556292a336c13d055a29a41de8a6c827b4d4c4f640a78a9602ac175813d06320c6c2bf854f014e438209ec0ab05aa0ba4175854b068a143c2e593610a7e4d8c9b98223048208dc189874b0bda04f449a892712460dec1558653124217948dc892909ce36ec1c887b70f6624c4420881303a619b418486b323ae0d7449b4dbb8a1e070c0e38309121e0d6c8eb413d8b960d1417582e905aa4d8429f93630e9617bc72585cb068a0bac17482d526c214fc9b1874b0bde36d42f6834526c24d8c09e8dbb05560e443db88411b7a19cc3298a39228e29526deca4b228e2a826ddca7110b3074c287850d228e21623a5cf291e9a393c7878dbb1dce00dc23280ef00a20f646de81170e961cec03a4dbd827a4dd438b8dbca6eb29d452793718e264dc29b9c54b26c215fc9b1c68f26c63d0a90ac1c924294d8e2f78f32a6c3029c7a4535b907a21243d087bd060a064c1c85353877a27c29a8c915055a249a947c7bd07214a1e52782ad13cd3ce6048829e9e3f0ef42454f1d9e3a0aac15689e49e3b27ac1548a3c9b7b17c4417839086130c246d9c1b701c13656897885981d21f6e06885e68d6329d415689f68a970b9c05541f98202113a055cf1d0dee1bbc055853d0a963c6c0fc86b114e60e6c8d981a513261f6c9b0928e8d63152c29e8f1b0d621f6e3238aa68d631bdc37786b1069a36549b1899283f307e405543098a1e14343828bad01c24a5c06785e683f3152c29e80a681571bdc37786d503f236cc18480ab154e1af47a587db048236f41ec8f3a81571bdc37786d503f236cc2f780ab22ae3c7c55140ab8dee1bbc36a81f91b660c2442c86bd014e09040554ee98ca619ca055ca77055629348a38aa2814f17bc79b40018156000405348598bde3cea184c6ef1e722a9c6ca86bd0612453c539430993ea144c28887050dee1c0c1a682a713262924943815b0396033c9a881c1067e3ba418480ff05b208a40c38dbd016a454442c4f398dde17bc79c8f1f8d7a3cea78cc2d9030d36ce0fc86f70dde1b5478d8db31e3d3c4e02f917c9b6714fc7898f19048236cc1ec8f149e331bbc78c8aa71e7327e4156914f14ed3c6635d8f1883f31bdc37786d503f2150437b86ef26e63ce49ba9353055a2a9c6ca834d26b54dde0ad833ea6eb41249ba8aa70d7641129bac5ef206d4dce377914e9e7315045398a770bde40dc35e909c9e3b3c7429e854b1e913c7678e81f91e9209046dd90e11e723ca29b8c6530be219cc9b7c841104d3ce61ec8f389e3b3c749b78f490afe1a3c7a1536f8dee1bbc36a8541216a4dbc5538d9505ae0cfc0d2815b0736264c1a68a72a6df15049a986ef055a453c53b86bf21613c7682385411e394ca69948118a6db072c0c353538dee1bbc4fc936d13d24d644fc936d13d206940ad839b26a54db61a4834b13d646cc4b9536b80be0f329b4c62d063a2a929b3d17308094d9630580ef057d4d8e0ad936185b60cfa9afc5e525e94d7637b86ef1b2a2a9c18c82db14e60cfc1a6815b13254d46287850d26a14d6e4c9815b26b30b5c19f535782320024054535581de0af29a9c9f912e60d344f54d95954e298c6ca8349236629ca9a8c29d043a005c133534f812e099a260c6f70dde13029a6c3fb1bd936564c9928f154d03ce22e80f2979714cc5e543518c220d425dccd9517714ae68b692b8a5071bdc941524383ce490a9a5c5310229121e0988486a6930204641462f8a5e18ba3c1c0310f05168629785a0804f009c0554851a58e214297dc55925f54d1e01881eea68b00d40f7513f88ae44fa5e9c38517a54d0e01983b2a64314c48724c4d870231328e3c423238d48b6334922c97ab15245ea46218cc21882195c34b065546162359184a463071c9185249839e4922425c6ab1095)) (q (ReplayFast.packedGroup 6 0x1bdc37785cb14aa4a6c0968ee90ca64dc40ff8847107a2124409859d0eb61ef40a2839100da0d1435a824315460bbc36a5287894e4a1a9c9c6f70dfa10dc31e8624a6b30b9c9ac5351808604a2943c4370273127c24d8139079941e61d683a90935284e0f383ad0c4614aa444c3190329219643188650a551ac645388ab0a5506560ca82cf83260b3a336c03b00f50b3e2ed8a9e832b176c2b885e30af614a47b885e527260b3c156889d14d245b4211819514260f243369078832b179429482cf055a29a421185711ee222748b6935100e64e4c06785cb0dfa1ac40ca8a6d064204ec16293b0859f4e4c29493510bb615c42f1857b11120b3c50989f10a5217944f68315250e1d74036914694271bbc37e84a90c721a42167c52913d61c5c2b8888927264d442f286b1059e284c252843721fa0c82167c5290bb617942b885e30af60c8416783c909664eca167c57111124e4c06786fd02760b3c251862327630c3c10a9147276201ea9c9c529272627ca167c5df0bc6179437e935f079a46e41878017059e09a29d9c13d20f5284e4f88a130fef19443fb883d0ce54ec601d918ea69b10dc25b51b384563d027b8c1e503c646e233ac6751e811b7e86284a08ceb08947b846718cea1b7c3384889910e22248b647ab8f562aea7b3c2a7148131569d789f295730ef40988c548b6b02541334571809e15c42da86f70dde2ae429e86d2957346cc027457195724d3402785db1ece15c48d9d1b30bfd3d9e52689f9054e29da55cc04f25764a349a68aa2942727b44fb8f7313e1048e064813102451da63b4817e8f572ae43168ab28edb1eac3b64a0d8702289451984e70e1a3654188835512f628347b38a129c97194c7258ee882470ef432b8122a6bb12d49ae84b6a69b013c95d804f269a2a842b791dea75f291c1538a709b8708946e153ab825a4e6e1a69386a72f119c251537b869a26429a6d34d26f541f683e9072a6f7013c95d804f0bb64dec4f9938d854e291a1bfc2010d320dfa9c2c915054e24829bdca7112624dec0275381817a102a9bdc70d0bb627cc523831114aa4da610090eca6bb10d41a953539e6e08947b651bba3ee46ea7b3c0c9038a3d9a772c22904563b929a6c04f0ae2477a398c731015148de975866ea3bf16dc2ff51c782760c3a8d9c5b7009d36561b392368ff7108c9b847b19dde485a027c04f0f621fec0e8850f0a1a14a42f380d11b2a4e1401d83fd00f6017c20d47ff87a63c9a3fdc3190f610dfe1bf86570f4e4a9a3f0c1cb23bd10460d284cc8247048c2084195877a3dcc8d987fb032a1f8420847b18f621ffa8d9c12f1ee6468e88d81448fff1bbc3b18a9e8f63471c3ff82ad236517c621187130be21ec48d151c78dde1d8c538505b8eba29b23ffc19320b51d7609683bd0cae122c3fd87ff0fc21d748e381950289416e53882ab20b645a652385e50dd1416e18e8aa1009e150c29d85450a8e17045518f3720ae4eac84e5059894a439a7b9c12f19e13d861608bd69e3b0b045eb8df5835e0c3a6f9c12d060537a626784c902c246026f0cf37045637c2678c3bd128b1944245419f833e104242cd1691bf11f569cd8f1d14e60a9c5244793924e248415589328f0300e41d9477788462c12148c0b9026d013e9cb831d009d029e3259380809f0a449cb804f00da24cc18c8a73154a1c540e48241014e07a43bb8a570ca604b490a8145068a1d6c2608847154e4d7433793690a9e0ed4545477786264e5a2f6c103038115ce068857285230a449cb804f03260c742f646e9884629fa2f6c9310e2e01b40e48aa1062629541efc653025a43da148c04f05220c649cb4291a72e08d4120806d0446029c296892714e217b414685e5055e29a43c984230eee07bc01c803507be0a440a145ed83a6143c51e938d1a764cf42f78f73051e3e5a2b9c08f01264a5c2a5841a809f013c42c8a9e85ff12dc21a84b481570aac523404fa72e029c0728859009e108c53f85e501550a463ae87d4841b128c0b3815f0899013e9a682370ae6088c287850d10b2013c2f380ab81a203a40e88053948e0aac538404f90b214fc29e852d0b960a342f280cf015603a40e182910bda014c8be800d009e00641068df51bc200e40f7877d0f92441441a8dab08a204a2106c02b03de1dd43be87790f021f243ca881d055e0dec17f8cf11ec2416c10685030aaa169c86c883b0d661ba217fc83508a212dc0949093220a3aea029c0531bd237846df803905fe2512029c02b03de1dd43be87810f92014c1ea9077096e114441a42919be6416401581ef21221df425b87c905214d36287850d269a0a342f381e9048614349bd80d126a637b29a6c859148e14b49a650f3828a43cc3374e37807200c471b53ad863229ca9d5c62d25d94ea62c38bcaa74f1c4c87653a5807207ba64ecc9d0ee91ec63d8882ca74718b433a534d8bca0a3411181e9048637c414e821100563e4497a81ef0eea436c3cb934d20fd4d761a2935ca74316242d1881b1046436c3bf800503dd25162ab8944a73f071c9cec34d10754e6e78e89f4a5bf00c400092df03dd49d60a7925f24e94e5e9cb939b0dde074427b539b953e46cc1548a470a524e5e0c99396a7331a3c2bf5397a3664e5654f9393855a29c28d9c9f303271bbc3b141478cea211c3ad8143828e064c0a150518332) (ReplayFast.packedGroup 6 0x19c2a0bc1e503c20a02a0ac125031d476626c91d8a4b3129492c512b89ca194489554018c760bea943c12d21da3ba40ff8847250e090a9efc5ef21694eae083844ca50f1d6c94344c186e213029cdc1a509ed434614790d09153194c45453718bee4f8a8d4c587222d3c661ac82fa96ef194c7734acfa82a0a1249dc60b16ed046e1b7811b030d242e1bf89c88327064c02985bf2802064c12085fe8327064c48583191275268621189569217064c02981f513420c649ef94011216505c03680530626171c56f812d163627749cd8b6a9217014c0fa890b13430dbc05d828103961bdc4d092eb235126860ad8f19067d242e02994170b8e500418c93df0e26014c0fa941700f201b41118313159e242c0e189a107be2b524d0c2ab13424eac556490b80a602fc975890b05d20b6499d94249217172c2ce8053017e4bac9f180e70362032c0688b1f28224aac0769423284a0bac4858423160a0aac55f490b9e6e4dc44858ebea84b1bdc140833f2351508e16a82c71bde0a029efc31927bd17b6382870301fe17b2a10c1f528330dbc14551a98e0a1c0c6f7941923514e2e0b1938aa83f074c8e9541d8e2e0e42a0dc235061d506604b8deea82f014c0fa940f050a0a2ca0ac35918d2101aa09c5ef2161242e01a909d0eca4032473c90b11ce0aac46454118a3a148c2f3540d8e2a0e4258fc3a928192b8e4de8ae306962c7aa07c0bf00a52b3e58f82ab159d50361d593c52817034420d54098e2a2c6a773c7151dcd501e066806a9e1f1bdc139833f1bdd229638a8f0e85970b2c452540580ca4f1aa01d08f1bf20f5c83d50afa11e17bc8575401a7d2014a7cacc2508fd3dbe7ca828f1edd37be2cb826a9bc7378c6f7905507aa41da9ffcb0b09aa2c5a9fec53d27654fee29f93b2a7f3072c05d80e0a7ef15841e44db3834e36ca9f0c50d27c14fd659189bf06962b929f9c43502d24a5a9f8c06925e94fbe37e93ee927725b449d894ca7df128c55c83ad22d124ee155893a8dbf41e436f53d5834e4f529f6c94d038a26f29f5c1e503c20a129f4c0bf01c94f9e143833f04d54f962ac856304854f8e29d93b2934326844ee53e18a1e179a4d0c2ab134110fe37b86fd0a4a189421f8022a78b146c9e253c78e0a1bdc38186ef278d4f7e5b48b1d05562b329edc7050e060236047808d0381122e03183cc833f19441de819f09154f662cb8266a7a3025c0e053c7a30e0882928c1a524a14e1695084b4a6ef10dc25a534d83964cec0c452eb834e4f42095c12b061d4a1e0368144a4e312cc279520da5d619ca88dc70d038a044c828c62d02953d7e0e2920c95734d342514a3980f600ec07348a5834e069437b86fd0c4a0bc408445df8a4e149416582c924e2008a2b8c63b2769121e1649376832b18ec31241318bbe178c37e83ad142645b40f1830e80a704c418e805282634f1c2eb85d90baa014c0ca85710dfa04c44528c55062e121a452c4ab2569121e53f8a470d6227cc52a928704022a4c953865715721e92098c053032a4e149e385d70bb2014c0ca857127b2229462a92b503a612a43478687237641441e493cd00da0ee483e93db223604c41538a69149e0ef4100848708b23d7a098c12f147a28fc0988a38a23704bc4f589ed13ce04c60e48657028a446c0985385a70a0c6c49353dd9e6608947b553db862a014a770c1d30956439a6dfcdbf04563b829e3c19500a64f1c9ecc31b00a54f5e2ac857aa7a7006c1e653cda64e37b2828ca6d13e20a9c5214f67845637023fbc1c7069a20ec5b787f69b77146428f85e697fb1944455c1c911531c541a68bfd107522967b389ee86ff044c0e4834d09b220ec3db87bb0eb21d9c82840538326014a0a5c12d0ca648da029c9311542014c2b8814b153e229c455837e8f3f192436b4695a26a07f401f80e486ff468431d8a0c82970dfc02981950ae2172c54f8a71114e22ac62a8aa30bb21c540e491a114fe139c0a593cd14c20d241c887b306fa194c1898a548297139c3038a7103921c541bd8aa3148e229445485cb13220d341c887b70f761ecc3d188410626295409686531b760c0c626837d102608140a586950f3e18ac337534f867a4d3c19f53cd82b60d6c9e64f679ece29aa9e7c16304cd283637b86ef27950dfe4988aa100a606542b88a9f06224a3452a85d914fe139c45588a72342291c37781d10736172c551870d27a60c649e782d527262834530837f15254f560db80e8a7a71c3452a86530b962a243fb883d06fa0d54530411d817a0394073933b023a062401e92aaa7a306dc073534da69a12829e7c6ef06aa4f340d2839aa79b175437b833f0682079c1648267004246829e5c5bb0da54f262dd85fea78f0c743ea53bfa77e29a29e2c5210bcd4ec621d83ed0991291652282ab14dd014e9d881950326014a9e1c113246d4ec60c9819506324ec29e0c58d0b914efe1558a3ea77b056c1ad93bb85820cfa9dcc649236d4ede2cb8d3aa76b1bdc37786d6a0a341440a053b38ab215da9d8c9f30552291a94dc2ab1301487e52082ab14d545a62f0921e859f12dc87e4195832a0b3a7b9c2c9067d22264c9834d154d1fde386862d0cdd06560c98194826304c478f46b58fee3dca27cc4a509f106560ca828d0ae222248b48a71063a24c455085db0bc615dc2f28a7f09ce0c4c0e4871706f6)))) (q (q (q (ReplayFast.packedGroup 6 0x4b0633092c0a68f14cc9a34f398ad23ce2310c1350c410efe1d083bea4d349b4934537f80be4dfa9afc56326bd50fe3248480a87b128c25a4ab98ac214aa027c04f157150ee008801900f550e600e807aa86b00fca1a404f8b76013aa1bcfbb1fae0f4c7e4404f809e2ae29f6c5590a7e15ea116c22d0f0a1eda027c5c7009d47169a98fda82af004c00d807a809f055c02793ed00a63faa8cec05f25293b269769066909b017c97a47dfa2e6100a027c04f24323b92027c6f70dde013c36b4195a33a3b24a1b413187a640aa027c157009e4a449f687df0b1a0d741b8836905aa0ba41348131074e151402090cb00f6114423383f9003606548b687d5109a3fc2098c157009e1f7c098836906e21f549f68403278e2c721c6c145238a0e329e3c56108264daa9dcc05d277104c62c6835d06e2055c027929104d20b541b492190b8204c48dc53938dee1bf4251830b835e1332098c5e30bca4dac37b87030dde21441858315278e12dc25a9393026127f64fd8975068e27f2a1bd0a708b63b6a764c45908ca3b228ceceab20c241ca739c17726ad37366e68e73233950d62a381fc9cf750d473d845f1cd950d623184611f851f7e90c87dea7b70a9c1568ac28fbf02fc027928d02ae00ec03d805d1dca016c3ef87d500be4fb41ff8b1c8fbf013c06f93db0e0a037438181c10fbe4ed2a19c369248116f61b885bca8630b5c1874f578ac6086a55acab5054e0ab45654db99b723d5a9f1d3e3143950be16091a4a85b15642a0857aa8570b6c1874a6194c229c2a11c073028950462118a24980307246004ee58c92190425b4c5981163162417c82f14e5297e535898b068e297a027c04f01c9370e0f281e1050536e67728dc31b71503e5008a19055628a2a02d3f106414ffe29a8f4aa7e30c1c17d4ff98a6e3fe27a4c5311e914f96299853920e14ee62b1821ca22b445429b85391f85126624c84d09f6b3fbc2328e749eaf374c78082271ead37368ce845d08ca3ee26e5c8190983182431a404f82ae4f949f8804f0982014c6e544c18ab21bdc1b884c10b7a19042be4dcba7e215649f281570dee1bbc9dc857d0c821b4a646cc8d1f6e3ed46e54c8d991a3ed41e98dcc991b32346e753b9a7e24f949dc9219009e14fc2b793f3896e47827dac3d707b23ed2027d3f127ca055c2ac857b0afe013c29f868f23c137466e88f55044e3bf29f8d40f27e1013e260804ea7e34f9437b86ef2756011c9dc90cb0c8e1b4a9f2c5bb02ae4f949f6c5590a7615ea9f2c5c707fe014c9d54ab596360aa455a53e394620aac50253c786420d4c25a53c59f7e4bb478053ab9fb6374c1ec8fbea72f4f5492880e9252e122a952d2a51ba54e1619082d5238d4b9e32091b09b5b3aac1ec8daca42f377c81383d9206d055e0ab8ab8a427014c8f0cfd71ba20f647dd5141817e508a7e5c2db0da9188e31193aa9f8b02049734ec78a6607ba754c531228136ee32486d2991b0f547e24b1f88b24bb258ecfdb1f7e0f4c7e54ad5891a12ba489c91327d92ae637b86ef191907de0f081f7004526f61ae8340929b12dc481d397096919c638a8671072920bea0289928eef194452945f3937a2c2c4a693ff20de044c2b8cec708b23aa20abc5710482055a2efc7771635055e90c81570ae20c742e380530bbe033c9f2864900424ed41ae8235242d177e2b885c7063a014c0ab85e50bc64dac7b885c124321bf48b6863b0bbe4bac55c84b51fd5177e03c80cf1ee21c1437b87030dfa02c406f90bd0bbe0404312457182ae033c7b885c10b8e16ec07283ff01624f8c2b885e7875237b22b8c5e522da15c41ae921727e237b20abc5e70b76072c1b980bd256247840ac8157175a4f14a0890bc8bcf16ec2f380e5163e4bac99d89031b76504497d831d03263fac2dd9411063a064c03b92f50dfa0c4c03c806d24320c642ce87050e06172c25b84b50c924ed42518345284e4aac0e081c3105e17cc58e482f8b9620bc90949038bce039412085e726764bac3829297038616ec58f85c10626486418c831d03263fac25b84b50c924ed41a282d5272645a446f838d0f6e2104481484d9ef63f447d08fe51cf2389c308802f1099240ea158902832b1bdc37e81948bcf179c17382ef2769179e2f382410bce037406f85bb01620ffc2e085c72432163418e819315aa064c03b8b1f0e0a1c0c37e941125ea42f407b81011fd612dc9c2848095ab2c7c56a93c727cb12dc7f553c78bc219249da82e927e5179e2dd83fd0b8248642c693e50626179c068841b278e4f8e18e93e2a78f0c749e38242a1ff1c5c1ca476581de1d92739d0ff1ce54dbe07d8128a4272da456f896d281204b49094ad586ba4f3c56a81e722d12b561ae82c9279d17ce58d8ad50e263ba49b785f294c329844c8482f8e2e17cc41791d4a80b0d1c5314a61868e29829e3d405278e495a9f7d32b0c490a460588290a79f46949e79182a78f078c2b193c70bce01a49f7542b8e2a3ba446953f381a21c143818483090212d42b9810109224fca489c1c9038e244a57ccaf906920d344d84af995f20d1c4ef5429817e1012a13c4b7087212d29c2c4b7096a04d49c247698d3205343b486c6a84b02fc8c7528184a20d641414afda5022da24f1c0bf051526d64f18349069a26d24f1c9e3068e2bf2a11c1f516df0dc4145467196de) (ReplayFast.packedGroup 6 0x14aa3f2c55b0cc214aa3e1cb3b0c5a2cf23ccc0d10fad1cbe02390ca884b1c8c27943eb8b2214aa1e0c4e709c6022c2c583ea830b00fc8844007809a061429f85451b2614fc6b7854d0a7e30f4288852d09ce13943cc83fb177e3604018842d0d76357488987750efa1de43978745101a207421285a708c6140c5fc80a5230a001c1e08d228f3334e41f187cd1036360435d90e48a97161c1f190d50b3d13761e4936b172612345c744db9ab612346b54491803204a20c2c185009910ae27384e309b910962718b9e83e3138c27286090855061628a85130a5a143427184e109ca06140f883d907a62e745bc8d6f1a464dac2a5805f25f212346ae84590c1210ac3f887c701a20ecc882802500662fe45df87e7100d07c668381858a761e6468681f119ca0f5c67d8b87030a1df43f484e70fca10920c2c53b1a1a150460d818522262ec20c2c53b1a1a150460d8b710a2a144c28884e10076203c5ed8d01085a33dc23580fd265646040c2818309220234929442d89c613943048455085a2024215442d89c61aec22a84da83e31e642a08c1b0f8633dc0f88bdb08ba10b43f987f483e31e643e18cf70a7634342a08c1b0a5a1fb45c3802b17422ec45bf806918b6089c0f8860909c613943f5842b08aa34025d0c02b0c12138c27291130eea1df43f58745086600240524b7f805618242968043174248ca3f6c6090a7634342a08c1b16e2145428984e309c21394789805f007a2dfc5d880b1004603b421987ef0fb20f8c67584150fd92e8628a851309c613943e687eb07c610cc67580ed1717024c0114b7f807a182427184e50062444c3ba877d0fd61d14215843308a20024076910701511f0e29d87991a1a150460d87c319f51f9e06f808c8fcb17bc64a47c38a2214b428684e3230a12345ed92f9079e495c01a8b870032316c8c0822708a207bc680877d0d76203426d47998a8214b41ec83d30fce1f0c5c98d19186a3c4c01c87991aae1f941d9845f1ad51f9602f85150a261f043e587cd0efe0f8c698880f17de00f407e83f100451f0e2a0851109c61f0c5bf8b8b00721e645c7918516f6119488287c710162e7c5cb479989c613943cc47c38a821f0c3f28c208f331164304879910691f963f292ec973f1aec26d47e588be34723e1c5410a1a3c4c97c848d173e30bc3e1845f1ab51f0e01c850d25f2123441a87c30fca139c21285ef193d2e7e02f85150a2614b427184e109ca1164304842b0fe236143e383b3220a45940128039178e2e9c0428c2701261054403c0230fdb037c07b47e78a8214ec296850d09c613946938c43173e35d497c8039091a358422c860907661e668af842a87c7139c271858707c5137604183e4809b5204601804d1a2600dc1ec83d3174236646bd8d2b0aba017c97c848d1ace116c21687f10f8e0ecc29c8c49047e363a026d48118061f9c5d083d71b3234ac6bd853f0aba137400683cf091a359c65b9481180614fc26e804d1892011c5e184e70fea1fb43f7877f0fca1f6421285e90af6088c9a38d9d268a0fe427e8d8d187634f226ec4e321961e64228846709ba2f0a3f3d481180601043f38bc31af61e6429f8d988f33201c6ce84e709c6432c1fd845108ce34f46b3858707c61e6421647e78fce4b2c6cc4cb7885a115c6c647e7a902300ca4187e7196d13766c68d6702ee10b440484dc996f52046018041100e36742738cb6a9071144271880b1b1a05dc26e442d89c61394078842c900f139c271854507fe432c5e183f908a2363469e8177010613741f287cd100d5206a419480a90b107c5984cb7884a17bc65b5483a90a520c5d054859b320f4c69582410ed5520e1ec94819b32344c8df8d7aa8ff114c976547d8b0e0fa2180c5390601197e1c3865f0e1151ee034947a8adf15bc2b6852aa16f1c942ec84f70352107a110d0b7044151ee2b483cca297452c88854798cea3faaa3bc665094149de1999276a8db176c877946d054151d628b850f0af94b5629b92d48b5316a48775473802e034c10f90eea8e30ef459e49cb877a272aa37c61f0c361c22a36c0d304d151ae30a86130e1151a611b90a8a7631a949d854678e424482a32cb5d06922bd214cc0c90531518e29d8576a8c3196c32c852aa8bf1944339545d8e4a180a244c12f0ca21c541ca87b70eb21fe44209247091211743374945825e2512a2dc7190da51b9604f81868beb1b942fa436d86da4902a2cc65d0941515e6f1940325bb011c96e54558b220fdaa29c5650e114fde9978576905b495c15285e527ed209e95f8023235e017415247e38e2617d20cfc5cf0e2617d4413882d0ff21f8c0cf53238a864c8c2e4545187560e9c29085130b9210029e9c5190aed3ed67da8fba9cf714749e945f18b9e17c2245c519091539de73d8fbd1fe6119473b43758a1a145c2e4412186ea171c36d411b835206c405d936d02360484955544f8b1e1722a26c2ad0b9e108c2fa544b8c921b6aa24c6f70dd61802a23c55d0af525f629d85170b1e45142bc497592ea25f41558978a88b0d244bb544382ee05ec73551cfa39e389a57cc36522ad2ae61d48ab8942325e4510834b142127861a489e095c72be457153e3853a4ee255acab527c5168601785a09e9314e47a44ea98b3a3aa24dec6a3137950263899408a8831a8426744878d4e121a908c5d32421)) (q (ReplayFast.packedGroup 6 0x1c627391db15de01c44e380bd080501c626c811300e104fe0b3920e80e306740cb81a10dc20d2c3b4817f00e204fa247c54b078e10b4003804d0d42132426781b308a213942738b330882123c35088ef11da13844b182ff0d121b4c97d8708878f152c21684e709ca0f1c31587e716662cac5a184350f1d1f9e2a584e50fce18ac1e3854b085a001c3f984a70fe91fce47988f516a21fcc35088068feb10b42a5862b05fe1fd43eb81b109951fd6315854b05fe10b43ce462b8a9610b400384e709c613842728b5316722d2486984a712ca2d8c5c78843145e1f5c37786f70e0a17640c993f7195d0f1e2a5842d000e139c27187f5078e2ce45a484a712ca2d8c5c78a2f1086106c246862a9087138c27380d1167118ae27188fd09ce2ce447f86e108361f5c24986f722d20c4c3128add05663ba48758df2878f001c216854b0fea0134273884311da2cac47784a7086a255c5a08b8f0c56289426584c9035e05940b086f50d4a128c1e3855d004607dc6ae8c3d004a07c460381ee908710b43fa88430fae10640d8848d0995210e21687f50dee210c21a84c890871bdc003842d0a961fd447988f5100f45a422084c88feb152c27287e7968e13942a5842d09ce2ccc00387990f87139447b84e71666138c5a988f90dee45a421d84c88a97139c272854b0f8612ac3f387f5243a2c9a3fac7c30956001c3fa804c87c71c8c27b407187b201c40398ceb17b6333c1f182f30fba306c3bf8ec68fcf152c40347c38a96201c21691ef085a476c0ea854b0dce139c0cb84e5166a2bb45808ee70692486459b454b885a001c02684e7094a12a43f392190a96075440488430f8622a46f585770a2e21a44ac8b45160e1d8c37591f1121522a602684a90fce001c21684a52432152c40488430f86139c912872509ee069493684cf09961aa4213848d10d225644e48b45022613644068d0107a63472421c7d7083206a41e184f70e4a15da2a5c04d000e10b425284a90fce152c40447c389ce138c3e1454ba7664dc42ac85e90bb615f40c98c99196214bc2a586bb19511fce20c87d7091a0f0c0d884d10d4b1a94354852a8fcf12a425284e712ba1f9c90e8b2c8fcf129425481d5085a25748ed86e709ce065c90e8aff15d63b9c1a49219165d1f962ec87d689b714dc22a86bf098110b6003804d09ce139445483ed09b62ccc3f3842d166a12ac4048b26885b1f9c6c088a907da139426d84e7009a1f94593842d1aba254c2338d0707b21fca3f3c4e709ca136c45483ed0fce23c459a8b3303aa2c04003804d0dce13840cb8843166e254c3f98ee707b21af468083f91b0d23c627284e717562cca3f3c4e509ce22a41f684db1666001c0268bab09ca139c59981d516021b9c2708197166a210c59b86bf1dcd1f9627284e708c62e844a944db91520fb4003804d09ce13843f28a0d16e212942548843165a2d1426d845f08aa118c26c86bf0d7620344e48ccf1a1a48941b7837528c5136e3f284e711520fb45b884a911e212945968a0d07ea0fcc1d58007009a13845ba8b871ab6136c22187e71a3a1c941eb857f217a2e5a5b8ca0d0fca22a41f683f3000e013427384e111da2d04253868916562dc45ba87e7173b356c5c3c45908ba34048df8bf48fcf0eac3f34b7189ce22a41f687e51682129c5958a0d0d1223b41f983ab000e0134270845f08aa118c4068b7119ee1f9e26184410fcd28363f288a907da001c0268d81141a258c27384a910122cb23f2c8a907da001c02684e70fca3604506880912a210b45c34a0d88a210d42168d5c92c7139c4048b2a8fcb001c1d588a907e6139c1f6896311da1f94335804d09c22e745a184b70d4210d487481af0366128c2ae8577141a1c6c3844b9d87da139c3168b2b086a255c3f98ba100da042c24083fb01c9258e33588a907da0fcc1d58007009a1b9c27384e1032e12940ea884310d22cbc57f89510fe63b9c03683d70d7e2dd468e81d30aba4e5a434c0070cd601343168869174e1fca421c8430e3a1a840d593cb27ed21a627384e112b621a4421871d0d421f940d58709141a4fda454c04d09c6201c4b188a9173a25745d889690c5a48644b54bb1800e139c2718bb116762efc85b93b316512efe27184e71676001c1e192bb0aed2ec63f9804d174f0f5c5a58ba18dce065c0d086e124192d2e231845d09b634724aec4a509c61fb45a5895d0fe62e7e03691fc973b201c45484a512c6001c02684e31b0220245a5842d12ba2e1e6ae848d0fe60f5c69148a9915236044b18807096e11442168d5d091a119c5bccd2307a6341a216c04d085a07c46c987f107f20ff43e38d07177e14d49a148a989ce138c59c8963000e25945bc84e316c62e3c51784e71672065c5c38b6506262b743f9806d173a4a148a18b171152275a5cec3fd01c92e3e03987f2970f138c27391cd16712dfe22884b696f34ecc2bb8b3d8aba2ca6068841e92c7201c003804d09c6129c2548b490feb1a3c404431f89c6139c59c80d1063e15ec9eb87f4901b0ee48df8b7b17d20f5c2468bde9013360422f84631a0e4b445fc480789ca138c5a981d51626139c59886e7032e201c5aa896324323b9c3f98b5700da0d348a189d0900f138c2728bab16a51fd62ae841e8fe71b9c0cb81a10dc243da3f6c4e709c62ce42528b288fd30f645ce47e7a65e) (ReplayFast.packedGroup 6 0x1c31e87630866004c271807116920fac1e288fd11fe001c8b4841f036e0fbc2958665254251da1f5c159000d0f163b1801309c601c45a480070c7a1d8c00983c509c623f447f91690f310f162098006802710cc3b18071000e0fb4247862b075a185c21a83c3091a23cc1e292630d521a9400983ea878b001c2ee83c5157110ce038876309ca2d1c47b88f909c62d4c003843327620fb4247846d0802150c222443389c613945a983ed09c613945a98007091e18ac23484d082df12a44ae4071886601c40b7866b08a249c20b7c4330cd601c4228800709c613945a9854b02de274c215864d0a92150c1f684008857185430b931682df13945ae845109c213645ba816f0bb251ac215864c82df13942718b530dc606740cb8b5916ba189c1f691dd091e2bd430b834b0c9a15d42a4816e8aeb497c8b3454b80e2001c27184e516a61a8422883ed1bd2185c247449982ce1ab419f443380e210cc5ad800709ca23dc47c84e316a6189c37181970dc2190c320863906362d748b48b150932152c42987bd1075152e22886c30b3a0fb4200872f080d126627288f711f2138c5a9834528ca2a4c5fb825928c24492219d21d086505861a68160886701c427184e516aa0f04279407181a201c2215c5430a7a17ea20ac3d907ae33921f2c7e91a0d05662a483e480e301c40ac8b7f00e20f06343800682b348740ac416189b249748ec4159878e01c4228800702b205843eb841b0bba17641d4848d082a0f04009c5492196004c29543c1800e12a49fe83c0882b177400384e311fa2ae4209c54907d7150c20043e58a7a2de21e3c5e10786107a1e0c3c11a0d05863b18160878335742298d8083e306ac27b416188a201c40ac84b70756001c27184a911fa058420f83c307de190c295416191fa0eac321916882b301c4003863908a21d8c25b4071800e139c27184e500e2056437e85dd0bca058430386190c2e07c424f8413035e34c46ab8cc101ea10cc3f787d907820f942158c7f00fa2ed47878d3a82c31bf483c8007078e0f148b4415980e2001c27087d7083e05841e183c7078a0eac0ac43c789c613cc47e41b98756150c1f5407180e242fa0b0d46b0c2e184c0dc849e80e30f1c00381610c2e1bf483c85dd0bc201c429543c7800e0f1629e8d6e82c31bf41e281f080e31bdc03881af07da126420d407180261bf422884a10826432c90e8403017e229a003c071000e018e0e984f4809b05840114007809a01c400384e709ca018c59988ed11de0f1c24b841509ba0ee421a83f38cca04e6352813907e614aa26ecd1907ae2e4a20ac07109ce018c1e3849709ca2ccc02680072526128486583b9034e06dc02380e28273110409c43c789ce018c2728b3300e213741e384150273198409c44dd80e213462ae8d6e882b139c03188ef11da1394599804d000e1a9429583c707e70fcc26443c7879a00340268071000e109c21a90cb09ba0f6467d4063882a01340318441086a0eb40388007078e125c86583ed002645a420c449799f60f4c68c43c7809a0fb403183c3082a01342208435075a001c1e390cb002611168b486a524c50f1e1e38071000e33ec1ec8b930f32176412093d680c7013403883ed2816018c1e3855d25f210b2031c04d07da502c03880071ade15741e7800d00c6432c3e187d6882b01341f68414885b33ec1ec8b92882b123c02643c58dee104c959849e863f06c420a84d083e3127424d81b70dfa107a026c071009a001c18f83c509c610b40f88b63088a01c418f847e888b138c0858ba112c907c61e284e3063e01c42728b530cba127c335845111fa139c59c88ff009a355c30481f10fde1fac3ec8831088a33ec29a8632888b139c27183b7218a01f41f883e51a6110b62718b491aae116422e8cfb25a22fba20bc49f034e13d218fc31f078b01c400384e709c613941e284f309ea1bbc3918725034e0f1c2bb855d28ee52121e3c0711add0f1603881a909e90c7e27384e31672034427384e316720c7c3eb84e516a60f1c24b83c3078a23f41d68071000e013427083ef07e214ac30f8445004635bc20b842d16c61c842ba87090cbe28bc1c489ad15ba0804564442d89c613945a98437169213843168b6516e61c6ca3744178af602e427188fd217a039218fc4e309ce2ce403880070bb217945b08ac91ade4ecc18f8b170556328a1e3c4e311fa139c59c84e516a60eb40388007078e107c37e85d91ade346499893d707ae1b7c03c8b92878f138c47e84e7167213945a98071000e06dca3b84a10dfa198420c815987de14aa038c4e709c61394216854b00e22d4c59c8159091a502a0acc42d0a96139c271807116721e64038854b09c610b42728b5309ce2ce43f383c5092a124c47e88ff078e1144003804d0dee1c142ec9169082e18943fa92970bda1fcc4eb923d02b2450c1dc803d217a511c0ca47f38a9601c41e38007009a05ac3f947f583961fce02784e313ae11445b284d9173a20223f3c41908361bf40db84a280e310b42a583c700e211442478ad50c57106420d86f724b5123e26484cb0dee4982038c3c708a2152c2168007009a139c2728b3311da23bc2478b430c5a2d0432e896300e2132426586a5035e15742514071809a001c27284e70a962ccc1e3848f168611444b18957085a109c03883b9101a118c5a583d7172d))) (q (q (ReplayFast.packedGroup 6 0x22220bcc93199a106420a89ad0712341420b92c91832089412089e4882f09fc20b8bae88570ba4044441984ea2ba220bc09f173510564d6828f18f10fce2ae823f0a8215ec2be83ef8e421802091c5d302450faea218e0502f238721f2c0bf080d0f1624084ae84971a0c25641a1818e0f1412581a11a060fec69a84ef1a960f1c68f840f07fe362405f8cab0bde2a021e3c4ed09de07321e2c1a11a06092c1ff8d3e87831f1440e910e863f08e46844303810600c498e424b990e2eea0d0c4ef1a960f4c1ec80c71a3e3c4c5cc419d8a6e35c4260419781e211740b7c609086105860b08e8f08b23a1a0b0c46508b6404a0acc08102b213f427d8789049905660f781590eea140c86d824c82b332740f741399e72036ca3d4047839602ec0c64013a342180a003c4e50dc206840cb84e309ce1b9c00386270026011c09c815916621fb42548955167605849e189c482c3139c0ac801309c604e402384e5166212a459d8955171e288c0b0831916050586023813909ca138c00984e702b22cc42548b3b11d223ac37381971dce0d1453e811b823645c20acc04703aa092c09c8013000e189c37384e7032e06843708303095205844a38b0715fe05649e189b682b3011c09c83030952092c0ac800682c3011c09c83030952092c003816102b349143ab815d08561bac266864d091a05620b0c04702720c0c254824b0026001c31386e70dc6139c0ce819703421b8418f816f165a27240b0895882df004c00386270dce139c0cb81a10dc205bc48890f300da4fa44c4416f808e04e4254824b0026001c37384e702de25444558b2e82df189c37386e309ce06740cb81a10dc205843fb895a82c305840b7431fa432011a181c047049604e45d584b2849704e40238013000e189c37384e7032e068437084e5094a11cc2558b3512a643cc036841507ca07362ae83c882df2cbc9e18b448273018c023404d82ca0132038c03b1715011e0b7807109ca139c0098b33000e189c373819703421b8402381cd091a04e4253895716820f1427384e3167223bc4768f130aba1a9492884cc8273011c0e6800702721a0c25b4139808e073400381390cfe12da09cc01302de011c27383e526d6146442684e516660734249848d00e2138c59c800709c204e432686a10e1206cc8744139808e0f040e6404780e204e486583b9008e039209cc01309ce01c447788ed09ca2ccc2718b39000e11cc21a83b7027249a433281af24f105be03884e7002623bc47684e51666138c59c800702de073426e83b917aa0fcc949416f8026139c00386270dce065c0d086e112ae05bc5a084b708e61054879416f8026139c0b789c700e213945998007094e1a0c5958b7902264b5c865804b17be0f5c5bd41cd802610b46b78f13092d05be00984e709c62ce40ae88ed09ca2ccc003816f039a11cc1db9268839b004c27384e3167201c40b7815d2196012c863416f82de102c2738013000e138c59c815d0dc6065c37081cd05ee4ac20e6c59d0c4e06240c781cd068a1b445828b430d864a3c429416f8026139c0618a7e80e3001c29e85490a1a004c5bc936b07c9004e0389265002501c6038816f0026138c18f830316ca1c7c38d8b1704962d82181c16f07d621243de883d0f4201c400986eb09c6065c0d083c7162e0c0ca0643c789c60fba18fc16f07d601c400980070c4e1b8c27181a10dc20f1c5b0831f07df462454d43c78e361c9c5b283c7162d0fae00386270dce1b8433743c78dd620f441f87a1104a1b0c181c345069a0d244eb8af721764ef4159830315b90c7e27184e516a605bc3358013000e17a439586cd01a2364c1e3853d0aed01c627184e500e20344a128a9080e30c7c009871d0e4a05bc33580710dda001c1f5864d094a0fbc24b8d6f078615da1f7c4a508da105a1f5c0070c4e1b9c271819703421b842a4853d07ca01b48798966863f004c394871d02de19ac03880070c4e1b9c271819703421b8403184a50c9a15242a1853d063e252c1e2d0f300da0f9218fcd930497001c31386e7032e1b842f78ba482df004c1258729002605bc27184e516a61c8c5aa416f8026138c125872312d205bc58c424b8026001c271868116c505be03180130e46138c38e8b6700e2001c252816f0c9a0dfc2a485432702276a038c013000e189c271861900e20c7c391871d0e520f14125816f07d62d9c4b48b1906fe478c4ed43eb80260c7c38e8723000e0f14313861900e21ca4125816f0e4a146428885770dce138c0cb81a10dc20fac4a5923721e6044c036914313750fae30b84e307de0fac4b543ef8dce1b84313866f10921ef40cb940d068a0e5430b84e30fee0d241f7848722c627644c782510556267a1f7c4e312820fae5d08d5d08ae3602125c6e709c6065c37084e516ae2c4c5aa83eb04950f16009831f0e4a1c8c1e243eb89c613941a2834d0692274485d8af2878b144428c85771add0c7e03880070c2e149c292851100261bcc37786ed09c613945a9831f093e06bc0d381b7026a1f5c1f883c50c7a138c2708b491aae2e4c1dc925319f6116c5f743c580da10b41fd8db2863f004c003867f000e18f425b4071800e185c00986ef0dd60fb420c831f0fad004e003843307d60f0c1e2876309c6004c47e8071169218f447f83ef0827192c29543eb89c601c43b180131692) (ReplayFast.packedGroup 6 0x1569788d55075e021c29c862705ca2fb4989845b05be1e0c66b4005800a35e402a8cbf05c64bc41728c331aaa2fb422d92ec80ab00146bc805505de30ca02ac0a918fa14c401c91110ef2207402a809f075e07a404480051af2302c17b8cd70d8235a202ac0a918fa2ecc0f98c33040e015466b4207a5c2436c3ba911283e72ecc01980a918fa00146bc81f305ea335c0ba82f917d907ce4d692e50e7a436c0b99334815307cc0544205a60e35a20f9c03300722ecc6cb8c328153015466b8389070a31a469780051af214c40f98205176602a417c8c328153020c2c3911323ca1dd43be87cd0e8a0fa405484b9069611c41a88d54840b0e241c28c691a5e161c4d68d97186632841128bcb0bde35120f9c05519ae0e241c28c691a5e0ebc5f681f3013e365c04441f39766020c0ba80a90e8e208c9a58d6880ab0014005c2eb1af100160058cd7000a11941748bec8017002c6198039000a11646aa92f1197e182c31385310b3a0e7c4d681db0df60e143798389068a1af40f986d50eea1de4075881d264234bc6378c7d0b120c9415d8771040a2ac2005c00508ca0bb45f640058a620e7c1c28389000a31f46348d2f0b0e01545d9803322ca020c3e087cb0f8e1f343a9881907d20f9c206800b17da1fac2c389ad03b62dcc1bc8151197e4bc46aa860901e210bc26084bd077e1dc431981170ca2251435b855318c1054607581db0c1603bc3b8872d04120af2005c77f135a076c5b98379222630cc1708cbf0c161dc42ab85550aa6345c6b68f131722014400580f502a218cc31a870d0d661aec90d881680ab365c9768c32800b00142c4853116e626b41bc8bed05e6459497680551866081c65f42f397da162429883af16e626b41bc8087197e441402ac0ef0c1600dc1cf81db0f821f2c3e380eb0ee21d4c02a8819057a0afc2a987bf022e18cc31a814d065207149ba4005a5da30cc29889ad0c3a0ecc650828f000a436c40d82f28c3b1f1440e82f38b1243641798cd6840f162429883af073e26b40ed82e125e2021c5f68d55006602048b280f10c121f0439690db0ee2081c99a461989da48e230ac5190a2215f22fdc0cf0fc117d621a92ac8bdb187416945dd8b7e18022bcc0cf054a463c8a380b90f5d15d606794248ae7074c049841d0dde1c142f0857309e5152e0e5818a89fb1c4c3db87b9108220a42fa867289f726b45be8229181d0e4e388814f09ae0e4a270c663058a0c3a26ec6a71ee513464958af912bd12b60e891f4892f3d5c8bd860289270d94920448f84c602549e842bb8c160c9415d44898e1a4da2243c1430392493a236c1c9091111162019455081510ce28e85150aed10c683c849f038203f4955442d8a6214d485a442b80624bf488844178062246220ac51d0a2a15e2157c5170a1e15da13cc3890e4a176c38442498dee0cfa11fc2ad0ce1080e101872c82b326b41c2838712ee08044d340a1935a0e141c48c9302b2092463c8415055e2ebc0438cbb1a0a08fc5c28229014209e46668325047a27ea11fc23f01430564050824905060abc215423f882e0abc0438cbb175e324c124841518f205641c2838904f208fc666832513f5105e157808719762ebc6498249082a31e40ac80a11a1626b437d83850de60e241128c1904f2333417783251a221b5435e8ab0855f09240ac80a1013e09b698d8284849310b41248baf07120e146348ce902b2028468582af199a09b420b42af885a0abc124815901420d1414582ed068a0e140d581b307120e0c0c381f513f910b61578249175e05640508d0b192626b437d86f3035606cc1c48225183209b41768ccd17b2061c17781751a221b5435e89a4855f028464989ad0e0a1bcc1c38383055e0a9c15482010c022b5a157c249175e0e241c28c6919d2028468582af082f30649a3803111710abe0508d0b04922ebc0ac826d199a105c1578cba882f0e141c392ef05c60b8467a8d110b422f62157c2af02b209b46668389070a31a467480a11a16161c1d189ad03b61bec3798387082e0be468886d50c161af488b81f5040a283a20bcccd07120e146348ce90142342c1248baf261e161c1d18c93135a076c0d581b3070e0e0c5ec8187005e03bc0ba860d0e7a1d1c39688230406168c15589a8855f0284685852f05de3442124cc93135a05641378c19044a02846858389070a31a4674858719de2f2a0acc0a102b2313c1c2936682b302846498c79082a056466682e902b2333468582e718324534044415987120e1451d8383147a1bec379834506920c945268fcb197502866498385035606cc1c4838302b20d140508ae918f2105451e8a3b064a0d1c65d898105b21b9404340a182b2324c050827104fa31e420a824905ae32ea124cbaf068a0e140d581b307120c941768bd9030e05d44cc40a182b2324c050841504ee2ebc60c8031135a08940f5877d0e8a09240bd8cfe849330640188389070a10546348c5119d1028660c8159070a0e241248c7918d209dc6748baf01062ebc64989ad044a105c4d68225006207ac3bc87950efa1d1415783470141105e1c281bd03560e244fd8d0504820382124cc93135a30641128345048a0a0404f8087011232ec19282f11a2214dc30581ed0eea436c075834f0491056664989ad082e2e141148051199a106420a8c7905ce306401582e902b2)) (q (ReplayFast.packedGroup 6 0xb3c1458b6f05d61cac2a787090a56187c87e8481096d0b3e13a93f108261b0c31e82ce84bf017c00980cf0dca430418a913b015219b4a3d941f23224d7c2b4882d00f600f494886e31a420ea41df8449267604ec29480cf02ae50ec94883891ec2097c3eb872b096e1b8424f46e5a4d64bd415246e380be363a370c70909861aca36fcec91e811b0e30b84138a8611f212fc25f07122f5c395870924ee1a9c20982fa8d6f004c02f926b25ea0b82359d46f08991aa630086030aba469a1eec2c1061d0efe02f807b00820dae336840a85c7123424040a98aca19a497c401380be01ec01f8041007a055c33680a91e720ea4171836b077e30541e6850d0a320f74009862b0d5228fc524842326a51aa68ab82a928f212942468a8b05d606521eec053148e0a9c1548a7124422a7a1dfc0d1283e039c0e893ae86d70b8c02f866d06d6507c4f9436b85c627cc02f83cd0a3214340ab80a900da0eec1d4801313ea27941ee89ec85c7017c03d803f252219b41df8f3900da0eec1b586b305c61ada009c72500250b8ea0f8a33143a24740e482e30d5228b21b5c6c315f20dac8c4806d077628941ee849314610f7621183dc86d70efc57c836b0d860aa4249896d16d22dac386936906222b7a1eec3dd24211b0e02f807b007e19b41df86c315f246245668abf06ca0c44920828b155a2b2c2ce85cf0ff51b0e02f807b007e4a4433683bf1e721acc502941f0d6f1aa460a46b380be01ec01f92910cda02a41df8f390d523054a0f84b528f11aa6190866904064e14160930c87e70344a1240a9877e017c2bf855d28ea469c339857d07e6430c39287270cda01ec0548c54813302641fb467f8aca197497c45918b320ccc13544259c36089470c43bf877e109439086730d1e180a212c05f084a03442c881d114711646212805f0cda507c55a4425877e3054254831b15690efe1df831b08490efe02f83a90e4219cc30186010aba3c4c97c80d105be16441df46738bb221321dfc7210cda055c97580e70ade0efc0d5861f0c3102a60548359051510962128ab48cc3224c44582ab111d197e2c6858f0e1118ae3ea805305c118762e285b30a5511f68b6852b0b261b72194c483065211f22aac58d0b2647422a9c99114e224c4551837f151113469fa84d113660d3457d44d1868e278225ed27707321c22238d3e51e923c9a217d0570bde41c220cd0b9206d10362cc833e87cf05d400043bf8cba127a1cfd3db15660aa458642f38b260bca1bccf27044a3d921a7c60b057d0ca630b81b885f313444a442f58dda1bf4301424f864a0d3c12742f38892099404a82a485cb164c13b85c885c704bc8d1894485c3033c15242df81a21f9215dc0b125d5081e2c9827723ad081639184a909e5080e33491c683e71464288857683d700f46234173841e0a920acc5a70f0e45820a8c14d0696060208ac4d724e902a6007803b007e47e203ec241211d01562998225051e17bc9d0400b851e4cd2002c005197e002c16c8bec8017002c66b8d69000a32fc9788d550df61bcc0d581b3021605e422b818b00aa30cc1718d790dae11fc3c54055800a32fc9788d551ad2115c0058cd702f203c401a81190ea220dc26d82db1af1002e00282d5197d00160058c3305da002c619800519ae26b40ed86fb070a1bcc0d581b3070e0e245f680ef1ad2062c0bc805518fa31a49858d971a5e35cc36c8bb30746020c360802f00fa26ac4d282030e7901564d6838507123284192828f1331002e02a8d6903561bcc873800519ae002c63e8325070a06cc5f6818b02f226c202acd6903561bcc873800519ae002c63e83250df60e141788d790dae2fea005c00b000a335c4d68385071231a4697805500622ecc13b8d73194214cc11281ed0ef2207408a8d6880ab0e241c28c691a5e02a402a8d7281530e241c28c691a5e001466b89ad24f62ecc650822503d61df43a28d6900fb020c6414055800a081466b400b870a0e240058c7d15d231a46278d731a5e105c5d9400b800a335c4d6838507120c940b98a3a800b0ba400280a1001635cc02a83a302b1015602a8bb305ce30cc0058d73083231f4040800501422fb401a89ad05d635e440785370eea05442c58158801702a402a8bb305ce30cc5f68035135a0e141c491130a661dd40f98c7d18d209941318d2f0b0601f41d18151001507ce1738c3300aa2ecc4d68173229902a61738c3317da00d400280a1135a02a420c8c7d1942089414781eb0eea436c3cb815987f234ba054c05517660b9c6198bed006a35cc88985330eea0a144d68385071231a41758d2f1af20e8c2c3808302a1015600280a117da0b9c61982eb1af2203c3bd881900aa182c4278d6880ab0ffc6b9400580aa0b9c1038cbf03e62fb4054809f000a35cc02a930b18fa0e140d581b30712335c0c38175064a26144cc81f502b1081e16b805483e70bb402a40a9800a35cc02a8bb3232e08f46b64055815230cc02a8d6918220bdc5f640a999ae02a402a83af05e20222054cd691866015401c85390df606cc888947f18221df46aa8bed0e8a11c49a484cf18de31f202acc331af2015429c803910061df43e48d69010f117c9a1405598660ebc5d9808900aa0ba466b4055800a35cc1c4927b18fa015465f803910060c943ba90db22c20ff46974055a5e2355402a8b1f1af1) (ReplayFast.packedGroup 6 0x44444a412183c2079414182810b3a027c08a4111822216fc05f93ea82231494088817d024221d20bec11102fe22d4292851b116e231c38b81e703c2071c0a6834706e20bec08583910f761d9c0be417f83ce07941b091a48223232c28d88b706be21d41a681c70a4a079c0f0939d0f761d9c08882fb0216075c45a83291182135c0bf41d78a3622dc1a681c7029a05f60be809f282d0446465835f10ea231c1ac88b510ce146c45b81c7273a1edc420871703ce078c08888b304060c5445f945f1191044628d88b7038e4e743d987a924560cac34c814d0f6a20943dd87670f6e1e8c1a6871710be075c15a82b7025a1484088854f03021b1c42d8081266a215c3c686550e6a0824182454f8a3622dc38b84d71186230490e88bb09ce173c1be865317562322290c51b116e071c9ce91ff0f6d0d7e465835f116a1a6428d88b706921494463871703ce07841b7852105f6049443388bd039220ec3da88250d8e134c46188c101864922292c51b116e1494465854f069a0d2443a835f1169153e0f081e50a9e21d41b780bb0501153e29288cb0c4e146c45b856f118216042a7456f8a3622dc46385251196189c38b8329116a1a642b786c50b03214c3de939e8adf0ca445a86990a3622dc0e3871706f6136446188bd243a191445d88c909ce173c2b788b30ca6204c3d9939c8adf146c45b837b03ce078c10188bf0ca2204c3d9939e8a9f135c3e1435f83ce07941af878a8a4b0dc40f081e50b8e0a0a290c1e103ca167406182888a3722541b288950a2707840f2854e8653059c194411b802a046a0a0c653025a1d643d18841028237cc337810b254510862af823923150fae19f833b0b3234ea1dfc4a728b10eb6a2f911f12890eae37e86ef0d210ea632d856a874f1c44635838e873b005435386ab0add0e6626a84d916c90db61f58e2486b738b481a81771d2d0ca60f381e50d5a0d0a086c2e72481008681383d51bbd007605f92ea802b008418e801d002a01ec2c080210d1e0432139c27324ed0b3e12886b685730d6c0e580bd22e9097e351835d0c7d09560fa89e28337194c33741738dea1b5a09dc04f0c0101f627382b8804301f409d8021096d04ee95d92190fd90086010819b1209031602782e08043066c12f80c507520eb409d88f906a623544368021065205cc44190f510da07141d483ad06a6235409680c5074e0504085943e804300840e281c911060db4371402187560b7c477812d04aa23fc27187e9059e1e8494e81ff235a23140648739029e054c441802111b10b3e3d982cf11b20e640b98882873350cc371834728190b3e29285130a42146c35186490b7a1ac212fc485018a19240cd83a7075a12d423d419ba43203120b9c3a7075a192412f413f819e05ca062c6e1018a220c29285130a420e9c28d83ab0806030c358413b87520eb43288653077d04361d385e6818b03143708908818b1b844368905018a231408688ef0192174c1cc410d87520eaca0540c58e1a07142108861073a0ea41d583ad02761b0c477834d273e139c9c387b70f761ecc03687590ece1f4c3d49247021a044416789010fca0e640cd80c50e7a1a5c47f813f0992236493686f506fa06bc251865111f11fb61d383ab080602fca28469789ae20443068180859f1b0c1a6816b07560eb48ca824501ca48ac04f88d9027e0b3c8e588fe87331c340e284210fd20ea41d583ad073223fc93684c9029206bc37a8693094644ac47c43998e1a071421087e907520eb42718697029e068c9b9881711aa19441cc46e1874e0eac37092bb28a1184639286008573174c15c40f58c2203d23f4c37b07021b0c46247e7877a48423f2c5cf0ba223bc09d88c482ff071c0a7817e8f871a5c38886c48f5f06d438442bf8a724e9207ac0f5064a0afc86491608f2b372c40f478b82b60cea03ec78b0f2a01f42c083a907a6090483d407d80fa16023cac581002a50e23c7d08f07a641ea3c5c3a70b02007400a807b0482419a3c4c1d90062020c91a47878a7246aa373c02b0a662ef40f74581874e0ea46f143639dc608947b340479d8a41ac769845b2145008601085210b020d8c0ad804704cd1b8e1d383ab113a1b8605f84028d8714a444e85290aea238235bc1f50a9f02fc14042cf859e2422210c3a9075a04b409783bf91aa0e661a988f8865324143898900859f220c26b88fe84f30944143425f824a120212ac3ab075a1e3a09dc5e507520eac06d84208153428483284592159004e12a867300260e2469086b7218202a412f82790e121c84194916f03d604ec20542798ce60b3c2cc82788653095409d85fe84f319cc16792bf075209e2167c85d027304e436e42798ad24a4494182688277004c12a813b0ad246b20f5c05f0cd904ee12a8d210ce6004c9b5926b218202a412f91910b260b3c06d92bf252209a45e9813b0712017c1df8331066607040f5870904f20e643eb807b039601041758329091a12042e643298652154a1dfc25f00264dac8c8859304aa4a44134936b24d644ec33992bf00be0ea4336933b25060cfa12fc2550b7e004c12a85ff04be45bc02f836a859f495c9358c1484bf16fca33425584aa004c789926b231a0c542bf425580261b8c1c48d2100be0ea403d866d02ae033c294803d008220b4372947b0ad24d7c8609191283e02a418a825f04aa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18dc419881d181632020ddc6ff03760b5c18782bd064110a637c81b5067e13a46708cc9187e322217bc6f9036a0cfc2748ccb19c6331c6208c8a857b1bc40d682e7073505ae063816b05ee088c15e84290c8215fa17bc4290de216ec381860084970034248416b85ee12c415e824b085205ac37c86f1036a0b6c1758bd706321b6466c85c714bd0bde12584e9144d092e15e84e909da0bdc22b860f018e092c2a492d117e1183e30782f78df210a437887e50db20af461c87ed19f2118417b8bea8fdb0af461c85490fda4b445f547ed857a30e469b8d9a8fcb0af461c81bf035a150c3f287ed19f20ffc1dc80e28fdb0af461c87e508c22fac6928d588fcb0af430783ff190e06fc0d68bb725ae038a15ec6f10df210a415e86d2885305ac3f2842919b51f9627484eb07321f9426989de8fcb13ac27487c38732275a15ec16b09d213ac3e182bd09aa1f941cc85bb16c11f9627484eb13ad135626984d513be16ec4ee42bd8f860af427484eb09de1f9426a842316711f963e182bd02d6108c27484ef138d0af63f28d43185a354c23182bc8fcb11546a947c38852336c27485c7151110a60b584e9139a13a427584d716910af615e8bf082d705ac17587e486cf14d48da878082d712c40b542bd980a115422f8beb08522f720b5c7e505ce0b5415e87ed0f8619ac0b58d7d186e330c2318537006a03bc3058c84857b1f9416a82e706ce1fb40b58d7d17e230dc66184630a6e00d4077811921f61d2411180eb06420bf415e47ed85d21f923f4c6bb0d7e33823f2c1b525611e7e37c86f10f3d1f0e063868f17e11ef669984bb1ab11ed624187ad08f516de2d685b70a491ebe275804f0c821c6435086d30e121e9e2d885c10cb518e632186390a49046e1b7811a8f23072438a83de8f1b182c29786bd0b1218d441890db01d6093a3c5c23d21491da629a845f0d761ccc41a470f8226121a0aec15d0e1d1ce629d85c880cf019c979416782ce1ab41ac93ba8e6f0d5492047358136166c133470f83964562371d1870abe031a06cc0d900451b8679c90d328f51b1e28e85150af91b166fd906907b24242361cf6b1b820f647b146b78a3a157c2ae806b00451ac6a03802283471c540d1865326b51a9625290e7034e49e223ec56128a5005600a847c88270054209461d802a187234fc01524dd01c600a80708d2f0054352404d802a0132349c015104d19be00a91328cc3005491e465b802a5182148c015052107de00a81f68cab00549c54651802a48fa327c01522d1047600a811c8c7f005498045f3802a4aaa2f3c0152571030600a80c08ba700548b645d1802a490a2dec01524a5160600a920a8adf00548d0454f802a2152298c0150d3d04de00a81368a5700548624527802a42f2011c0150045149600a852a8a434cec04e451b8d761692272c1e103c613946dc4513806a13ee30592d4871b07241c644e58446055a271c4cd088912b637b8602887f06cc3d7412b825619821c9c34d0725105639384ac874f1c4ca2f430180720c021c8d33f02210df63918ee086c32e0c27d40878a6a021a1afc53927fd0cae1ae942e86534ce40884273812209ca193c015051a04448d74317890217ca15bc02f1ce50ad61a587688533149c21f429780623f1214ac70d27450a4e30b8bb88513171c8a041a38e2a3ba2092c125031105f6298859e82934cec958412b82220a9c15488e2824304ac90c81208257229c09085c71b86229a090c2b703ce07940958513116204840a4834d0676056c43941218a2622c409581210a4e1454291851d10ca0c4c44b831d115e1c440f081c9107605060a087b682a7194c096838109c6054c0d193730f4a0a4c182412b856e04aa090c2b7024204ae289889a8243144c088817d054e048415b85270a2a148c28e88b1113205243888c91071e1eec3d9812b039221920bec513110d05260be889a825704441c081e703c607947a88f751f32080414b8295064e225c1be81a30c9e04aa090c1e703ca0cf419d86eb034a048427b89068243079c0f2833b02b6069419e86eb024213dc4404121856e079409081e1069a226c14080bf1135048615b8111051205241008121110d0a260f381e50676056c19e8693056a0ca408881e1119a225c468888d10ee0a9c0e384d7051105260f181e11dba079c0f28f4f0676056c19e869306520c8c15b8317029204860f381e50676056c194888f112221c438881c702410a261c982892445052615b83230652079c0f2833d0676056c0f18f4f034a05243758111065621e443f82a70e220e3c3db87bb0f661e8c3e98791254e0a6443e835f0e6e47aa1afc4d31102416443d432b83c63d740f381e50676069419e86eb0652135c27b88fc862f044499c889b114621cc26b81c707260e9c5f980310a6e452c8b542b783ce0794920851306320adc18b88b10e1e0d7c19e869306550d7e15b851311621c3c18b83192482226434c832b8222221c10085d10702078c18d8415115e218c329929d18da1e9a18bc513062e0ad444b43178a26225c08882b70ba2144c1c081e703c6080c458889911421c3c34c84e5062e22bc32888151082517a15bd2410a2622b215ac1e703c6079419e833b0dea37d2144c59d013e0a22104c2271b9104467b8811083af079c0f2933682ff23f444084d511e505f61a488988223) (ReplayFast.packedGroup 6 0x15c476b43578d460d5c36b45a98c7a104a25ec5db0e4e0e0c0e880cf097a16a430144bda32a49042ed872707060cc404b84bd089209a42fe867b28e91be604b81c08de316fc8e446e78dfa15943cc83cc8db34f4c326447d8a6607b201cc03908f9197e01c865e8d6700e435944bd807212f2302c0390c09123e01c848e886300e421845ed807217b2369c03927ed16a601c85a8811b00e4046464b807251ba2e6c03928d5088601c82208b7b00e44be45ad80724b4a298c039265d13be01c85cc820300e408044ed807216f2275c03922a113a601c8850892300e48a2447b807214c2215c039220503de01c80f6885300e438441c18072070208ec1cb0239052e089814a83f300e4a3781f880cf00e403383cc818f17bc06340a58012000c05244278072078c36486cd0b62461c29243d18a32186c187941b23ed0f1e2f48de6876f495488242bd80ba08e48f941ef82ea10aa0f4d31f2225073628c85110af506fe26e8524837716b430041a18d1e51a201cc039034106b62a181be831730542b5416b8f9a1fac49f40c784561b9a01cc03903fe06ec402803902d6062c06383b503d1031e0b58039018e06ec27684ef07a2120c3da88010a2251a442c40c78e0e1be437886e3018e192c944418b807206ec378816b0c8a1bfc348831508420af401c81bb0de205ac32286ff0d22157c18e818b03c61be41da857b035a0ba416c8cdf085218942db41ad82d619140d681cc836b157c2bd418b82d6062c17481bb05d6120c1da8039036a07a6a3480c6836b062c0d6c31d02d60ba40dd82eb09060edc1e38038831705ac0d681b50f3e07a4213810b02f2062c0f7442783762fc40b58127037600e40638237078f12446a341e9837633620e6c1cd03d206ec0b584ed09d63e5417d41cd839a11ea0f7c4ed09de272c4ea41cd839a109c01c83c703de05ac1db8231037607fc402849187ae311c5ca447b8376351a214c7e9198d109e0dd8c36878f07340dd816b075e120c1768c36839b00e438386f90de207320f7c1bb02d630741768482839b1b8c063853d0d0a4a220ddc6d3018d00e627484ed007207340dd8c3703de031c3698c6719fa14e40b58451084e46aa15ec2bd19e60f545c641ef8072031c0ec816b08e611e46a683c718ce2fc46ac8d1b00ae00d41d280f103de34cc4b783fb19022edc04081770e6107be1e38d1b0976109c214824103dd10a627684eb09de288c1de8a2a884f089465241cd8d0e12d20dfc5930da209d42e440398376031c01c81cd0a7605ac0df81ad0da61ed428c80e9048215f4335816b0f6a181c2288d7d19fa0d9c61b42f780624b5215ec3d307ae2e220f7cb9507ae351a0e6c2bd0073031c27684ef007207bc0e68d2c83df00e40f780c702d60bdc21383c717c211d468d416fa8fa00240b7442789da13bc0e68ce685ef00e406384ed09de0bdc35d81cd1a510bde17b853702d611443c087c710320ebc01c80c7084e10a4369847a885313b42778cd3039a32f2213c5371b1500e617b81ef018e109c21484910da60e840b587b50c0e1b642ab8c7118ba00e43b446d98a6e07640b584510db21e04687863510621dc42c3858919da25bc63d46d98a6e1cca248c1bb018e07bc17b8427074207640b5845118ea367c68a85571d521e043e086d30f6a181c24846d389d213b431b4429818e07bc27484ed0da610a460246d3818e07bc27484ed0d762ffc214c637037607bc17b8427074207640b584510f6a181c2148ea90d7631d468a85570f021f04248c7710b0e162464544299b3e1afc1748ce0884f05ac2138bff08ea35da213c16b0742076437886f90da613b427584ef0a66109c23a8467180a2f345f586bb0aae1824214947116ad10a65f584bb17c625bc2148bd0884f1bc437c86d31afa0e8427584ef0d76319c5f8855719be3564304842728e21ef44b78c810853162488b442789d213b45ae42f783de06ec0b58451189630246228bc90a5e12440ed842705ee30a438183a30ee220c4317866b09d213b425a8c3685ef312c62286bb092214bc17b8c8f18450bde21381db05ed07be0dd81ef18963024622852f03b61aec21384290db230a46478c2305ef0e8417b46d9989610a40ed8c450e061b62214c6090c1610a4618470389da13bc2a885570792308a36cc3a3084e312c297877118bd109e2c38589185225bc60641ef83de14cc29b8d9e83df031c0f7842702d611449768d1508ce35f2213c10b02d613a427686d883df042c063816b09d213b40f784270db318dc23f41ef806a07bc6318c7119a6314c30586d9109d07be08580c702d613a427681ef090618de34784b483df031c0b5845103de088c1128cb30d761c0c31b866b1a7e15fa381c0350db331cc41c41ef82d600d40f7877b0ef2206440e86d90d76358c2338d768db305ac22886350a0e182c2d384ed09d633246128d628c1f07b43bd877910322074258c6350a0e4362248c6070c121eb4618442999a6304a0ddc1bb047606fc0d680e8837706ec06342bd837e06b421441bb82d606fc0d682ed05de0b9c16b879f037619ac3478483078e0af4214c3ff01cd0af615e8d7d0852315c65c8cd119aa33840ed860b0742155c29786bb235110a635f8d330746319c6618d771a36076c305852f0b0e0bde2ab9116857b05ac22883e112de0bdc214852f0d76)) (q (ReplayFast.packedGroup 6 0x3eec229853907821e020eed3930afa014c29e816f096a3f847bc8fe91f923fb47dd8f551fde114c0ee85890aae0f1a1c2c385058e023401144c79246248449481231259113e77b8eff1df605ac70a43ef809a133218fc3750aed02ce059840701360a120ddc6ed0dfa180209ec02f0ea21d149ab401ba5d6128a003c31f04824a5402c87d9000e50948a4801b027a16fc55a413d84824a5402c8007017e0c7c3ec80170a7e06ec09e43e585ce1f9209ec53f063e090494a805b00b2001c8a481f9017e4cec9658f1309e61f6400b813d02160a2c1438407017e25842cd8637089e11fa00dc53f063e090494a805b00b2001c8a481f9017e4cec78984f30fb2005c09e810b2596006c1f2863708fe0fbc145828712c2166c227c4c30fd10fbe1209295003614fc18f8059000e02fc3ec801707dd0f9600d83e5000d0fbe12081bb85ce1f943fd857a803714fc18f8241252a016c02c8007229207e4965801b023a02fc78984f3003204f4085845100da0ebc1fc85bf0c6e11fc2bf857b0a32113c8ed831505a606ec173836d07de3e74710843b81de097a1f7d425098d06ee1fc8f1304824a5402d84f3003214fc18f8059000e45240fc8637259604f4085847f0b7e15ec28c844f23b615fc18a82d30cd611440dd43d18d821afc84f41bb9fde3bf42898f9e800f3c4c120929500b613cc31b853f063e090494a805b00b2001c07381d103f206ac8c792cb00361f6400b92c91e2613cc00c81bb027907e6342857d0642156ca1541bb823a14fc1f7810b08fe06ec2be857f0642156c401830f05820fe42dd82d503f22b8c7ad9043205a3c5c8688f7e83f3388c3c48fef1dfa3eb4004853703dd06ee33d868b03f215ec0dd85250876187c1fb842b080d07e628c856d0a62113c26186a1289e101a003c241252a3c4c02d84f3003204f408592cb0a7e0fec06f8637000e15fc2bd93ed0d0a19ec345851908fe07e422784eb0df6133a003d2cb04823c4c94a805b09e618dc03183ff0036047429f831f00b21f6400b83ef259204f4085806d075e200c2b687210d0a18040dd847f0ade284c21d83d10f2a0c6c8db8053000e2a8a401c57d0ab2156c300882b0e360c8418782c105aa1eb657187ac8ff7145c35c41a7894a069a3fbc4a709461bb437a86fd0e02180436947f58a6e4d123f9c1770a664b7a09ec24102791fb605885268b3f307c2cf463f8d760672306c5ef2751146e295849c88f300c430643a58162008a0b7c3a1074a3f1a09ecf13252a017496584510fda146c1ff83fb0fea04f423c846f0c7e3f247aa855702dd0fbe13383ef28e918fe94a801b2596016402e87d90a7e1fcc23c831b0faa1c8431f86008fe715f42bf80530ab620ac3f9413d8fea1fb496492951e26016c279805d1c9a39d47588e55044a04f23fad2951e26016c2798637a7324aec31b451b8fda4a54789805b09e6016402e87d90a7e039c8c781d10fea1a3c28d47f1809e0dda28dc53f252a005c02c805d0fb21fb4789805b09e6463c07381d10fea0fbc28d463f88de0b6431f41bb8baa06ea1f7d23b04ce4f6428b83ef0af5146e965853f252a016402e87d91e26016c27987ed231e039c0e887f50c8a19ac99d92c90036047422887f105d20b6428d833b14c11fd6964805d002e15f4a3a84b50ab6099c3f887f385b2393c19047f19c9a39d472a8e0f1cc6089414b47eda52a016402e87d9002e02fc8a4942526761fb455a85bf0a7e1f943f8857d28ea156430086eb0fd11fc62df87210c021bdc2ea87e88fdf44a41fb47e98f6a0b9c9f347e58b7e1f9435c87210fd11fb605f929500b250949658f1300b613cc02e87d9002e11443f6847508f211bc7118fef1fc2182417687e51dfa19ac17b47ed8c6e39d2279d2cb0a7e0efc279857d08ce156c25147e98baa18023f2d4750afe16fc35c47d9a1de4fb415247959e264a5402d84f300ba3f5c83b93dd145a0ef4512477394e22644550893117fa2a4a3a1c34d0e071a5c5a1425f805e1d0c0004125824a0dda0d9c1b30032006c00b825e8d2f108c5b544c7898e18be21189c684bf097c3d781688a37410c7178f1706f63fea263cb59167e1c0c56f437b806213ea003c00712260dec5238a71040229520fcc1b3252a016c02c8f13259613cc23f81f9087f131c21f41598b120562100c2010e2208b41ca44bb8d2e133a1fac52f0d761e5428d439d870a0e74214416b81e205dc017816b0e9204620b7cfed1fc23f3c7aa8fe91fde076c0b743c78c1214bc35d87730ee22074418859f078e18ba0b7c52f0b0e0e8c25d86090ee6142c3ec87f102dd02762f98023089e02c402683f501391f3e1fa84ca8f5b1eb47d647bd81ce4cec08485f28f6b0b5416b828a8f5b3dfc8198f171eb6015482047899eaa3fbc77e8fc91c463f3c29b83a100ae1e220b1c16302be008a3afc53f165217649eb4703877a48243e783da89e751dca2c870286f725ec50e8a05123a28945168a2f06f604bc06483bd029e0f6c3e8875e834f13d427981a7256d1e7e58e884d27551cce9cb8c8c85bf0ff416f47319462108c5948a248e4f466c2c984048e1309740b1922f0db91c1e2a280148e0714fc2be46ff8a76511a2fecff704563802032c06500c20702099d2a90266113a09cd35f02723ce22b8c5710bfa3b2c22f8ea48bfb114c22a8eac8ae3) (ReplayFast.packedGroup 6 0xe1c29d85f9234e42a433186a90a620a441ee935d0d5d13566fb8f3f04563fa21b5c7ef0a490d8e11190a50a7e45bc85488b9052102d605680b500450a461b18dd0808f087c023805d04460da4449836b043e011c2af822306d2469a023d1ad043e4b241b48187070e088c948943b02ae224402381bb1056184426a803b01be19b405e8291112a017c27583dd02d24d743d644d586d2011c111821f07ef224c20541f99de64bb47d240478446087c1b481870bf21aa418885f9030e0e1c1118369234e14c40ab94750a76198ca1d92912592224c1fb803b01be19b405e8291112a13ac727876307ba07e40b482d926ba120c93980470ee62a3a1fbc1870446055c1b494750cc6185444992eb2676210c18783dd03f20b64357854b07ee4aec9ae43f7a56a120c2a9421f843e17fc07283ff1bda088c10f83f701ca17fc1fe86e087ef087c11181dd1b71087e11182f5043e0fdc01d866d188e017c2b543f78446061c1b4945d05ea087c948851725d6135462385690082448c3c7886726ba0fda26ad33b04460da4a2e85ff095a0bd410f9291286a15aca3c919d096a22cc24684e2843f088c2ff84ad28ba061c948821f097a47dc62391950aaa00ec134933b277512f6111836909ca17fca1a818728f212d410182c50b6d087e111929106d2517427282f5095a17fc0c38387112a010401e803b25d64cec42191f7232a155410f8269065e0bac2db862509de12f49b5878e897b51742f491232332120c00984d51fd10e7645d892686d30c540c3d2bb04460e740c38a71097a49041b48489954224c452a8aa30912291a24bcef925da3eda1cec18706364aec5384187830e04ee2dd813a830f088c1c583212576088c0c3872103c6125c8ca85db28ce15548de90c3073a22020c3c187235a4e3411188c10f85061e38883450396088c3f080bd036203340c380e4919350ec27641eba3a6448c0f591fa8e2348944988a55154604b438880732429231e1a58a5a918b26541a68aa891870d1c53348c1a6f62a8a45fc98d069a2a6245ec7150e222aa245dc937069a243a1c7c715071d22e625a8669129919864f589f7122a27c423689ee82c719840b148b7807a50ec09446e3935a1b8a45ac99107262a6a3b0c3070ec20d0a3e1c677126201cc4f9467792621f0c52a45d1867e09742e844cb824206340c7803d0cc1013602684ca82d7115c0b5444b85820cea023c2fb0896011a31cc6770c71061e8bf81868f7b4bac3de40c1817a072c8988db3175a038c2d680c091670f0c8914853817a2eb442947c3825a0e3226ac8b309aa1f0a459cb511692135c26a89cc82bb05741bb45cd8b9a1932458d32727551e3e3c79066915f00dc70148ab8ec612d2454c6650ad51d9601a8764873b196c1ce48a390860c8209bc13706412256623889482c7058c1bb48a18a1a1464326489d9b8e0f647c1489983a246ea42ec37705aa217244bc4eb0cd9225694881371085224e44980068b3316641324893a2de1d7a448d47526f1113e2278e46911f0b1c29341d7866e17b2092d33b0b76215c0e5811d03ae0492446c79b1f7114ce2998ff891173bc477d879b1e0921ee06f887a82771c6c09d4887825a4bfc94e48838e6a100a440c26928da157ca39487f88ce270a282c4650a09218e29d886290fb150489a487b81ba03dc29346ab86861a9c35548798a76518c1ba86cf0d961b4a060c0cb018121de16a82e9021121d62ae947690e7047c011479b92761e6c96c484fa1be213a438d42702110cc6198848e90db196c34846398cbe18e2434c1cb23a61bb4375872525d612dc25a80e7265a032ca2a811d1cf6219e25b890308052196328818890c7197c2e4466f815a19ba430c0b10a55217e977848090bb1ab49b147ff9e6e1ffc796485b8b8216c433145238a4614542e443f187e21f5a42bc85706ed2166173824290af0b541a144ad8dd612b20aec15d0d5d2156032821890a7072c0c44851975237b2424c0530e5610a237dcb81035216d428b8220802f005c37d484385aa0c3a41fc519230120ee02590cc843f0a340888389019e072c8d681c100ca087c09b80b525d514e6371821e898b14e4262482788c215c2412c57108ca41ba2c7c58f0d4e149237dc00d0df5186630c86650a4913be9bb84ee8d571aac292482380720f32333c35d040e0392331c6670cc6149240bc2f305411e562d8879486630cc40e048158d961b3c21448138cfa1a3421445958b2a204c6ed83d31bb1204e1eb83d92045204602793c0901f06ac0de80e8901b197c2e4804f0f29202617184b48263409c0989036900f331408c46a187fe0ff43cc86a0900b0b1c0844803a84e50f23fdcddf20560f5c81b4021804240aa3f4c7d70d411f965d6936c84c702441f582628fb3151c25f479588f617223c4c6410f031c6436a46fb80321a4a2b7c53f0add1a86a3d8dec8d2b02442cd9173255a0fda33dc05f28f61b92209c3890a86104c2be85c88c6f0fec3eb460185a214922cad0291bba0f54812447b8cb611ea2bec6cd0b9915be2ae8be68adb08d48fb44f383a2039a262c46123550f0616f947a857b03ec01141dd8d2a15048ef408f80a606c40d280e7011e176492885ff000e10042ca8f13098a4aec2ed82bd25924edc2eb85e907821a3c0ee43c78d761b047d943c19fc23de477e8fe91fda))) (q (q (ReplayFast.packedGroup 6 0xa8a16ec0470afe018c190860305ba0484330854305de0b6c14085930cc6393c94a86111fd513be2a18121070e4f8c27785cc8cc30b740908603064216cc2e286630cc20b5c72781848cc30b7430185b3064217147f58013058b0484331929128760b1401e82d91c9e008a162c1210cc64fc417d82c1058a4c3429285e30ad50b76301832104f60bac16a82e90b66171416e804102ae198c44a42dd86420bf416e861180261e3a16ed11505b9180e1908387008e50d430881210c060b6c34c885b0d9a1b24324863b0852109c029820328f2198234cc54306420e1c39585c90cbe27cc18694788c0750d430881210642011c301885b0d364fc40c7862b28f20db44b946038c220c84023872b0c0650d41908387008e197c2e485450d321a6e01e82d925851a669f8862b0c333bf47dd8fb525d91846a1a832105fa011c17582d505d219cc1868619009e1842339c62b28f23bf47f78f9f0eca39d230cc72b070e0bf432f85c90a5a14442a282dd00a621243ea815d23a10b7677e8fef1f3e39d47dd8fb5006a0b749aa4615809e2052199d3e308520576199815c8c230e1c40a8603861a18ac7f5460185d60a2a2fccf710e0d052e0e2814a884f17042134521819614822f4c70d20a100567b8801485370a6c37d45e7808e20420cdc7150335177695f869e8bb71c5ca26419f8846067a2eccf710bcd153e7b8854e86d31a9c1b440078ebe001a2ebc2710fb105960b287ce81a7034c38443578e3e0d5a2eac1ff0dc5054e34d81528b7b011c3ed45bb8e2e3ba22dbc58d0b7916a623492f689df4fc414d82170b5113964628a7489c722fc53644cf85a20cfa16fc15f05bd132e7f68f9f1fde1e347bc44bd97ee3092256c51f0e4d124e7e18f9b1dea144c73641698f0e41520a6c66d287605a42754047808e0c540a64457a36637e20e1cf190d5d04ee01185f30a41011e0239205038604ec44986f1008d10c60728285252209aa20ac457104e418a1fbd291188e00fc98643e583964cec072936d2522232216fc12105be0d02081c10303810bfe948943b00f612d4275937f05fe05a21e0c3c114220d341a38a1486f31ffc8e2822506f20f4c7b443c192fe51144bc4381858e0cea1b4c2c906790d8e51a891d144e28741bf897a85eb31a420242df84b2180419f42cd90be0bea148c52b093d05360a6813b827609040e1422b80f2149c29581010945087e04b826a843b41bc412905f0ae10536023814d09260c82035c52b091a01aa0fbc1010d6507ae1158f4683bb09d413882fa829b011c0a693e883874fa4023414da52204ec21091ad029a1bdc2ea85f7008e02fc1f2933b0f6a4f9a0a6c7210bba011a09dd205008d04968be8f132405045630c8428821b07fc4d6805d24a20192023c047024a08dc2ff823501ca0f049e64047827607ac8d6810d008e090493f92bb063a0c641664047808e27940ee868f256a27ca086c115021a011c18989f303a6517410e85fe822b4f2408a407d870204b40a688bd0ca61a6403e4115821a011c07292510bfe12b404f859d03ee070c0e881d3039627cc18e83fd099e29c45518991030e2a6c45e811483ef17fc8d6810d01ca49ec40784ad27aa4944074808d019a087c1218859063a0b5c177831903ee0bb41a0810907fe02f495d9427207e3b3c2418a5e843f17fc02389e503ba1c84301821d8bae014c40780e507fe1cca086c10d03a2074c0e5821d008e0c4c4f9421d8bfe16ec10e831d0599087602389f2821b04340f5c313024b011c95d89f2821b17fc09283ff021a087c2ff8125043a4aec2dd80dd0fc248841664125843a0bd497591df024a1bbc02986731fd622ac2518cdd163904962ff91ad03d601e410e80e70b76032c91d84ad00ee4884a2e82910e9e049426582cd85be24c2148d1ad03d612b410e85ff01ce032c91d807923a616ec910945d0c064cec97582f50522215c09085f3059a509c27142df94e22a8452a81871e990b363c78c15093e110c22242918bfe01e48e9933b25d62e6c17a88690f1e39ec60a843110c908768d6831d03d7011c4f281dd0e4217fc10e860303d60ffc10fc0530f3d0776023832103ba10544f6421d895a011c5cd933b23a613ac4f681dd0e42180c03d882300a608260208b1c83bb011c48a89e7025a0e044fb83210ca61cdc9468d9513d227e44b986990e1a07140a6807c83773bcc1048f50830f2304538410d85be17fa047c0650439011e09d92bb011e0da402385d90bb6175c0c383870446039492893d50376074444c810d00ce02341488db911724d742fb8dbc8377023c9ea8369008e014c0c3822311620d8c0dd935f191906ee0c38369011e4f54023805311620d8c072822310fa1bf414883dd108612dc22880bd14c207e2047d2bb008e176c11181872772175c1c381bb01be225c25e85f7011d06ee02385db04460da49dc85d7097a17dc1fb404786d2061c111821f008e0774072925127aa02f405880b925760c44a3a86c706c61394a2481bb232a46b410a91d700460b342e882e910ee21c46f192570872154a0ddc18706d2087c023822303ba4f5407292bb09ca0d8ca3a80b103763ce48918de326ba41320ddc21f0446011c07292bb030e0da405881dd27aa13940dd83630d8e02e4148830f096a12dc16d82d90586008c171940689cb088c36394750c2a) (ReplayFast.packedGroup 6 0x6142f9805f06520ee408d918f07f2114420d836d06a63884738843b1f390ca658e82a78d1e50da02ec2a700ba15141dc405d854e0174a1d929102ae07bc02c866b008e0cac29d857b0d1e1a2c9eb82e106524c64140930d0a620cdc19c82fb116e072c276432985aa0ba413a8fb50652124a195c05903de055c153832b0cd6046c45b911506cf3efc7d88e7706650cae17482751f7e39dc19442a780ba50ec948815703de0164023832b0502164c1538545233a001c02085f32676046c1fc918f281606fc1d5847506da3f6c1a9c62f13b906fe17083a9037e4c32153c32b08a20164335911503f20ccc7e18ef51c3e00c427d8f9b054e0b64347848286674bb470a8f0500660ecc3e587c70e8e206400092cf02ea3bc416c8e4681030a042c993190b861c64027886d05c20204409432b88a201640f7866b05aa0ba413a8329092615148ce83f9000e19ac19484931fd633747138ff11cf23f940b58fd086534bb470a8f051dd6391c01983b721ad017602c8315287607bc02e88010842462c96282a3030a14642b1920104ea0b4c17d86871fd504ae7b8812a862f3fbc7dd845f1fd10b8e58d89dd12da0dfc5b542dda3722ad2162c1e5020e4bbc12b8022840326bc4e78349137107be02c820103dd08260298315063610841624201808e14eca23800702ae4a449eb857b17362ca41ba87af088907be02c820900b22eac02c831526762e6ca1d929102ae50d402382010e32013c0f782e1247626f42f682dd0a8a46741d4879485bb19045cd82e30cfa185416e42e3a5ce19fc58e420180b22e6c0ab804706ea0b8c10085450bce513c4098fea85c71a0431c420180b20c54023837523164a44100923b05c249ac3cf4201808e0dd45cd815700b23fac33e868d101a144432f831506364ceca1d943504021bdc2de81cb10ae0d0416982dd963a1dac17d420180b20c548c591b9063601b458e805f0ed64dac98183cf23c61e641f68dcd094e244c513831715822d441008ada858b0b843ea420980a6011c18a831b0faa0b848c5837503df1c6427486a31b06100c8b982a2836f3c047df8ff71f42182c1b3405980b206dc0e88383267613ac0c241b7808e15fc02c831103de004c10480590a524b141b2914f0dda1bbc2b5812103a24cec07380cb036e4c32104c1ef008e0164009852906224b140e88383267613ac03d804102730754029813906f21cc20f7c05903a214a40f7836515f2453c375820902424cec07380cb261a0cfc16385f3008212dc153c4512789082602c81ef06ca453c375852903a2048499d80e701964c3419f82db05b20b1c2f980410c3107be02c928d008e0dd40e8838326764bac275929726d6082403d41b789ba18720b3c5d3054904e68e289f281031a8c9864059810204e48c78059030904e604082d7064204e416e415d8986100a09cc185096a19a4727408185ba0c84040813902ba17140b381b7231e032c0f741b78b8a0a042c980130642011c2bf937d0589059e1908d83036e507c2ba918f0196059c986424786a60d3456882a7146d06de14085c7008e13ba0aec13901020c8416e804705aa09d40ae8203237204ac2e285b30cc60c3c0db94250969057609c837106b20dbc13a82e905d60204009832105ba1674023806d1b0615fc9488c47004a0ccc0e9941f0aea15b42a8907d0ffe13dc222853722221c2c3be874502ba091c19483f70f560cac15493892129091e15682ab05c627fc50392590be2280a0aec53722221dfc0ec8387156e2c845918ae511ca0574314876f25da091c7c24387a2221df43a2838707ef11449768f8521ae38d21c3c353070e28dc514837f123d0e1e1cf82a7072e044c49e435392ea0a9c4d143338b66078c39584b5096e4d741a984370d5e175430e432b8656288426c8a1886570e7c15484d915750ca64ba82a913350b8e15682ab12ea282448b837f14010ad6839846320d905764a789bf16462b940e2811309b20ad209cc08106420e1c023862b0faa014c194805d061a1554067821723a2104c8c782e300a60ba440a84bf109214440ae4081864204e41998081252217140f7c12126764bac27081b9261a174c17041b985820cfc37a83dc81030ccc09c8321008e4a440dc804f05c248ec195808122fe0bc416c8e4f02e71bb40b940818afe3ec40c78a65105e39e47138f011ef605d404081ef052e261c4878537039208fa0dcd43b066604e4090832105ba04dc0dc803d05b217cc101918f096904dea1d92910642467402081370be6463c45c41b9866604e419080470afe0dd409082dd25d613841fb81b908050fde58e93031cf23fdc83093c486670ccc2e3813906660a0416e8d830642011c94884ef283e15d41fb816782ce1112277c05d22fe4fc439584b5096e13bc79c922c86670c84183805d02720e1c199917f27e2500421343338642017409c804706ea47dc2aa85c90a860b8e8bf93f082730c8409c82e30b8a16cc0ab866325d6210a171c2d5064204e410182dd05c6486425a42e38642080c0238523096622ac08e86ed25d60f741bb413985d20bac190838705ba011c1868d830c2a0b8c2e2827522ba04e458e42e39b060c841868387008e0dd48fb8555019e17248c785110e560b8c19980cf231e360c190919125224d7422242e380ba0f3c17184b685474b1c02e92c5019e)) (q (ReplayFast.packedGroup 6 0x4a44a1d80250f6a0a2c1428345048a029421081e900ae00cc0188e49005e385a019d2ed006622ba02bcea90412091c76f8e491c2e305c7908f2b1e0e306c0ed805701de097c0b683a10aae182c9678171106220dc075872d0ee21d449aa834f00fe161408b812d0eda0cb2123d1110ef6206483592cf2001082697688350f8e20647a292cf1e1507a60f48f2920ea401471b84fa83d34bb47a140a5848e3c940f48031806200d47044025863619ac02982090faa1a4c2388025048e3c94888877d0e8a07a47558e35014a0b543c19026848f4bb47a041e99e4e400c27d90728013020416e868f03d20bb417382ef001207ec00d827b19ba091a13dc1e901020b74347827a85bb00240f481fb008e3faca238007286d087e0ad821e85a711441b141e9808e006c040831b00122dbca0c828b05d60ba40f4868f0cd61ed4169804127d650ec2f98d8306b201b48c78f0105ba11441dc850f086249ac7ed8ff50bbe0d4c17185eb0e1e268216ece791fee144c7d042d388e22c74a1d805f00f6009416984511b9a4c0c246883e85a7124c97683b31e0a4ba477841e98012006c14582eb010219ac14382d28013020418d8315003600240f482dd0d0e055ca1d80410be642948ce800717360f948c782f508ea22da17ac2fb05ea061c7d842f58d3a1e2216ec009050f46740038fea84b304141c68a4f14e6416c53441e981020c5418d80090082055ca1d85f300da0d148c78258836f39c42318fde80130204335801b036e4b243478685222a0b4c00482d9062e0a1a004c2d3222a3ed40fc83331f82387c77a8e6d001207a2169d11505aa0ba47da849325da38547818f051de24ba48b241b7836e09ee1948184836f06dc040866b00363fac343827b0ed62c72143c1f90666387c77a8f9b06f63f0a13dc47106cd0026004878284b319dc53841b785d20b5417582e7010219ac73b81b6826f1bd437586908103006c040812128760b4c13d828b007e0b74151828b138650540c2805b024200fc62382ef03f60a1c023857f064204dca1886ed0dea198c36a8259215e134481f42dd8036020413d828b024250ec01f82a305b904e609c8c6885bb006c040827b0516061402d803f188e07ec14387b506424aa4270919b081109ee1698081008e0b7417a804104f50bd6a1d8121008e311c2f984f30c550b768ab87d5019e463a13dc08105ba0c44294915304f50b761698013008e020400d83210c560c1c0ee42d3a8760204090804700ba4674020807b0be6016c8c782d309e60c82169c57f11723faa0eec0530faa49f420281dd23a10a8e2f984f2848f3fdc73c8fb11fea389c2d08fe483df2a2c52f90b883bb45cc09cc49912c102060ab81ef0272091c0ab943b027201042f981dd0102011c27987d482730204173801b02720d6417a828482730774009808105ce011c3ea8311258a04e213dc48913e504e63ea857f027107be0ee943b02ae011c040827b008217cc0f78365067107be0f7827b83ba004c023857f0f1d091e1b2813683bb055ca1d8247008217cc0ee84f302ae04da123c1dd05d20bac17380470afe4f142288dcd04f612ca0eec08105ce006c0ee8359050a31a47f68efd1c46105c7e741dd83ba07be0208157287617cc62380470afe0ba416a82eb05ce011c279832105fa19ca0eec0470afe0ba417582e71f6a4f120dfc675215e27d2040c52906420204020805c810350ec9488f710d261bf444a405d8036102a02cc4532145006e02e801300b2006c34386850a8619141dc878e80370174009929102ae07bc02c801b0a8a001c02083b9188e4cec2d9808105d20bb423a83ab037d020600d804100ba151402c83b903de0df4623831b008e020413882dc8103055ca1d801b008217cc02e80130a8a0fe420d805906360ee41be81ef023611442e38c47000e19ac0238081156a0a0412881670c0e07741e08a3112f650441ad41dda6a610942ef82ad09a23c6c17b90488103006c020805d0a8a01641dc81ef06fa311c18d804704ea0b7200dc05906360174a1d929102ae011c00d803d0be6020429d93d703af1a4c19c408183de006c94881571002016402e801306560bb417482810b260b64040826b0b8a4cec12481be81030b8437e86f70756178c23586250c39006e02c831528764a440f7804703ba0b5c16a93190502075c0f781dd05ae0b5414085932522020402c831b062a01740098157008e01b400d826b258a17142e382c9066a152c0df83ab0c9e04c41bc8975156a12a419b8247069a0aac504401b85ae0b541408315002650ec12882d325de146432c918b05c20eac2ba801b095d07760f781dd00b201740238315054646e4009831b156a1c8c0e990e70d1e0c6c3c7868d0ec62ad219bca1b143e246c50b875d1415020602c831528764a440f78047066e0b5c16a9319050202040ebc53b0d164f5c0eb8490810307bc19b82d705aa0a04948931900b20c6c18a805d002650ec0ab8047023604c43c7868d09560e1c04083790782094455a4387a7c64b1490085ec866f016418d805d2876055c0f78047066e00fc1388c470be646e419cd18f15690cde02c831b062a01740f7804705f609d415191b906fa2ad2195c11b116d0ca602f8b1c84f7123458e405d80b2017434386851fd50176a1d815703de0164023805d007e151c13d82ed05ae) (ReplayFast.packedGroup 6 0x17c0c284b7090205a605f800705d2047c090828123d2149a0aec4b507e6305208acfb700271e1c77c4009801215849f4884d0bca15b4003831d00263faa02cc6f70dfa0b649f7401d82d23cca004d3e9000e171c02f80090a8600740c2831d00b2114436f40598c9a228497b8613093e0f3a004d3e9000e08d403c805f030a171c18e8313063201642418063017e2e6c99d801d0b6617143958feb0012079408881211cf60dbc3cc8f6f07da05fa004c0bf00120a9c08a864b040605740e1400980be01ec60a83ed01aa07bc402800880b3001c03c80bf00be061417481210502046c02c91e9024d016699580590dbd035601180d507e10d2e18e80068027004c426926b032501d6015807481b7036c5d4433988be1e1a19bc23703690a7e84e907307b2380206dd191053d035e41680d701b60f2a14fc29f28f614349c74229845208946da433582f205ec70543338d921b3436943318bfa3d2a196c22104850cae0bb817b1d390ca614f8f38862f188430e42ff9f723f0c22a8fbc82671464612813285ef0794109829d08f50bd616282fa85c70b1c98642dd85ba3ce214fd19128f6153c245829e85bb0c4c5d442d3886e1872104cde11fb5050616d820881b305041ca40d581aa0362160c46b05b2189215ac3c311510a9e106849e850f4234849845f20a909ee0ba8e4284db13f40ab4209867a0cec375939a81530d7c29b907280b302a402c845f0411016602c906a848f1bb4123425f961627341a68b5084b3277c26989d6848f1bd437e8114843b0bec24084bd0599083637a86fd0e020452104c45520b900e601c852484074bbc3568622806f00dc0168da4812b025437c42018b4a447423e41fd8b6a0cc20bec45f0d7605f20fbc3d31b5105f641a910b02f907be325844683d314fc85441dd8a7e4b420edc45507e9005e4da801683af011c2bf41bf81720e920d9c5310a49060e8478df907b2419a0b8c53f036905b607b935082af072487f4127824e21ca032c06523e5053629f9446827b033c2da412ba1fe0e54a048b68802f005c573834b16490296052820116220d2c570400980120f3a081c17702790296100834d068e2bc201dc0ff05f5006e5478a6b069a262a00bc9b5138100268ad8038800f011c0038017070605c40044007802e0024336805f1936325c1e98cad000e028200bc01b05da002400b866d0076006c06f84eb030622dc23a806300be001c6239479013302fc4f94017814a0024336804701320c6c00b40998036002433682e9014a037c275818302560e6c8ab86ed02060262095c1bf014b0024336812b00be0a9c0b6401b8036053418d81be803700240a680df07c60c6c00480bf0035016e01a863e80370024336801b00be001c7ed804700120374336805f003600ec62380df00b613ac0a6828725ae02f41fd841b00fe001c7f883ff1fea1a3433e80a5095e0c540d98157078e1a5c5424157808e01b41a28258814b129c25183b9014a14449f081570f6106fe004804702e319b400bc0bf002d05b600483290cd9006e00480bf029a0c6c0a6801b0d1e011c004866d002e0ca20abc4a70419006e00480470cda005c00d414d82ae05b40ea8009017e0534852800907fe011c2bf803b188e06fc0b8414d8012037c336805b00be4a4425b8467129a1bb437a839b20960d541fd84c9029905c6023817082db055c0ea81030012011c2bf866d00be04ac01d815701be311c0b680990dda0e6c173837913e50266004866d008e15fc02f803b00a61e3c25b84b501be13ac06e8c4705fe17d44f98379232e07f4287809882db02f4004412b801219b402f80470255055e00480bf2522002401d81d702da037c023866d002e311c02d80bd07f6076c27b86eb0dda4b5c1ff857f02ae0c8444a83dd029a13242338e791fb63fdc7f8846303dd076e25a80090cda017c06f803b188e4a44190935d04060b040a641d7808e0024336801702e315fc7f5416d801219b402f8047002e04ae2bf8b1c820702fc00440ff81fe040a04cc401083e026208bc21d0ae2118c20a40a5887e07da02ec39700ba0ad2040c05323a21f5203fc9a112d9005e02980170fa901ee60a92f90bc21e6202ec397209e118485940578e321b5a01fd0351c7605d475e40319c8205d4766402f8bc22ca2012c5170a1e12b200dc05f286d002600d804701020c6c00480130256009433e868d0d0e1a3c02e80411b064a44a1d807b0be6016c0958b9b2676463c2d6802f00a6013c3da826d0b2e101c01f89c30d72179402b8031238a0b4a018c0310bbd015e5a68a27055a2c2a01fc6f708ce0ed426686250c9e2582018c363055a0b8c5a6402f97362ca417087d50f6a09b401f8139080d0096040831b0012006c01282ef05d60b6c14580530062011c00981dc804b0024040831b0036011c012803d05d20bb41458053005d0096004801301020c6c00d8047004a114402e800700820eac948943b13860ee462385dd0a1e1ae43ea403f88520b842c84025808e020418d80090256004c012803f00ae001c1d5943b0be6463c023929128761a4c55a4057804a00fc0238081063600240098c470f1e50b4170848300670e7ca074025808e020418d80090256004c012800700820eac948943b0be6075a018c047008200be3ea801700f50096004801301020c54335801b008e)))) (q (q (q (ReplayFast.packedGroup 6 0x48e52a81231541098e1398dec829f3cdc1cf909a82472ddc5384105829e048c023819f0846041425283c2829f2a145348989072629f2082c047020a053c49483bd1259067e55284231505053e023819f071e1edc3fc81051246481c4964105820a053a091c047098e098c54b8a831496048c52c43c3808e2a2c5398a5712662a9c32981c90c5a2f12139c31d10124e0a0d8c05927d20bec4298243068a0c6418e8313036248640ff81a28363090c18c81ff068a0c7418981a324a2074c3b180e90dd606c442b40d9833e30040e4871501b2294a131c19f071e300427e8a94829f067c1318c01131a053c548419f94e629a40cf8a6c84c70e3c0e48c010f76290c6268a7a84631bdc13991d083c3293453b82ab154d054e4448a7281934e9c38986b514a101660f0823101ca016413e854706260c7418c82e705ae179c131811d07fe0b8492883eb008e0ff43cc81532756011c06483b682a751041ba84ba81930e5c0e2921714ca20bc3898347147a293c52d8a6914de03240a9426381ca016413e823106320ffc9d5805d0755016607281e105ce0c4c18e831903ea0b5c92883cb04c60f1c22883cf0a960fec1e18fb109963fd4233805887870edc029925107d6011c1fd83970f321b6c03e8419061205e41e1407d838a29245398a57154a298c553807d15010f3e9d5811d24a20fac02383970db6485c417834707810f1e07282e703ea0b5c92883cb04c6270c1e343cb83ea08c406782e10f621bdc9ac43c785ae07d418c82e701ca08c405e925106764eac8dc804707560edc1cb83c702260c2441743c79d3a409c23290488787504c84a4397872e261a1d5c04707550f064638a76876f011c3c94347855626041a38a3a8763142428085a68757014c5358a8b05c20aac520432da4a20cb2114c2291b7d0ea62da840d091d0e961ac825705010e869928008873f105c83f439b9516108c53c4081808e02021cbd29b13250e3690f8a8a870f29442118a5680d3078c034802286af2a8c26c899082d304840b4419183220d5c914438594d226241a38a5c8347295453881a315410e0e0b584a286f710b4839852f20e1016602c8f7b0f1a3e821a0d0e306810de61ea8eae86d729c445a8aa286cf05fc25f436380120a121afc4571fd50d6e2998f0086a32b7c2118ad8869f3a5c6ee903b1e2a40c481a9039005218fa1a0c3690a490cd60bb84de864f007c21c8290862f293c4938a750bd229da01cc65f00710c0e22f84531fcd046e7108fcd1ce2046c7ec41eb83d637f2171c5bf00110b7e00f82df04d50b4e7f184591fe5070e35e81c2856b1c7436b41679ee2059a14dc5e1056906c60d8829a85830c4c00342bd83ce0af2150c04711c50a1e023890c84ff011c4424259808e23ea120c04710dd083602388ac80d71d8410c400d801a01aa101c5d1068107be0f38384838714bc30741b784b227320cacaa31536135c4c8401d850e0072061c0c326a106169da93c081db0a9440b81b1230500fe076803e82ff164c9e7922882eb0c9c2e986dc82d71bb410641698b1e0d020aec7d7083617841e741399c3a39ac7d38faf02d63eaa098c1b71fb1046e0b58fd481eb3f7c35f8fd881db0cd41ad40d5887221da054cecd215a117485040599f463f9c7be80f51fa500269f48009005f09040034009a7d2001c05f805905d6048416d82f127d20d2c2a1823b0012171c140859326764bac8f4852702124bdc30b843d0a4a00bc222405f82ea38f202cd3e900120d2c05480d500b209d49f482352371016605486ef27d20d2c0048059018650543ab84b70f1d0166054870527d208ec02c812100ee037c02f813905f50166054858d06320c4c9f4834b047600242e385c500b2035417d82810bc6094450982cd026206540524059869608ec01e805901ab064c58e405982421bdc37e85d300b2114416086de8153046c18c831327d20d2c11a823b0446002406a834504fe09d4150878f1652100c0ae8451090203b40888b1d0ffe239c05481ed0efa1d443a2816902fe0aac21188da82ff235c4718f4d10dd05a63ff878702fe3afc15b8e3281db4cec59485b30b8a03b425a88ab231e1bb4065856b06d505769758b29096e12cc3b1918f11521bb406584a3088a110430e8b1d11ce0174467886b1e9a237206ac0bf01aa046c9f4823b05f604842d985c506320c4c1a582350012171c140807905c201dc975815d058a12d4395820d094505760e98139231e032c17185f28273027c06e8581011203fa08dd3e9069608d411d8009007a0ba409080d5023605a4259812911520c5a076c8a905a503563c78009a7d2002405f93c70805017e057887a80134fa4004805f0b8e03b4343815d01aa129445083f3079903569f4868702ba12542468007046a0b8403c805f030a12dc23b80bf2676100c17582db02420a0408480d5027105fe71d8f35052e3e3a076d3e90012001c11a82e100f2088c02f8185063a0574242848d092a02fc0bf941f231e4cec73d80cb0be603b443b8281261a0c8c1638139038607bc18187871e9507be10181ef1e461e6c78342038f0e3cf43cd8f0c8387070c10183039e56414c71c80a90605080e1af83b1203e3d2c1a890a68387070c79381ef815207b43ba80eb069e38a41818ffe83870d7c22c8f3d1c7e0c0c841417fa7d2001c18e815d091a) (ReplayFast.packedGroup 6 0x40e11c8f59052a3c4411383f907f6040a063c0c71f45040e71590210fe6406a063c2391eb20a547888225018e1e1c80340c79d1e00bc11c8f59052a3c44112900f1bae040c80582b11c560ffc8108587018d0ac623c87450efa4af2081c2391eb20a54788822507f638ac1fc9021268e1df41fd8e2b0206406a11cd01f0472401c29f81a1202d08e61588239000d0ac66eb83d9201d0abe1ec9006852f150411e855d12850a56807901f047a05a46eb83d9200e0f5c80490170d1e45ba0b4c23b000d023e11d80168103014c00380e507fa0ffc040859324f61ce406787e905c1020600380e5232e203c92883750102023c14a81691b71023e029808123a20744047429583aa27ca131c1f5000d092e2e98dee84933d84190423785fe0c0c169418d86da04ba0c4c18905d20632018c18f006204ba0d9c71b0a7a1b242d585f70afa06ca114c6db24ee516a109c2291ea504be487812f1321083630580ef100d05161568394825f2eac4ca812f1316084c4c6814508da07544c34145808e2eac11b8994825f05144c08213131a04bc106804713260df44ca8713049233c421193090fcd09261d6898907762ca20a2c1d5130e0724109898d008e264c0a28973055a055c3db8759041f04bca11414583aa261c0e48213131a04bc10682e1041e07fc4c18657254e1e943fe875b1e3e05145cf89888427084c1028994846f08dc4c98713041a0922109c213041a011c4c98713046e09264c38397055a25cc17081ff041e43b44c1423793260c644b982a90a522602109d219132e084c4c5821d894a018a109c1d5130e1c540e483950f6e210414a420d8dde1d8c4c841f9863208d40d8c04700a60b8405541a7800e03920cfc00701d105a62db8738826702fc099413784ea12fa06cc0d9095d047e1c683b702260e5a08bc0a10f0e0212083c53d0db1041603c85f30a4e02448c7409d88a60ac200ec4350d4a439c37a841080370c3410d4017863a005c00d809d0039036606782e10532059a04ec0e507fa14ec05e80b127d20ba42f38799013a092c06c80e522fa12dca2b409d8242039402193d5008e047c2f986b728c5007600d801701ca49449f4823705da0c4c17482d9063202741f580e527d2088c02382af1a76041408381dd096e0072083c04727d2039409080bd0162010c9ea8451023e1b6c2f986b7030e15dc29f8168820b048407280bd01624f54085804703a648648fe8125280e049c0ee8c8d0b2a0e5c1db83ab105e07141a38316813b033c17082490f6101560238055105d006e072801700360bb41ff83fd017a090c04e824b0626214412191470426434c9c183cd28ad027617683ff0162010c121811f00d237b202ac38508463cdc71e82971f21006e07283190036005c17682e900aa02749c18182813b02fc05e80a90aa5015612180bd016202fc021811f0db601a4082401b802e010c05881d301d2033415e93d524a2451c8fe9219017a02fc085831305d20bb4196812107520cec286812700364b449d5401b808e0e5c1db838d038a01f418b83470831005e18e801b00aa005c04e80e481b3011c29d9219063d027611b80470a7602fc0c282e124f649441ff823d06260c6417d809d22ee4bbc1668117075648649f9409d8a76011c18f401781ca006c11e805505f60c6400b89e3024208dc1118047055e036404e921305c234ec00e409d808e0abc0f980b90a7e4fec39793d50aee0b8423f855d10ea34ec08394070139036602380bd017202c44f18121096e12d422886db0a56036409b818702d302ac0fc4137817a027c4f180cf05c21ec402985f506d5036629f84670aee15743fb4017847a0c4c03191fd03a604944f1912d27aa0bec05c80e9019a07bc96d81210be6041c00b87630dda128c10e84b2802f47f40e981250172048407485f305f6041c4f1912d27aa03340f79157243202f404f853f07f61cbc0d3804d0ec6114438580d9008e0e5c1db807d026e005c27186b5070904de111834f033e108c09b8a68806305a494c803082d33a647178177207904ce068926b00b1015618c831d27d2006c023887900aa0392091c88b0f0e3e6c4468fc2815729c40558a9e80ab006c9ea925102d202e405893e9068a08dc11e8223008e10cc0918133236e10041708735003b007436186c51b6e478402a889c8267486425b84b5090210e424686b08247011c05e9219122614fc1fd872f0aee51048cf855d129a128423f8133024505a69f48169036107f644d82ab041906c618980bd1226068e1a2812282d3006c9f4914703a64f5492880bd06ee0b5402382af03fa0d0c3758762826f22947a68776819304848d881370f4e1e02054c3ff0db50166048924c8037039400d81b105aa486436d83ff04c6060a00dc1b105aa006c05e87e48037039402c831903620324031816927d20e3c00d80b90162068c1ab80a8871f02e4058847f0347041ca018069048505a60d882d5019240fa086c375097e05a2064c0590192090c0ff93e906320c741898187034504160c387fa8193039405c809f00b2090c0ff93d524a24fa40d882d503ce0c6418e8313008e074c8a3832d01d2043494b82dd0ace0dd42f981ef020e128c3b186eb099a032406cc0d90209032602383b7072e01f420c84e50192138a0a7c14f1c790366023839d01b21392139c5450011)) (q (ReplayFast.packedGroup 6 0x540f28389019e081c04883ff007602d4897925107fa02e4869805702520b840e6879e80af07942c9813b040e1a8c00f8389022e0a7440a805704060c8205ac389022e005a01dc00701be1954293887b038204d408083c4802b007c02a85c7071204dc2c981e5238603940d38223002a0974933803b14c23ea436586cf0fe210a440b813b0b5e08cc2a284510229005600f8055022e17040d381e501ca149c2e3844900ee01e4975933b019e0e242c9813b002a19ec40182f702520b4496080d8802b1a8c1c485e5016a2054267801480ab007c09b80d704ea09dc89380090a8a0fe402a8cdd21a600ec08d40f980fa028c93540d7897e151406b82070fbd035e25f854506ea164c39c85d7003e045c0f2825d06464eac58e80070a4e035c9818223090a0b1c07c401fa4f6058400f84bf0e6a15142014139805e039201cc00727d1007e93d80e5069649ec139800907f207940728cdd0772007c37586f711561e6401c401f84e6002493d81610b26039466e813704ea01541fc85d7022e069c0f280e517360bec18c816304d6007c082813b0e5610a40c98ae30271058e0f28257111d05862e3816302c2170490c84b50b26099c948802f245249ec09b81e5046a0d740bf82d90592149414d807d0109058e91481170d460d7402b4161a4f6039209dc16b0cb612d209bc5fb0b26087c93d92af04ea0ae491441178a8604ec1728593097e04dc003807703ca00241fc92d717aa2e6c9758063022e01ec373849e822f00bca058161022e423a09dc5430b26079409d863b0a4904ee2e385430a321b3436485d5025206b416d8366826f042c0d68543097e2ba431d82db009e109c076817e8253033c0b3410b84ee0392054c6a3102e166203fc64f0f3101f6059804700831ba454f403b800e0c641a580b3000e08d40d880770076045c017806d008e01fc57e94090bbe2c747f58487079a123425b810b287e0dd201dc03b07721454020811701aa011c08b80a90cba19a403f806d000e0c6403e85de815300ec1dc850d26d6045c1a5813680fb2bf43c8835080770d2c05988a70582001c18c8007046a01dc08b803b008e010406a813725ea0b8403f811d06a62bf411d80b3005e177c0948127004610e419392d70276037c03e83451e9a0d4203ec3ff0bbe0bec05481ef0e0601f41a684188277011c99d887701560632094c0470bbe001c11a8077022e00ec02080d5026e4bd4170811d06a602cc0948163069a04ec3814163808e045c059803b000e047403b804101aa04dc1e692f5046a0b840948afd0bbe01fc1a9802f02760dd420c8f4d14ad04ee02380b10166512c1fc852102fe0b64055836c825301fc1a981c50345035643092ea8077011c1da80410166045c03f86690cba199457e81290bbe001c03b803b068a0b540fc811d02d604ec9a081630d560984011852b01a907e67a688d28077001c11d81170cca01dc023936b0e0201040598121023a0d4c12d81f901be03740588023049600ea0fcc00700ee048412d81f906d9096e23a846f024e0aec24e424b808211cc5ea851a82cb1fb4151413b8dea1bb42d88dba826f253425040b38696001c11a823b055e01e405f92eb022e04dc25b83b90e9e1434287936b09421bf417080b30d7104de0368117000e01e416082af04760af403b8047017e0ed409d831905121cac01c8bd5086a11bc162896105f604dc2034039876a001c03b80bf25d60ac423a80390a32147c9b583828073001c1448235047602fc975933b1736092c2938165074a02cc12d86af02d600e41c1424b803e21dc08482c7261a092c170413b817e4bac99d8281050a0fe406a813a857b011c05f92eb00fe145409088d31cf6432c1a2812d077e2bf49c383650bbd0ac624f849d0aca0f32157c0bf05c6102a08bc04700da01fc63b8129022e0d2c57e41178bbe072408b41298632001a08bd40921f102d6935856924f9028676180b501423ab205aced31d863b6c0178db10a7e011c34785770aba0f5c75a40ad8446001a050c3d91b6200bc76d409d831e0632042c03f025d0036091809f0252028417882af05da02140068cb50672329a006c2e9001a0bb404f8129055e045c2288005096e1a3c6bf400d82520284157809f05da02141788121135a0c043be87c903fe06f40218117013a114422f8d65000a03f499584b7095e02b405a834b00190abe1768223000e0d82094c12903e306f40d5819e8253048c18e800508ea12da091c6f303e103e611b812280ab11d401e812901f24dbc45b83b90a1e1d3c4e191bf063a4e0c18c82c103a6015406e816d0de613da02ac1d32432278c1118047283e463c8aa812f0b6a0cec02a841900fa24ca0d9c54303660cca123c53b06ea091c2bb4295819e067a123c6890cf2218a11cc5350c6908b60e281c7124d006e37a86ed0baa006a113c07303921c5c1168144844b1e3c9b5818282c3091c24d410f8b7e4292081c54908e61cba051c235000d01d603a80a2818f157429e9314814737147c48f8d008e0f641eb8f811f1615bc7c34075805e3e32028d01f005e375c80782af00a246fc80b4051a01e031c22880511bae4b2c8038161202e4c441e9900880a3403c157901b1d1e040c80583a304723d6402882951e22089c0638451006a076496e8e2b010605dc051873d0e7e1cb439d810f00e9) (ReplayFast.packedGroup 6 0xb9c000802702d2021c04580d900be027c1bd8465220a1f1c3e28819103a00dc7fe805d203900de88287c710321f2c3a987c101d61194077860b26aa4d9401b92cf0a0a08e4823870d038a1aec774815502a1017e6d083d900be40da01bc465006d022e043800105ce270c2288093010e009c00082e705ae0bbc1fd8105011605e48248ffd208e106407b902e81173fc480c90b3210e42c405085ef0c16161c0454105a06e05e484a40f78b0e1aec305808a81b303640008179010e41b206cc08702d20b9c90b40a1a08a42cc35e90b08127024c0bc81771c61024e13d9044810f03dc11e8541017e44d202ec6bd0a5e12c201bc53501de182c105402780ba009c11d9434804f0bbc01b802680bb09f40fa81a6807f4eac37f8c8c806f203c0474003808e047a000c2ed000200dc0018ed8806f05a400182e705da009c0fa803713860ffca0a8e131daa0cac097403780060bb46d68ebe8007000c11e8027a32e069a001c2ed00023b4400182970d1e00bc11e800105da15fc013803707ae36bc0878da6806f3acc0878e9e804f3b040878ea280070a5c01782ed00060f641bc400383ee36aa000c001075e000c2ce840a8003000417680031c1e0bb400080031c120bbc0508e051c22382c2f781db10fe3832000c02700060bbc17680a1006e1af429782e700ba114431a883710661d1440e803f0b4a17bc1b68000807f00fc000405d93860bb475582ed00ba00bc6d382971d3e0f5c751405d85da0174753823b04c6429202ec00301c9009e00182ef05da028401b86bd0a5e0b5c283860b0c12381c74385a710421d143e4805d22ca39fc2a68e8908ce0ee46d18e8b02f6009a02ec2ef05da028416b860b08a201744e18e7e80bb141c17782ed014214bc01b86bd05ae000c3058e070b4e20843e480871d15011635e852f0b12302c40d90db01d60362001c00305de0bb405080370d7a167417386db008a09bc082805d0b0e167473785ff01263ada02ec045020a09bc173859d05de1b6c17680a1006e1af416b805d0c1639a42ff8e85012717bc553405d85de0bb4050852f006e1af42d3881f1032011408282e70b3a1b6c137863501260172082c23d2271024e3c585ff154e0c2473c404585de000c17680a1006e0b5c02284511386024a06cc60b049d024e35e852f012603640ac83251cfe117c74540d99d42117c75c40939cca117c72e404585ce167417786db00060bb405080370d7a0b5c06c8045012604142d28e591d063a1440d90db0f9a357c3cb8c591ca20a342078f391d01041635e860b0f1a022c2c38e5e81270bbc17680a1006e1af42ce81f5047a17fc553404581b217bc730878d1d09000e04982ef05da028416b83fb00063a2c73f845f0209000e17783fb008a0bb4001805d047a02fc89e400387f6024c001410585de0bb405082d700063a347458e7f1d0a08f489c802f1cd239646d185ef0b1200b40be400385de0bb405080370d7a14bc305878d0c6a20c4419881d0b4a0ec42d38503020a3b547338eab0ed209bc0018ba2820b08f489c8e570bde398206cc0d91cd1022e297859f0c6900de07b82e705da022c74a816905de028416b8e7d0c160fec74880370ed23a6a045c2ed05ce03dc17780a10a5e161c08281f503f609bc7358e5b01163a5c2f785a31036436c3e6824d18b20a3c2078e5306523a4a082c2ed05ce03dc0228105227a3a72082c2e705da08f474e40f782d20392070c469096d03663c68e5681af1c8489092e2819300bc73c408183f60202062c00d10f502ee14a91ba816b07240a240b38e4a43c200ec4a5003902a60af8380812f16e41394015808e0052048c2eb028102160e5866e81033dc40ba407b87da1e6202bc0bf003f011c00f828a807707d402380bb28420dbc00fc281002b007c00a8062803f00ec03d84bf00ae045c00f8007046a061417082f324f61cd40bf91790f3201f416c8084803f007c1ae922880f700ec00a85450a1a015c0178593027a001c03b878f044a08d409986e51105015e02b807b0102025c95880908103005408b803b097e01ec04080c915d2005c2c9813d247611242948249034a03a2048c03b097e045c03d817315d2005c00a80810192179c2c9813d012202a491d84490a52092419081a51e3a1a8407040a9802a045c01d84bf00f602040648ae9002e02c404b819104922982048c01500f640fc040c03b15d2045c00b84bf0bce020424881b50151020601d8ae9022e005c2bf407b8076015c33384be80af00ec5748015022e15142e0808123c100ee0858007062609dc975800700ee01e42e285c704ea09c400a81170b26028c00483f9077200ec1a583b9005e0794395805708fe0a9c093807b266202cc847405788de0bd201dc079005e07940b2914f2312470c37686eb0dde0c9c0c582de803f001c11a80c4802b007c0678015284a00ec00a81d3003e033c1c4811703ca12fc2a28763231e451c0cf81050e46081c05c815f020203dc0e0848101aa12ca01dd219002b024402b80e5040e1a8c00f80cf002a171c02982a5071202d401d86a0816b007c02b80b48123015c00a801f0712045c0408277224d020600b808080af001c00a801f019e079402b85e300a609dc1299155001209cc2938cdd059617e202bc01f00ab033c05182a48077181488c401580aa170400f8055022e))) (q (q (ReplayFast.packedGroup 6 0x452039c0f11b9e01cc282415785820d2c036800706320024550893114e21e4452a41558a76036207fc52701ba03fa0a8c4a92381053628b850f01b1017e0839219096e017a0a4c6bb10160cd2062c4d50189047e8488f330386424a06bc11f25ba053406b831d02920c7434780bf024a3f5a0a6c14d0a7e011c18e93b2829b011c9f64149808e05342bf837d0e61051681c86bb2069050e0a1842312e22c8c5b68c0116bd050e4ad8b09168a300459b40d78002050c017821304460ffc29f855f2152035c0b84143817e088c96e83fb023e0df402393ed0f32010209ac55d01c5049609281d5008e04d40038047228e1f52085c10b046208620a0d0970d7a426209ec01523a100d601a87f50efa1d443ba87eb033a065c26b9100827702f41b98148826f07f408840e781ca039c068807c8237046c188804702360c4c09ad39513e5046e08d812593e6011c54f82ad055229c42948a46823724c408981c500a629540238319063a02ac55082e103fe221a071c53d0d0603660238576803b007437686eb01b102d690c84b6814b474400b821a8067015c08d838b014a011c019813512722b0c0ab8ac103a61ee441480b50bb62af406880bf000e038a02bc0b5024a0dc40008056824b02d406780a5000e4fe409a811b0aea04941c58047169a257c12f82ad23aa1ee441482ad044e176c0ff926b165504d605a80a51402033ca128a268263008c22183ee824b07244af40b5808e046c052812514822a2c4f7892b0e2e02d43db87b90eb21f443c288290262176c0398a79045e49f41dd83db2722050a098c04715161c5c49580b50f6e1d640e4820f150e2a24102823f1519049654582ad13dd02be0008242814b029409281111512451c051914700ee033c8c781d305c21b9477786fd0dde043c873831d09650296092811b071604c41a282cf019e00ec0fa80a5003e02bc09a806f002d04d6323863b0bb104c608d81250aea0c7401d838b12260c4c0238b4d283a1edc4208b4f0b762b6a094c1f5003d049618e811b0716011c5628ac312720494136838d0e2e07249f4806d07be04a2092cac5024a04a61898aaa824b011c5618ac124322b1c2118abd1272046c0e48b770f220d3403691431339047e023802f002e15fa08dc11f02360c6c5598a6b063a001c05f912682470d6413c411f823e14a418c804715861c4c003928d158e2b048ab91fd06220d5455e8aab155e139c2e78e4a811f02fc047411f8cd60be40238ab3161a033c389811f06262b4c77493a7108a07fc414926b05c22bfc2e584230fc62c2ca1283aa823f0be40238a190afe01cc08f84b71bf20b04190411f83a60a5208dcb0f0a522b1208cc6d10242046202fc2ef00be171c5b740f788ce03da002c005048d046600281b2802f001400b4117800a05b2032c00500c903fe00280fe810b0014042410f800a08aa085c0050a710416002885480cf00140334101800a1eba07bc0050d650236002808c81eb001411040f3800a4a5a077c005020103ae00281c081b349e421a830a818b423484290ab1e7e18347f440a180223ebc7d284c51de502560db929f07322d22047c0010515022e23992268113001404a826a810f04bc46183c081070314003407b9be6066c159862700a101be0028121018a037406f852701fe014202fd24b05d600c202ec005091a0a4a02dc223000e00046dc405180020bea008c01100ae3a74008802f1b4a15040288e91008e0f54749855d03ea15ea028c0471d3a01440a68e93005e36941eb8e9680a30044028825480233a5c73580111d3a011c029802f027236941fd83d70f323a4c02081d30249014602883ff02723a72028ce9700233a441ec8e9d005e3692007ce211ce23f6429b805b0f964d0c7db80111fba0fe408d800f08ce3f5a008c6bb00a1003e4e18ef91ce2189c2a283ff0e9e0ee471083f9001e00447ec81311b9e3f3408d81770106016c3ee805d0a0e181c1f484b90899017641c83a30a6e189c01a81d90c6a18cc07a866b1f5201742c1858b1eee09d41348323065e3e740778bcf21f601bc994405d800a1f741f484b9089a3f6c30f861b085607ca02dc7530e8e0ada028c5370c4e444c8f3877b0a0e20640988634806f182422e80f109fd009e03d83ed0f3900360478005800a009c0de81ab0246039c1ff800d01d207c41118705006e18dc03e4037806e009c233847308a200046158d4f1a9235445f2805b1a8100de0de81ab033e1bcc0d5800509ee4e0a013cb9b013e009a014c2e30515009e00680890003021c0b482ef00be3804177805f010e4274000802905ae0bbc02f805101de017401b8087004e0b9c8399049216a270c22881190e9a20747fb93df0b4a1b04859405f80ba00dc0438169004e000417382d705de017c838901d208e36446ff90cf138603bc014845102321d243a680eb0e824d941928f9707ce391400b913680bf0174043816905ce0b5c297805f1bca37546f88ddf1386182c35e84510c6a20cc40e8dd30bde443202fc08700ba000402f845108c6270c836405f800200a4297805d006e021c01382e705ae0bbc02f820d0d76028202fc0290a5e400c7fe86bd01e6404443f901480bb00dc043816900020b5c02e91050f961d4c3df8dd507b2403202ec2ef010e0ebc0b4829e806f021c0b482ef01160a7c17682ef05ae) (ReplayFast.packedGroup 6 0x2e405894070046200c08492190b510046012828480133cdc84e9089006a4252002c047000a00fc00b80430012000412183ff002a0c4c06d8028800b00241ff800502ad002600a8005007e04e407292eb267608ec00880970012007c1fc8521063a00ec17482eb05aa004c007908f10e20e4429340138036244c0728079219614841d78235237201dc03680e700fa06a43cc841b03260a641dd807f11be027c3db87d107b50046072801b0022003c00a803f046a46e400280aa80230394002807d02ae15141fc85e70f31001600981d32432006c00a803f04461d8c5d584f50dde04f4002854507fe0fe441d841d004208ec03c802f046a33741dc821d0022007c16a87bd0222012447380670556236c211933c80cf0a1c12c827f05422ff412040498772114466e844f01923fc495e877d0ea21d1415b8e26802300140e984f50a8a00841ff933b25ae00bc3b1883b0dd6004c90c801b002a215c08680870021008600281d309ea2eac90c803f002e4fa42399322800b00fc3b186ef03a613d45d580132432006c00a800906ea001403383fd083a01ec00b854305d64c8c16d8049043a021c010407ba6d600a2033c1d309ea4864004800506ea507c99d80670051004e01f80bd269a0bc400b82e9002501860f58ff0807f011c01f80070741015e2ef874306a500fe0d383ff024a001c023803e806f08640308036808708f4342804705d6015c02183ff003d015e0048685008500a658e8ded069600a4023805500124722014c0471bda001c0c9823b0ffe02b400d8b290052002405a8137013a078402b870d0626055c3b1807b08a204743c3812f20ae08b49438386813b48640ab40299bda1e3c003823b0ffe4724014842f003602d4056806d0f0e114425b807b24321d5c0f08057013a000c3868146813b0784316805680f71e3c25980070326011c37686eb0e3a1ca42788079165201dc03d840b231e100c00480cb28aa148c098407b81ba02c405f8137021d010e0a681190e7100f62258086803b2a7c499801d152a00a40ea8a7318022eac552401d92662a7c00d801d007a1294982403d94e6072400e9245154e00a4545803d154a18b4338403d82a2007609781c5007a2a9c03d8a7302a600741bf8a8a803b2a7c00e802924621eec3e98042803b007454e407b953e00f4553812f06220c6c52b8aa5223613e4545403da4322a7a014c02906260492014c125063a2a7c04e9245025e03fc8ab8a73038e1c7452b8aa50e2a03ec3518933025a0414545814b02263d7c44386270eaa1d6c0ff86d50f42211c6f9807b056600a401e833c820b192415a40fb953e027492280ff22ae29cc41780fa81ff04949d6834501f7295c092831d21c22a9204eca9f01fe073c0928933063a2a9404e8a7314ae01547a6834501f6056c8ba92cd07d503fe52b812512660c74552809d14e6054c7a640fb871620bc531813b06922a9a01cc039024903c60a2903a81db035c6f1403588aa00d2016c02d000d02d602a83b6803b129400e409f871604aa024c1210681010e26b8bf323da0e4c2ce83e1013e101a010c3c9004100f62c9934f04c900a602980290bba03ec0764029807a0124025804305d200a201ec125007a02ce1788016813b0c640924093a8263fc2039c6a314c1015e5528a7500e61d2a02ac073243201cc09d812f024a0a3402a80170c92046c02b4085a4ce0102039c529024a015400b8627013a0214029809305c207fc023807301662a82042c05305c2028c294809d01ca027c04989350ca6011c499805323a2091409282e1042207fc0678f71016a021449692a70f4220f41d340b5924e24dc097839d045a4e7c3db87bb0f661e8c3b387a9254e0c14915892d033224940c084d909ae24ac2fa892e80ab014c02a40b380a615e2049c05305c2028c049409d863a0492049d14700a6049409f8a5480e74a743d0883d274e066c539401b8002006c05f8365003d006e18d81d503a2011c18c83110a52001c092857f13e63fac6dc8ba9020a006c0d7894d254900b60f3802c80bf1e6403e40379e723d5c20f402d81be02c407f402b85160272008c185002204f40c7809d01260e5a009c1210ca24ac2007cfd70002003c7ef815f001e3f7c343801308d23f6c02392dd00bd003e009802b08ce00ac77c8fdb1fb200b4738846325ba003a015c02d1ce23f64231802b04460452016cfdb237e004c23581590d1e12cc2468c8c8057004c7ed868f0056157424683c9096a15fc0aa80b2805705647ed8013191a119c96e80e4802700040ac803700563f7c2398451005a0824009402d806e00ac7ef8473026a03c2015c03702b200b40008ef9005611d473887f504460824109868f03d100ae000802d1faa18247ed8fd902b2373c77c8fb700560afc3b4821302c23f72016cfd50c1200dc22887750ef61fac01684751ce23f6489f8fcd07f60fe471081491fb900b63be87c9006e11440ac8dcf1f6e00b429a83b2806f3f5405a8fdf00023be429b81631ce201cc3ba877b0fd6206401b407382c639c40008ef9016a3f7c0ac87f504460824109868f03d201ca0b1cfdb000202d47ea8fdf237e3edc22c849682c314ec0d040b58d0e3f6c07180b51141057e0ac8fdb026a32320acc02f1fb5004e7db8001002503c60178c8c80e73f547ef80011f6e00bc0398fb708b6)) (q (ReplayFast.packedGroup 6 0x1ec2013c00903ad006600380bf0036002400083210046049417582e905aa0bf4023857f000a000c945833100c23e8473c860b109e4d52004c007017e04940038003005e00ac01382d5000e008c0178315024a00043358011000a002c001804700b64a2c1ad83311f42430400481df0c1600a41fd80610d7618c440c8703062a430401480b103c60004092800506b6000c0278719020208a48cf86910216029400c855101ee05bc28585890b0e01d2013c0070046006c0088005004e00b40398788805f004c34386450c861cbc00e402d803600440038023030e009a015c68f01ae4782013c315024a000400181bb1f624304009868f01d9008e00380110131007600181828023486400d800301ca00443b186eb0dda074c1f18063000649448fe914701d20334000802328f6007400b8021062603d445084731bd9007600180e9019a001492893d50016011c19080bb1782019428b833f01120a0c01e90b90039008e00193d502420094190830f058606fa008c7630dd61bb40e983e30006000407293d5228e03a404680cd0022009445140118006010c001925101ca02fc0358376801f000c9f4400d800649fa003c0e50007000c0118005080d000e0078023000e000c0068235000a05a4008859b0136010435c857500f9008e05f8002801f000c05f800302d20014300400380060014000802d006e003c175802a801f000c007802300fa0344016800700ee01e4013808b17aa0fec058841b02ba1b9c17581210521009e001800f004601f406880df006200b4002802f008e00a47f5805d003a009c04980bd0329008e016802305e200d2011c031005a006c0038235000a00bc02380d124d6507c2b98059017a0bac0908527003a008c20c4035807600e401a403b805a001c03c803a807300b40038079017a00e401dc08b00c500e601682eb005a000c0028001000e088c05880dd03a600c400d81210a4e03bc20080a10d2a02440434031a43200c201bc2f1005900c60168003005e3b947f5402d8006003c002803100720fec0169219236e017a016c03b0006003c0178005006200e4023801d01260fec01b80bd005a037c00d800700a24d0442e819509ee108c37586ef10ae1e6444f86548077000c007802f000a00c401c8047003a024c05e812f07f602c406e80df000e01e400d823503ca04cc999807d0caa476c90c8bab01d60354211814309ae29f201cd2eb267600e407980470006003c018803b076a0e6c00e80e72432006c0c4812f084629a4542837f125100ee023801d0006003c01c80e70062001401783b900c611d401d934d025d00e60188003001e001401780470396007409780391fd600ee23a91cf012500e60e98003000e00bc9c18fea806f001c0588036806300d400380b1006200de174806e806300c401a80050802037406f800700ee00bc240848301de01c428e9303005100c601a80dd0fc2037c0018001005e045c73b93c4804702a4043401f80063ec2005c003001d002693e80368007000c02a80cf00220024072918f01f1002601880038006069c004812900060024072800502d22b3a004c01b008e007400180e5027200240028169014638f49b0803f0eea436c84d8f6d029e002c39a8f908013011c00e84230156507c9df4003817e04940018021000602fc004812505ba02ba004c003017e011c00e812500520ffc8578103002d000e05e80bf025e006c05a80df01ba00bc092807700f204dc023801d00a600e40588023010603bc002816906124d8400181130f0e10bc1fd804d0fae29149df8423003e1924004401f803e135c84a4039844600e2018c0bf00a900960128242802302fc0728005005e426c0178011000200ec0188e3d1e6e42543f98ebe80234fa400381f5000e02fc01783af008e0124002823506c650a4008809b278e0b8435c4049875e00a2022c12304a24a0405b836901520202021c2eb002d010693586b880630ba4018804b0076492c02184750e9e0124020803100760ba402184751386011402491bf1e6e019c41d852d237e42540bd92de80cf46fc71e40458092010c23a924b0096270c41d85110a5a1d3c1fd8045213e437484b908100ce3e4c0f687750ef61f3440c8c6509b612e48c9908a80cf010c02584750e9e425c4e190dd2496427c1fd804910761444287852d03da1dec40c84db00da422a022c04307f611d49258049138620ec288850f0a5a46fc0338f3b07f63cbc79a90e5103e20640228eed00f63cc422a84c080f70fec23a806d81fa464c8ed80c323ad011602282d91e11019e23e8779103a169c2c3907e8093010c23a804b13861d3c8df8f15009240e420c82008093010c23a924b00961d3c0784043800a000402181dd211d010e9258451023e40ca020c3d1028100ee0008223006202b410482130a7e157c01d403fa226426a01dc0470af500c60188035800a102a018c0bf001e049482b8025805e00860098016803f011c02a81e0801b001400682848027007c01786850a7a03642ae80131bc5007e175802f00420094023801f025e0bc40008005002600c41fd80c5006a40cc0bc8eba806b018c0204025800a0bac04740218d0a14f406c85591679007e0238685005e0bac090813b0182041a00ac2db0211004e175812105e20b6c02380c7005e1a0c29e80e3066e156c09c93d524a2) (q (ReplayFast.packedGroup 3 0x6003800100060024012925127aa02c405c8021002e00a403480150006002400b8021003a1a1c00880e0800b000c00480170a9204840108011000a002c0239227003e512c31e807f00ad002600d800900020c84011801100064f54007802700b60c3479c8029129a0d7a007c00324a20064090801b001200041908007000a0a340158307042a003c022849909ba034c092802d0026035ca028127232608dc019402d8032006c004832100560c1c007884b0242085c001925109ba149424c8bd7000a00040118011014e0254030400f8022002c023800f010900ae067800324a24f5400c801b00120c8400381b9017e) (ReplayFast.packedGroup 1 0x34000800300860022000c00500120c640004005800602cc00440018002001c1fd80b90009)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30430 : (runProg 6 (evenMask 217) (s30430,get4 s30430 0) p30430).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z737 := (m.upC 14 0 [10, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1327 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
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
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 32] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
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
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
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
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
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
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3192 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3958 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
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
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [17] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6193 := (m.poolC false [17, 33] [30] 0 0 (by decide))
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
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [29, 36] [30] 1 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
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
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h22 h36 h44 h48 h52 h72 h76 h88 h90 h92 h100 h102 h104 h110
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u28 := (R u92 Z1394 92)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s30430 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3737,(R Z7592 u44 44),(R u1 Z4 1)⟩,⟨Z922,Z5215,Z922,Z922⟩,⟨(R (R (R u102 Z1971 102) u104 104) u110 110),Z6166,(R (R (R u102 Z1971 102) u104 104) u110 110),(R (R (R u102 Z1971 102) u104 104) u110 110)⟩,⟨(R (R Z2909 u88 88) u104 104),(R Z6882 u52 52),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z200 1),(R Z4174 u48 48),(R Z7801 u104 104),(R u1 Z200 1)⟩,⟨(R Z1123 u88 88),(R Z5394 u22 22),(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨(R Z2187 u110 110),(R Z6332 u44 44),(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u92 Z3110 92),Z7098,(R u92 Z3110 92),(R u92 Z3110 92)⟩⟩,⟨⟨(R u65 Z447 65),(R Z4712 u48 48),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,Z5726,Z1356,Z1356⟩,⟨(R u49 Z2512 49),(R Z6555 u110 110),(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3259 127),(R (R Z7212 u52 52) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z695,(R Z5073 u22 22),Z695,Z695⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5966,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2699 u100 100),(R (R Z6691 u52 52) u110 110),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3498,Z7445,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,Z7632,(R u65 Z30 65)⟩,⟨Z969,Z5267,Z969,Z969⟩,⟨Z2029,Z6199,Z2029,Z2029⟩,⟨(R u113 Z2956 113),(R (R Z6952 u88 88) u104 104),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z4290 u22 22),(R (R Z7833 u44 44) u110 110),(R (R Z268 u8 8) u22 22)⟩,⟨(R Z1177 u88 88),(R (R Z5413 u22 22) u48 48),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2240,(R (R Z6382 u44 44) u88 88),Z2240,Z2240⟩,⟨(R u127 Z3153 127),Z7129,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u90 Z502 90),(R (R Z4937 u22 22) u76 76),(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u92 (R Z1445 u76 76) 92),Z5750,(R u92 (R Z1445 u76 76) 92),(R u92 (R Z1445 u76 76) 92)⟩,⟨(R u113 Z2535 113),(R Z6590 u52 52),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3295 127),Z7248,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z5098 u48 48),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z6027,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R Z2775 u22 22),(R Z6728 u52 52),(R Z2775 u22 22),(R Z2775 u22 22)⟩,⟨Z3572,(R (R Z7498 u52 52) u88 88),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R Z7725 u44 44),(R u65 Z65 65)⟩,⟨(R u92 Z1016 92),(R Z5320 u22 22),(R u92 Z1016 92),(R u92 Z1016 92)⟩,⟨Z2121,Z6226,Z2121,Z2121⟩,⟨(R u90 Z3004 90),(R (R Z7027 u44 44) u110 110),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u102 Z291 102),Z4350,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u90 Z1262 90),(R Z5490 u48 48),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2319,(R Z6431 u44 44),Z2319,Z2319⟩,⟨Z3197,(R Z7156 u104 104),Z3197,Z3197⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4997 u76 76),(R (R Z588 u28 28) u44 44),(R (R Z588 u28 28) u44 44)⟩,⟨Z1497,(R Z5833 u48 48),Z1497,Z1497⟩,⟨(R u113 Z2571 113),(R Z6630 u104 104),(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3375,(R (R Z7284 u44 44) u52 52),Z3375,Z3375⟩⟩,⟨⟨(R u79 Z757 79),Z5146,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1791,(R Z6092 u52 52),Z1791,Z1791⟩,⟨(R u102 Z2796 102),(R Z6774 u44 44),(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3632,(R Z7529 u88 88),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3958 u48 48),(R Z7756 u52 52),(R u65 Z126 65)⟩,⟨Z1069,(R (R Z5359 u22 22) u48 48),Z1069,Z1069⟩,⟨Z2154,Z6270,Z2154,Z2154⟩,⟨(R u127 Z3056 127),(R Z7075 u104 104),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),(R Z4540 u48 48),(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨(R u90 Z1322 90),Z5656,(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2401,Z6528,Z2401,Z2401⟩,⟨(R u63 Z3235 63),(R Z7181 u104 104),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z657 79),(R Z5041 u76 76),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1535,(R Z5863 u48 48),Z1535,Z1535⟩,⟨(R u113 Z2632 113),Z6667,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3451,(R Z7355 u104 104),Z3451,Z3451⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5191,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1871,Z6136,Z1871,Z1871⟩,⟨(R u127 Z2849 127),(R Z6841 u104 104),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3684,(R (R Z7552 u44 44) u88 88),Z3684,Z3684⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3745,Z7604,(R u1 Z12 1)⟩,⟨Z937,Z5221,Z937,Z937⟩,⟨(R (R u102 Z1975 102) u110 110),Z6172,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u49 Z2920 49),Z6891,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z211 1),(R Z4192 u22 22),(R (R Z7820 u52 52) u104 104),(R u1 Z211 1)⟩,⟨Z1127,(R (R Z5399 u22 22) u48 48),Z1127,Z1127⟩,⟨(R Z2212 u44 44),Z6344,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3114,(R Z7102 u44 44),Z3114,Z3114⟩⟩,⟨⟨Z455,(R Z4720 u48 48),Z455,Z455⟩,⟨(R u92 Z1370 92),Z5731,(R u92 Z1370 92),(R u92 Z1370 92)⟩,⟨(R u49 Z2519 49),(R Z6560 u52 52),(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3263 127),(R Z7220 u104 104),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R Z719 u110 110),(R Z5080 u22 22),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5992,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2707 49),(R Z6696 u110 110),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3519,(R Z7461 u104 104),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3829,(R Z7698 u104 104),(R u1 Z37 1)⟩,⟨Z976,Z5295,Z976,Z976⟩,⟨Z2096,Z6204,Z2096,Z2096⟩,⟨Z2966,Z6961,Z2966,Z2966⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4299 u22 22) u48 48),(R (R (R Z7843 u44 44) u52 52) u110 110),(R (R Z272 u22 22) u38 38)⟩,⟨Z1189,(R Z5417 u22 22),Z1189,Z1189⟩,⟨Z2274,(R (R Z6387 u88 88) u110 110),Z2274,Z2274⟩,⟨(R u127 Z3164 127),(R Z7133 u110 110),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R Z507 u76 76),(R (R Z4944 u22 22) u76 76),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1465,Z5818,Z1465,Z1465⟩,⟨(R u113 Z2539 113),Z6596,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3300 127),Z7255,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u79 Z744 79),Z5116,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z6038,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R (R Z2779 u22 22) u38 38),Z6739,(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3589,(R (R Z7515 u88 88) u104 104),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3864,(R Z7731 u52 52),(R u65 Z69 65)⟩,⟨(R Z1044 u22 22),(R Z5324 u22 22),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2131,Z6231,Z2131,Z2131⟩,⟨(R u90 Z3010 90),Z7043,(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨(R u15 Z320 15),Z4362,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨(R u90 Z1268 90),(R Z5499 u48 48),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2342 u110 110),Z6444,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3208,(R Z7160 u52 52),Z3208,Z3208⟩⟩,⟨⟨Z618,(R Z5005 u76 76),Z618,Z618⟩,⟨Z1504,(R Z5843 u48 48),Z1504,Z1504⟩,⟨(R u113 Z2575 113),(R (R Z6638 u104 104) u110 110),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3412,(R Z7290 u52 52),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z764 15),Z5170,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1812 u100 100),Z6104,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2801,(R Z6795 u88 88),Z2801,Z2801⟩,⟨Z3639,(R (R Z7534 u44 44) u88 88),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4090 u76 76),(R Z7761 u44 44),(R u65 Z130 65)⟩,⟨Z1074,(R Z5365 u22 22),Z1074,Z1074⟩,⟨Z2165,(R Z6278 u110 110),Z2165,Z2165⟩,⟨(R u127 Z3063 127),(R Z7082 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R (R u72 Z404 72) u88 88) u104 104),Z4630,(R (R (R u72 Z404 72) u88 88) u104 104),(R (R (R u72 Z404 72) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1326 90) 92),Z5662,(R u92 (R u90 Z1326 90) 92),(R u92 (R u90 Z1326 90) 92)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6538,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u63 Z3247 63),Z7187,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z669,(R Z5049 u76 76),Z669,Z669⟩,⟨(R u90 Z1539 90),(R Z5869 u48 48),(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u113 Z2636 113),(R (R Z6674 u44 44) u110 110),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3458,(R Z7367 u52 52),Z3458,Z3458⟩⟩,⟨⟨Z864,(R Z5196 u22 22),Z864,Z864⟩,⟨(R Z1896 u38 38),Z6147,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨Z2859,(R Z6849 u104 104),Z2859,Z2859⟩,⟨Z3694,(R (R (R Z7557 u44 44) u88 88) u110 110),Z3694,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3763,(R Z7620 u52 52),(R u65 Z21 65)⟩,⟨Z949,Z5247,Z949,Z949⟩,⟨Z2002,Z6182,Z2002,Z2002⟩,⟨(R u49 Z2932 49),(R Z6897 u110 110),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z4234,(R (R Z7825 u44 44) u104 104),(R u65 Z226 65)⟩,⟨Z1135,(R Z5403 u22 22),Z1135,Z1135⟩,⟨Z2219,(R Z6359 u88 88),Z2219,Z2219⟩,⟨Z3118,Z7118,Z3118,Z3118⟩⟩,⟨⟨Z470,(R Z4913 u76 76),Z470,Z470⟩,⟨(R u92 (R u90 Z1421 90) 92),Z5737,(R u92 (R u90 Z1421 90) 92),(R u92 (R u90 Z1421 90) 92)⟩,⟨(R u113 Z2527 113),Z6566,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3268 63),Z7226,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R Z723 u110 110),(R (R Z5084 u22 22) u48 48),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R Z1629 u28 28),(R Z6010 u44 44),(R Z1629 u28 28),(R Z1629 u28 28)⟩,⟨(R u113 Z2732 113),(R Z6702 u52 52),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3536,(R (R Z7471 u52 52) u104 104),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3842,(R Z7712 u104 104),(R u1 Z41 1)⟩,⟨(R u92 Z998 92),(R Z5307 u48 48),(R u92 Z998 92),(R u92 Z998 92)⟩,⟨Z2108,Z6212,Z2108,Z2108⟩,⟨(R Z2987 u26 26),(R Z6989 u52 52),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 (R u72 Z277 72) 102),(R Z4310 u22 22),(R (R Z7849 u52 52) u110 110),(R u102 (R u72 Z277 72) 102)⟩,⟨(R Z1204 u22 22),Z5453,(R Z1204 u22 22),(R Z1204 u22 22)⟩,⟨(R Z2291 u76 76),(R Z6395 u88 88),(R Z2291 u76 76),(R Z2291 u76 76)⟩,⟨Z3177,(R Z7140 u44 44),Z3177,Z3177⟩⟩,⟨⟨(R u15 Z531 15),(R (R (R Z4948 u22 22) u48 48) u76 76),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1481,Z5823,Z1481,Z1481⟩,⟨(R u49 Z2547 49),(R Z6611 u44 44),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3321,(R Z7272 u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z748 79),(R Z5134 u48 48),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u36 Z1727 36),Z6063,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u102 Z2787 102),Z6747,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3613,(R (R Z7519 u52 52) u88 88),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,Z7739,(R u1 Z91 1)⟩,⟨Z1051,(R Z5344 u22 22),Z1051,Z1051⟩,⟨Z2136,Z6242,Z2136,Z2136⟩,⟨(R u63 Z3024 63),Z7055,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 (R u72 Z335 72) 79),Z4450,(R u79 (R u72 Z335 72) 79),(R u79 (R u72 Z335 72) 79)⟩,⟨Z1280,Z5507,Z1280,Z1280⟩,⟨Z2347,Z6500,Z2347,Z2347⟩,⟨Z3221,(R Z7165 u44 44),Z3221,Z3221⟩⟩,⟨⟨(R u15 Z631 15),(R Z5029 u76 76),(R u15 Z631 15),(R u15 Z631 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5849 u48 48),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨Z2594,(R Z6650 u104 104),Z2594,Z2594⟩,⟨Z3418,(R Z7309 u88 88),Z3418,Z3418⟩⟩,⟨⟨(R u79 (R u72 Z792 72) 79),Z5178,(R u79 (R u72 Z792 72) 79),(R u79 (R u72 Z792 72) 79)⟩,⟨Z1817,Z6112,Z1817,Z1817⟩,⟨(R u63 Z2815 63),(R (R Z6801 u44 44) u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3654,(R (R Z7543 u52 52) u88 88),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z4122,(R Z7766 u52 52),(R u36 Z156 36)⟩,⟨Z1109,(R (R Z5369 u22 22) u48 48),Z1109,Z1109⟩,⟨Z2172,Z6288,Z2172,Z2172⟩,⟨(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R Z7088 u88 88) u104 104),(R (R (R Z3095 u28 28) u44 44) u52 52),(R (R (R Z3095 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z4642,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u92 (R u90 Z1330 90) 92),Z5692,(R u92 (R u90 Z1330 90) 92),(R u92 (R u90 Z1330 90) 92)⟩,⟨Z2499,(R Z6543 u104 104),Z2499,Z2499⟩,⟨(R u127 Z3251 127),(R Z7202 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z682,(R Z5055 u76 76),Z682,Z682⟩,⟨(R u90 Z1544 90),Z5915,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨Z2686,(R (R Z6680 u44 44) u52 52),Z2686,Z2686⟩,⟨Z3465,(R (R Z7389 u44 44) u52 52),Z3465,Z3465⟩⟩,⟨⟨(R Z888 u26 26),(R Z5202 u22 22),(R Z888 u26 26),(R Z888 u26 26)⟩,⟨(R u102 Z1901 102),(R Z6152 u44 44),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R Z2880 u52 52),(R (R Z6866 u52 52) u104 104),(R Z2880 u52 52),(R Z2880 u52 52)⟩,⟨Z3703,(R (R (R Z7561 u52 52) u88 88) u110 110),Z3703,Z3703⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3774,(R (R Z7627 u52 52) u110 110),(R u65 Z25 65)⟩,⟨Z964,Z5261,Z964,Z964⟩,⟨(R Z2024 u104 104),Z6194,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2947 113),(R Z6914 u52 52),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z238 65),(R Z4266 u22 22),(R (R Z7829 u104 104) u110 110),(R u65 Z238 65)⟩,⟨Z1154,(R Z5407 u22 22),Z1154,Z1154⟩,⟨Z2230,(R Z6371 u88 88),Z2230,Z2230⟩,⟨(R u63 Z3128 63),(R Z7123 u44 44),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R Z484 u26 26),(R Z4925 u76 76),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u92 (R u90 Z1431 90) 92),Z5745,(R u92 (R u90 Z1431 90) 92),(R u92 (R u90 Z1431 90) 92)⟩,⟨(R u113 Z2531 113),(R Z6583 u44 44),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z7244 u110 110),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),Z5090,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u92 Z1645 92),(R Z6016 u110 110),(R u92 Z1645 92),(R u92 Z1645 92)⟩,⟨(R u113 Z2744 113),(R Z6707 u52 52),(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3555,(R Z7490 u88 88),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3849,(R Z7716 u104 104),(R u1 Z45 1)⟩,⟨Z1006,(R Z5314 u22 22),Z1006,Z1006⟩,⟨Z2113,(R Z6218 u110 110),Z2113,Z2113⟩,⟨(R u90 Z2995 90),Z7000,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u102 (R u72 Z286 72) 102),Z4327,(R u102 (R u72 Z286 72) 102),(R u102 (R u72 Z286 72) 102)⟩,⟨(R Z1256 u26 26),Z5462,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2295,Z6408,Z2295,Z2295⟩,⟨Z3192,(R Z7148 u110 110),Z3192,Z3192⟩⟩,⟨⟨(R u79 Z556 79),(R Z4959 u76 76),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1493,(R Z5828 u48 48),Z1493,Z1493⟩,⟨(R u49 Z2551 49),(R Z6619 u52 52),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3327,(R Z7276 u104 104),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z752 79),Z5141,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R Z1762 u100 100),(R Z6086 u110 110),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2792,(R Z6761 u52 52),Z2792,Z2792⟩,⟨Z3617,(R Z7525 u88 88),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R Z7752 u104 104),(R u65 Z115 65)⟩,⟨Z1058,(R Z5350 u22 22),Z1058,Z1058⟩,⟨Z2144,Z6254,Z2144,Z2144⟩,⟨(R u127 Z3045 127),Z7069,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z344 79),(R Z4500 u48 48),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R u92 (R u90 Z1317 90) 92),(R Z5628 u48 48),(R u92 (R u90 Z1317 90) 92),(R u92 (R u90 Z1317 90) 92)⟩,⟨Z2367,(R Z6516 u44 44),Z2367,Z2367⟩,⟨(R Z3227 u110 110),(R Z7170 u52 52),(R Z3227 u110 110),(R Z3227 u110 110)⟩⟩,⟨⟨(R u79 Z646 79),(R Z5034 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u90 Z1531 90),(R Z5857 u48 48),(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨(R u113 Z2621 113),(R Z6656 u44 44),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,Z7331,Z3434,Z3434⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5184,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u36 Z1831 36),Z6130,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨(R u127 Z2840 127),Z6829,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3665,(R (R (R Z7548 u88 88) u104 104) u110 110),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z4146,(R (R Z7779 u52 52) u104 104),(R u72 Z179 72)⟩,⟨Z1119,(R Z5390 u22 22),Z1119,Z1119⟩,⟨Z2182,Z6310,Z2182,Z2182⟩,⟨Z3105,(R (R Z7092 u52 52) u88 88),Z3105,Z3105⟩⟩,⟨⟨(R u65 Z437 65),(R Z4680 u48 48),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u90 Z1334 90),(R Z5704 u48 48),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2505 u104 104),Z6548,(R Z2505 u104 104),(R Z2505 u104 104)⟩,⟨(R u127 Z3255 127),(R (R Z7208 u88 88) u104 104),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z690,Z5062,Z690,Z690⟩,⟨Z1553,(R Z5943 u52 52),Z1553,Z1553⟩,⟨Z2695,(R Z6686 u44 44),Z2695,Z2695⟩,⟨Z3491,(R (R Z7406 u44 44) u88 88),Z3491,Z3491⟩⟩,⟨⟨(R u90 Z905 90),(R Z5207 u22 22),(R u90 Z905 90),(R u90 Z905 90)⟩,⟨(R u102 Z1956 102),(R Z6159 u52 52),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨Z2896,(R (R Z6875 u44 44) u52 52),Z2896,Z2896⟩,⟨Z3719,(R Z7566 u88 88),Z3719,Z3719⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,(R Z7594 u52 52),(R u1 Z5 1)⟩,⟨Z934,Z5216,Z934,Z934⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z6167,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,⟨(R (R Z2910 u88 88) u104 104),Z6884,(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z201 1),(R Z4176 u48 48),(R Z7805 u52 52),(R u1 Z201 1)⟩,⟨(R Z1124 u88 88),(R Z5395 u22 22),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨(R Z2188 u110 110),(R Z6334 u110 110),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3111,Z7099,Z3111,Z3111⟩⟩,⟨⟨(R u65 Z449 65),(R Z4714 u48 48),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1364 u28 28),Z5727,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u49 Z2514 49),(R Z6556 u110 110),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3260 127),(R Z7213 u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z702,(R Z5075 u22 22),Z702,Z702⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5974 u88 88),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2700,(R (R Z6692 u52 52) u110 110),Z2700,Z2700⟩,⟨Z3500,(R Z7448 u44 44),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3817,Z7688,(R u65 Z34 65)⟩,⟨Z970,Z5287,Z970,Z970⟩,⟨(R u36 Z2036 36),Z6200,(R u36 Z2036 36),(R u36 Z2036 36)⟩,⟨(R u113 Z2958 113),(R (R Z6954 u44 44) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R Z4294 u22 22),(R Z7836 u44 44),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z1179 u88 88),(R (R Z5414 u22 22) u48 48),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2241,(R (R Z6383 u44 44) u88 88),Z2241,Z2241⟩,⟨(R u127 Z3154 127),(R Z7130 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z503,(R (R Z4939 u22 22) u76 76),Z503,Z503⟩,⟨Z1447,Z5751,Z1447,Z1447⟩,⟨(R u113 Z2536 113),(R Z6591 u52 52),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3296 127),Z7251,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z741 15),Z5099,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6030,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2776 u22 22) u38 38),Z6735,(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3575,(R Z7500 u88 88),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R Z7726 u44 44),(R u65 Z66 65)⟩,⟨(R Z1019 u88 88),(R Z5321 u22 22),(R Z1019 u88 88),(R Z1019 u88 88)⟩,⟨Z2122,Z6227,Z2122,Z2122⟩,⟨(R u90 Z3006 90),(R (R Z7031 u52 52) u110 110),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u102 Z293 102),(R Z4354 u48 48),(R u102 Z293 102),(R u102 Z293 102)⟩,⟨(R u90 Z1264 90),Z5491,(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2338,(R Z6432 u44 44),Z2338,Z2338⟩,⟨Z3199,(R Z7157 u104 104),Z3199,Z3199⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z5000 u76 76),(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,⟨Z1499,(R Z5834 u48 48),Z1499,Z1499⟩,⟨(R u113 Z2572 113),(R Z6632 u104 104),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3376,(R Z7285 u44 44),Z3376,Z3376⟩⟩,⟨⟨Z758,Z5147,Z758,Z758⟩,⟨Z1808,Z6099,Z1808,Z1808⟩,⟨Z2797,(R Z6776 u52 52),Z2797,Z2797⟩,⟨Z3633,(R Z7530 u88 88),Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4058 u22 22) u76 76),Z7758,(R u65 Z127 65)⟩,⟨Z1070,(R Z5360 u22 22),Z1070,Z1070⟩,⟨Z2155,Z6272,Z2155,Z2155⟩,⟨(R u127 Z3057 127),(R Z7077 u44 44),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z4542,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R u90 Z1323 90),(R Z5659 u48 48),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6532,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3239 63),(R Z7183 u44 44),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z658 79),(R Z5042 u76 76),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1536,(R Z5864 u48 48),Z1536,Z1536⟩,⟨(R u113 Z2633 113),Z6668,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3452,(R Z7357 u44 44),Z3452,Z3452⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z5192,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1892 u38 38),Z6140,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2850 127),(R Z6843 u44 44),(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3686,(R (R Z7553 u88 88) u110 110),Z3686,Z3686⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3746,Z7611,(R u1 Z18 1)⟩,⟨Z939,Z5236,Z939,Z939⟩,⟨(R (R (R u102 Z1976 102) u104 104) u110 110),Z6174,(R (R (R u102 Z1976 102) u104 104) u110 110),(R (R (R u102 Z1976 102) u104 104) u110 110)⟩,⟨(R u49 Z2921 49),(R Z6894 u104 104),(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z213 1),Z4194,(R Z7821 u104 104),(R u1 Z213 1)⟩,⟨(R Z1128 u88 88),(R Z5400 u22 22),(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨(R Z2214 u44 44),Z6348,(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u92 Z3115 92),(R Z7103 u110 110),(R u92 Z3115 92),(R u92 Z3115 92)⟩⟩,⟨⟨Z459,Z4722,Z459,Z459⟩,⟨(R u92 Z1375 92),(R Z5734 u48 48),(R u92 Z1375 92),(R u92 Z1375 92)⟩,⟨(R u49 Z2524 49),Z6562,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3264,(R Z7222 u44 44),Z3264,Z3264⟩⟩,⟨⟨(R Z720 u110 110),(R Z5081 u22 22),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨Z1606,Z5995,Z1606,Z1606⟩,⟨(R u49 Z2719 49),(R Z6698 u110 110),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3521,(R Z7463 u44 44),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,(R Z7702 u52 52),(R u1 Z38 1)⟩,⟨Z982,Z5298,Z982,Z982⟩,⟨Z2104,(R Z6206 u104 104),Z2104,Z2104⟩,⟨Z2976,Z6970,Z2976,Z2976⟩⟩,⟨⟨(R (R (R Z273 u8 8) u22 22) u38 38),(R (R Z4300 u22 22) u48 48),(R (R Z7844 u44 44) u110 110),(R (R (R Z273 u8 8) u22 22) u38 38)⟩,⟨Z1191,Z5436,Z1191,Z1191⟩,⟨Z2280,(R (R Z6388 u88 88) u110 110),Z2280,Z2280⟩,⟨(R u127 Z3165 127),(R Z7134 u52 52),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z512,(R (R Z4945 u22 22) u76 76),Z512,Z512⟩,⟨Z1470,(R Z5819 u48 48),Z1470,Z1470⟩,⟨(R u113 Z2540 113),Z6599,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3316,Z7256,Z3316,Z3316⟩⟩,⟨⟨(R u79 Z745 79),Z5126,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6050,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2781,(R Z6741 u104 104),Z2781,Z2781⟩,⟨Z3591,(R Z7516 u88 88),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3866,(R Z7734 u104 104),(R u65 Z70 65)⟩,⟨(R Z1045 u22 22),(R Z5325 u22 22),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2133,Z6232,Z2133,Z2133⟩,⟨(R u90 Z3011 90),(R Z7046 u104 104),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u79 (R u72 Z328 72) 79),Z4366,(R u79 (R u72 Z328 72) 79),(R u79 (R u72 Z328 72) 79)⟩,⟨(R u90 Z1271 90),(R Z5503 u48 48),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R Z2343 u110 110),Z6448,(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3212,Z7162,Z3212,Z3212⟩⟩,⟨⟨(R u15 Z619 15),(R Z5007 u76 76),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1510,Z5845,Z1510,Z1510⟩,⟨(R u113 Z2576 113),(R (R Z6640 u104 104) u110 110),(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3413,(R Z7291 u52 52),Z3413,Z3413⟩⟩,⟨⟨(R u79 (R u72 Z786 72) 79),Z5171,(R u79 (R u72 Z786 72) 79),(R u79 (R u72 Z786 72) 79)⟩,⟨(R Z1813 u100 100),Z6106,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨Z2806,(R Z6796 u88 88),Z2806,Z2806⟩,⟨Z3641,(R (R Z7536 u52 52) u88 88),Z3641,Z3641⟩⟩⟩,⟨⟨⟨Z139,(R Z4094 u76 76),(R Z7762 u44 44),Z139⟩,⟨Z1075,(R Z5366 u22 22),Z1075,Z1075⟩,⟨Z2166,(R Z6282 u52 52),Z2166,Z2166⟩,⟨Z3071,(R Z7084 u88 88),Z3071,Z3071⟩⟩,⟨⟨(R (R (R u72 Z405 72) u88 88) u104 104),Z4632,(R (R (R u72 Z405 72) u88 88) u104 104),(R (R (R u72 Z405 72) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1327 90) 92),Z5680,(R u92 (R u90 Z1327 90) 92),(R u92 (R u90 Z1327 90) 92)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6539,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7188 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z671,(R Z5050 u76 76),Z671,Z671⟩,⟨Z1541,(R Z5870 u48 48),Z1541,Z1541⟩,⟨Z2645,(R (R Z6675 u44 44) u110 110),Z2645,Z2645⟩,⟨Z3460,(R (R Z7378 u44 44) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5197 u22 22),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z1897,Z6148,Z1897,Z1897⟩,⟨Z2873,(R Z6851 u44 44),Z2873,Z2873⟩,⟨Z3697,(R (R (R Z7558 u44 44) u52 52) u88 88),Z3697,Z3697⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3765,Z7622,(R u65 Z22 65)⟩,⟨Z950,(R Z5254 u48 48),Z950,Z950⟩,⟨Z2015,Z6184,Z2015,Z2015⟩,⟨(R u113 Z2940 113),(R Z6898 u52 52),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z227 65),Z4242,(R (R Z7826 u44 44) u104 104),(R u65 Z227 65)⟩,⟨Z1136,(R (R Z5404 u22 22) u48 48),Z1136,Z1136⟩,⟨Z2223,(R Z6362 u88 88),Z2223,Z2223⟩,⟨Z3124,Z7119,Z3124,Z3124⟩⟩,⟨⟨Z472,(R (R Z4917 u48 48) u76 76),Z472,Z472⟩,⟨(R u92 (R u90 Z1422 90) 92),Z5738,(R u92 (R u90 Z1422 90) 92),(R u92 (R u90 Z1422 90) 92)⟩,⟨(R u113 Z2528 113),Z6567,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3269 63),Z7238,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z5085 u22 22),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1630,(R Z6011 u44 44),Z1630,Z1630⟩,⟨(R u113 Z2733 113),(R Z6703 u52 52),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3546,(R Z7472 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3845,(R (R Z7713 u44 44) u104 104),(R u1 Z42 1)⟩,⟨Z999,(R Z5308 u48 48),Z999,Z999⟩,⟨Z2109,(R Z6214 u44 44),Z2109,Z2109⟩,⟨(R Z2989 u26 26),(R Z6994 u104 104),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u102 Z283 102),Z4318,(R (R Z7850 u52 52) u110 110),(R u102 Z283 102)⟩,⟨Z1235,Z5457,Z1235,Z1235⟩,⟨(R (R Z2292 u76 76) u100 100),(R Z6396 u88 88),(R (R Z2292 u76 76) u100 100),(R (R Z2292 u76 76) u100 100)⟩,⟨Z3182,Z7143,Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z4949 u22 22) u76 76),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1482,(R Z5824 u48 48),Z1482,Z1482⟩,⟨(R u49 Z2548 49),(R Z6612 u44 44),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3324,(R (R Z7273 u44 44) u104 104),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),Z5135,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1737 u38 38),(R Z6082 u44 44),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u102 Z2789 102),Z6753,(R u102 Z2789 102),(R u102 Z2789 102)⟩,⟨Z3614,(R Z7521 u88 88),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3879,Z7747,(R u1 Z92 1)⟩,⟨Z1052,(R Z5346 u22 22),Z1052,Z1052⟩,⟨Z2141,Z6244,Z2141,Z2141⟩,⟨(R u63 Z3025 63),Z7057,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4454 u48 48),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1287,Z5601,Z1287,Z1287⟩,⟨Z2354,Z6502,Z2354,Z2354⟩,⟨(R Z3224 u110 110),(R Z7166 u44 44),(R Z3224 u110 110),(R Z3224 u110 110)⟩⟩,⟨⟨(R u15 Z634 15),(R Z5030 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5853 u48 48),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2607 49),(R Z6652 u104 104),(R u49 Z2607 49),(R u49 Z2607 49)⟩,⟨Z3420,(R (R Z7313 u88 88) u104 104),Z3420,Z3420⟩⟩,⟨⟨(R u79 (R u72 Z793 72) 79),(R Z5179 u48 48),(R u79 (R u72 Z793 72) 79),(R u79 (R u72 Z793 72) 79)⟩,⟨(R u36 Z1819 36),(R Z6114 u88 88),(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R u63 Z2826 63),(R (R Z6803 u52 52) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3658,(R Z7545 u88 88),Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z4126 u22 22),(R Z7767 u52 52),(R u36 Z161 36)⟩,⟨Z1110,(R Z5370 u22 22),Z1110,Z1110⟩,⟨Z2176,Z6290,Z2176,Z2176⟩,⟨(R (R (R Z3096 u28 28) u44 44) u52 52),(R Z7089 u88 88),(R (R (R Z3096 u28 28) u44 44) u52 52),(R (R (R Z3096 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4658 u48 48),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R u90 Z1331 90),Z5693,(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z6544 u104 104),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,⟨(R u127 Z3252 127),(R Z7204 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z683,(R Z5057 u22 22),Z683,Z683⟩,⟨(R u90 Z1545 90),(R Z5935 u44 44),(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨Z2688,(R Z6682 u44 44),Z2688,Z2688⟩,⟨Z3467,(R Z7395 u52 52),Z3467,Z3467⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z5204 u22 22) u48 48),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1905 102),(R Z6154 u110 110),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R Z2881 u52 52),(R Z6867 u104 104),(R Z2881 u52 52),(R Z2881 u52 52)⟩,⟨Z3704,(R (R Z7563 u88 88) u110 110),Z3704,Z3704⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3810,(R Z7629 u110 110),(R u65 Z26 65)⟩,⟨Z965,Z5262,Z965,Z965⟩,⟨(R Z2025 u104 104),Z6195,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2952 113),(R Z6929 u52 52),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z239 65),(R Z4270 u22 22),(R (R Z7830 u52 52) u104 104),(R u65 Z239 65)⟩,⟨Z1167,(R (R Z5408 u22 22) u48 48),Z1167,Z1167⟩,⟨Z2236,(R (R Z6374 u88 88) u104 104),Z2236,Z2236⟩,⟨(R u63 Z3140 63),(R Z7124 u110 110),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4926 u76 76),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u92 (R u90 Z1433 90) 92),(R Z5747 u48 48),(R u92 (R u90 Z1433 90) 92),(R u92 (R u90 Z1433 90) 92)⟩,⟨(R u113 Z2532 113),(R Z6584 u44 44),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R Z7245 u52 52),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z732 15),Z5091,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1656 u88 88),(R Z6018 u52 52),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u113 Z2745 113),(R Z6708 u52 52),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3557,(R Z7491 u88 88),Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3854,(R Z7717 u104 104),(R u65 Z62 65)⟩,⟨(R u92 Z1010 92),(R Z5315 u22 22),(R u92 Z1010 92),(R u92 Z1010 92)⟩,⟨Z2115,(R Z6222 u52 52),Z2115,Z2115⟩,⟨(R u90 Z2998 90),(R (R Z7018 u104 104) u110 110),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u72 Z287 72),Z4338,(R u72 Z287 72),(R u72 Z287 72)⟩,⟨(R Z1257 u26 26),Z5463,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨Z2300,Z6410,Z2300,Z2300⟩,⟨Z3194,(R (R Z7153 u44 44) u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4962 u48 48) u76 76),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,Z5830,Z1494,Z1494⟩,⟨(R u113 Z2568 113),(R Z6620 u52 52),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3352,(R Z7277 u104 104),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z753 79),Z5143,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1765,(R Z6088 u110 110),Z1765,Z1765⟩,⟨(R u102 Z2793 102),Z6762,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3618,(R (R Z7526 u44 44) u88 88),Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3885,(R Z7753 u104 104),(R u65 Z116 65)⟩,⟨Z1059,(R Z5352 u22 22),Z1059,Z1059⟩,⟨Z2145,Z6255,Z2145,Z2145⟩,⟨(R u127 Z3049 127),Z7071,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z346 79),Z4522,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u92 (R u90 Z1318 90) 92),(R Z5634 u48 48),(R u92 (R u90 Z1318 90) 92),(R u92 (R u90 Z1318 90) 92)⟩,⟨(R (R Z2369 u38 38) u48 48),(R Z6518 u110 110),(R (R Z2369 u38 38) u48 48),(R (R Z2369 u38 38) u48 48)⟩,⟨(R Z3228 u110 110),(R Z7171 u52 52),(R Z3228 u110 110),(R Z3228 u110 110)⟩⟩,⟨⟨(R u79 Z647 79),(R Z5035 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u90 Z1532 90),(R Z5858 u48 48),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2622 113),(R Z6659 u110 110),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3437,(R Z7348 u44 44),Z3437,Z3437⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5185,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R (R u36 Z1842 36) u44 44) u52 52),Z6131,(R (R (R u36 Z1842 36) u44 44) u52 52),(R (R (R u36 Z1842 36) u44 44) u52 52)⟩,⟨(R u127 Z2841 127),Z6830,(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3668,(R (R (R Z7549 u52 52) u88 88) u104 104),Z3668,Z3668⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),Z4162,(R (R Z7788 u44 44) u52 52),(R (R Z191 u76 76) u100 100)⟩,⟨Z1120,(R Z5391 u22 22),Z1120,Z1120⟩,⟨(R Z2183 u110 110),Z6312,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u92 Z3106 92),(R Z7094 u88 88),(R u92 Z3106 92),(R u92 Z3106 92)⟩⟩,⟨⟨(R u65 Z440 65),Z4682,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u90 Z1339 90),Z5706,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u49 Z2509 49),(R Z6551 u44 44),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3256 127),(R Z7209 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z691,(R Z5069 u48 48),Z691,Z691⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5959,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R Z2696 u100 100),(R Z6687 u44 44),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3493,(R (R Z7408 u52 52) u88 88),Z3493,Z3493⟩⟩,⟨⟨(R u90 Z908 90),Z5210,(R u90 Z908 90),(R u90 Z908 90)⟩,⟨(R u102 Z1957 102),(R Z6160 u52 52),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R Z2906 u104 104),(R Z6876 u44 44),(R Z2906 u104 104),(R Z2906 u104 104)⟩,⟨Z3721,(R Z7583 u44 44),Z3721,Z3721⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7595,(R u1 Z6 1)⟩,⟨Z935,(R Z5218 u48 48),Z935,Z935⟩,⟨(R (R u102 Z1973 102) u104 104),Z6168,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R Z6887 u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨(R u1 Z206 1),Z4178,(R (R Z7808 u44 44) u110 110),(R u1 Z206 1)⟩,⟨(R Z1125 u88 88),(R Z5396 u22 22),(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2189,(R Z6338 u52 52),Z2189,Z2189⟩,⟨(R u92 Z3112 92),(R Z7100 u104 104),(R u92 Z3112 92),(R u92 Z3112 92)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4716 u48 48),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1366 u28 28),(R Z5728 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u49 Z2515 49),(R Z6558 u52 52),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3261 127),(R Z7214 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z708,(R Z5076 u22 22),Z708,Z708⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5990,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2705 49),(R Z6694 u110 110),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3510,(R Z7450 u52 52),Z3510,Z3510⟩⟩⟩,⟨⟨⟨Z35,Z3823,(R Z7690 u104 104),Z35⟩,⟨Z971,(R Z5288 u48 48),Z971,Z971⟩,⟨(R (R (R Z2054 u8 8) u38 38) u48 48),Z6202,(R (R (R Z2054 u8 8) u38 38) u48 48),(R (R (R Z2054 u8 8) u38 38) u48 48)⟩,⟨Z2961,(R (R Z6955 u88 88) u110 110),Z2961,Z2961⟩⟩,⟨⟨(R (R (R Z270 u8 8) u22 22) u38 38),(R (R Z4297 u22 22) u48 48),(R Z7839 u110 110),(R (R (R Z270 u8 8) u22 22) u38 38)⟩,⟨(R Z1180 u88 88),(R Z5415 u22 22),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2269,(R (R Z6384 u44 44) u88 88),Z2269,Z2269⟩,⟨(R u127 Z3162 127),Z7131,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u90 Z504 90),(R (R Z4940 u22 22) u76 76),(R u90 Z504 90),(R u90 Z504 90)⟩,⟨Z1452,Z5752,Z1452,Z1452⟩,⟨(R u113 Z2537 113),(R Z6592 u52 52),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3298 127),(R Z7252 u44 44),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨(R u79 Z742 79),Z5101,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6034,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6737,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3578,(R Z7512 u88 88),Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3862,(R (R Z7727 u52 52) u110 110),(R u65 Z67 65)⟩,⟨Z1023,(R Z5322 u22 22),Z1023,Z1023⟩,⟨Z2125,Z6228,Z2125,Z2125⟩,⟨(R u90 Z3007 90),(R Z7034 u52 52),(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4356 u48 48),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u90 Z1265 90),Z5492,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2339,(R Z6434 u110 110),Z2339,Z2339⟩,⟨Z3200,(R Z7158 u44 44),Z3200,Z3200⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z5001 u76 76),(R (R Z590 u28 28) u44 44),(R (R Z590 u28 28) u44 44)⟩,⟨Z1500,Z5837,Z1500,Z1500⟩,⟨(R u113 Z2573 113),(R (R Z6634 u44 44) u104 104),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3378,(R Z7286 u44 44),Z3378,Z3378⟩⟩,⟨⟨(R u15 Z759 15),Z5167,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1809,Z6102,Z1809,Z1809⟩,⟨(R u102 Z2798 102),Z6785,(R u102 Z2798 102),(R u102 Z2798 102)⟩,⟨Z3635,(R (R Z7532 u88 88) u104 104),Z3635,Z3635⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4060 u22 22) u76 76),(R (R Z7759 u44 44) u110 110),(R u65 Z128 65)⟩,⟨Z1071,(R Z5361 u22 22),Z1071,Z1071⟩,⟨Z2156,(R Z6274 u44 44),Z2156,Z2156⟩,⟨(R u127 Z3061 127),(R Z7078 u110 110),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R (R (R u72 Z402 72) u88 88) u104 104),Z4543,(R (R (R u72 Z402 72) u88 88) u104 104),(R (R (R u72 Z402 72) u88 88) u104 104)⟩,⟨(R u90 Z1324 90),Z5660,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6535,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3241 63),(R Z7185 u52 52),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5047 u48 48) u76 76),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u90 Z1537 90),(R Z5865 u48 48),(R u90 Z1537 90),(R u90 Z1537 90)⟩,⟨(R u113 Z2634 113),Z6670,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3454,(R Z7359 u52 52),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),(R Z5193 u22 22),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R Z1893 u38 38),(R Z6142 u104 104),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6845 u52 52),(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3690,(R (R Z7554 u52 52) u88 88),Z3690,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3747,(R (R Z7615 u52 52) u104 104),(R u65 Z19 65)⟩,⟨Z940,(R Z5243 u48 48),Z940,Z940⟩,⟨Z1977,Z6176,Z1977,Z1977⟩,⟨(R u49 Z2927 49),Z6895,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u65 Z221 65),Z4202,(R (R (R Z7823 u44 44) u104 104) u110 110),(R u65 Z221 65)⟩,⟨Z1129,(R Z5401 u22 22),Z1129,Z1129⟩,⟨Z2217,(R Z6350 u88 88),Z2217,Z2217⟩,⟨(R u92 Z3116 92),(R Z7104 u52 52),(R u92 Z3116 92),(R u92 Z3116 92)⟩⟩,⟨⟨Z460,Z4726,Z460,Z460⟩,⟨(R u92 Z1376 92),Z5735,(R u92 Z1376 92),(R u92 Z1376 92)⟩,⟨(R u113 Z2525 113),Z6563,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3265 63),(R Z7224 u52 52),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R Z721 u110 110),(R Z5082 u22 22),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R Z1627 u28 28),(R Z6004 u104 104),(R Z1627 u28 28),(R Z1627 u28 28)⟩,⟨(R u113 Z2727 113),(R Z6699 u110 110),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3524,(R Z7465 u52 52),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3831,(R Z7707 u44 44),(R u1 Z39 1)⟩,⟨(R (R Z995 u28 28) u52 52),(R Z5299 u48 48),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨Z2105,Z6210,Z2105,Z2105⟩,⟨Z2977,(R Z6985 u104 104),Z2977,Z2977⟩⟩,⟨⟨(R u72 Z275 72),(R Z4302 u22 22),(R (R Z7845 u44 44) u110 110),(R u72 Z275 72)⟩,⟨Z1200,(R Z5439 u48 48),Z1200,Z1200⟩,⟨(R Z2289 u100 100),(R (R Z6390 u52 52) u88 88),(R Z2289 u100 100),(R Z2289 u100 100)⟩,⟨(R u127 Z3166 127),Z7136,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z518 15),(R (R Z4946 u22 22) u76 76),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1471,Z5821,Z1471,Z1471⟩,⟨Z2541,Z6600,Z2541,Z2541⟩,⟨Z3317,(R Z7262 u52 52),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z5127,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6058,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u102 Z2782 102),(R Z6745 u52 52),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3596,(R (R Z7517 u44 44) u88 88),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3868,(R Z7736 u44 44),(R u65 Z71 65)⟩,⟨(R Z1046 u22 22),(R Z5326 u22 22),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2134,Z6234,Z2134,Z2134⟩,⟨Z3012,(R Z7048 u44 44),Z3012,Z3012⟩⟩,⟨⟨(R u79 (R u72 Z331 72) 79),Z4426,(R u79 (R u72 Z331 72) 79),(R u79 (R u72 Z331 72) 79)⟩,⟨Z1273,(R Z5504 u48 48),Z1273,Z1273⟩,⟨(R Z2344 u110 110),Z6494,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3214,(R (R Z7163 u44 44) u110 110),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5008 u48 48) u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1516,(R Z5847 u48 48),Z1516,Z1516⟩,⟨(R u113 Z2577 113),(R (R Z6642 u52 52) u104 104),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3415,Z7292,Z3415,Z3415⟩⟩,⟨⟨(R u79 Z787 79),(R Z5174 u48 48),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R Z1814 u100 100),Z6108,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u63 Z2811 63),(R Z6797 u88 88),(R u63 Z2811 63),(R u63 Z2811 63)⟩,⟨Z3642,(R (R Z7539 u88 88) u104 104),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4108 u48 48) u76 76),(R (R Z7763 u52 52) u110 110),Z141⟩,⟨Z1107,(R Z5367 u22 22),Z1107,Z1107⟩,⟨Z2170,(R Z6283 u52 52),Z2170,Z2170⟩,⟨(R (R Z3093 u28 28) u52 52),(R Z7085 u88 88),(R (R Z3093 u28 28) u52 52),(R (R Z3093 u28 28) u52 52)⟩⟩,⟨⟨Z406,(R Z4634 u48 48),Z406,Z406⟩,⟨(R u92 (R u90 Z1328 90) 92),Z5681,(R u92 (R u90 Z1328 90) 92),(R u92 (R u90 Z1328 90) 92)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6540,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3249 127),(R Z7195 u104 104),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z676,(R (R Z5051 u48 48) u76 76),Z676,Z676⟩,⟨Z1542,Z5872,Z1542,Z1542⟩,⟨Z2678,(R (R Z6678 u44 44) u52 52),Z2678,Z2678⟩,⟨Z3462,(R (R Z7380 u52 52) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5200 u22 22),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨(R u102 Z1899 102),(R Z6150 u44 44),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2874,(R Z6853 u52 52),Z2874,Z2874⟩,⟨Z3699,(R (R Z7559 u44 44) u88 88),Z3699,Z3699⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3769,(R (R Z7624 u44 44) u52 52),(R u65 Z23 65)⟩,⟨Z960,Z5257,Z960,Z960⟩,⟨Z2016,Z6190,Z2016,Z2016⟩,⟨(R u113 Z2943 113),(R Z6903 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4254 u22 22),(R (R (R Z7827 u52 52) u104 104) u110 110),(R u65 Z232 65)⟩,⟨Z1141,(R Z5405 u22 22),Z1141,Z1141⟩,⟨Z2224,(R Z6363 u88 88),Z2224,Z2224⟩,⟨(R u63 Z3126 63),Z7120,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z480 u26 26),(R (R Z4921 u22 22) u76 76),(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R u92 (R u90 Z1424 90) 92),(R Z5739 u48 48),(R u92 (R u90 Z1424 90) 92),(R u92 (R u90 Z1424 90) 92)⟩,⟨(R u113 Z2529 113),Z6568,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3271 63),(R Z7241 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z5086 u22 22),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1631 u28 28),(R Z6012 u44 44),(R Z1631 u28 28),(R Z1631 u28 28)⟩,⟨(R u113 Z2738 113),(R Z6704 u52 52),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3547,(R (R Z7479 u44 44) u110 110),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3847,(R (R Z7714 u104 104) u110 110),(R u1 Z43 1)⟩,⟨(R u92 Z1004 92),(R Z5309 u48 48),(R u92 Z1004 92),(R u92 Z1004 92)⟩,⟨Z2110,(R Z6215 u44 44),Z2110,Z2110⟩,⟨(R Z2990 u26 26),(R Z6998 u52 52),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u72 Z284 72),Z4322,(R Z7852 u52 52),(R u72 Z284 72)⟩,⟨Z1247,(R Z5460 u48 48),Z1247,Z1247⟩,⟨(R (R Z2293 u76 76) u100 100),(R Z6398 u88 88),(R (R Z2293 u76 76) u100 100),(R (R Z2293 u76 76) u100 100)⟩,⟨Z3186,Z7144,Z3186,Z3186⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z4950 u22 22) u76 76),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1490,Z5826,Z1490,Z1490⟩,⟨(R u49 Z2549 49),(R Z6616 u110 110),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,(R (R Z7274 u104 104) u110 110),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z5136,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u102 Z1755 102),(R Z6083 u44 44),(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2790,(R Z6757 u104 104),Z2790,Z2790⟩,⟨Z3615,(R Z7522 u88 88),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3880,(R (R Z7749 u44 44) u104 104),(R u1 Z100 1)⟩,⟨Z1053,(R (R Z5348 u22 22) u48 48),Z1053,Z1053⟩,⟨Z2142,Z6250,Z2142,Z2142⟩,⟨(R u63 Z3036 63),(R Z7063 u44 44),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4456 u48 48),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R u92 (R u90 Z1315 90) 92),(R Z5604 u48 48),(R u92 (R u90 Z1315 90) 92),(R u92 (R u90 Z1315 90) 92)⟩,⟨Z2355,Z6504,Z2355,Z2355⟩,⟨Z3225,(R (R Z7167 u52 52) u110 110),Z3225,Z3225⟩⟩,⟨⟨Z643,(R Z5031 u76 76),Z643,Z643⟩,⟨(R u90 Z1527 90),Z5855,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2609 49),(R Z6654 u44 44),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3432,(R (R Z7315 u44 44) u88 88),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z794 79),Z5182,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u36 Z1822 36),Z6118,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u127 Z2834 127),(R Z6815 u52 52),(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3660,(R (R Z7546 u88 88) u104 104),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4130,Z7768,(R Z162 u8 8)⟩,⟨Z1111,(R Z5371 u22 22),Z1111,Z1111⟩,⟨Z2177,Z6292,Z2177,Z2177⟩,⟨(R (R (R Z3097 u28 28) u44 44) u52 52),(R (R Z7090 u44 44) u88 88),(R (R (R Z3097 u28 28) u44 44) u52 52),(R (R (R Z3097 u28 28) u44 44) u52 52)⟩⟩,⟨⟨(R u1 Z426 1),(R Z4660 u48 48),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R u90 Z1332 90),(R Z5694 u48 48),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨(R (R Z2502 u104 104) u110 110),Z6546,(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,⟨(R u127 Z3253 127),(R Z7205 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z688,Z5058,Z688,Z688⟩,⟨Z1546,(R Z5939 u110 110),Z1546,Z1546⟩,⟨Z2691,(R Z6683 u44 44),Z2691,Z2691⟩,⟨Z3488,(R Z7400 u88 88),Z3488,Z3488⟩⟩,⟨⟨(R u90 Z901 90),(R Z5205 u22 22),(R u90 Z901 90),(R u90 Z901 90)⟩,⟨(R u102 Z1906 102),(R Z6155 u110 110),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R Z2884 u52 52),(R Z6868 u104 104),(R Z2884 u52 52),(R Z2884 u52 52)⟩,⟨Z3706,(R (R Z7564 u52 52) u88 88),Z3706,Z3706⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3813,(R Z7630 u52 52),(R u65 Z27 65)⟩,⟨Z966,(R Z5264 u48 48),Z966,Z966⟩,⟨(R Z2027 u104 104),Z6196,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2953 113),(R Z6948 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z244,(R Z4272 u22 22),(R (R Z7831 u52 52) u104 104),Z244⟩,⟨Z1168,(R Z5409 u22 22),Z1168,Z1168⟩,⟨Z2237,(R Z6378 u88 88),Z2237,Z2237⟩,⟨(R u127 Z3151 127),(R Z7125 u52 52),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z492,(R (R Z4933 u48 48) u76 76),Z492,Z492⟩,⟨(R u92 (R u90 Z1435 90) 92),(R Z5748 u48 48),(R u92 (R u90 Z1435 90) 92),(R u92 (R u90 Z1435 90) 92)⟩,⟨(R u113 Z2533 113),(R Z6587 u110 110),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3293 127),Z7246,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z734 15),Z5095,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z1659,(R Z6019 u52 52),Z1659,Z1659⟩,⟨Z2753,Z6711,Z2753,Z2753⟩,⟨Z3560,(R (R Z7494 u88 88) u104 104),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3858,(R (R Z7723 u44 44) u110 110),(R u65 Z63 65)⟩,⟨(R u92 Z1011 92),(R Z5316 u22 22),(R u92 Z1011 92),(R u92 Z1011 92)⟩,⟨Z2116,(R Z6223 u52 52),Z2116,Z2116⟩,⟨(R u90 Z3001 90),(R (R Z7019 u52 52) u104 104),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u102 (R u72 Z288 72) 102),Z4342,(R u102 (R u72 Z288 72) 102),(R u102 (R u72 Z288 72) 102)⟩,⟨(R Z1259 u26 26),Z5481,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2312,Z6416,Z2312,Z2312⟩,⟨Z3195,(R (R Z7154 u104 104) u110 110),Z3195,Z3195⟩⟩,⟨⟨Z576,(R Z4963 u76 76),Z576,Z576⟩,⟨Z1495,Z5831,Z1495,Z1495⟩,⟨(R u113 Z2569 113),Z6627,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3372,(R Z7280 u52 52),Z3372,Z3372⟩⟩,⟨⟨(R u79 Z754 79),(R Z5144 u48 48),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u36 Z1770 36),(R Z6090 u52 52),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2794,Z6763,Z2794,Z2794⟩,⟨Z3619,(R (R Z7527 u88 88) u110 110),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3886,(R Z7754 u44 44),(R u65 Z117 65)⟩,⟨Z1063,(R Z5355 u22 22),Z1063,Z1063⟩,⟨Z2146,Z6256,Z2146,Z2146⟩,⟨(R u127 Z3050 127),Z7072,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u72 Z380 72),Z4526,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u90 Z1320 90),(R Z5643 u48 48),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2370 u38 38) u48 48),(R Z6524 u52 52),(R (R Z2370 u38 38) u48 48),(R (R Z2370 u38 38) u48 48)⟩,⟨(R Z3229 u110 110),Z7177,(R Z3229 u110 110),(R Z3229 u110 110)⟩⟩,⟨⟨(R u79 Z648 79),(R Z5037 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u90 Z1533 90),(R Z5859 u48 48),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2623 113),(R Z6663 u52 52),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3439,(R Z7349 u110 110),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z5187 u48 48),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R (R u36 Z1843 36) u44 44) u52 52),Z6132,(R (R (R u36 Z1843 36) u44 44) u52 52),(R (R (R u36 Z1843 36) u44 44) u52 52)⟩,⟨(R u127 Z2846 127),(R Z6832 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3670,(R (R Z7550 u88 88) u104 104),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z194,Z4166,(R Z7795 u52 52),Z194⟩,⟨Z1121,(R Z5392 u22 22),Z1121,Z1121⟩,⟨(R Z2184 u110 110),(R Z6330 u44 44),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R u92 Z3107 92),Z7096,(R u92 Z3107 92),(R u92 Z3107 92)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4694 u48 48),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1341,Z5707,Z1341,Z1341⟩,⟨(R u49 Z2510 49),(R Z6552 u44 44),(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3257 127),(R (R Z7210 u44 44) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z692,Z5070,Z692,Z692⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5962,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R Z2697 u100 100),(R Z6688 u44 44),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3495,(R Z7410 u88 88),Z3495,Z3495⟩⟩,⟨⟨Z913,Z5211,Z913,Z913⟩,⟨(R u102 Z1960 102),Z6162,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R Z2907 u88 88),(R (R Z6878 u52 52) u110 110),(R Z2907 u88 88),(R Z2907 u88 88)⟩,⟨Z3722,(R Z7585 u52 52),Z3722,Z3722⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3742,Z7596,(R u1 Z8 1)⟩,⟨Z936,Z5220,Z936,Z936⟩,⟨(R (R (R u102 Z1974 102) u104 104) u110 110),Z6170,(R (R (R u102 Z1974 102) u104 104) u110 110),(R (R (R u102 Z1974 102) u104 104) u110 110)⟩,⟨Z2912,Z6888,Z2912,Z2912⟩⟩,⟨⟨(R u1 Z207 1),(R Z4190 u22 22),(R (R Z7812 u52 52) u110 110),(R u1 Z207 1)⟩,⟨(R Z1126 u88 88),(R Z5397 u22 22),(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨(R Z2211 u44 44),(R Z6340 u52 52),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R u92 Z3113 92),Z7101,(R u92 Z3113 92),(R u92 Z3113 92)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4718 u48 48),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u92 Z1369 92),Z5730,(R u92 Z1369 92),(R u92 Z1369 92)⟩,⟨(R u49 Z2518 49),(R Z6559 u52 52),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3262 127),Z7217,(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩,⟨⟨Z718,(R Z5077 u22 22),Z718,Z718⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5991,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2706 49),(R Z6695 u110 110),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3517,Z7453,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3828,(R Z7694 u52 52),(R u1 Z36 1)⟩,⟨Z973,(R Z5294 u48 48),Z973,Z973⟩,⟨Z2083,Z6203,Z2083,Z2083⟩,⟨Z2965,(R (R Z6956 u52 52) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R (R (R Z271 u8 8) u22 22) u38 38),(R (R Z4298 u22 22) u48 48),(R Z7841 u52 52),(R (R (R Z271 u8 8) u22 22) u38 38)⟩,⟨Z1187,(R Z5416 u22 22),Z1187,Z1187⟩,⟨Z2271,(R (R Z6386 u88 88) u110 110),Z2271,Z2271⟩,⟨(R u127 Z3163 127),(R Z7132 u44 44),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4941 u22 22) u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1464,Z5817,Z1464,Z1464⟩,⟨(R u113 Z2538 113),Z6595,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3299 127),(R Z7254 u52 52),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z743 79),Z5115,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z6035,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6738,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3579,(R Z7514 u88 88),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3863,(R Z7730 u52 52),(R u65 Z68 65)⟩,⟨Z1038,(R (R Z5323 u22 22) u48 48),Z1038,Z1038⟩,⟨Z2130,Z6230,Z2130,Z2130⟩,⟨(R u90 Z3009 90),(R Z7039 u88 88),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u15 Z318 15),Z4358,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u90 Z1267 90),Z5493,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2340,(R Z6440 u52 52),Z2340,Z2340⟩,⟨Z3201,(R Z7159 u110 110),Z3201,Z3201⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),(R Z5004 u76 76),(R (R Z591 u28 28) u44 44),(R (R Z591 u28 28) u44 44)⟩,⟨Z1503,(R Z5839 u48 48),Z1503,Z1503⟩,⟨(R u113 Z2574 113),(R (R Z6636 u44 44) u104 104),(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3380,(R (R Z7287 u52 52) u110 110),Z3380,Z3380⟩⟩,⟨⟨(R u15 Z761 15),(R Z5168 u48 48),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1811,Z6103,Z1811,Z1811⟩,⟨(R u102 Z2799 102),(R Z6788 u44 44),(R u102 Z2799 102),(R u102 Z2799 102)⟩,⟨Z3637,(R Z7533 u88 88),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4062 u76 76),(R (R Z7760 u44 44) u52 52),(R u65 Z129 65)⟩,⟨Z1072,(R Z5362 u22 22),Z1072,Z1072⟩,⟨Z2164,(R Z6276 u44 44),Z2164,Z2164⟩,⟨(R u127 Z3062 127),(R Z7079 u52 52),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R (R u72 Z403 72) u88 88) u104 104),Z4546,(R (R (R u72 Z403 72) u88 88) u104 104),(R (R (R u72 Z403 72) u88 88) u104 104)⟩,⟨(R u92 (R u90 Z1325 90) 92),Z5661,(R u92 (R u90 Z1325 90) 92),(R u92 (R u90 Z1325 90) 92)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6536,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3242 63),Z7186,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨(R u79 Z660 79),(R Z5048 u76 76),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1538 90),Z5868,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u113 Z2635 113),Z6671,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3456,Z7360,Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5195 u22 22),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1894 u38 38),Z6146,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2855,Z6846,Z2855,Z2855⟩,⟨Z3692,(R Z7556 u88 88),Z3692,Z3692⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3756,(R Z7617 u104 104),(R u65 Z20 65)⟩,⟨Z948,Z5246,Z948,Z948⟩,⟨Z1978,(R Z6178 u88 88),Z1978,Z1978⟩,⟨(R u49 Z2930 49),(R Z6896 u44 44),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4210,(R (R (R Z7824 u44 44) u52 52) u104 104),(R u65 Z225 65)⟩,⟨Z1130,(R Z5402 u22 22),Z1130,Z1130⟩,⟨Z2218,(R Z6358 u88 88),Z2218,Z2218⟩,⟨(R u92 Z3117 92),Z7106,(R u92 Z3117 92),(R u92 Z3117 92)⟩⟩,⟨⟨Z463,(R (R Z4905 u22 22) u76 76),Z463,Z463⟩,⟨Z1393,Z5736,Z1393,Z1393⟩,⟨(R u113 Z2526 113),Z6564,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3266 63),Z7225,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R Z722 u110 110),(R Z5083 u22 22),(R Z722 u110 110),(R Z722 u110 110)⟩,⟨(R Z1628 u28 28),Z6007,(R Z1628 u28 28),(R Z1628 u28 28)⟩,⟨(R u113 Z2731 113),(R Z6700 u110 110),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3525,(R (R Z7470 u104 104) u110 110),Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3832,(R Z7709 u52 52),(R u1 Z40 1)⟩,⟨(R (R Z996 u28 28) u52 52),(R Z5303 u48 48),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z2107,Z6211,Z2107,Z2107⟩,⟨Z2986,(R Z6987 u44 44),Z2986,Z2986⟩⟩,⟨⟨(R u72 Z276 72),(R Z4306 u22 22),(R (R Z7846 u44 44) u52 52),(R u72 Z276 72)⟩,⟨(R (R Z1203 u8 8) u22 22),Z5447,(R (R Z1203 u8 8) u22 22),(R (R Z1203 u8 8) u22 22)⟩,⟨(R (R Z2290 u76 76) u100 100),(R (R Z6391 u52 52) u88 88),(R (R Z2290 u76 76) u100 100),(R (R Z2290 u76 76) u100 100)⟩,⟨Z3175,(R Z7138 u104 104),Z3175,Z3175⟩⟩,⟨⟨(R u15 Z519 15),(R (R Z4947 u22 22) u76 76),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1478,Z5822,Z1478,Z1478⟩,⟨(R u49 Z2546 49),(R Z6610 u44 44),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3318,(R Z7265 u104 104),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z5131,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1712,Z6062,Z1712,Z1712⟩,⟨Z2783,Z6746,Z2783,Z2783⟩,⟨Z3602,(R (R Z7518 u88 88) u110 110),Z3602,Z3602⟩⟩⟩,⟨⟨⟨Z88,Z3874,(R Z7738 u52 52),Z88⟩,⟨(R Z1048 u22 22),(R Z5341 u22 22),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2135,(R Z6238 u88 88),Z2135,Z2135⟩,⟨Z3018,Z7051,Z3018,Z3018⟩⟩,⟨⟨(R u79 (R u72 Z334 72) 79),Z4442,(R u79 (R u72 Z334 72) 79),(R u79 (R u72 Z334 72) 79)⟩,⟨Z1274,(R Z5505 u48 48),Z1274,Z1274⟩,⟨(R Z2345 u110 110),Z6495,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3218,(R (R Z7164 u44 44) u52 52),Z3218,Z3218⟩⟩,⟨⟨(R u15 Z622 15),(R Z5009 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5848 u48 48),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨Z2593,(R Z6646 u104 104),Z2593,Z2593⟩,⟨Z3417,Z7296,Z3417,Z3417⟩⟩,⟨⟨(R u79 Z788 79),Z5177,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R Z1815 u100 100),Z6110,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u63 Z2814 63),(R (R Z6799 u88 88) u104 104),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3652,(R (R Z7541 u44 44) u88 88),Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z149,(R Z4110 u76 76),(R Z7765 u110 110),Z149⟩,⟨Z1108,(R Z5368 u22 22),Z1108,Z1108⟩,⟨Z2171,Z6286,Z2171,Z2171⟩,⟨(R (R Z3094 u28 28) u44 44),(R Z7087 u88 88),(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4636 u48 48),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 (R u90 Z1329 90) 92),(R Z5683 u48 48),(R u92 (R u90 Z1329 90) 92),(R u92 (R u90 Z1329 90) 92)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6542 u104 104),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3250 127),(R Z7199 u52 52),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z678,(R (R Z5053 u48 48) u76 76),Z678,Z678⟩,⟨(R u90 Z1543 90),Z5887,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨Z2684,(R (R Z6679 u44 44) u52 52),Z2684,Z2684⟩,⟨Z3463,(R (R Z7388 u44 44) u110 110),Z3463,Z3463⟩⟩,⟨⟨(R Z887 u22 22),(R Z5201 u22 22),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨(R u102 Z1900 102),(R Z6151 u44 44),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2875,(R (R Z6864 u44 44) u104 104),Z2875,Z2875⟩,⟨Z3701,(R (R Z7560 u44 44) u88 88),Z3701,Z3701⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3771,(R Z7626 u44 44),(R u65 Z24 65)⟩,⟨Z961,Z5260,Z961,Z961⟩,⟨Z2022,Z6193,Z2022,Z2022⟩,⟨(R u113 Z2946 113),Z6907,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z237 65),(R Z4262 u22 22),(R (R Z7828 u104 104) u110 110),(R u65 Z237 65)⟩,⟨Z1142,(R Z5406 u22 22),Z1142,Z1142⟩,⟨Z2229,(R Z6366 u88 88),Z2229,Z2229⟩,⟨(R u63 Z3127 63),(R Z7121 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z483 u26 26),(R Z4922 u76 76),(R Z483 u26 26),(R Z483 u26 26)⟩,⟨(R u92 Z1427 92),(R Z5743 u48 48),(R u92 Z1427 92),(R u92 Z1427 92)⟩,⟨(R u113 Z2530 113),(R Z6582 u44 44),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3273 63),(R Z7243 u44 44),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z730 15),(R Z5087 u22 22),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R u92 Z1644 92),(R Z6015 u110 110),(R u92 Z1644 92),(R u92 Z1644 92)⟩,⟨(R u113 Z2739 113),(R Z6706 u52 52),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3553,(R Z7486 u52 52),Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3848,(R (R Z7715 u52 52) u104 104),(R u1 Z44 1)⟩,⟨(R u92 Z1005 92),Z5311,(R u92 Z1005 92),(R u92 Z1005 92)⟩,⟨Z2112,(R Z6216 u44 44),Z2112,Z2112⟩,⟨(R Z2991 u26 26),Z6999,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u72 Z285 72),Z4326,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨Z1248,Z5461,Z1248,Z1248⟩,⟨(R (R Z2294 u76 76) u100 100),(R Z6399 u88 88),(R (R Z2294 u76 76) u100 100),(R (R Z2294 u76 76) u100 100)⟩,⟨Z3188,(R Z7145 u104 104),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4951 u22 22) u76 76),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1491,Z5827,Z1491,Z1491⟩,⟨(R u49 Z2550 49),(R Z6618 u52 52),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3326,(R (R Z7275 u52 52) u104 104),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),Z5140,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u102 Z1756 102),(R Z6084 u44 44),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u102 Z2791 102),(R Z6759 u44 44),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3616,(R (R Z7524 u88 88) u104 104),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3881,(R (R Z7751 u52 52) u104 104),(R u1 Z104 1)⟩,⟨Z1057,(R Z5349 u22 22),Z1057,Z1057⟩,⟨Z2143,Z6252,Z2143,Z2143⟩,⟨(R u63 Z3037 63),(R Z7068 u88 88),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4458,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u92 (R u90 Z1316 90) 92),Z5605,(R u92 (R u90 Z1316 90) 92),(R u92 (R u90 Z1316 90) 92)⟩,⟨Z2358,(R Z6514 u44 44),Z2358,Z2358⟩,⟨(R Z3226 u110 110),(R Z7169 u110 110),(R Z3226 u110 110),(R Z3226 u110 110)⟩⟩,⟨⟨(R u79 Z645 79),(R (R Z5032 u48 48) u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1530,Z5856,Z1530,Z1530⟩,⟨(R u49 Z2610 49),(R Z6655 u44 44),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R (R Z7317 u52 52) u88 88),Z3433,Z3433⟩⟩,⟨⟨Z811,(R Z5183 u48 48),Z811,Z811⟩,⟨(R u36 Z1825 36),Z6126,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u127 Z2837 127),Z6817,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3661,(R (R (R Z7547 u44 44) u88 88) u104 104),Z3661,Z3661⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z4138,(R (R Z7777 u44 44) u104 104),(R u72 Z173 72)⟩,⟨Z1112,(R Z5372 u22 22),Z1112,Z1112⟩,⟨Z2178,Z6306,Z2178,Z2178⟩,⟨(R u92 Z3101 92),(R (R Z7091 u88 88) u110 110),(R u92 Z3101 92),(R u92 Z3101 92)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4678 u48 48),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u90 Z1333 90),(R Z5698 u48 48),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R (R Z2504 u104 104) u110 110),Z6547,(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,⟨(R u127 Z3254 127),(R Z7207 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z689,Z5061,Z689,Z689⟩,⟨Z1550,(R Z5942 u52 52),Z1550,Z1550⟩,⟨(R Z2694 u100 100),(R Z6684 u44 44),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3489,(R (R Z7404 u88 88) u104 104),Z3489,Z3489⟩⟩,⟨⟨(R u90 Z904 90),(R Z5206 u22 22),(R u90 Z904 90),(R u90 Z904 90)⟩,⟨Z1923,(R Z6158 u52 52),Z1923,Z1923⟩,⟨Z2886,(R (R Z6874 u44 44) u110 110),Z2886,Z2886⟩,⟨Z3716,(R (R Z7565 u52 52) u88 88),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3814,(R Z7631 u52 52),(R u65 Z28 65)⟩,⟨Z967,Z5265,Z967,Z967⟩,⟨(R Z2028 u104 104),Z6198,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6949 u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z247,(R Z4282 u22 22),(R Z7832 u104 104),Z247⟩,⟨(R Z1176 u88 88),(R (R Z5412 u22 22) u48 48),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2238,(R Z6379 u88 88),Z2238,Z2238⟩,⟨(R u127 Z3152 127),Z7128,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z495 90),(R Z4934 u76 76),(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u92 Z1438 92),(R Z5749 u48 48),(R u92 Z1438 92),(R u92 Z1438 92)⟩,⟨(R u113 Z2534 113),(R Z6588 u110 110),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3294 127),Z7247,(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),Z5097,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z6023,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R Z2774 u38 38),Z6712,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3561,(R (R Z7496 u44 44) u88 88),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3859,(R (R Z7724 u44 44) u52 52),(R u65 Z64 65)⟩,⟨Z1012,(R Z5319 u22 22),Z1012,Z1012⟩,⟨Z2119,(R Z6224 u52 52),Z2119,Z2119⟩,⟨Z3003,(R Z7024 u52 52),Z3003,Z3003⟩⟩,⟨⟨(R u102 (R u72 Z289 72) 102),Z4346,(R u102 (R u72 Z289 72) 102),(R u102 (R u72 Z289 72) 102)⟩,⟨(R Z1260 u26 26),(R Z5484 u48 48),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2318,(R Z6430 u44 44),Z2318,Z2318⟩,⟨Z3196,(R (R Z7155 u52 52) u104 104),Z3196,Z3196⟩⟩,⟨⟨(R Z587 u44 44),(R Z4991 u76 76),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1496,(R Z5832 u48 48),Z1496,Z1496⟩,⟨(R u113 Z2570 113),Z6628,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3373,(R (R Z7283 u44 44) u110 110),Z3373,Z3373⟩⟩,⟨⟨(R u79 Z755 79),Z5145,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1783,(R Z6091 u52 52),Z1783,Z1783⟩,⟨(R u102 Z2795 102),(R Z6772 u104 104),(R u102 Z2795 102),(R u102 Z2795 102)⟩,⟨Z3620,(R (R Z7528 u52 52) u88 88),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3915,(R Z7755 u110 110),(R u65 Z118 65)⟩,⟨Z1064,(R Z5356 u22 22),Z1064,Z1064⟩,⟨Z2153,Z6262,Z2153,Z2153⟩,⟨(R u127 Z3051 127),Z7074,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u72 Z390 72),(R Z4538 u48 48),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R u90 Z1321 90),(R Z5647 u48 48),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R (R Z2374 u38 38) u48 48),Z6526,(R (R Z2374 u38 38) u48 48),(R (R Z2374 u38 38) u48 48)⟩,⟨(R u63 Z3233 63),Z7178,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u79 Z656 79),(R (R Z5038 u48 48) u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1534,Z5861,Z1534,Z1534⟩,⟨(R u113 Z2624 113),(R Z6664 u52 52),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3446,Z7353,Z3446,Z3446⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5189 u48 48),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R (R u36 Z1844 36) u44 44) u52 52),Z6135,(R (R (R u36 Z1844 36) u44 44) u52 52),(R (R (R u36 Z1844 36) u44 44) u52 52)⟩,⟨(R u127 Z2847 127),(R Z6836 u52 52),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3683,(R (R Z7551 u88 88) u104 104),Z3683,Z3683⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4170,(R (R Z7800 u52 52) u104 104),(R u1 Z195 1)⟩,⟨Z1122,(R (R Z5393 u22 22) u48 48),Z1122,Z1122⟩,⟨(R Z2185 u110 110),(R Z6331 u44 44),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3109,Z7097,Z3109,Z3109⟩⟩,⟨⟨(R u65 Z446 65),(R Z4696 u48 48),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,Z5725,Z1355,Z1355⟩,⟨(R u49 Z2511 49),(R Z6554 u110 110),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3258 127),(R (R Z7211 u88 88) u110 110),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z694,Z5072,Z694,Z694⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5963,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R Z2698 u100 100),(R (R Z6690 u52 52) u110 110),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3496,(R Z7439 u44 44),Z3496,Z3496⟩⟩,⟨⟨Z917,Z5214,Z917,Z917⟩,⟨(R u102 Z1969 102),Z6164,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6881 u52 52),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩,⟨Z3724,Z7589,Z3724,Z3724⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30430 ok30430)
