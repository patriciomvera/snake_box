import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s35405 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3539279) (lf 1098999269317050460) (lf 57349)) (node (lf 15503646887) (lf 954858784151683096) (lf 15503646887) (lf 15503646887)) (node (lf 120410953392339) (lf 1008926169741606988) (lf 120410953392339) (lf 120410953392339)) (node (lf 13724918087124272316500) (lf 990873288056471572) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171595) (lf 3539325) (lf 1171595) (lf 1171595)) (node (lf 16443187349) (lf 819740898920677404) (lf 16443187349) (lf 16443187349)) (node (lf 120410684874907) (lf 134153237332004) (lf 120410684874907) (lf 120410684874907)) (node (lf 8255266875) (lf 14093533220) (lf 8255266875) (lf 8255266875))) (node (node (lf 15944596496403) (lf 107214598111286) (lf 15944596496403) (lf 15944596496403)) (node (lf 1423172670715281436) (lf 8043645202929371578414) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 942183) (lf 945863686705791044) (lf 942183) (lf 942183)) (node (lf 8658067521) (lf 129756331606064) (lf 8658067521) (lf 8658067521))) (node (node (lf 14832378013) (lf 6420169578360718196752) (lf 14832378013) (lf 14832378013)) (node (lf 1477237857281687620) (lf 9298023806540972556346) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16846266603) (lf 882780298319003656) (lf 16846266603) (lf 16846266603)) (node (lf 3309863) (lf 1062964968028782652) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1597579) (lf 3440987) (lf 1597579) (lf 1597579)) (node (lf 10994736881380318601250) (lf 954865381221548056) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 46734814781461) (lf 115461539487826) (lf 46734814781461) (lf 46734814781461)) (node (lf 16980549861) (lf 127553281785876) (lf 16980549861) (lf 16980549861))) (node (node (lf 85771571773572) (lf 107212047974416) (lf 85771571773572) (lf 85771571773572)) (node (lf 101717107957927) (lf 8265006121918684200988) (lf 101717107957927) (lf 101717107957927)) (node (lf 68725718605853) (lf 1098983323848310826) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727329366109) (lf 107763280150566) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 3691192343) (lf 107215269232704) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 1116988373153185838) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1990819) (lf 945866985240674378) (lf 1990819) (lf 1990819)) (node (lf 3219847) (lf 107764085456946) (lf 3219847) (lf 3219847))) (node (node (lf 1564833) (lf 9297942718657935556624) (lf 1564833) (lf 1564833)) (node (lf 129206509461643) (lf 9298276008120105762874) (lf 129206509461643) (lf 129206509461643)) (node (lf 16980484331) (lf 828737102253850632) (lf 16980484331) (lf 16980484331)) (node (lf 3424567) (lf 13960249412) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13221666949) (lf 3309923) (lf 13221666949) (lf 13221666949)) (node (lf 25841409253391) (lf 138546787188760) (lf 25841409253391) (lf 25841409253391)) (node (lf 134705007206549) (lf 9127583752) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577650871) (lf 127550328537124) (lf 16577650871) (lf 16577650871))) (node (node (lf 1187857) (lf 113262784528408) (lf 1187857) (lf 1187857)) (node (lf 1405189058732695606) (lf 8043735265026314502172) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 121510733455517) (lf 127550328922160) (lf 121510733455517) (lf 121510733455517)) (node (lf 9445872513900345131228) (lf 1098992669697146922) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10330428900450345598984) (lf 113262784528456) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1728707) (lf 864791188845625398) (lf 1728707) (lf 1728707)) (node (lf 16443613413) (lf 14093639762) (lf 16443613413) (lf 16443613413)) (node (lf 3522833) (lf 936857586492817464) (lf 3522833) (lf 3522833))) (node (node (lf 6509830169) (lf 9150449830861283524624) (lf 6509830169) (lf 6509830169)) (node (lf 43435743043599) (lf 9298086860234290741312) (lf 43435743043599) (lf 43435743043599)) (node (lf 7449976881) (lf 936857583271591944) (lf 7449976881) (lf 7449976881)) (node (lf 3506497) (lf 9003074065242245660740) (lf 3506497) (lf 3506497)))) (node (node (node (lf 1122313) (lf 3342709) (lf 1122313) (lf 1122313)) (node (lf 1369129474381430800) (lf 1117015860944044056) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1108007568553951430) (lf 1062954525352886292) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 141303956283625) (lf 114362363183140) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3422724115) (lf 1116999920441557020) (lf 3422724115) (lf 3422724115)) (node (lf 94902964506261946789871642) (lf 8043600166933097791534) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1827035) (lf 14966784056) (lf 1827035) (lf 1827035)) (node (lf 2105591) (lf 114362363183152) (lf 2105591) (lf 2105591))) (node (node (lf 14698373275) (lf 1008926174237950042) (lf 14698373275) (lf 14698373275)) (node (lf 56630687883271) (lf 1116992771199696950) (lf 56630687883271) (lf 56630687883271)) (node (lf 15503777959) (lf 1062970471157170268) (lf 15503777959) (lf 15503777959)) (node (lf 3490077) (lf 990899676335603772) (lf 3490077) (lf 3490077))) (node (node (lf 1400995) (lf 9298275985030361579536) (lf 1400995) (lf 1400995)) (node (lf 123709085573265) (lf 981901273039798344) (lf 123709085573265) (lf 123709085573265)) (node (lf 16443662547) (lf 129751499767816) (lf 16443662547) (lf 16443662547)) (node (lf 3408201) (lf 13960298570) (lf 3408201) (lf 3408201))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3277139) (lf 120960372670546) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 1116988373152940056) (lf 12416508041) (lf 12416508041)) (node (lf 120410819158163) (lf 1135043453861691468) (lf 120410819158163) (lf 120410819158163)) (node (lf 136905641320661) (lf 8117450179329202356244) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 11476787339) (lf 3441023) (lf 11476787339) (lf 11476787339)) (node (lf 16376021140) (lf 9150404801462079504412) (lf 16376021140) (lf 16376021140)) (node (lf 9224371956933029609626) (lf 11140849702) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 16980599003) (lf 16375513124) (lf 16980599003) (lf 16980599003))) (node (node (lf 10182981044251920580612) (lf 1116999922186387510) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 1564735) (lf 95662612480046) (lf 1564735) (lf 1564735)) (node (lf 1925349) (lf 990899676537126980) (lf 1925349) (lf 1925349)) (node (lf 1056865) (lf 14764703792) (lf 1056865) (lf 1056865))) (node (node (lf 270359) (lf 702640711807500304) (lf 270359) (lf 270359)) (node (lf 1663051) (lf 1116994970222919738) (lf 1663051) (lf 1663051)) (node (lf 16040943787) (lf 1062924286098178056) (lf 16040943787) (lf 16040943787)) (node (lf 3260715) (lf 16375513148) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1089541) (lf 3277149) (lf 1089541) (lf 1089541)) (node (lf 11745452171) (lf 105557948629016) (lf 11745452171) (lf 11745452171)) (node (lf 64327672045589) (lf 666607518017028104) (lf 64327672045589) (lf 64327672045589)) (node (lf 2023543) (lf 9003001981259928535060) (lf 2023543) (lf 2023543))) (node (node (lf 3154255887) (lf 981874338628845584) (lf 3154255887) (lf 3154255887)) (node (lf 100617327796375) (lf 954848888547246108) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725987057741) (lf 107758515421232) (lf 68725987057741) (lf 68725987057741)) (node (lf 114852675792889672658419804) (lf 120957419880486) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12282159251) (lf 954868679756505152) (lf 12282159251) (lf 12282159251)) (node (lf 140750441922744) (lf 7896161322331974303790) (lf 140750441922744) (lf 140750441922744)) (node (lf 7852597349) (lf 1062960575552520266) (lf 7852597349) (lf 7852597349)) (node (lf 3293443) (lf 13960101938) (lf 3293443) (lf 3293443))) (node (node (lf 1826971) (lf 7896026197850478526480) (lf 1826971) (lf 1826971)) (node (lf 1053962173196812426) (lf 981890277923422272) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 909419) (lf 114358336585736) (lf 909419) (lf 909419)) (node (lf 3359035) (lf 115461874925636) (lf 3359035) (lf 3359035)))) (node (node (node (lf 4764803079) (lf 3244397) (lf 4764803079) (lf 4764803079)) (node (lf 91277957943850287122137102) (lf 119852807847960) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1098999269653364884) (lf 1062954524547579912) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 66528440393785) (lf 101159096746020) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 1225005489071464462) (lf 136350381572120) (lf 1225005489071464462) (lf 1225005489071464462)) (node (lf 16711622839) (lf 8265105201110486532124) (lf 16711622839) (lf 16711622839)) (node (lf 139103322218653) (lf 114362028539954) (lf 139103322218653) (lf 139103322218653)) (node (lf 1139548161054703836) (lf 114361155076144) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 3959660571) (lf 123158389325896) (lf 3959660571) (lf 3959660571)) (node (lf 42336097181701) (lf 8265006136212335362102) (lf 42336097181701) (lf 42336097181701)) (node (lf 1892455) (lf 1062964973599031378) (lf 1892455) (lf 1892455)) (node (lf 3293461) (lf 8707773031077955321912) (lf 3293461) (lf 3293461))) (node (node (lf 10805813393) (lf 981863889644355600) (lf 10805813393) (lf 10805813393)) (node (lf 114912858300615) (lf 9150539929242110165056) (lf 114912858300615) (lf 114912858300615)) (node (lf 13577380159482921549872) (lf 936859782294880264) (lf 13577380159482921549872) (lf 13577380159482921549872)) (node (lf 3195205) (lf 13960265798) (lf 3195205) (lf 3195205)))) (node (node (node (lf 40133852209157) (lf 3449251) (lf 40133852209157) (lf 40133852209157)) (node (lf 11289920813158002606098) (lf 6862972507520915324956) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 9076798001593970114710) (lf 105015306240036) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 1153058410315284712) (lf 1062957271447273508) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 5570453523) (lf 837765192699297838) (lf 5570453523) (lf 5570453523)) (node (lf 102816351084699) (lf 7084387489496965791790) (lf 102816351084699) (lf 102816351084699)) (node (lf 1585337444088922204) (lf 107764957872188) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 2056439) (lf 1062957271447273520) (lf 2056439) (lf 2056439))) (node (node (lf 51131384569877) (lf 819734300642705424) (lf 51131384569877) (lf 51131384569877)) (node (lf 98531217821732469624815622) (lf 9150539923744552026166) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8121032805) (lf 666607514057605128) (lf 8121032805) (lf 8121032805)) (node (lf 3440927) (lf 13288128572) (lf 3440927) (lf 3440927))) (node (node (lf 1315106069256880132) (lf 864776894657298456) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123159329751184) (lf 1117010363385823304) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315731) (lf 81367081975828) (lf 16846315731) (lf 16846315731)) (node (lf 3162443) (lf 120959835799626) (lf 3162443) (lf 3162443))))) (node (node (node (node (lf 1335429) (lf 3359063) (lf 9003002015344788996178) (lf 1335429)) (node (lf 12349390984) (lf 100060658843672) (lf 12349390984) (lf 12349390984)) (node (lf 8929188018558074372242) (lf 9298140914424935563348) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 16443662549) (lf 111060607123476) (lf 16443662549) (lf 16443662549))) (node (node (lf 13624500363) (lf 89619861536784) (lf 13624500363) (lf 13624500363)) (node (lf 65424767508531) (lf 7822257242551085383708) (lf 65424767508531) (lf 65424767508531)) (node (lf 53332555817037) (lf 882798991828877354) (lf 53332555817037) (lf 53332555817037)) (node (lf 16846250203) (lf 91263492030502) (lf 16846250203) (lf 16846250203))) (node (node (lf 117108525670547) (lf 102265520750650) (lf 117108525670547) (lf 117108525670547)) (node (lf 516143) (lf 1008901980485648430) (lf 516143) (lf 516143)) (node (lf 1925351) (lf 909835989198389318) (lf 1925351) (lf 1925351)) (node (lf 17249050849) (lf 1044956066809086000) (lf 17249050849) (lf 17249050849))) (node (node (lf 221199) (lf 7084333429808762830864) (lf 221199) (lf 221199)) (node (lf 58829979623499) (lf 1008908577555447866) (lf 58829979623499) (lf 58829979623499)) (node (lf 9224444023324234301610) (lf 74770817613832) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3178801) (lf 108864805060676) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483200005) (lf 3408225) (lf 2483200005) (lf 2483200005)) (node (lf 15771984011) (lf 1116998268757737496) (lf 15771984011) (lf 15771984011)) (node (lf 121510330785989) (lf 860285394489851912) (lf 121510330785989) (lf 121510330785989)) (node (lf 16712130803) (lf 11408850980) (lf 16712130803) (lf 16712130803))) (node (node (lf 9731956871) (lf 95668450738200) (lf 9731956871) (lf 9731956871)) (node (lf 9076653869361651925142) (lf 1134992876326420508) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 51132995575837) (lf 111057050353712) (lf 51132995575837) (lf 51132995575837)) (node (lf 114852675792886373586534460) (lf 801734196187250730) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14429905047) (lf 981891934036115520) (lf 14429905047) (lf 14429905047)) (node (lf 1597507) (lf 9150548926545760272430) (lf 1597507) (lf 1597507)) (node (lf 7315693637) (lf 1704127) (lf 7315693637) (lf 7315693637)) (node (lf 3211529) (lf 114361557811256) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627507527822) (lf 837748700360425488) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 59929625469003) (lf 927847081589702720) (lf 59929625469003) (lf 59929625469003)) (node (lf 7449731119) (lf 7453367386077380771848) (lf 7449731119) (lf 7449731119)) (node (lf 3522875) (lf 127556503011396) (lf 3522875) (lf 3522875)))) (node (node (node (lf 11208302727) (lf 3441009) (lf 11208302727) (lf 11208302727)) (node (lf 1071961176664260774) (lf 1117005965339246616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1761367) (lf 105013292957716) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950943288) (lf 1098979471933243428) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 14026940559) (lf 837759151358033948) (lf 14026940559) (lf 14026940559)) (node (lf 1581241) (lf 9150593952646429409308) (lf 1581241) (lf 1581241)) (node (lf 1135030266232520860) (lf 1044940128856637490) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 1056863) (lf 107756703416368) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 138551552344136) (lf 10537361555) (lf 10537361555)) (node (lf 97926681115943859833552900) (lf 963870381587365942) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16040927463) (lf 14764728412) (lf 16040927463) (lf 16040927463)) (node (lf 3424537) (lf 120958627840056) (lf 3424537) (lf 3424537))) (node (node (lf 15100813457) (lf 927820693310636048) (lf 15100813457) (lf 15100813457)) (node (lf 114912858267791) (lf 9150593972437638709312) (lf 114912858267791) (lf 114912858267791)) (node (lf 1657395038865129520) (lf 13959757832) (lf 1657395038865129520) (lf 1657395038865129520)) (node (lf 3342661) (lf 115462009143366) (lf 3342661) (lf 3342661)))) (node (node (node (lf 9740205143286557491204) (lf 3187075) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 16308953267) (lf 7600842270470639566876) (lf 16308953267) (lf 16308953267)) (node (lf 104576584825608357357961242) (lf 111063492804644) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 1153058410315186360) (lf 114362765885476) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 95668450983982) (lf 14161191059) (lf 14161191059)) (node (lf 1126004372998078634) (lf 8264979110216524578862) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 141302345474257) (lf 115461539381308) (lf 141302345474257) (lf 141302345474257)) (node (lf 2023615) (lf 114362765885488) (lf 2023615) (lf 2023615))) (node (node (lf 10478164998020239958042) (lf 79169937670160) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1035945575865442498) (lf 9298167919530025418806) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16712016101) (lf 936830095480487944) (lf 16712016101) (lf 16712016101)) (node (lf 3178789) (lf 1062960569982206012) (lf 3178789) (lf 3178789))) (node (node (lf 30239724199943) (lf 1008892084880637976) (lf 30239724199943) (lf 30239724199943)) (node (lf 50033618231379) (lf 1135030259721961544) (lf 50033618231379) (lf 50033618231379)) (node (lf 2007157) (lf 891794094777827348) (lf 2007157) (lf 2007157)) (node (lf 3391821) (lf 14094565458) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 1335431) (lf 3490135) (lf 129757942218856) (lf 1335431)) (node (lf 127555698213000) (lf 1135007169977434136) (lf 127555698213000) (lf 127555698213000)) (node (lf 51132995625029) (lf 9298276023513268551766) (lf 51132995625029) (lf 51132995625029)) (node (lf 136905641205973) (lf 115458653700116) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 10537279621) (lf 819744752043212816) (lf 10537279621) (lf 10537279621)) (node (lf 93696104730989123407855654) (lf 864776895462899740) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 68725718605909) (lf 945860936517435434) (lf 68725718605909) (lf 68725718605909)) (node (lf 2072701) (lf 101166210285606) (lf 2072701) (lf 2072701))) (node (node (lf 14295408773) (lf 105564055601216) (lf 14295408773) (lf 14295408773)) (node (lf 1564847) (lf 954858784151928878) (lf 1564847) (lf 1564847)) (node (lf 1990891) (lf 990900782491205702) (lf 1990891) (lf 1990891)) (node (lf 17248821441) (lf 1099008059235991600) (lf 17248821441) (lf 17248821441))) (node (node (lf 86441664369572614215221262) (lf 7895990169053459496976) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291179273090748661770) (lf 9150539925943575281722) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 68726792478797) (lf 7231925392399170682888) (lf 68726792478797) (lf 68726792478797)) (node (lf 3277107) (lf 936859786321412164) (lf 3277107) (lf 3277107)))) (node (node (node (lf 10000343173) (lf 3514795) (lf 10000343173) (lf 10000343173)) (node (lf 1933482) (lf 117653516124184) (lf 1933482) (lf 1933482)) (node (lf 117112149942421) (lf 909832137216704520) (lf 117112149942421) (lf 117112149942421)) (node (lf 16577880279) (lf 108856349163556) (lf 16577880279) (lf 16577880279))) (node (node (lf 13892706443) (lf 107215269134360) (lf 13892706443) (lf 13892706443)) (node (lf 35737953558553) (lf 981870486714155036) (lf 35737953558553) (lf 35737953558553)) (node (lf 123709890978005) (lf 115455096930352) (lf 123709890978005) (lf 123709890978005)) (node (lf 141304224719085) (lf 936856486041649194) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 84626873552489231146975240) (lf 1116999922857476160) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 680003) (lf 9298276001523035996206) (lf 680003) (lf 680003)) (node (lf 6778560549) (lf 127557309030504) (lf 6778560549) (lf 6778560549)) (node (lf 3375377) (lf 107764488110136) (lf 3375377) (lf 3375377))) (node (node (lf 4362346525) (lf 864770298393133072) (lf 4362346525) (lf 4362346525)) (node (lf 1495254456089550922) (lf 1008911876090331200) (lf 1495254456089550922) (lf 1495254456089550922)) (node (lf 16040911023) (lf 8117450172732132589576) (lf 16040911023) (lf 16040911023)) (node (lf 3375425) (lf 8707854102468317904964) (lf 3375425) (lf 3375425)))) (node (node (node (lf 11208417415) (lf 3539313) (lf 11208417415) (lf 11208417415)) (node (lf 35737416622097) (lf 1117009263874179096) (lf 35737416622097) (lf 35737416622097)) (node (lf 12618104422856248672278) (lf 114359142178836) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13872528070710125199416) (lf 120952453562404) (lf 13872528070710125199416) (lf 13872528070710125199416))) (node (node (lf 14027071633) (lf 85767007526940) (lf 14027071633) (lf 14027071633)) (node (lf 33539064487979) (lf 819750794525327406) (lf 33539064487979) (lf 33539064487979)) (node (lf 778331) (lf 114362028589112) (lf 778331) (lf 778331)) (node (lf 974959) (lf 129749620326448) (lf 974959) (lf 974959))) (node (node (lf 12550627475) (lf 1008919577168183374) (lf 12550627475) (lf 12550627475)) (node (lf 1026937276495052932) (lf 954863182198439990) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911047) (lf 15838576735) (lf 16040911047) (lf 16040911047)) (node (lf 3244315) (lf 8707854095871248138296) (lf 3244315) (lf 3244315))) (node (node (lf 319523) (lf 1116971880478769168) (lf 319523) (lf 319523)) (node (lf 8191291231262545068174) (lf 116553870311496) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7852679219) (lf 115457848393736) (lf 7852679219) (lf 7852679219)) (node (lf 3260743) (lf 134153707094086) (lf 3260743) (lf 3260743)))) (node (node (node (lf 1138699) (lf 3416479) (lf 1138699) (lf 1138699)) (node (lf 8929061901273685835922) (lf 9150368772665060474908) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510733439131) (lf 778276) (lf 121510733439131) (lf 121510733439131)) (node (lf 8389615723) (lf 115462680231972) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 1116988376039227438) (lf 14161240211) (lf 14161240211)) (node (lf 35738222026781) (lf 864786791067549742) (lf 35738222026781) (lf 35738222026781)) (node (lf 1153045214564941984) (lf 909834889686761540) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 2105473) (lf 115462680231984) (lf 2105473) (lf 2105473))) (node (node (lf 121506572230805) (lf 981863889643962384) (lf 121506572230805) (lf 121506572230805)) (node (lf 57729259987013) (lf 7600923351756606799930) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742763) (lf 9002677715489687502856) (lf 7315742763) (lf 7315742763)) (node (lf 3309861) (lf 129756331606076) (lf 3309861) (lf 3309861))) (node (node (lf 12282355879) (lf 837765192095219736) (lf 12282355879) (lf 12282355879)) (node (lf 102157552558725185994768402) (lf 981901273039798348) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867093) (lf 1044916484390125588) (lf 68727597867093) (lf 68727597867093)) (node (lf 3408207) (lf 15839395948) (lf 3408207) (lf 3408207)))))) (node (node (node (node (node (lf 90117) (lf 3162451) (lf 1062977069367787624) (lf 90117)) (node (lf 15503515783) (lf 963865983540641816) (lf 15503515783) (lf 15503515783)) (node (lf 133605092925651) (lf 1135026961187029068) (lf 133605092925651) (lf 133605092925651)) (node (lf 13724936101522781798484) (lf 7453367392674450538516) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1269899) (lf 3359103) (lf 1269899) (lf 1269899)) (node (lf 12349489300) (lf 819740899189112860) (lf 12349489300) (lf 12349489300)) (node (lf 9224371956933029675210) (lf 882796792805621798) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8255135803) (lf 14764703780) (lf 8255135803) (lf 8255135803))) (node (node (lf 15944596496389) (lf 100066497495094) (lf 15944596496389) (lf 15944596496389)) (node (lf 1423205656265465914) (lf 8265006131814288850990) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 942187) (lf 945863680263340100) (lf 942187) (lf 942187)) (node (lf 1056889) (lf 134154378182704) (lf 1056889) (lf 1056889))) (node (node (lf 14832345237) (lf 6862891436130552741904) (lf 14832345237) (lf 14832345237)) (node (lf 1477220814650114056) (lf 102259682246714) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 15906726091) (lf 909801896485879816) (lf 15906726091) (lf 15906726091)) (node (lf 3326247) (lf 14764703804) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1335443) (lf 3473755) (lf 1335443) (lf 1335443)) (node (lf 10994736874783047434250) (lf 981886979388424216) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 64327135158293) (lf 1564767) (lf 64327135158293) (lf 64327135158293)) (node (lf 16980549845) (lf 129752305074196) (lf 16980549845) (lf 16980549845))) (node (node (lf 1171471) (lf 89619861962768) (lf 1171471) (lf 1171471)) (node (lf 135802102669491) (lf 9150449837458353291292) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555767885) (lf 105015306240048) (lf 53332555767885) (lf 53332555767885)) (node (lf 68727329366077) (lf 13960003622) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838675991) (lf 927847087293972544) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288176160) (lf 1135002771931103278) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 8929278100447367282850) (lf 945866978798223434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3227907) (lf 108863597101106) (lf 3227907) (lf 3227907))) (node (node (lf 1269911) (lf 7084369458605781860368) (lf 1269911) (lf 1269911)) (node (lf 1053962173398212802) (lf 105558217130048) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16980484325) (lf 936849886690082824) (lf 16980484325) (lf 16980484325)) (node (lf 3506487) (lf 990906280384888900) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1105927) (lf 3342691) (lf 1105927) (lf 1105927)) (node (lf 61026049810471) (lf 113254932774936) (lf 61026049810471) (lf 61026049810471)) (node (lf 134704470204565) (lf 990896930509520904) (lf 134704470204565) (lf 134704470204565)) (node (lf 9150697582724241866934) (lf 134148203610148) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 26939175854089) (lf 117660831105048) (lf 26939175854089) (lf 26939175854089)) (node (lf 1405189058732695576) (lf 8265096193911231774748) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 139103053766813) (lf 134153237332016) (lf 139103053766813) (lf 139103053766813)) (node (lf 1153060609606975724) (lf 120957688315946) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 10330428900450345582600) (lf 116561319460936) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1613893) (lf 864791189114060854) (lf 1613893) (lf 1613893)) (node (lf 15906676933) (lf 990907379560972370) (lf 15906676933) (lf 15906676933)) (node (lf 3178773) (lf 108863999754296) (lf 3178773) (lf 3178773))) (node (node (lf 4362346513) (lf 9298023783451228373008) (lf 4362346513) (lf 4362346513)) (node (lf 12322920488879339946054) (lf 7896161332227578953792) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 7315726385) (lf 108860778528776) (lf 7315726385) (lf 7315726385)) (node (lf 3522881) (lf 936859786455629894) (lf 3522881) (lf 3522881)))) (node (node (node (lf 13745036271623) (lf 3252619) (lf 13745036271623) (lf 13745036271623)) (node (lf 1466419) (lf 1135030259721961496) (lf 1466419) (lf 1466419)) (node (lf 999917328870719638) (lf 105014769303588) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 141303956283577) (lf 13153894436) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5570207763) (lf 819750800632234030) (lf 5570207763) (lf 5570207763)) (node (lf 94905178124558541550665770) (lf 8264961095818015064110) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1827031) (lf 990896933730746424) (lf 1827031) (lf 1827031)) (node (lf 2105583) (lf 13153894448) (lf 2105583) (lf 2105583))) (node (node (lf 8043618171440365453450) (lf 1117015863829921888) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 98531217821735768226848834) (lf 1135007169977614390) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 9076870068535266164902) (lf 1062977068226936936) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3522845) (lf 1044942872669356092) (lf 3522845) (lf 3522845))) (node (node (lf 1466531) (lf 783712100156669976) (lf 1466531) (lf 1466531)) (node (lf 15034097870) (lf 1008922871206674504) (lf 15034097870) (lf 15034097870)) (node (lf 16443662515) (lf 134149546344456) (lf 16443662515) (lf 16443662515)) (node (lf 3424585) (lf 990906280787542090) (lf 3424585) (lf 3424585))))) (node (node (node (node (lf 1106053) (lf 3293523) (lf 127557442535506) (lf 1106053)) (node (lf 15637880999) (lf 1135002771930857496) (lf 15637880999) (lf 15637880999)) (node (lf 120410953375891) (lf 9298113889528636407886) (lf 120410953375891) (lf 120410953375891)) (node (lf 16712114419) (lf 8707745989688981749780) (lf 16712114419) (lf 16712114419))) (node (node (lf 13624270987) (lf 3473791) (lf 13624270987) (lf 13624270987)) (node (lf 16376070292) (lf 7084387479601361141788) (lf 16376070292) (lf 16376070292)) (node (lf 9224371956382669815962) (lf 105014769352746) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 16980598971) (lf 1062970465587003428) (lf 16980598971) (lf 16980598971))) (node (node (lf 10182981046450943836164) (lf 864793393975787578) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 532543) (lf 954858784151896110) (lf 532543) (lf 532543)) (node (lf 1990885) (lf 1044942878508122180) (lf 1990885) (lf 1990885)) (node (lf 1056833) (lf 15570108464) (lf 1056833) (lf 1056833))) (node (node (lf 270351) (lf 8264843985735028801552) (lf 270351) (lf 270351)) (node (lf 50033081294923) (lf 1135009369000837178) (lf 50033081294923) (lf 50033081294923)) (node (lf 16846250187) (lf 91268592222216) (lf 16846250187) (lf 16846250187)) (node (lf 3309867) (lf 1062970465587003452) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1409359877) (lf 3293533) (lf 1409359877) (lf 1409359877)) (node (lf 15772016811) (lf 105558217064472) (lf 15772016811) (lf 15772016811)) (node (lf 64327135043605) (lf 105012487553032) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121147479) (lf 114360349671460) (lf 8121147479) (lf 8121147479))) (node (node (lf 5301739535) (lf 1008895936393117712) (lf 5301739535) (lf 5301739535)) (node (lf 135801968418983) (lf 981870486714122268) (lf 135801968418983) (lf 135801968418983)) (node (lf 53332555702301) (lf 108864469516336) (lf 53332555702301) (lf 53332555702301)) (node (lf 114852675792889672658419772) (lf 93462515286058) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14429642899) (lf 954870336271843392) (lf 14429642899) (lf 14429642899)) (node (lf 1153027620231119008) (lf 8265096203806836424750) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7047258181) (lf 1098989372571549770) (lf 7047258181) (lf 7047258181)) (node (lf 3318163) (lf 120958225186866) (lf 3318163) (lf 3318163))) (node (node (lf 1237135) (lf 9150404794865009737744) (lf 1237135) (lf 1237135)) (node (lf 8634058124478159274122) (lf 1008911876090298432) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 909415) (lf 9127297032) (lf 909415) (lf 909415)) (node (lf 3391803) (lf 8117513256112264724548) (lf 3391803) (lf 3391803)))) (node (node (node (lf 4765048839) (lf 3285391) (lf 4765048839) (lf 4765048839)) (node (lf 96218744414351) (lf 123151745384472) (lf 96218744414351) (lf 96218744414351)) (node (lf 1098995421161226388) (lf 1098983321566609416) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 70926621122665) (lf 882806686598234148) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 10035244966473436872712) (lf 136352529055768) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12953526455) (lf 9150548916650155622428) (lf 12953526455) (lf 12953526455)) (node (lf 139103053717661) (lf 114361155444786) (lf 139103053717661) (lf 139103053717661)) (node (lf 1153060609204256988) (lf 11945787440) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 6107144219) (lf 136352529055816) (lf 6107144219) (lf 6107144219)) (node (lf 97926090784102505085681668) (lf 9298023804341949300790) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7047274567) (lf 1062964968028889170) (lf 7047274567) (lf 7047274567)) (node (lf 3326229) (lf 13960151096) (lf 3326229) (lf 3326229))) (node (node (lf 12953329821) (lf 1008885487811231760) (lf 12953329821) (lf 12953329821)) (node (lf 131405666967755) (lf 9298113881832055013440) (lf 131405666967755) (lf 131405666967755)) (node (lf 1657385143260479536) (lf 111059801817096) (lf 1657385143260479536) (lf 1657385143260479536)) (node (lf 3227973) (lf 990906280519106630) (lf 3227973) (lf 3227973)))) (node (node (node (lf 40133852274697) (lf 3473785) (lf 40133852274697) (lf 40133852274697)) (node (lf 11289920815357025861650) (lf 7084333436405832597532) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1794139) (lf 12818284580) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 1098986069003108388) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 864786796906020910) (lf 10134659219) (lf 10134659219)) (node (lf 138001260109995) (lf 837765193034842158) (lf 138001260109995) (lf 138001260109995)) (node (lf 12987084341976450695200) (lf 107758515421244) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056431) (lf 1098986069003108400) (lf 2056431) (lf 2056431))) (node (node (lf 10478020867438799962132) (lf 837748699420622864) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 98531217821735768159698950) (lf 9298113876334496874550) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8121032777) (lf 666607514862911496) (lf 8121032777) (lf 8121032777)) (node (lf 3473695) (lf 114362765885500) (lf 3473695) (lf 3473695))) (node (node (lf 1315106069256880132) (lf 85766739034136) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 123159329751184) (lf 1135024762163740744) (lf 123159329751184) (lf 123159329751184)) (node (lf 16846315699) (lf 882786895388770324) (lf 16846315699) (lf 16846315699)) (node (lf 3244363) (lf 127556905664586) (lf 3244363) (lf 3244363))))) (node (node (node (node (lf 1597573) (lf 3408215) (lf 127558113624156) (lf 1597573)) (node (lf 15570763942) (lf 954863182198259736) (lf 15570763942) (lf 15570763942)) (node (lf 8929206032956583854226) (lf 9298167936022699835476) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 139104933028069) (lf 8117477200926966628372) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10537279627) (lf 734172510832263184) (lf 10537279627) (lf 10537279627)) (node (lf 30239992635415) (lf 8264979100320919928860) (lf 30239992635415) (lf 30239992635415)) (node (lf 68725987057755) (lf 891817740988891178) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250171) (lf 114360349753382) (lf 16846250171) (lf 16846250171))) (node (node (lf 14295408787) (lf 927843788759089210) (lf 14295408787) (lf 14295408787)) (node (lf 1581247) (lf 1116988373153153070) (lf 1581247) (lf 1581247)) (node (lf 1990887) (lf 945864786217418822) (lf 1990887) (lf 1990887)) (node (lf 17249050817) (lf 1062970465587003440) (lf 17249050817) (lf 17249050817))) (node (node (lf 188431) (lf 783705504831881232) (lf 188431) (lf 188431)) (node (lf 50032947060747) (lf 1116994970222952506) (lf 50032947060747) (lf 50032947060747)) (node (lf 1941613) (lf 882780298319101960) (lf 1941613) (lf 1941613)) (node (lf 3244337) (lf 8117459212916736180292) (lf 3244337) (lf 3244337)))) (node (node (node (lf 4630683653) (lf 3440993) (lf 4630683653) (lf 4630683653)) (node (lf 102816082649227) (lf 1135012667535654936) (lf 102816082649227) (lf 102816082649227)) (node (lf 134705007206611) (lf 828737104602660872) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712130791) (lf 101158828245028) (lf 16712130791) (lf 16712130791))) (node (node (lf 11745239183) (lf 107214597963800) (lf 11745239183) (lf 11745239183)) (node (lf 9076653869361651826838) (lf 927827290380402716) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 68725718556701) (lf 13960208432) (lf 68725718556701) (lf 68725718556701)) (node (lf 139105067245805) (lf 828755793951522858) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 963870385950048390) (lf 1008911880586788928) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 565315) (lf 9150566940944269787182) (lf 565315) (lf 565315)) (node (lf 7315693605) (lf 1704031) (lf 7315693605) (lf 7315693605)) (node (lf 3260681) (lf 12348522552) (lf 3260681) (lf 3260681))) (node (node (lf 1318945) (lf 837748700628860944) (lf 1318945) (lf 1318945)) (node (lf 59929625468997) (lf 954868679756578880) (lf 59929625468997) (lf 59929625468997)) (node (lf 16040943823) (lf 936856483759947784) (lf 16040943823) (lf 16040943823)) (node (lf 3277117) (lf 129755526299716) (lf 3277117) (lf 3277117)))) (node (node (node (lf 13355786375) (lf 3457393) (lf 13355786375) (lf 13355786375)) (node (lf 1071961176664260750) (lf 1135020364117164056) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 65426781003847) (lf 882810540257738772) (lf 65426781003847) (lf 65426781003847)) (node (lf 13872528070710259515448) (lf 107756703416356) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 114908697059465) (lf 864780749122306076) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711688377) (lf 9298167905236374257692) (lf 16711688377) (lf 16711688377)) (node (lf 1135028616763703452) (lf 1062954527366152242) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 1007735) (lf 13959135280) (lf 1007735) (lf 1007735))) (node (node (lf 10537361547) (lf 116559171977292) (lf 10537361547) (lf 10537361547)) (node (lf 125358554259650) (lf 1008906378532159542) (lf 125358554259650) (lf 125358554259650)) (node (lf 16577798375) (lf 15570821224) (lf 16577798375) (lf 16577798375)) (node (lf 3473689) (lf 127555697705016) (lf 3473689) (lf 3473689))) (node (node (lf 15101075617) (lf 954842291477512208) (lf 15101075617) (lf 15101075617)) (node (lf 131405666967695) (lf 9298167925027583557696) (lf 131405666967695) (lf 131405666967695)) (node (lf 1990771) (lf 990906276358357000) (lf 1990771) (lf 1990771)) (node (lf 3162439) (lf 120959567364166) (lf 3162439) (lf 3162439)))) (node (node (node (lf 9731907719) (lf 3219847) (lf 9731907719) (lf 9731907719)) (node (lf 12550824083) (lf 7822203199355556839452) (lf 12550824083) (lf 12550824083)) (node (lf 104576584825608357357895706) (lf 13959421988) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1153058410180968632) (lf 13556596772) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 954858789453594670) (lf 12013723795) (lf 12013723795)) (node (lf 1126004372998078618) (lf 9150422825756193669166) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123709890896033) (lf 1564732) (lf 123709890896033) (lf 123709890896033)) (node (lf 1958111) (lf 13556596784) (lf 1958111) (lf 1958111))) (node (node (lf 10478164998020038606868) (lf 927820693310210064) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 963883583311200390) (lf 9298276005921082507318) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355080093924) (lf 7748299118475156291592) (lf 136355080093924) (lf 136355080093924)) (node (lf 3195173) (lf 1703996) (lf 3195173) (lf 3195173))) (node (node (lf 56628540203047) (lf 1116978477548142616) (lf 56628540203047) (lf 56628540203047)) (node (lf 63227757764691) (lf 1135043453861691464) (lf 63227757764691) (lf 63227757764691)) (node (lf 68727597867123) (lf 114359141793812) (lf 68727597867123) (lf 68727597867123)) (node (lf 3440973) (lf 1044950576230367314) (lf 3440973) (lf 3440973))))) (node (node (node (node (lf 1597575) (lf 3539287) (lf 134155988795496) (lf 1597575)) (node (lf 15570763912) (lf 864793387331960856) (lf 15570763912) (lf 15570763912)) (node (lf 64327672045651) (lf 9298167939321234718810) (lf 64327672045651) (lf 64327672045651)) (node (lf 16712114405) (lf 8117513229723985657876) (lf 16712114405) (lf 16712114405))) (node (node (lf 1187973) (lf 837759150552727568) (lf 1187973) (lf 1187973)) (node (lf 93696104730989123407855638) (lf 7600923335263932383260) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 51133398294557) (lf 945849386612178986) (lf 51133398294557) (lf 51133398294557)) (node (lf 68727732084845) (lf 114360349851686) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 954848892909928580) (lf 107215269199936) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 1581121) (lf 963865983540887598) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 1062958376529264710) (lf 1925315) (lf 1925315)) (node (lf 1157563659344150720) (lf 101167015591986) (lf 1157563659344150720) (lf 1157563659344150720))) (node (node (lf 1319067) (lf 8043564121643404345360) (lf 1319067) (lf 1319067)) (node (lf 99740291233316286277107722) (lf 9298113878533520130106) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 8389501029) (lf 97865662087176) (lf 8389501029) (lf 8389501029)) (node (lf 3309875) (lf 111063828348996) (lf 3309875) (lf 3309875)))) (node (node (node (lf 13221568645) (lf 3539297) (lf 13221568645) (lf 13221568645)) (node (lf 1433647) (lf 119852807815192) (lf 1433647) (lf 1433647)) (node (lf 134704470319253) (lf 945860934235734024) (lf 134704470319253) (lf 134704470319253)) (node (lf 16577880247) (lf 13959036964) (lf 16577880247) (lf 16577880247))) (node (node (lf 11745222791) (lf 13086818328) (lf 11745222791) (lf 11745222791)) (node (lf 66524816023607) (lf 1008892084881031196) (lf 66524816023607) (lf 66524816023607)) (node (lf 139103322218715) (lf 1564720) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304224719069) (lf 107763548586026) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10330320810210796666888) (lf 1135014321366990912) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1614019) (lf 837769591081353270) (lf 1614019) (lf 1614019)) (node (lf 15906709733) (lf 127557308317791) (lf 15906709733) (lf 15906709733)) (node (lf 3440913) (lf 8117450199120411656248) (lf 3440913) (lf 3440913))) (node (node (lf 6509830173) (lf 7822284257551779889168) (lf 6509830173) (lf 6509830173)) (node (lf 1495254456089550916) (lf 1116998268757835840) (lf 1495254456089550916) (lf 1495254456089550916)) (node (lf 16040714415) (lf 8560172030501967134728) (lf 16040714415) (lf 16040714415)) (node (lf 3408193) (lf 9003002007648207601732) (lf 3408193) (lf 3408193)))) (node (node (node (lf 13355901063) (lf 3178869) (lf 13355901063) (lf 13355901063)) (node (lf 4362477615) (lf 1135023662652096536) (lf 4362477615) (lf 4362477615)) (node (lf 12618104422856248573974) (lf 12819005460) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 136905775554793) (lf 127550328635428) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 114909770817673) (lf 89620667269148) (lf 114909770817673) (lf 114909770817673)) (node (lf 32439015923739) (lf 819750794793762862) (lf 32439015923739) (lf 32439015923739)) (node (lf 778327) (lf 114361558097976) (lf 778327) (lf 778327)) (node (lf 909407) (lf 134148203708464) (lf 909407) (lf 909407))) (node (node (lf 14698111123) (lf 1008922875703066708) (lf 14698111123) (lf 14698111123)) (node (lf 1026937276495052932) (lf 963870381587398710) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040911015) (lf 16376127604) (lf 16040911015) (lf 16040911015)) (node (lf 3375389) (lf 909834881834975292) (lf 3375389) (lf 3375389))) (node (node (lf 352291) (lf 1134986279256686608) (lf 352291) (lf 352291)) (node (lf 8781650092566125297806) (lf 123151745384520) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 7718199347) (lf 9002956938666584981512) (lf 7718199347) (lf 7718199347)) (node (lf 3293511) (lf 8560280150977884684358) (lf 3293511) (lf 3293511)))) (node (node (node (lf 5033287691) (lf 3441021) (lf 5033287691) (lf 5033287691)) (node (lf 12416606357) (lf 9297942725255005323292) (lf 12416606357) (lf 12416606357)) (node (lf 138003542139083) (lf 120959097602084) (lf 138003542139083) (lf 138003542139083)) (node (lf 8389615707) (lf 1703972) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 1135002774548742190) (lf 14161436819) (lf 14161436819)) (node (lf 68723839311931) (lf 7600923345159537033262) (lf 68723839311931) (lf 68723839311931)) (node (lf 9445746397716005126304) (lf 909834883244310596) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 8658067577) (lf 1703984) (lf 8658067577) (lf 8658067577))) (node (node (lf 14832345243) (lf 1008885487810838544) (lf 14832345243) (lf 14832345243)) (node (lf 40136939708425) (lf 7822284280641524072506) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255266859) (lf 74770012209160) (lf 8255266859) (lf 8255266859)) (node (lf 3326245) (lf 134154378182716) (lf 3326245) (lf 3326245))) (node (node (lf 11745419399) (lf 864786790262095896) (lf 11745419399) (lf 11745419399)) (node (lf 102158438002440724053245970) (lf 1008922871206674508) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306045013) (lf 101165002326036) (lf 66528306045013) (lf 66528306045013)) (node (lf 3440975) (lf 16376266868) (lf 3440975) (lf 3440975)))))) (node (node (node (node (node (lf 155653) (lf 3195219) (lf 1099005866386817128) (lf 155653)) (node (lf 100617059360903) (lf 981880382318559256) (lf 100617059360903) (lf 100617059360903)) (node (lf 118211795902611) (lf 1117015860944044108) (lf 118211795902611) (lf 118211795902611)) (node (lf 13724936103172250566740) (lf 7748515297854340235284) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 1400971) (lf 3383707) (lf 1400971) (lf 1400971)) (node (lf 16376070322) (lf 7822239228152575868956) (lf 16376070322) (lf 16376070322)) (node (lf 8191345281055680184474) (lf 945847187588923430) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 16980599027) (lf 15570108452) (lf 16980599027) (lf 16980599027))) (node (node (lf 46731190542357) (lf 927841589735833654) (lf 46731190542357) (lf 46731190542357)) (node (lf 1423205656064114716) (lf 9150449847353957941294) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 106994141370981130044981282) (lf 13154902084) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658034785) (lf 14093533232) (lf 8658034785) (lf 8658034785))) (node (node (lf 990879889489084564) (lf 7084252365015470014480) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 1477237857281687560) (lf 954865381221662778) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906726059) (lf 114358336389128) (lf 15906726059) (lf 15906726059)) (node (lf 3162411) (lf 15570108476) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1597587) (lf 3490139) (lf 1597587) (lf 1597587)) (node (lf 10994736881380117200906) (lf 1116994970222805016) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 64327672045637) (lf 127556167467103) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443547861) (lf 134150351650836) (lf 16443547861) (lf 16443547861))) (node (node (lf 1140973579) (lf 79169938022416) (lf 1140973579) (lf 1140973579)) (node (lf 101717107859607) (lf 9298023790048298139676) (lf 101717107859607) (lf 101717107859607)) (node (lf 68725987057749) (lf 12818284592) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727329235005) (lf 990906278371622950) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 5838659603) (lf 927848738507571264) (lf 5838659603) (lf 5838659603)) (node (lf 96718788228421268019740704) (lf 7822347324439237607470) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 1876069) (lf 13557555274) (lf 1876069) (lf 1876069)) (node (lf 3252619) (lf 111062620389426) (lf 3252619) (lf 3252619))) (node (node (lf 1269903) (lf 819734301850910736) (lf 1269903) (lf 1269903)) (node (lf 981897982089117834) (lf 927847081589669952) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 138554371817700) (lf 101164197019656) (lf 138554371817700) (lf 138554371817700)) (node (lf 3522871) (lf 1044949475913433156) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1543577607) (lf 3211625) (lf 1543577607) (lf 1543577607)) (node (lf 91277957943850287122169894) (lf 116553870311448) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 1098999269653364932) (lf 990866691188293640) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2039929) (lf 114361155076132) (lf 2039929) (lf 2039929))) (node (node (lf 1224996691971784712) (lf 119859854393368) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 12953526455) (lf 9150539909450900865052) (lf 12953526455) (lf 12953526455)) (node (lf 139103322218709) (lf 882810542271004722) (lf 139103322218709) (lf 139103322218709)) (node (lf 1153060609606975708) (lf 129753781469226) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 117660831105096) (lf 1269787) (lf 1269787)) (node (lf 46734412161093) (lf 7822284278442500816950) (lf 46734412161093) (lf 46734412161093)) (node (lf 16443547845) (lf 990907373118521426) (lf 16443547845) (lf 16443547845)) (node (lf 3195157) (lf 111063023042616) (lf 3195157) (lf 3195157))) (node (node (lf 6509830161) (lf 79169938063376) (lf 6509830161) (lf 6509830161)) (node (lf 12322920488879339945998) (lf 8043735284817523802176) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 8657936433) (lf 8117459179931387346952) (lf 8657936433) (lf 8657936433)) (node (lf 3547567) (lf 111063962566726) (lf 3547567) (lf 3547567)))) (node (node (node (lf 40133852209159) (lf 3375481) (lf 40133852209159) (lf 40133852209159)) (node (lf 11289668611578869858322) (lf 1135043453861691416) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1108007568553951382) (lf 12818186276) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 136905641238713) (lf 990899676335603748) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 3422740499) (lf 837765192095219747) (lf 3422740499) (lf 3422740499)) (node (lf 94905178124558541550665754) (lf 9150404811357684154414) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1827023) (lf 1044940129259290680) (lf 1827023) (lf 1827023)) (node (lf 2105567) (lf 990899676335603760) (lf 2105567) (lf 2105567))) (node (node (lf 1286173) (lf 702640708586242064) (lf 1286173) (lf 1286173)) (node (lf 98530627489893313900199942) (lf 7896161326730020814902) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1908841) (lf 1099005865245966440) (lf 1908841) (lf 1908841)) (node (lf 3359007) (lf 1062957271447273532) (lf 3359007) (lf 3359007))) (node (node (lf 160531180961796) (lf 819740897712504856) (lf 160531180961796) (lf 160531180961796)) (node (lf 123159329751184) (lf 1117009263874179144) (lf 123159329751184) (lf 123159329751184)) (node (lf 16577880275) (lf 8560280116893024223240) (lf 16577880275) (lf 16577880275)) (node (lf 3457353) (lf 1062963874825601098) (lf 3457353) (lf 3457353))))) (node (node (node (node (lf 1138821) (lf 3342675) (lf 129756465823826) (lf 1138821)) (node (lf 15637733513) (lf 864791188308672536) (lf 15637733513) (lf 15637733513)) (node (lf 8929206034056162730178) (lf 9298122896727891165262) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 9002893894868871446548) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 11476885643) (lf 3506559) (lf 11476885643) (lf 11476885643)) (node (lf 1499191) (lf 837755297430192156) (lf 1499191) (lf 1499191)) (node (lf 1810525) (lf 93464864096298) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1062977062656868388) (lf 16846315739) (lf 16846315739))) (node (node (lf 10182981046451145187332) (lf 878307492936286266) (lf 10182981046451145187332) (lf 10182981046451145187332)) (node (lf 516155) (lf 963865983540854830) (lf 516155) (lf 516155)) (node (lf 1876163) (lf 1062957277017636932) (lf 1876163) (lf 1876163)) (node (lf 8657838145) (lf 15838576688) (lf 8657838145) (lf 8657838145))) (node (node (lf 778273) (lf 6715398548333900709904) (lf 778273) (lf 778273)) (node (lf 58829174317131) (lf 954865381221695546) (lf 58829174317131) (lf 58829174317131)) (node (lf 16846250155) (lf 7231889363602151653384) (lf 16846250155) (lf 16846250155)) (node (lf 3359023) (lf 1062977062656868412) (lf 3359023) (lf 3359023)))) (node (node (node (lf 2483101701) (lf 3318163) (lf 2483101701) (lf 2483101701)) (node (lf 12550758539) (lf 954868679756480536) (lf 12550758539) (lf 12550758539)) (node (lf 12544308438262509879316) (lf 860280996443275272) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 8121147447) (lf 11140382756) (lf 8121147447) (lf 8121147447))) (node (node (lf 5301985295) (lf 1116982327450206224) (lf 5301985295) (lf 5301985295)) (node (lf 7010591510958326464662) (lf 1008892084880998428) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 108858027065392) (lf 68725987057693) (lf 68725987057693)) (node (lf 114852675792889672658288700) (lf 114360618188842) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 12282159239) (lf 963875884313002048) (lf 12282159239) (lf 12282159239)) (node (lf 140750441922720) (lf 9150539919346505515054) (lf 140750441922720) (lf 140750441922720)) (node (lf 7047258149) (lf 115462681124946) (lf 7047258149) (lf 7047258149)) (node (lf 3350935) (lf 129754318340146) (lf 3350935) (lf 3350935))) (node (node (lf 1564823) (lf 9297978747454954586128) (lf 1564823) (lf 1564823)) (node (lf 51132458688581) (lf 1116998268757803072) (lf 51132458688581) (lf 51132458688581)) (node (lf 909391) (lf 1062924286098374664) (lf 909391) (lf 909391)) (node (lf 3440955) (lf 9002956971651933814852) (lf 3440955) (lf 3440955)))) (node (node (node (lf 9597689991) (lf 3375473) (lf 9597689991) (lf 9597689991)) (node (lf 131403384971431) (lf 136347495530520) (lf 131403384971431) (lf 131403384971431)) (node (lf 9003002017000365523092) (lf 105013292859412) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 66528306077753) (lf 891813885987192868) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1225005489071464456) (lf 783715955829489692) (lf 1225005489071464456) (lf 1225005489071464456)) (node (lf 136902151184567) (lf 8265123215508996046876) (lf 136902151184567) (lf 136902151184567)) (node (lf 1135030266232520916) (lf 12819251250) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 1056887) (lf 882806686598234160) (lf 1056887) (lf 1056887))) (node (node (lf 6107389979) (lf 138546787188771) (lf 6107389979) (lf 6107389979)) (node (lf 97926681079912863791333380) (lf 100060658991158) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 1098993770618060882) (lf 7047274535) (lf 7047274535)) (node (lf 3375385) (lf 1044949475108126776) (lf 3375385) (lf 3375385))) (node (node (lf 15100813469) (lf 1116971880478736400) (lf 15100813469) (lf 15100813469)) (node (lf 114912858300559) (lf 9298122889031309770816) (lf 114912858300559) (lf 114912858300559)) (node (lf 1657395038999380016) (lf 8117477194329896861704) (lf 1657395038999380016) (lf 1657395038999380016)) (node (lf 3260741) (lf 1044949476047650886) (lf 3260741) (lf 3260741)))) (node (node (node (lf 9739988966106397196292) (lf 3506553) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 12550856883) (lf 783712101901647900) (lf 12550856883) (lf 12550856883)) (node (lf 51133398278219) (lf 107764957872164) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 13288128548) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 878307492130979886) (lf 10403094675) (lf 10403094675)) (node (lf 138001260044443) (lf 837765193303277614) (lf 138001260044443) (lf 138001260044443)) (node (lf 12987084341976450695200) (lf 108864469516348) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 2056383) (lf 114362497417264) (lf 2056383) (lf 2056383))) (node (node (lf 10478164982626875818004) (lf 864770297587499024) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 127008023109831) (lf 9298122883533751631926) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757368004680) (lf 7231790284410349322248) (lf 13282196222757368004680) (lf 13282196222757368004680)) (node (lf 3490079) (lf 13556596796) (lf 3490079) (lf 3490079))) (node (node (lf 1315106069256880132) (lf 85767007469592) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15034097808) (lf 1135026961187029064) (lf 15034097808) (lf 15034097808)) (node (lf 16309182643) (lf 9932406804) (lf 16309182643) (lf 16309182643)) (node (lf 3293515) (lf 129755928952906) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 1138823) (lf 3424599) (lf 129757136912476) (lf 1138823)) (node (lf 15570616456) (lf 963870381587218456) (lf 15570616456) (lf 15570616456)) (node (lf 8929206034056095482002) (lf 9298276022413756923988) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104933028053) (lf 8707773011286746021908) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 1187979) (lf 783715955024183312) (lf 1187979) (lf 1187979)) (node (lf 65424633258023) (lf 9150422815860589019164) (lf 65424633258023) (lf 65424633258023)) (node (lf 53332555816989) (lf 114362028474410) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846119099) (lf 11140464678) (lf 16846119099) (lf 16846119099))) (node (node (lf 10537312389) (lf 1008908582051905594) (lf 10537312389) (lf 10537312389)) (node (lf 1564859) (lf 1135002771931070510) (lf 1564859) (lf 1564859)) (node (lf 1892547) (lf 13289119814) (lf 1892547) (lf 1892547)) (node (lf 17249018081) (lf 1098999263142838320) (lf 17249018081) (lf 17249018081))) (node (node (lf 778263) (lf 783705505100316688) (lf 778263) (lf 778263)) (node (lf 99740291233317385855918146) (lf 1135009369000869946) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8389501035) (lf 9127198728) (lf 8389501035) (lf 8389501035)) (node (lf 3162419) (lf 8560181070686570725444) (lf 3162419) (lf 3162419)))) (node (node (node (lf 4630814725) (lf 3473761) (lf 4630814725) (lf 4630814725)) (node (lf 8633913991695749628042) (lf 5100863512) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 121510330785941) (lf 882810539452432392) (lf 121510330785941) (lf 121510330785941)) (node (lf 16712130775) (lf 4026925092) (lf 16712130775) (lf 16712130775))) (node (node (lf 13892722831) (lf 102265520603160) (lf 13892722831) (lf 13892722831)) (node (lf 9076653868811560468630) (lf 954848888547278876) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725718491165) (lf 13959422000) (lf 68725718491165) (lf 68725718491165)) (node (lf 139105067245789) (lf 101166478721066) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143619751945) (lf 1008913531800387648) (lf 18143619751945) (lf 18143619751945)) (node (lf 581699) (lf 9150593962542034059310) (lf 581699) (lf 581699)) (node (lf 7852564549) (lf 1827024) (lf 7852564549) (lf 7852564549)) (node (lf 3293449) (lf 7453367412465659838520) (lf 3293449) (lf 3293449))) (node (node (lf 2214830105) (lf 9297996761853464100880) (lf 2214830105) (lf 2214830105)) (node (lf 12249124504285601153092) (lf 963875879145537600) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 16040943791) (lf 7748515291257270468616) (lf 16040943791) (lf 16040943791)) (node (lf 3326269) (lf 134153572876356) (lf 3326269) (lf 3326269)))) (node (node (node (lf 11208351879) (lf 3482023) (lf 11208351879) (lf 11208351879)) (node (lf 1071961176664227982) (lf 963886874261880856) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 47834326425623) (lf 891817739512496148) (lf 47834326425623) (lf 47834326425623)) (node (lf 13872496543863466164280) (lf 13959135268) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 10805715081) (lf 878307490923020316) (lf 10805715081) (lf 10805715081)) (node (lf 2039993) (lf 9298275991627431346204) (lf 2039993) (lf 2039993)) (node (lf 1135030266232471708) (lf 882810542673657912) (lf 1135030266232471708) (lf 1135030266232471708)) (node (lf 1007727) (lf 491568) (lf 1007727) (lf 1007727))) (node (node (lf 12550643867) (lf 123156241842252) (lf 12550643867) (lf 12550643867)) (node (lf 116561454579844) (lf 1116992771199664182) (lf 116561454579844) (lf 116561454579844)) (node (lf 15638257863) (lf 15570108511) (lf 15638257863) (lf 15638257863)) (node (lf 3490073) (lf 129754720993336) (lf 3490073) (lf 3490073))) (node (node (lf 1008911880453062800) (lf 963849490866470928) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 131405532717255) (lf 9298276011418640646208) (lf 131405532717255) (lf 131405532717255)) (node (lf 7986913395) (lf 1044949471886901256) (lf 7986913395) (lf 7986913395)) (node (lf 3211591) (lf 127556637229126) (lf 3211591) (lf 3211591)))) (node (node (node (lf 9731907717) (lf 3375485) (lf 9731907717) (lf 9731907717)) (node (lf 16308986035) (lf 7895990175650529263644) (lf 16308986035) (lf 16308986035)) (node (lf 121510733439179) (lf 115461539381284) (lf 121510733439179) (lf 121510733439179)) (node (lf 2056315) (lf 990902974870536228) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 981880387217866798) (lf 14161207443) (lf 14161207443)) (node (lf 1126004372998013082) (lf 9297996778346138517550) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1153045214564942032) (lf 127556167467068) (lf 1153045214564942032) (lf 1153045214564942032)) (node (lf 1958079) (lf 990902974870536240) (lf 1958079) (lf 1958079))) (node (node (lf 10478164998020239958036) (lf 954842291477086224) (lf 10478164998020239958036) (lf 10478164998020239958036)) (node (lf 1035941177349128326) (lf 864793387868880954) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1925227) (lf 81372987424776) (lf 1925227) (lf 1925227)) (node (lf 3227941) (lf 120960238452796) (lf 3227941) (lf 3227941))) (node (node (lf 10847144907794593103878) (lf 1134992876326060056) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 47834460741651) (lf 954876376337989708) (lf 47834460741651) (lf 47834460741651)) (node (lf 66528306159701) (lf 9932505108) (lf 66528306159701) (lf 66528306159701)) (node (lf 3490125) (lf 14765654108) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1204363) (lf 3359067) (lf 134156257230956) (lf 1204363)) (node (lf 1400875) (lf 102259413696536) (lf 1400875) (lf 1400875)) (node (lf 51132995624981) (lf 9298276029010826690656) (lf 51132995624981) (lf 51132995624981)) (node (lf 16712114389) (lf 9002956945263654748180) (lf 16712114389) (lf 16712114389))) (node (node (lf 1286289) (lf 864780748316999696) (lf 1286289) (lf 1286289)) (node (lf 93696104730989123407757334) (lf 7822284264148849655836) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718605901) (lf 12819185706) (lf 68725718605901) (lf 68725718605901)) (node (lf 68727732019293) (lf 11140562982) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 1237015) (lf 105564055633984) (lf 1237015) (lf 1237015)) (node (lf 35738222010417) (lf 981880382318805038) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925283) (lf 1098987173548294214) (lf 1925283) (lf 1925283)) (node (lf 3162371) (lf 114361155158066) (lf 3162371) (lf 3162371))) (node (node (lf 1319063) (lf 8264925050528321617936) (lf 1319063) (lf 1319063)) (node (lf 99740291233317385788735498) (lf 9150566947541339553850) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389501005) (lf 8117369107938839773192) (lf 8389501005) (lf 8389501005)) (node (lf 3326259) (lf 8117477227315245695044) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1220741) (lf 3162467) (lf 1220741) (lf 1220741)) (node (lf 26941189349415) (lf 123151745351704) (lf 26941189349415) (lf 26941189349415)) (node (lf 134705007206597) (lf 945830694914506760) (lf 134705007206597) (lf 134705007206597)) (node (lf 16577781975) (lf 393252) (lf 16577781975) (lf 16577781975))) (node (node (lf 13892706439) (lf 10939367448) (lf 13892706439) (lf 13892706439)) (node (lf 66524279136281) (lf 1116978477548535836) (lf 66524279136281) (lf 66524279136281)) (node (lf 123709890977949) (lf 778288) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304224653533) (lf 13960036394) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10330428900450345598996) (lf 10939367496) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1630403) (lf 837769591349788726) (lf 1630403) (lf 1630403)) (node (lf 16443580645) (lf 134154378797172) (lf 16443580645) (lf 16443580645)) (node (lf 3457297) (lf 8707746009480191049784) (lf 3457297) (lf 3457297))) (node (node (lf 2214797329) (lf 7896071233846752313360) (lf 2214797329) (lf 2214797329)) (node (lf 1695823) (lf 1135012667535753280) (lf 1695823) (lf 1695823)) (node (lf 1076488969238724782) (lf 8707745983091911983112) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 3440961) (lf 8707908145663846449220) (lf 3440961) (lf 3440961)))) (node (node (node (lf 13356032135) (lf 3277173) (lf 13356032135) (lf 13356032135)) (node (lf 3288719377) (lf 1135024762163740696) (lf 3288719377) (lf 3288719377)) (node (lf 135804116164807) (lf 9932890132) (lf 135804116164807) (lf 135804116164807)) (node (lf 136905775554745) (lf 129749620326436) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 936836693155233928) (lf 85767007789084) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 67623924949035) (lf 7822239238048180518958) (lf 67623924949035) (lf 67623924949035)) (node (lf 778319) (lf 12819300408) (lf 778319) (lf 778319)) (node (lf 115457138689183988937637950) (lf 891820483057057840) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550627467) (lf 1117009268907638868) (lf 12550627467) (lf 12550627467)) (node (lf 1630279) (lf 981884780365316150) (lf 1630279) (lf 1630279)) (node (lf 16577781959) (lf 16375513183) (lf 16577781959) (lf 16577781959)) (node (lf 3391773) (lf 114362363183164) (lf 3391773) (lf 3391773))) (node (node (lf 417827) (lf 9298113855443775946768) (lf 417827) (lf 417827)) (node (lf 8781650092566125265038) (lf 136347495530568) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16577896691) (lf 120955406614536) (lf 16577896691) (lf 16577896691)) (node (lf 3342663) (lf 8707854103567829532742) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2885902347) (lf 3473789) (lf 2885902347) (lf 2885902347)) (node (lf 16443187379) (lf 6863008536317934354460) (lf 16443187379) (lf 16443187379)) (node (lf 121510733373595) (lf 127556167467044) (lf 121510733373595) (lf 121510733373595)) (node (lf 8389615675) (lf 120960238452772) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 864791194952532022) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 68723570860061) (lf 7822284274044454305838) (lf 68723570860061) (lf 68723570860061)) (node (lf 1153045214564843680) (lf 114362364190788) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1056893) (lf 120960238452784) (lf 1056893) (lf 1056893))) (node (node (lf 10805813397) (lf 1116971880478343184) (lf 10805813397) (lf 10805813397)) (node (lf 57729259986953) (lf 8265006138411358617658) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 828737101985251336) (lf 7181262891) (lf 7181262891)) (node (lf 3162407) (lf 14093533244) (lf 3162407) (lf 3162407))) (node (node (lf 15503581351) (lf 95662343831576) (lf 15503581351) (lf 15503581351)) (node (lf 102158438020455122562727954) (lf 1117009263874179148) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 13724936103172250681444) (lf 8117396136133673811988) (lf 13724936103172250681444) (lf 13724936103172250681444)) (node (lf 3457359) (lf 1044956073788506204) (lf 3457359) (lf 3457359)))))) (node (node (node (node (node (lf 155659) (lf 3227987) (lf 1099008065410072684) (lf 155659)) (node (lf 8486322024707295297670) (lf 1008901980485435416) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 133605361361107) (lf 1135030259721961548) (lf 133605361361107) (lf 133605361361107)) (node (lf 139104933028083) (lf 107762072190996) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1663115) (lf 3408255) (lf 1663115) (lf 1663115)) (node (lf 134152768077972) (lf 8264961085922410414108) (lf 134152768077972) (lf 134152768077972)) (node (lf 9224371956933029675162) (lf 12819152934) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 16980599019) (lf 15838576676) (lf 16980599019) (lf 16980599019))) (node (node (lf 10182728842672787832836) (lf 1008906383028650038) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1423205656265465884) (lf 9298023799943902789678) (lf 1423205656265465884) (lf 1423205656265465884)) (node (lf 1892581) (lf 13154115652) (lf 1892581) (lf 1892581)) (node (lf 8658034753) (lf 990907372917112880) (lf 8658034753) (lf 8658034753))) (node (node (lf 270363) (lf 702640711539064848) (lf 270363) (lf 270363)) (node (lf 1477237857281671176) (lf 1008908577555415098) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 16040943819) (lf 9127100424) (lf 16040943819) (lf 16040943819)) (node (lf 3244331) (lf 15838576700) (lf 3244331) (lf 3244331)))) (node (node (node (lf 7158066364012550996100) (lf 3539291) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12550791339) (lf 1135009369000722456) (lf 12550791339) (lf 12550791339)) (node (lf 51132995510293) (lf 860268901815189512) (lf 51132995510293) (lf 51132995510293)) (node (lf 9298276040563618513108) (lf 8707854076080038838292) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 1140973575) (lf 927831143100301328) (lf 1140973575) (lf 1140973575)) (node (lf 135802102669479) (lf 85767007830044) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332555767837) (lf 107764957872176) (lf 53332555767837) (lf 53332555767837)) (node (lf 68726792364093) (lf 1098992669428711462) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 5838921751) (lf 954868679756480547) (lf 5838921751) (lf 5838921751)) (node (lf 106115624272032) (lf 9298086850338686091310) (lf 106115624272032) (lf 106115624272032)) (node (lf 7315726437) (lf 13556768842) (lf 7315726437) (lf 7315726437)) (node (lf 3285391) (lf 945870282903142450) (lf 3285391) (lf 3285391))) (node (node (lf 1564827) (lf 819734302119346192) (lf 1564827) (lf 1564827)) (node (lf 1053955576127045770) (lf 954868679756546112) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1957999) (lf 882780298319200264) (lf 1957999) (lf 1957999)) (node (lf 3277113) (lf 1062963874422947908) (lf 3277113) (lf 3277113)))) (node (node (node (lf 2617319431) (lf 3178861) (lf 2617319431) (lf 2617319431)) (node (lf 91277957943850287122169870) (lf 117653516156952) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 990909030104334484) (lf 1044940126038065160) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 66528440393833) (lf 11945787428) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1225005488064806920) (lf 123156241842200) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1515703) (lf 9298113862040845713436) (lf 1515703) (lf 1515703)) (node (lf 123709890928797) (lf 891817741525762098) (lf 123709890928797) (lf 123709890928797)) (node (lf 1153060609606910172) (lf 97860561813552) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1946378259) (lf 119859854393416) (lf 1946378259) (lf 1946378259)) (node (lf 55530505183301) (lf 7896071254737473241142) (lf 55530505183301) (lf 55530505183301)) (node (lf 1099008067021611204) (lf 1044950575089516626) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3277077) (lf 8117477220718175928376) (lf 3277077) (lf 3277077))) (node (node (lf 6510092321) (lf 954842291477479440) (lf 6510092321) (lf 6510092321)) (node (lf 12322920488879339913230) (lf 8265096213702441074752) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 1657395038999380072) (lf 8707754990291166740488) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3178821) (lf 8117477228414757322822) (lf 3178821) (lf 3178821)))) (node (node (node (lf 13745036271621) (lf 3424633) (lf 13745036271621) (lf 13745036271621)) (node (lf 11289920815357227327522) (lf 6715398554930970476572) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 1108007568553853078) (lf 6375735332) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 141303956185273) (lf 1044942872669356068) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570256915) (lf 837765199141748782) (lf 5570256915) (lf 5570256915)) (node (lf 94905178124558541550600218) (lf 9297978763947629002798) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1843297) (lf 1062954527768805432) (lf 1843297) (lf 1843297)) (node (lf 2105535) (lf 1044942872669356080) (lf 2105535) (lf 2105535))) (node (node (lf 33537051025429) (lf 783705503086870544) (lf 33537051025429) (lf 33537051025429)) (node (lf 98531217785703672605851654) (lf 8265096208204882935862) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 8121032807) (lf 1099008064269221996) (lf 8121032807) (lf 8121032807)) (node (lf 3408159) (lf 114362497417276) (lf 3408159) (lf 3408159))) (node (node (lf 160535408844834) (lf 837755296490422296) (lf 160535408844834) (lf 160535408844834)) (node (lf 14027440272) (lf 1135023662652096584) (lf 14027440272) (lf 14027440272)) (node (lf 16577880243) (lf 9003001974662858768392) (lf 16577880243) (lf 16577880243)) (node (lf 3490121) (lf 115462277578826) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 1204357) (lf 3391829) (lf 134154512400466) (lf 1204357)) (node (lf 15637880969) (lf 100060390408216) (lf 15637880969) (lf 15637880969)) (node (lf 8043744303020015894674) (lf 9298276019115222040654) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 16980549875) (lf 108861583835156) (lf 16980549875) (lf 16980549875))) (node (node (lf 13624369291) (lf 3539327) (lf 13624369291) (lf 13624369291)) (node (lf 31339772796967) (lf 837755297698627612) (lf 31339772796967) (lf 31339772796967)) (node (lf 53332555817045) (lf 882810541734133802) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 1099008059235991588) (lf 16846315707) (lf 16846315707))) (node (node (lf 10537312403) (lf 107214866546746) (lf 10537312403) (lf 10537312403)) (node (lf 516151) (lf 981880382318772270) (lf 516151) (lf 516151)) (node (lf 1876131) (lf 1098986074036666436) (lf 1876131) (lf 1876131)) (node (lf 17249050873) (lf 16375513136) (lf 17249050873) (lf 17249050873))) (node (node (lf 221207) (lf 6862972500923845558288) (lf 221207) (lf 221207)) (node (lf 43435877294091) (lf 963872580610654266) (lf 43435877294091) (lf 43435877294091)) (node (lf 15772246187) (lf 93467615510536) (lf 15772246187) (lf 15772246187)) (node (lf 3506479) (lf 936857587298123844) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4630585349) (lf 3375457) (lf 4630585349) (lf 4630585349)) (node (lf 15772115115) (lf 1008911876090232856) (lf 15772115115) (lf 15772115115)) (node (lf 12544308438262509764628) (lf 74773166424072) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 7986667575) (lf 114360618139684) (lf 7986667575) (lf 7986667575))) (node (node (lf 9731956875) (lf 1134996725959720976) (lf 9731956875) (lf 9731956875)) (node (lf 9076653869361651925158) (lf 1116978477548503068) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 68725718556749) (lf 111063492804656) (lf 68725718556749) (lf 68725718556749)) (node (lf 114852675792889672121417788) (lf 11408900138) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 14429642887) (lf 963877535526600768) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231119008) (lf 9298113871936450363438) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 7852630117) (lf 115462680338514) (lf 7852630117) (lf 7852630117)) (node (lf 3178761) (lf 882806686598266936) (lf 3178761) (lf 3178761))) (node (node (lf 1564815) (lf 7084387473004291375120) (lf 1564815) (lf 1564815)) (node (lf 59928551710789) (lf 1135012667535720512) (lf 59928551710789) (lf 59928551710789)) (node (lf 909359) (lf 7305793433487435923464) (lf 909359) (lf 909359)) (node (lf 3506491) (lf 120959433146436) (lf 3506491) (lf 3506491)))) (node (node (node (lf 10134560903) (lf 3408241) (lf 10134560903) (lf 10134560903)) (node (lf 855780147877691534) (lf 138546787221528) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 1098999269653250196) (lf 860280997248581652) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 13872528070710259515496) (lf 12348489764) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 9731956873) (lf 819744752848519196) (lf 9731956873) (lf 9731956873)) (node (lf 16711622839) (lf 9298140883638609985564) (lf 16711622839) (lf 16711622839)) (node (lf 1008927827197329564) (lf 11946156082) (lf 1008927827197329564) (lf 1008927827197329564)) (node (lf 1056879) (lf 12348489776) (lf 1056879) (lf 1056879))) (node (node (lf 85232590957988797898440714) (lf 138546787188803) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 97926681115941660810297348) (lf 954863182198407222) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6912794663) (lf 14765514844) (lf 6912794663) (lf 6912794663)) (node (lf 3408153) (lf 115461069619256) (lf 3408153) (lf 3408153))) (node (node (lf 12953329809) (lf 1134986279256653840) (lf 12953329809) (lf 12953329809)) (node (lf 131405666967751) (lf 9298140903429819285568) (lf 131405666967751) (lf 131405666967751)) (node (lf 1657395038999347248) (lf 945870280084570120) (lf 1657395038999347248) (lf 1657395038999347248)) (node (lf 3293509) (lf 1062963874557165638) (lf 3293509) (lf 3293509)))) (node (node (node (lf 9740205138888510980100) (lf 3539321) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12282388627) (lf 783712102170083356) (lf 12282388627) (lf 12282388627)) (node (lf 67626072694811) (lf 108864469516324) (lf 67626072694811) (lf 67626072694811)) (node (lf 1121531563521933496) (lf 1062958370958917668) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 107214061240366) (lf 12013707411) (lf 12013707411)) (node (lf 855786745484361882) (lf 7822257252446690033710) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1585337444088922144) (lf 13959422012) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 2023663) (lf 13288128560) (lf 2023663) (lf 2023663))) (node (node (lf 85837127663781805736280084) (lf 79169669234704) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 118211393151111) (lf 9150593966940080570422) (lf 118211393151111) (lf 118211393151111)) (node (lf 16712016103) (lf 7453151213295266594824) (lf 16712016103) (lf 16712016103)) (node (lf 3522847) (lf 990902974870536252) (lf 3522847) (lf 3522847))) (node (node (lf 1368103) (lf 954848888546885656) (lf 1368103) (lf 1368103)) (node (lf 1728595) (lf 1117015860944044104) (lf 1728595) (lf 1728595)) (node (lf 9224480056519836713138) (lf 882786895388868628) (lf 9224480056519836713138) (lf 9224480056519836713138)) (node (lf 3342667) (lf 8707854105766852788298) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 1204359) (lf 3473751) (lf 134155183489116) (lf 1204359)) (node (lf 127555698213000) (lf 1008906378532012056) (lf 127555698213000) (lf 127555698213000)) (node (lf 1744981) (lf 9150593984532266614870) (lf 1744981) (lf 1744981)) (node (lf 16980582645) (lf 13959856148) (lf 16980582645) (lf 16980582645))) (node (node (lf 1286283) (lf 878297594512916496) (lf 1286283) (lf 1286283)) (node (lf 93694038668630720082395158) (lf 864776895194464284) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398294605) (lf 114360618573866) (lf 51133398294605) (lf 51133398294605)) (node (lf 9298289549712696230074) (lf 801731997163995174) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14295474325) (lf 1135009369000796218) (lf 14295474325) (lf 14295474325)) (node (lf 1564855) (lf 927837185985052718) (lf 1564855) (lf 1564855)) (node (lf 1892515) (lf 13288333382) (lf 1892515) (lf 1892515)) (node (lf 17249018049) (lf 1062977062656868400) (lf 17249018049) (lf 17249018049))) (node (node (lf 778255) (lf 7822203192758487072784) (lf 778255) (lf 778255)) (node (lf 99739700883462732043010058) (lf 8265096210403906191418) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7315742797) (lf 990866690986606600) (lf 7315742797) (lf 7315742797)) (node (lf 3227955) (lf 8707755023276515573828) (lf 3227955) (lf 3227955)))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (node (lf 1941675) (lf 116553870278680) (lf 1941675) (lf 1941675)) (node (lf 134704470319301) (lf 891817738707189768) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712130743) (lf 107756703318052) (lf 16712130743) (lf 16712130743))) (node (node (lf 11745222795) (lf 105564055535640) (lf 11745222795) (lf 11745222795)) (node (lf 1515577) (lf 963856087936237596) (lf 1515577) (lf 1515577)) (node (lf 105181121531399715726983196) (lf 115461539381296) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (node (lf 139105067180253) (lf 114360618287146) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 31337759285257) (lf 1116998271643877440) (lf 31337759285257) (lf 31337759285257)) (node (lf 614467) (lf 9298167915131978907694) (lf 614467) (lf 614467)) (node (lf 7852564517) (lf 120960238477404) (lf 7852564517) (lf 7852564517)) (node (lf 3326217) (lf 936856486981173304) (lf 3326217) (lf 3326217))) (node (node (lf 2214830097) (lf 864770298124697616) (lf 2214830097) (lf 2214830097)) (node (lf 1495245658989871172) (lf 981890277923455040) (lf 1495245658989871172) (lf 1495245658989871172)) (node (lf 16040911055) (lf 107761266884616) (lf 16040911055) (lf 16040911055)) (node (lf 3350935) (lf 8560280149878373056580) (lf 3350935) (lf 3350935)))) (node (node (node (lf 13355835527) (lf 3506545) (lf 13355835527) (lf 13355835527)) (node (lf 8781505959233624260750) (lf 1008922871206674456) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617996332616565440534) (lf 909832138022010900) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13872528070710259417144) (lf 491556) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 14026940553) (lf 107212853280796) (lf 14026940553) (lf 14026940553)) (node (lf 1531963) (lf 7084369475098456277038) (lf 1531963) (lf 1531963)) (node (lf 794719) (lf 909832140437930040) (lf 794719) (lf 794719)) (node (lf 1007711) (lf 120952453562416) (lf 1007711) (lf 1007711))) (node (node (lf 14698127515) (lf 136352529055820) (lf 14698127515) (lf 14698127515)) (node (lf 125357547602052) (lf 1135007169977581622) (lf 125357547602052) (lf 125357547602052)) (node (lf 15638257831) (lf 15839256684) (lf 15638257831) (lf 15638257831)) (node (lf 3522841) (lf 134152767569976) (lf 3522841) (lf 3522841))) (node (node (lf 303139) (lf 1008885487811264528) (lf 303139) (lf 303139)) (node (lf 8781650092566125297862) (lf 113254932774984) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7852679251) (lf 1062963870396416008) (lf 7852679251) (lf 7852679251)) (node (lf 3227975) (lf 129755660517446) (lf 3227975) (lf 3227975)))) (node (node (node (lf 79174032212100) (lf 3391869) (lf 79174032212100) (lf 79174032212100)) (node (lf 16308920467) (lf 8264925057125391384604) (lf 16308920467) (lf 16308920467)) (node (lf 138003542139091) (lf 1564708) (lf 138003542139091) (lf 138003542139091)) (node (lf 8389615731) (lf 1062960569982205988) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 1008901984982138926) (lf 12013756563) (lf 12013756563)) (node (lf 9224227823600260169882) (lf 864786790799114286) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1013431976714698912) (lf 891820491177246788) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 9445859000902036996286) (lf 1062960569982206000) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 10537361557) (lf 963849490866044944) (lf 10537361557) (lf 10537361557)) (node (lf 1035945575395639430) (lf 864793388137316410) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7315742795) (lf 8117233999950018412552) (lf 7315742795) (lf 7315742795)) (node (lf 3260709) (lf 127557308317756) (lf 3260709) (lf 3260709))) (node (node (lf 10847144912192639614982) (lf 819750793317302296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 102158438020456222141603906) (lf 963886874261880908) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727329415253) (lf 990873288056373268) (lf 68727329415253) (lf 68727329415253)) (node (lf 3359055) (lf 15570960488) (lf 3359055) (lf 3359055))))) (node (node (node (node (lf 1335435) (lf 3391835) (lf 9003074085033454960744) (lf 1335435)) (node (lf 10994520702000933650442) (lf 102259682131992) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 64327135158341) (lf 108864469721158) (lf 64327135158341) (lf 64327135158341)) (node (lf 139104664461525) (lf 120956211920916) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1286277) (lf 878307490117713936) (lf 1286277) (lf 1286277)) (node (lf 93696104730988573316399126) (lf 8043645193033766928412) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 51133398229021) (lf 11409285162) (lf 51133398229021) (lf 51133398229021)) (node (lf 68727732019261) (lf 936856485773213734) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 1677910035) (lf 105558217089088) (lf 1677910035) (lf 1677910035)) (node (lf 96718788228421268288241712) (lf 1008901980485681198) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1990851) (lf 114362766057546) (lf 1990851) (lf 1990851)) (node (lf 3187075) (lf 936856486578520114) (lf 3187075) (lf 3187075))) (node (node (lf 1319055) (lf 9150368766067990708240) (lf 1319055) (lf 1319055)) (node (lf 129207314800843) (lf 9298167921729048674362) (lf 129207314800843) (lf 129207314800843)) (node (lf 13429788191944845590604) (lf 8707664918298619166728) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3359031) (lf 945870284111102020) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1613957) (lf 3195235) (lf 1613957) (lf 1613957)) (node (lf 26941189316623) (lf 136347495497752) (lf 26941189316623) (lf 26941189316623)) (node (lf 121510330671253) (lf 12818907144) (lf 121510330671253) (lf 121510330671253)) (node (lf 16577781943) (lf 120952453464100) (lf 16577781943) (lf 16577781943))) (node (node (lf 13892968591) (lf 13086851096) (lf 13892968591) (lf 13892968591)) (node (lf 66524816023577) (lf 1134992876326453276) (lf 66524816023577) (lf 66524816023577)) (node (lf 139103053766869) (lf 120959097602096) (lf 139103053766869) (lf 139103053766869)) (node (lf 139104664527069) (lf 990906278640058410) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10330428896601853558792) (lf 13086851144) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1663171) (lf 7822257256844736544822) (lf 1663171) (lf 1663171)) (node (lf 15638241477) (lf 14094426194) (lf 15638241477) (lf 15638241477)) (node (lf 3490065) (lf 9002893914660080746552) (lf 3490065) (lf 3490065))) (node (node (lf 4362346521) (lf 8265006115321614434320) (lf 4362346521) (lf 4362346521)) (node (lf 61028197556295) (lf 7822347334334842257472) (lf 61028197556295) (lf 61028197556295)) (node (lf 7449976937) (lf 9002893888271801679880) (lf 7449976937) (lf 7449976937)) (node (lf 3473729) (lf 9003056050843736145988) (lf 3473729) (lf 3473729)))) (node (node (node (lf 7305658333200028598407) (lf 3309941) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 4362477585) (lf 1117012562409111576) (lf 4362477585) (lf 4362477585)) (node (lf 118211661586583) (lf 1044940126843371540) (lf 118211661586583) (lf 118211661586583)) (node (lf 136905775456441) (lf 909834881834975268) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1204243) (lf 1008895937198424092) (lf 1204243) (lf 1204243)) (node (lf 67623924883483) (lf 7896026214343152943150) (lf 67623924883483) (lf 67623924883483)) (node (lf 1843423) (lf 12348809272) (lf 1843423) (lf 1843423)) (node (lf 2105595) (lf 909834881834975280) (lf 2105595) (lf 2105595))) (node (node (lf 14698111115) (lf 1008923975214694486) (lf 14698111115) (lf 14698111115)) (node (lf 47834058006599) (lf 1008906378532192310) (lf 47834058006599) (lf 47834058006599)) (node (lf 16577781927) (lf 1062970465587003455) (lf 16577781927) (lf 16577781927)) (node (lf 3440925) (lf 13153894460) (lf 3440925) (lf 3440925))) (node (node (lf 1368227) (lf 9298140877041540218896) (lf 1368227) (lf 1368227)) (node (lf 8781650092016033906830) (lf 138546787221576) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846332147) (lf 127552476479496) (lf 16846332147) (lf 16846332147)) (node (lf 3375433) (lf 9003002008747719229510) (lf 3375433) (lf 3375433)))) (node (node (node (lf 5033517067) (lf 3506557) (lf 5033517067) (lf 5033517067)) (node (lf 16443138197) (lf 7084369465202851627036) (lf 16443138197) (lf 16443138197)) (node (lf 138003407855819) (lf 129755190755364) (lf 138003407855819) (lf 138003407855819)) (node (lf 8255332411) (lf 127557308317732) (lf 8255332411) (lf 8255332411))) (node (node (lf 1220629) (lf 878307492667850806) (lf 1220629) (lf 1220629)) (node (lf 68723839311901) (lf 7896071250339426730030) (lf 68723839311901) (lf 68723839311901)) (node (lf 942181) (lf 114362363404356) (lf 942181) (lf 942181)) (node (lf 8658067553) (lf 127557308317744) (lf 8658067553) (lf 8658067553))) (node (node (lf 121506840682645) (lf 1134986279256260624) (lf 121506840682645) (lf 121506840682645)) (node (lf 57729259970569) (lf 9150449853951027707962) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 74770817515528) (lf 16040960235) (lf 16040960235)) (node (lf 3211559) (lf 990907372917112892) (lf 3211559) (lf 3211559))) (node (node (lf 12282290311) (lf 95662612267032) (lf 12282290311) (lf 12282290311)) (node (lf 102158438020456222074355730) (lf 1135023662652096588) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 13724936103172250681428) (lf 9932603412) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3490127) (lf 1062970472298020956) (lf 3490127) (lf 3490127)))))))
set_option maxRecDepth 524288 in
private def p35405 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x181c2d250bd81f6105214dc30f053519ce33987c8908f0c2c42350bb805e0d3285ccfa107663fd285bc087074942d60ab8153074942ce271903d004e05440d850b1910a1e32857c4d709da42b60b690ab90621d7643c875ca12341443fb508f8d0e1a14291508b81660372843c087074d3c0678083af1de137266eb83af1b910cbe189832ea10b064406450758d12130c3635025829611ca799c4e5017e409278dc0870751101e3468407090d21ce26186c890931f0441bc839106d211e0e383248fa700f482b80268efb1a0c0a682e48e63137c26384f886af01041ab46158c2a1b12395c1d3065d1c9e28288470b3d07ae29681ea8e4b07a4390c06f0e3f1dcc339c8730e61036e29280db1ea614fc7278f3903ae00d40f68f330ef21cac3e787770e4e21743ba87251092036c7a9853f1e720ccc72780350a7a3d5c29d8f550a4a1a8c33983510b3e42442bb8f448ce7036c7a9853d1eae14fc79c853b1eaa14942868509075e421c1d98f451ea242441d487e908ea175c7a743d181ae028206dc525210a36948478e4f03ae036c74c908b1e72425438f877d03d60dfc3b987210e6219ca06dd08b210a369472781d7211e14940f590851b4a3ce41bf80db211e0f447a283371eae14943bc872b0f9e0d341a783ad082e10ac3e98f511bf6017401e81831e36046a3e9d0851b4a3ce41bf8e4f03ae423c2928f430092425438f87d3018201bc39887210ee607aa3e9d0851b4a3d0c0248f3906fe423c1e88f45066e1f4c82483bd20e919ce0ec854d008e07d4037825d1d9d19be33986e10cdd423e0168e4e87a3021c286850907a20cd47a1908f074d0f4604390851b4a149428685091c9e0e9c0f487710e3e1f4c7a583d107920df47a150a9a1461dd2848c42b084a107c6fd8f511e9e03c4286850b082e107c84850a58d46167a84fc50d0a0e0dd2423c84710e220f20f3c1d703cd421601b909f210a3d2a78dc0df0ef21cac3e787710e3e200c19980db1eae149407780f11e363d3c2ec841f07f60d3c22890a4a14f059408550a58a1a141c1bc83771e85428606b8f4aa13f427c72780351e72422e2a1908b1ea9427e84f90a11c9d1f2e3e590a390c62122850c0511d32076429281eaa13f010c0298f430ee21c7c3be80511d3207642a581f5213e3ad411e8ecea13f422c11b8f548fd31a8c30140db8fd2393c2a28f39006a075c2a08f550a4a036c0f547e99c9e151479c8035066615047aa8525210e427c3f4834ca13f393c2a28f39006a149484cc7cf0e561de40f45087875e421a06dc7790e561f3c3b8871f0fa6393c2a28f39006a0ccc29e8f530a4a143428490991bf6036c1a683af07663d147a88f4b030600f405080d71b4a0e9c1e8c3bd07923d0c2a5804906cd036e2a28f390a7a3d4c287850d0a0e3374670837906fe3d2c7a18da500a60dd401c83d1004e415c06d8076a1331de439587cf1c9e151479c8035066614f47a9852521323d141d7834d06f20dfc7a58f431b4a4276029909b806e421284cc5451e721434284909b21320ea284dce4f0a8a3ce401a83330a7a3d4c292850d0a0e0d3c1bc837f1e963d0c6d283c900a60dd284cc421084e3d4423a8f4ea12f1c9c42e8602a127190409882b08fd31fa4843c0871e891fa684385250fd21f3c39587792125421e01a8e4e8fd30ccc292850700f2008400a90871eae150429e8f551ea6393c2bb83791e860dd41de83990fd21c7c84ac77103d1421e199852506a2105c20f8f4f212a3d0c1bd8f4b210e369284ac0210a160074209846b066614942838079002a0dd41de83970fd21c7c3b8909383d2393a848cf4f08ea104a847c3c91e9542363f488710f8d422e2e18ecea11300540068076a10f0054006908581ae01da841c1830235420629a803308560d4283fc51f0a160d6a83ec42301c6042a83dc53703d941e6320813108c941de3bb874790961d1a83ac3e71e9541ce32d86610ded41c601f8356a0df048c315814120db195c835c755107221b2834c19f033a095437782b2a0cf0c3c090862d053a195c832c79f110a2192831c689090d418626f84fca0bb0cfc82e505f8aee0ec42cf505d8b1e02441d3505b8d260bc282cc5230b7a177c37b505781da03ac0d85055805a030c71e50258b760f6a129c31904a51f6e27285bb07bd1b2e0bb817d012e06c407587da8d931b2436f86ca8fb7077c050802702ee05f4812478389ca0f6a396c72d0f051e063c0882d0fb5414e36e85cf11064146442884ca09f21c43f4504d8e3e1f4a221c33b08851e164388784a0970ec477248098e4e2022824c54b06cd411e2b688458e4221123f6c53f20891e6639387988fab1c843ea478b8fda1e2a3bfc8730efd411619d835688871514221835a849f0c6412747ed8e561fb2821c7030ca51e5e438877c8f0f1e5c4318786a08320d481fc8550e7940f6095812f004d40ee0968129004d0cb6189832ca0731a240ab8486a06f02a412c80caa06b1ea4442887486470c2c191503380e601d401346e58dce1b8c114825282ff054c0ab83a882f31b9c372817902fe06c2818c1df00361454103502f86f20dfc6e141e983ae07a2816c6e70dbe08b417a502b8dce1b7c0aa82f2912f225c44f825d11d940a612d825f131d225e12d825f112d409e02a902580b206c2811c25b04be267a810c1c70641) (ReplayFast.packedGroup 6 0xc483d482d8a6e07a20f5c1d703d51856387861484cb077413241e583ae0792192c30b064908860ed8220844b076c112439d866e0e72412c1c3206d0d8e19a836286d30cd41b4429d861e0a720fbc1d903ed07d60ec81f484930c441244399866e0e6214fc30f053d0a661878298852f0c3c14b42e3861a0b8a122c3110489087e0ed821e84d70774135426783ba099a3e2c30b20410c861858320863f0c2c18f434d86660d321a8c33306a10fee19c83fa86cb0cd41b24367866a0d9a1b5c33506d50fde19c83f687ff0ce41ff43f986720fe2239c4d908e50f1626e83c48ecb1f143b247c38f8a1f0a3d8c7c50f611e963e287a48eaf1f143ab47418f8a1d020ccc83903311d8641c87608feb20e43fa47ff90721ffa3f3c83910491cfe41c873e8f6f20e43f3475590721d523dac7b70f691dee3db877a8e6f1edc39b479d8f6e1e72004c82d001120ae416882a901720b4405485390aa214a3fec8550ff91f9642a87e4902b21a440a47e390d21f8a42ec87910ed207e43c881e901f21e440747f190f21fc23d5c8790f5520f6442883c8e532214394481d910a2072408c88510211fde44287f68f5322143d4479f910a1e7a425c84b10b920a642588288f67212c3d947a790961e9a0a7c863029d1fae43187ea8f27218c3c9476f90e21dba38ec8710e39200e43888028dbb222c36e4883911e1b72421c8870db9210644686dc907f222436e483d91061b72282c83f0a091dbe41e85048edb210c282476b908214120ccc76d03311da63b581988ecb1dbc0cc47598ed20662394c7650331053e3ac814e80131ca400447238e46002238ec71d001107b60eb852f03d9453e020843f06b50b8618682e085cb0c3417242e7861a0b9a238c4d908e1116626d845888af136c22b445b89b6116a1e1c4dd07850f1e26e83c6872f0cdc1cb439b866e0e6a1cac33707290ff619c83fca29b135c27544e989ae13a2898c33b226144ae0e3912aa22f0c5488b435986760d62831c4e120c50cae189832aa217078488550f9862a43e2884c3412211452e0e284ec908f1c3442350df8afa437a85ac33f216942de19f90b6a17b17b485e4f1b867e3c6a840c33321011cc60e687308efb0c343be5087867e421a83fc03f20fd0d5e19d8356a0e30cec838440789c2101a82dc31520b540e6261903884a30c6412842578632095a1efc4e507bd120e270848286ab0cec1aa435b86760d6a1a9c33b06a50eae19f83aa874b0cfc1d243a3867e0e8a1ecc4e507b10f5e27283d687bb13941ee42af862e0aba159c31705650ad618b82b4881b0d0420642f7862a0bda178c31505e10bbe18a82ee840f077c103441586821052207c341081d0dde19e837688d3138c234446789c6119a232c4e308c90ab618b82ac85630c5c15846e5816e1b9213cc1e304f108d60f0823486eb0cf41ba4371867a0dc21b9c33d06e50e9e19f83a687530cfc1d444138682104a230c4e308c1118e271846286530c4c194432786260c9a27cc4df09f1122e270848a890f1384243448589c21212244c4e1091105fe19f817e89ef137c27b44f589be13d227dc4df09f545260e590cea0f3138c83c5093862e424a8a3c03f0fd9110e0208442a28b04f48a1c8330ea321a43a847678ece06628a0c033069d44fe3d18819907220623d0c8690f4144f602a81b0a277089c17751398c02217e1a787cf10bd44de0e5832ca26b1d2442f51338abe155c33551318a860d6a897c1e30d161a1413c512d817602dc013434f86660d3a895c4d70e1a13aa894c4c509f140b60ae902ca24f1c342538105222242ac88f512185f24482892d1250846107c70351259c3210ac7d451238d12130c362441186821042890c4a72235447e0dc82f9223b05240b74fab88463eaa3b1c7c50ec5446e0e3910ca233053434183f108e1445e34582f089df135c277435980760d6288ac4d70e0a13ac32791139066219e4348866a223135c0dd84a709d540467148fbb08424042208c5ed01f61042887ca3105f22892886c4d70e1a13ac4248322a2170cfc2c7852285e70c54179510981e2104a883ce810832398a882c15d05e9440e2af855b0ded440611382f084d3077413450ff884236da87ec25d160943ee1a080f108213dfe2108f7ea1f31a2c17950f797762af417c8b9286571c4c19550518682104239ac82d0e691e36828878ca1eb02a412442f5862a0bd2879c3150d160bd2878c4c907d9095618c8254a1df0c4c0e58326a1db14ac2b650eb84a243a62dc85b50a450d2e199834aa1cf439c7d8837d1f21439e1bf837b1fa943961bf852b069d438e37486df0ce1438637e86aca1bf076c03f8224a1bb14c41a847cf905a1f3a86dc0e30062108c83d907702111d264168748a1b31f443a5c7b70e95435e28885130d2d435629d8557211d0f6e26f83e1016a0f6a395c3130e321caa869c1c501521cf641a88550e7a0322868c71903a60cb2123c5af062209740548246909f1bf433d859d093a1abc2e6887710f2213a867c71306594336380832089db135c38484eca197073c19650c98b3a0d32365c09d012e1b2c02a8026a14b14bc85250c78f0a1dc2862d08f0e1e1bda861c1d1211513f638c84fc844701fc11150c1845208ac1d4479590e21e5227ec4df03a613f27e0d0c10a6e14cc7e050c19cd214bc73550bf8a46)) (q (ReplayFast.packedGroup 6 0x1dec3b652e584c617c414452e394ca468451252e1839e0c9a89cd1390d614b7e1698717065d468617e91a0a5bb070496d47b18f62453296dc4ef259a4b663d2883aa5af0b1419352d5a076009c13782b0a5a709cc17952d1a07a119a3e9c08503c21f4a328c62d057a1942967c1cf258f0b441934b7194c62dc49638bf0a57b0af495e52cd857a4b2e09092c98c5a0a72963c56b20914b16186867d0b5a20f2961c13108d14b060e08140a57f18ac32952bd82424ac207ac0f901ea06c2567c4a90956124456752bb8802118295cd2b9095212b44f652b9949e12ac4fa52b787be0f8a95ac4a90956128c56352b38242048c5ad52b18e0a47560e091d4a55f0b44371832ea55b073426384f6a5571c0433d849d23c14aa618a815503614a9e0aa82f4a44b01ac91252a583f2095a951c5bb017e0f72936c12724d94a86173929f8f561eea8bdc1c722f54a763d482e6a537070c123870b21621ee41925231836e1bf4918521f907a487a842c1b70e7e1d848425299815643360db873d219948a60aa9228a52f089c17a48718b76456405f825510e207ec0fe837707bd48ce38481c52465081605d820504a91da63b480c8a52b1004232529387ce49c62dd9270a523093c0d582b4a51f01ac0a0528d8e3213e2945c1bb21994a2633d86aea50f09742e65285895a12a455e52838dd218ec32090fb090d4a0601c8076a4ff04a4156527d8ffa20d293dc13108cd49e68a691390d5944ee37f913aa4ef44b412a527586820cfc24252738b4e1742938c0bf04a949be0aa8184a4db18bc14d51d9a3b21fea400c765100149ae0ad81b0a4d30184065526785960cbc932c6e10dc6496a931c76302e146860a4867d234205c2930c7510eb1497e1148252a4bb0c343d4872905ca047413182b08a0b2114282525983f2094412786ef24b1496e0fc825524b306ac1595257844e456605f9158a4ab0184929c1ef0aca0862928c6ed0d8d493e349822f05e9483e18a920ea49b00e48808026a49744e48a65249834a0372923c03b06a949163a887bd064948660dd810524324442921c16105e53c067808ee0a48307443889060a2b7456c1e2523f820a05b291ec81f106148ee191817124731d843e052378156032291ad1cd069d48ce2d680ab21d548c62ce91f8a32f1c448cb522fa3da089c196819b033e47a2916c6eb234d48ae408882f09dd45f6388917ca453089c8795227843a47960a491e482a705440a98026a3cb0bf48f2522582420502911c1cf219d1da681f8768a443207c3fc521f909a173290ec15521e5486e0a88111030948668a18142a42f1b8437486c6a42b1c4434586c6a42718e437b5211871616c41e2520f8d1e0bcc2f3c5e70ded48362b6920b908a1dca904c17f07bd481e3718254a40b1f04901c83709dd47ae0aa91eaa403163411a51ff8d260bd28fec401090e1ba423251fb8d1212ec36351f9815216bc87551f7844e469c0d290f2a3eb052417c8170a3e70bfc3808322a2b7456c06451f18152096406451ef8dfe45328f6c2270dbe1b8c17a81a5234d434e12e90d2a3d7089c8f4d1a70dd60bd28f3c14923cb19f417351e38e02478619191df8d5e477642e87baa3b71f9441a51d9902a116a8ebc06b0195174605181910ba145a68b485cca3ab13bc8a18140a3a700fc1aa51a58e1646928e8c06103de085239dc7510e75473e0c891aca39b1dec3e851cba1621ce28e4c4bb09f1471e341838b08e547161158590a3870c848b38140a38340ec15951bf815a0f1a8ded0e5019146ee34a848aa373041409e51b78136025401351b586be18bc093845aa21b097c88651798b5a45e28d9c0ab078e0df42e751b184b202a48d651af807a02828d6c323230203228d5c5af04b646928d4c0b3234f089c12951a5a30a45c42e651a38b3a1bf425a814b0cf60e2c357918d08e5468635787638ec622028cfc14d0d060b9a8cec7610f4544ee89d914ca10b42140b8519b8a860d4a8ccc1230281465e0e684c909f546560e69060a327055c24451918ac20dda8c7c14b094219ec239518d8fce21fa8c5c1610d2a12228c4c10502dd461e3778466904f1d5c41345d185ce087412945cb8ba21b3c2e551858372460e3858322a3031cfc3e0517f8166094a8bec4c922c945ee3868322a2f302ac1e2517790a6173a8bac171215645328b9c5ad06be0f1a8b8c7c310b145be0e884f8a2db1d743a7516b83a241828b4d15f09dd459e3aa87c0a2cb073427c4fc387160d7c7e1516386be0e128b0c14b0cf60fc4238515f906e215a8aed0e50195456e3fb8738a2b316ec12951578b6209228aac53f06a5454e40487cca2a319ec238513b8d5e44e642e8830a2534104065476b8f9e1daa88cc1cb065d4406026804f036143d60cc8840a1d703242e690e58e82216286ec5352271436e33d8868a1ab02ac0654e439c6e14d472150cd8dfe4326256914c8f631ec441d50c1843a0b9a85fc52721911b2e01e86caa17714d484a50af8a8242fa83dc31921d541a60dd90aea0cf00b439244eb8e0a13aa3f4c5370fd1412615e9066a06f0c5489d502589be44a2810c4d92231223e01790e4911b0c4487a488b86324402444c1df21a9221e18590cc910b075c86d48798666437243bc3332175088e2be822290e30cfc860486989b24092431c1a120d1215619a90489073) (q (ReplayFast.packedGroup 6 0xcd463b876b0a9600d40f487790f9e0d3c39a8771209a164c85d8c5b26c208241408c4aa6c3086c18b831900a2081c289938b050a334c9b393611a9d4e2e18a831726eb03bc13c5361883206b4378846721f634fa85dc70300921664037836706d206f42d68d391ac60afc9a24d6382464afc6b0d06b027934e612e92870f1a2232694c25f04ba2bf267ac6a50c05339e2c1908699a7150418b831905021afc313851319a3081c028821a997f1504655c6bf0c4d31d623a840c8ed700d43b581e88b3301240384597806204dc9824335866a456c685433599560cd49ba8d530b2e31fc01a85991892082467381e90c9a1dae3b988452665166601a83790a9617640ee833300924e2c9c7904d0ede0d3c1a68367084a107c1de838d1ac23524694847526c1165e6a9859718ed0cd6655833518fa358c6688035267a351c2eb841f03d21ddc42587e919e90cd61999367066a31bc6638d1b03ae00d499e8d130bae107c0f487710ef21ddc3e7884b111e21e4301939b0b321dba19ac37919a64cf419a8c7f1a9200d420f9350866b4cf41bc854b06660c5418b83190b2e31d42eb841f066a081c288851304f200740778235189a318c01981db0af21dac1a7433586f20ccc18a83170632010c00a801700a209e46158519111e08d43e38c6303b60cd22cbc03503ae0de42a5833303d242ec3bc87730f9e21141a7834d266617d42cb876e99574d9c18a8317197e34e49c98cd31956005c02882790bc6343c68e8c4b1902359c017939e9957334c655915b9a1a32be2e18ca699570c5418b8319040e144c13c80ef267a4d9c8ad8cab18de344c6578c54a2b731fc6a48c61195f00d40f58421246932ae18a83170632081c2898279003a152428893970666075c01a81eb0ee21de48ad904d0f9e4e541a7834d195e165c1d38cab0ede0ef41f9836299a7334c2e18ca2a73f456c0f45393862a0c5c18c93931a1e33142f18279003a005c1038511273308d411c5393a6ce0de46378d1b272a32bc9c6d389047134e618a83171a1631f46b28cd1006a4cf42f1827904fe351c13e800f01be007462f8ce5084207a43bc8749021604240b281370142311c06b8d38997f32fc6a9537d810a08d265fd38d273234146ab9395195e4e2465f85790b86322a65fd395195e4df42e985db195700d49b38317063232ac61b8c3b06f207a43bc87cf069a0d3c1d984172726310a655c03526ce0c5c18c8051040e14440f487790f9e170c6558cb706f20d341d9934d197d4e761bc8d14a6fb00d4199939b03ba4df43b6539ba6ce0c5c18c85490a96081c0288c36a72b0ebc01a936703d21de43e7834d06f24e529cccc7f272f170c632538da71a4dd29cac5c319554e369c68c76a72711d404384130752005c9c8c511040d456e017837d0ef21f3c43b83af22b54e36682938f06fa4e3443b538f805a4e129c6c02d1aae0ebc0f5915b86fa01243b88779209a1cd442a807100de06f405585c30b7e456a9c5c02d0ee207aa9c4c31506324e1e2c78091046932be2e18caea70b4df43e843358a960cd49c35383990e4d9c83885250a7e15142a18319062e141c1038051062a142400a82350a16005c13c93830086354c68a8315063208d464e8c7706fa00b46ad81db0a960cd49c281eb0ee24e1e826876f10aa15f42bc83bd074e34a29c2c5d919994e0e6258c49186e311c6158c2d186215e419a854b03ae17643b7877103cd1416282856c873315f41cc538184be097457c537f949a4dde9bb8b60a6fb1dec0f5537b9372096c4ca53798a220e9a9bbc2b9057a2eea906c52d241a07aa9bad3671a294dce52f849114c14dc601681eaa6df13740568198a6db25a415d896ca6d7202c3bc536980121de29b3c31706324d962b0805d040d4d8e66e8d5b0c9a354a9b0c31706320e8c1d28511002a081a9afc5831e3542a629981e92152417a9aec53f06ad4d6e03b9359802a02829abd23902dd4d5629f914ea6a70f2482e5351a46a07a29a7c54b06c54d3623a8f1aa697014c1bb534980fe15f41cd533f8a8a4cfa9a3c7a30eaa04f22fec777109617f29a2c31706320c4c9a1cad7057a27ea9a0c5e10c4d4cfe21e8352a67b0c5418b933b81f617b413c53398b06169299bc003000a08943c3826a909b21342e7485b8bb2038499b82690f361e543a4885b02120afc300533785760ae408491350c014cd61be854b00920da283bc031021241dc0f4533386f2152c87653318aaa0dda997c5db01d20fea996c6e70de219b2995c1e926531804993c84b0eed4c9601d9044a647176430051098bc24422943c5af250d4c86186867d10794c7e3cf87b8a35b1c2c0e1825f23594c763e188828bd707840ef82508bcf17ac2f3531b8cfa1aba92fc027225a497a98cc03103c94c5e2a29070a62b183430f90e8a627094c12a822b03fa148a988c4f90dc2119a987c62b0c9d4c362d7825d0b9d4c2e2c285a4a61318ac091845aa60f02ac40b88110ffa20bc1e386cf25e54c16038871f8e3e07a2981c1610d2a121a93cc6ff24f14c0638a866c815f02bc0588026a5ff131c97ec71522c94bee8c08324a5f3052433e82e4a5ef12441c58fe2a5eb071491b52f3838a13ba978c62f024e0a72977c1cf25bd4bb62568170a3cf048c31584588f5b0bf48f392cd0f421eb2975c4b523414ba63d58842a5cf) (ReplayFast.packedGroup 6 0x20b435287710f0a32ec11e8c550446338c66b8183010e40cc0504c5580120c7411e9344989715cc6b24c39862a0c649be4c35a67a09fc616938b0ba618046ad4c2d9ab6107c69f486984f60024413c1ef042107ae0f5827b0aca314a1c8c0d71a6107ae62d8c35006a0ccc004854d267a07640f587710ef21ddc3a487cf109630b42159081111e34fc40180e30bae41f4084876f07f60ff43008603036a048c1c8867b093e21a43268827028130b601a81eb0ef21f3c3a48333267a30e46168c2b18aa10844478c4a98ab35242e18cb698970c5418b8319010a08d428c827901be003c2b2800903de042c0b280a1189609f41094c2d86664cf418a83171932328407184210bc6042c447827902ca30b4007801d0142035c64a4c39806a07ac99e8d3f0ef21f3c3a48333001215342b28315062e038c210810b111e059461c8279001e00740508c4b04fa314a625cc4b01ae34f2629c009189b07bc1094c398ba6178c199800903b21dc4401876f07fa15e42be846b1ace4d7c6954c3583ce1dc43c28797187230d48ad8c2b191e00242a681d9194e08f467e81f50446035c0258cf919ee0f241f34c398ee21e5c004854d008e07d46578d0d1856323c11e8ca698570c5418c858526f91cce28982068c97097412f89fa8beb1784828438d8d4e42a2086c1e9239a0d32004cc8727060024106838d0bea0434682864b006a00bc615464b862e0c642ab8207002a002c10693670626192c6378c65185632041bd853d18d60c7439980c10142060c6268ba28e670c5c18c820d0aae081c0058c6b04fe31a4615936718de0dec00a8043062a0c4c03787330e6e1ecc3e88c3918a62ddc43b82d90a62318c11b8c7e98a70c5c18c853d0aae081c00b800b013a3134220811a989b0c5c18c903103be1bb40d38c7b07660eb463f8c7126be160c24385e10a4530e618980a1137205940c18117060e31ec25789ba8c9732ec29c81e90eee1ecc3bc87cf0c96083461f464ba6ce192c1a7887718720c746794c39862e0c642ab82070016005c20b811b187233ca624cb41057a2eb261cc165060e12bc61bc1831a9d30c628c8234821b17d41c6810d1a09309e0718c36821b0c5c18c820d0416155c1038017002a010c0058c7718b600d429c81e90ef21d2439a8c491872042408680e101c6059461b8c27186131262108c37050530e609b8c3e986f0c5418b933d04f2178c6a64c2780da030405045f5871a0c5c18c8557040e0054021800b041a4d9c2fa8c370a6a309c6378c2b189a0dec017813708561664339834e984f309c61f813718b5309e29a803503d21de439a8749187203040368c270856042407080e318624cf461d4c398a6a00d40f487790e6a1d2461c8c3e988705940504c3980e20dec0508c5502ca10ac0864c3798da30d46298537005a04dc0f487790e921cd403680c10142059444281071a02038499e8cc48beb0e342fa8d048f6b060c05045f58be20c5c18c8557040e0054021800b041608349b385f50f6a109420f93631a851ed629a8c39005e30dc1a787590fa203043bd87b5014205940f48c6b18ca31ec18e86a5060d30de01785350be21bb4373837b18de34640f487790f9e0d441d683b31a2230dc68d4c398a6a17c437686e71856310c01a81e90ef21f3c1a883ad076630e46248c378b0614ec36285a48beb14d418b83190aae081c00b80150086002c10693670bea060c05080c1187e192c3acc02f069e19cc037464b86f634522fac41721050e361058cdc866b425c3ec4009a706002419a852d0a5631b219acd0b0a7231f2004c0091aa504963d087588013321c9c18c77066a4d9c37383170de20c64004864505aa19ac2a08617024a33dc66985a506fa144461a8051040d04963b5812506d3018410d4125a6ce0c5c18c8c3700a2081c072c5110b490026643938318ee075c19a8009024a0ccc01a81e90ee21de43b9904d0f2a1cd43e7884526a20dfc43b888f082e10ac212841f26c24e3c87686470c9617d43b785a901ca01242cc836706d201bc1c680ab23ce0f1460fc7fd102d039615b8c8726ce0c2460f823718aa324c13d857b198e33b444182d90f4a09ac13380e505394e3e9b38317063215242a5820718aa3464005801721054d862f8936726c2152c6899363a67a0a129b0c37f0be24d8c87653518be20c5c18c8c3f00a2082410385131a1f0a2c9c582848013321c9c180091a0a4d9c9ce4009990e4e0c63b83350012105c68790bb806a4d4268ec77b03d1343e9c18d0f0a82188c669cc8726ce4e0c67b854b03ae164c18b831903ce1dc43bc87730f0a1cd4422856d0e06169428885830b0a081c67c8c8f008601441118c350b5e00b469c806e99a31dec0f3400980120492655c5410c4e14642d24125a7063412004cc87270631dc19a9367006a07a43bc87770f9e1ecc1a7834d0012347411b8c93024a315413f8cd3198e33b468c82d9096212bc18241258a8210842138d131a3217846554009990e4e0c63b8035066a07a43bc87cf069a0d3c3b8904d0666075c18b83190a961dac85d80ff0842109c66882b7041200240218049040e312c62185070a221afc2d240098e060d9c1b485ad0c564afc43688190ffe11640c98125078a0e3c0044cd1990e4e0c19a83170632334428385110b4a0a2c14186bf267a350a85dcc872706)))) (q (q (ReplayFast.packedGroup 6 0x148a7d2c55906e93e3e37a86ef09c604bc2338dd580ae06c26e0c1ff056536be6d78dc11baa0df47d24dc19b8236ca6d7cf8f1b8236ba7c7cdd51f1d07d62a681f49bab0dfc1bd8fcc9b8337541bc8dc0a39f09ec0c2471f8e3e01b2272c4e5016a06c28e6c1bf027946ce24a914c9edf06e40e181bf12c93d6e7ad83b3075e3dba7adcf6107623d6a8c8c58f0122130c1d451778b5a02ac3e087bf0e7e1ffc42991b30195456e2d985228e7b0974054873d229544d60e9928ca263023c23e83a8a247138493550ed8c3a19ba863c14b215142f60dd816ea15306ec0b850a7837247d284cc2bb0572298284bc705257d42560188cfca1071c140e0922b23cd40c61bc91409acf178420a4d3589be13941f18d349acb2044432483983ae20e486382229a9b15141a943d1806e02141e84d4983ae1e743b7800521291cbe3cb872e9a8f076c11e822297f310641d68bf89a87150c8384d2b808e419a690c0e904d534763ca82669a370dfc43b4d198a9a011c0fa4d13838e1c3419288492255200640083c49a2301048984d0da2be17322bac46d0ae9342e16c90de9a03219c41f4cfd8bae33a483e4cf9a226195a404c3af0aee201c40487eb0f9a0e6c00188788b331c7c2cc44558a86453a229c51908290f065e5825b165d0efe22a845307820efc87a4cf790ce195a678d1dd0d5533b6519825b141530ee01a8c3a99d344d43014ce585620acc1388ce38402148a66bcca108993356662832499a7457c2e74cc7a2e2171a662d1770f7d32be8ee86ac994f08f40fa4ca1868242f264cc05306e5325637f86b0992712d40db86fd05fe097c8e7923a991f18ac0918707057e0c943de8751102a219c0a08c8788b60df432b4c818d2a058417a4a1b85fe0bf450d4c7f8e0219ec8f04c7d83be084a63dc05d232131c602581f4901715541ba479b90161e6a637c68909052fe62368bf898db160c1d34c6b83ae20e2630c58f0751317e0ab848a98af1a2c361456d8a960df42b64c5587c20dd2406c1d7101a1dec41c4c518dd21b84625c6210d851e6632092c28eff08b40ae82ee84d303a41358c4b03d1087e13484ff03ce1dc43c28795043d09a613393370f321ddc0f242258efe1dca10fc26704ca140c003822480f331dc03d821f1a0a0a2467980350a7207a43bc87490ee21dec6668c5b0666105c070810b02d2353c311879506320c4c2198d3f0bb609ac13482d905fa0be464e8079160d313e612865298971e543b84c47837248ea61dd09906a115d60748574986b14e4615c03503d121a62aa88688aeb176c1fe421f843e33ca110d36f108107c61d785770b3d01e600481d9062a0c640f981f10eda1c742ba80790469087e63b807b1a0a0a0c1448ccd006a14e40f4877521461dc43ca87851876087c6279389185630e462b8c610aea142428c8c51075e167c2e1869918be1994313421f85b230d4110821f0a06001c1354c35986a002261dc0350a7207a43b887950f0a00240708c3b05b209ac2818221047a32ea61dc0350a7207a43ba90a3193a4e246158c390aea142428c8d5718761a6431386651976170c6a94c3b8b3e0ebc6924c35847a3142613c7070ca60c94612c7c310dd1e76135879d0ed9308e38383249843164c11c486987920dc21c8c79504d107ae28485190c4d049618a8317062604265418b4305f22cf203dc07b18ed037e3cb81f480f701ec29c8d0480f707ac4348d0507224cf462d80df1a8e049421080e3184a00d40f4807b0ef21d24084810b026e05942ea8c46824b4cf46a3842101c600d418a83171aca178c13e827919ca003c00b81e90ef21d24084813700ee311a06fc1250c8a037c99e8c35184e00d418a831703d21de43a4810b02ca0c2413c85e31ab5037e01a8315062e10ac0f487790eee1d2442586010ba609e406f90a70611049601a933d024a105c2108427085635346a1853d0bc6189c34c86bf03d235243ba90a31842167c2ba857918723262610cd49075e4e346904125824a30842f8828a984300d400481ef184e07a43bc87490216059410885d5806e4d6a184c00f003a0282092cc4b056e00d499e826300120c541848317184614042e985d70baa09e461080df19e2083c0f48cb718761dc43bc80470f2e1d240fb81f50212042c090829b047e04d40b3812498470adc01a933d041e07a462a87790eee30ec3e7884b069e0dec6898555067235243f48cf0872321a462d8c230722341261ac4211a7d0e460048035018207a43bc8735186a0e42613c0df184d0e461c88c3e98d30adc1454c239a0a21a40f58c2298ab07a43b8880301c601ec2eb84db07f5312e13e8d5a9847316c66e933d04fa00d46ad8c231a7e01ee03d81e8867314ec2b9407b8bae108c07183390012076418487710ef21ddc401874910960fec1fe907d02121804301862b024619ec250814b036a1bec32b906f10da011c3f381990e3a01ec2394c35808e04dc036486983d609fc9c585190a1609ec4348cd5007a079c3b887750f0a1e4c61c8c8f19d2002461a80c1194e08f418e8260986b329c61c8c8f00120764373823d0472088c67c935f010e169489180a090d300d44348c2d9a3a2182434c27b2716142c28c851301de09fc99e81e310d230b461a86451872312c64e8c5519e5318e15d82bf13ed31562e98603007a00d428f800903b2) (ReplayFast.packedGroup 6 0x525e08281bf05fe12cc44393cb8f7a1f043a88761279550ae090862d2855490e13a9242a89f06ac06e51138382509c8898705289d525616a861d2601524e16a94918c2e19b2a47c105068a381aa46c51b0b79522e082942aa9130554a43c26d05e51b0631186c0a90b077c0f182aea907444c32a53cba79604f2a40c6eb0dc61b0a216d1e7085a203c409547fa64219f417e88750d5951f640f8842a8f715442b95479805a1c849b854778596073aa3ac86d0cad456e2db915aa8e709d417954718df617e4329546f894e0414276946da28604eaa35ce071c1e0dec6ba54698dea1bcc82b811aa8cf0b543059300a8cb388c2e18e20a8c7074c96f54618b860eea835d06b2399511ea239406a8b30b1c0fc945888071bac37784030c2217baa2fc56b282551760fc82cf27bd516e01e811a843307e41678218a8b309c4157545788ca11840978374a8ab0d0419e846080df01bc732545383c60d042f68522a30f06748c352678596499ca28c1f910c5513e96e92bd24aa3992a26c2d10651512e13882b0a28b0704082914522215126341814d08e144ae89587c6a88f18ac40888650cad1b3629981e88cb307840ef93828cab19643668654a88b17e42ce901ca88718ac32b5439a8722c1aa20c5f90d5942a685484eca81f119ca078460a87f3fdc7d083791f9150f68e39221a4424842a1dc48b034611a27a0c0ad024e3d023b1c76302dd50e658285f915f94e8633e82e2a3b30afc9d04f4186be18bc8ec4f379e9a3d041bc8f36a86f1a8c80a4c958952070464a53b79b5e4edc10a46b18df617e43585435895e50ce1a283baa863048c09d53b185aa4ec2a17c2c7249550b62619192a85735843295429856e086aa13c70509dd50961f78468a8474514276524b84da424a760c13105693a9e760823d1d4d32569258c9480df01bc9d35421a3a24af2855c1f9042542a685590a8a72715ac9c9541f8b8e4e3432c541d8336121a8ecd1d9078d506e1f88458a75705649d582f2a83312b417f87c4a82f0b1c1455415898a113a9f7c1c127dd504e15d8e64a8230d141c3538f8e064e3aa07c12b082550367038e0f06f23882a05c1f928130b1c10954078246500299bc121266d5016244848302b64142a01c70525b950061af862b08b54ffe38484eea7fb1c2427453fb81fe4fe61318288a7ef064c1e34723a1ce1c8a9eec56b27b93f3e2b593ee9baf3f3c6eb53f597a24e4c5a453f387c245aa9f8c62d057a195a9f7c70926de13ba358c4af0d61377e6ef85c31bc14fb61638206a4c3498409e51d58e1a47529f5c0f703614fa638491d4a7cf3f241bd8fa09f23153c1b54879875e21e2750cf9118e23a829f2c16102b2104a9ead3d503d14f8e016937106fa012439053e1828241ac3294225844a07a29efc13105654f763819048a7b7219c32740df81be1dc29ecc2d104354f5e37586e30d8d043601a810ca7ab44ac3b84fcf9f4e0dec7e753d3a0820312638c54f18e14f460dc93cf85fe221a9e6c81f0f75312e0a59263251105d66f08fb306f63f5a0b9c173030e05d20a1c6eb0dc6312a09fc143031204fa9e5c18f02dd4ba68f2867d25d14f26256928b215605d29e3c3750176093a000c00106994f160ac9032a7531c1c8e14e8b807601da73bc7052739397e72f8e771cd20eb4745506d8c5a41b4912531f816e4ea2817c707037e4c7a360c6eb0dc61b02391cddf205e36da0a7c14f0e4501be015806ea78716ec1f153c19fee170c7fc4cf7864233dc3de53bf8c5a048487a53bd8e0a4ece0e084ee9c97392c9d98d7ca7770ebc43b4d83875e360a9dcc3cf276f01741ba53b59b0e398c1bd8e6ca2c701243ac47df86be458c22d88110fbd4c7e966931f06414ece1bd8e4ca7631b8c377861b0ae219aa8edd1db09dd36060158d80a38706fc8e153af9d0a170c74353ad80c205029d0c1bf27414eae07981b0a753021412753a7a28a13ba9d2c35f08b54e8e0e393a0a2571e140ed47c5a25621243e253a18e1a48143e246c1898a1b020e7c1cf065d4e7e37186ef0cd14e7667c84ee9ceb07e41594e658c5a195a72fce751cca0ec472f4e75875e0ecc73a539b80a6202a9cbd11309dd4e560aa82f2a7271c0c9c94d018c5a340432b53938c5a4e3e2e38657271b219c42853838166093a9b7c83510a6171a68cc24d0b791cbe017837f00df011c68c872f00dd0f2e1e59086a6c7014c1ba46cb83be1b2a38fc02d0e3d33f62118cfc84d3176c134525f8bd6497a989d0e9262547e612e91f89a7316bc69c476b8a561daa976c1bb25d948960de9224a3571c2c8d551b1838646c27e6c5511f9946ce0dd91b28e7b071439e4c3b8a7230ea863c495218d40c6295903083e314c40f8529b84be4a6a908c0ad2421471e0a691c6a3e3070c8f8510d838a44328b0c49b22c113ae26b84eaa5f314e49b14dc1825a37028f9c2fd25f144260dc91f2911f1c4481242238666223a0edc1db04451f1638687c4a07310ec88444e189c240e29b1c0350699346e2958d1aa12b108c84a536188ea0ea29adc52b185549ee320927aa6a315442a986f6a68b14fc99253378c5a0a6a961c22719014afe042928d8102094a93ed14d24fa0f1a89cc7090b3a44e4945526b803a003c06c8181014148ee0ab8486a457073427b51f58a2a14342b951e180b60dca7e6c57f0a76)) (q (ReplayFast.packedGroup 6 0x1d403981d10dc6035c067954729fe13ec26286bf03c651a414454ff83a21bd437986e301ae033caa3948d09f646dc35f9542a99f09b43bf53f5813a1b8c8658be92a6a53442c9807300c2169ca6793f518fa084ca5f80750dde025406b948d2a394fd615b82c729fe53149fa93932a9553fea728fcf257a53faaa5c25b15c555262a085a4aa8f15fc37a86f301aa035c06785a5291a143c2a091b72a87415caa08288a99f1b8c8658be92a6a01cca639543299d551630782710509550e38495370afe018437a86f301aa035c067948d236e415caa0828305120adc2a092190b4a188ca7d55418dea1bcc07993eaa9371bac371949aa78b05749e2553f8e160c8215ac2b104120ad28edc08d2a290e168ed8384aa7b16747e7553b806a00c4703553983c603dc8195537926e096c47c553597d24eae04a80d7291a033c06a93aaaa67145c28e85bca75708e49d581e1206554c63838320a91b0cf4a4653ab8dea1bac3798239275654525becaa116fa0bf45e9552f85f62a3aa8cc0f10235535631186c497d31b8c8658be8a83f15ac381941e852f048414b520385f62a325f4d20317d2513c2bf86ef29aa5344a8c846706de5412a8cd20317d2534406082152a0a31ec02194e32a315366a6c8ba297d3480c04a809b013a15fc37794d50b6e0f841e78339042a077c968821503de086c15b857f2a5e168c8388be8aa5f0adc2d2854317d31c8ca6294f50e1253949ff82c7106653fc3d092dd25e22fa2a96c25b165554ae12d8b20aa532f4c12d8b36aa4f167489d548d867e5234a92c0b507b1548e29c8d2a99ef1c1c67b55218162017aa8fc04920cd54666e88e7b0e4300b439081e4a9ef37447fc8e7b1e9614cc695820b1d452db62ce8b6ca73b0164a5f50a59ba23e847fc8fe11ff600b42bb83af03d21dd485190a51ee5480e9ce92032a0a017410a5203a8f6149490191471cf6079c3ba86e322d6543c04e950d273a53341ea90a329ed540e58f825b177153de7d08ff91fc23fec0f883af0d4230ec7fa841709a94e76901939d2781538e6e88fc906fa3fda9cec6e32196480c04a809b0dde51ec8a391f50a1e4f9c9ce82b72a3a547a9ced203299a02d4a3d850f23ea0254924944f2a46082c02f91b7250b1bac11c92d32a29480e90183e12a05480e04a809b07c60f3c90186ef08ce4b44097850f28f65412901c3e3079e036404a809b013a1b8c865950f01821bd42d395212a460b1c11c951505ae5464a82821500860164272814505d24a14a7b92031bbe51e49d752858e46538c82293170a4a0a2407f93af03ce1ddc3d9939d0ad6531ca67952525094e769ce9018aa33548c2d3856528f6451c10585251d3a5464a7b9203a9ea53fc0da9203298e54945d65519a76a05d40f387770f664e76a8c94e5273a533ca9283030b3a2eeaa92c25b28322ce29cec5c52a3213bc4198867273a480c32a862b0d462db2a72c1c72a493a767af8dab1ed23a74a728e56aa4b06ec0e089e8aa47086c06d947aaa430f8c06c809501361bd437782b7043608448fa950d03be5474a5f805909ca08e414282e92a29547ea7a94ff057a0ae45d6551d9b824b52a8dcfaf1bba0dec7e952038e0618b4732938f10da480ca8cd51904b62c7c2ce8b36aa332ee42ce8bd2aa2f3e147af837f1b5554562c48234a7cf4f9c6e854cba9962a82a89cdd11f420dfc7fb5511826e385aa87c6eb0dc6540c11c81430d860784a3d860f2a0a006c8ad550d8a7a51eaa85c53f28f554268b783e2aa0f15641b840198032005400581ff2076017aa82c21504360b1ca5f5503a9aa54062c48238a9ff2d04a7ec25b15b12836506825b13ed53ee5e4825b1659533ea678aa2a9f328c412d8a08a9ef537c54b54f5945253ce12d89fca9e306e40df825b13c553be02e8fa4a9db096c4ff54eb945e096c50354e99cda361c1be8e84a9cf046c14454e586f634aaa71cf851ed20df46d54b51824604845a852d1a8aa4b42a27c19d289d538651781b5154152e62f194b8a9ab16f4a6694d4a98b53145d554df84b629b2a6ecfe11f423fc45fc8ff4a9b7096c58554d984b62c22a6bc55129ab156c10a53c983764f22a69c25b1625534629d947aa99f096c53c53f5975615ac9fa54cd8dea1bac37986e326a251ec28485bca50b2f545e88aa30e124a1483454cb84b629da5cec14b02922e72600c4b509423002a46c515291952fe37a86eb0de61b8ca5f54c98b0e0e9a7edcfdb06f63edaa63cbd104b62cd2a62c25b1621530e04180810361530602b8374a7ef18ac1af93f708b552fe8818206a493066c92454bd84da43e4a5dc1a3056152e6a29844aa96f007408d54a9857a52a2a5ac2bf09561f12a59c2bf2831321e15f8c86a9630afca4b54afa06a4c6aa56c72d10c1206640c87c09ac318ac0918d610cad52ae2508bb6a9531bec0da8105294f17e4a1552db89ba4c82037c1c1284e20cc433870502424b6c03792bca94b12ac834539584ea4e52948c2b70421444e15e9112917322e415e88fe99f3509c3158cf88ff707840ef81e32521115e1af8123237e1fec3a887e3102a04ec1c1842108ad528e2ac93b8a94300641ba549fa0ca3992a4ec1df0421526e26486c6a387144c28c85bc990f048c31581bf0e0e0bfc44391c30f7a20544338c86a93313748e3868328f94f2e0da93cb0641) (q (ReplayFast.packedGroup 6 0x45eaac4c70b0b91561e38585c92b0b45c48c1544b8da60b9a672c2c7290a3392671c2c7290a04c49ef944b19c5560e3df88532b031c2c2e6557fa9ca06fc0dc89f0aafb55f417d82ff152555f65cf82f915a555ee07d844aa91f089c953495d8cfa05243b14957844e09d488b48e19196252c4708957291e2572abcc67b0296128423847638ec61aba544ca89057227caabbc1bf037227caabac279051155ce1138238aae316e4ab4860f2a9955be1268210aadb1bac37780272a9a183c13b828901e217baab5c7f1106155a637586e32acf1b0c0a195658c1e43a25d0c6eb0dc65344a8686c296df42645b749099212232a56acad505f60bfc54a4ad595aa0be45d051db94b20ae45b450978e0a4e5c84b40898dea1bcc2c4823523b602240d8536d84be4db2612c1c518491ec60dd91e5095a1bfc3d85563897a4592612c4ab22e91956612865483ef012c0fb525d858e4972ab0c5651cc9502637a86eb0de61b8c16395452a9a3f348819408aabf06fc17d8cf6aabb142caa8518989664622864c6fb2191556e035856b0c56048c3ef555981fe04f2913c7a9244d260e4c1898505fa26baaa9c59d263552bea5791e4aa8f067427c51d1898a1b1267bc62d057a33dc2b28121057a4742a10c60f05111b06a1086c0a95712f48c95285806e028289ed4ab1779304625a849f09623042752cebf047a3a924c1c2fb05fe260a4e0c01713450f4e09090491cca07bc43689c104290aa69429553141a0aa4371913729f2073444b8097013e0f4caa3913d056e0b1c2c994210dc644dc81186e3226e169c12f825d27262bda942d553141a0aa4371913729f2408c1e986e3226e073444b8097013e551c15b82c7227a164c36085a7272643f28e8d02f23a24ea289ed547058e1bd4379823903c254540aa9285004e440410a94d72279535637586e3098a5352aabc1bf036a2612aaad5551375554e50683d32aa5555612d8996aaa7230c2ea9504aaa315fc2d25427838a509aaa7c1c709dd54d610d92dd842601444d14e9d9d3a270a154c6e3289a54d41e98a0d25ba31f432581c1112e139c37a86f30dde086c109949b00c200dca8e8097010602040ea9427036220cc08e82a90ea204ec07f8282aa9b15fcaa5c5a30a45551e63e86ef2a3a526e10d821300a252fa96eca0d0c9654d41e9949b058e4b74a10549b858e526aaa1c85d0d51526e506864b2a6a0f4c96e86c0a843097ca4d52dd8e0a508496e5541aa82009a89ec6f50de64e7489e8206aa6b2834371944d20454f4e9e9914c99f31c1467c54f184b62602a75c0fb08250f4e371944d07a552eea758238a77320f434d864ea75b0974535538f84da52ec179536d84ba2c1a4e0c75527590f4e1e985510aca283437790230c9615cca68814313824294035936d1b82268c06d82bf1bc20974a7a536da6da4e3a4e0c5510ae653440a1950b141a192c81183d30dde27046e089a30422036c15f89c313721674a78927b27723fe2a78d0fd06ee05d24e0d0230c96270406d536d857e0af4a4d4f9180963e424d1c03700ed1b0636089a2935726ac9b689c1857e0af44d149ab938225f415c89aaa937097456b4a238cf619f451154458dfe49f29fdc8ef04b2246a4d4c25b11391b0612d898c87ab0dbc02f43d38d820f54371916502f646540e689a9141a44dc8118897012e027c15b85510aca1bd437994cd0ae60f4c287864b036240ec9c7c25d29e126a650686e30d8244dc4d4864a9d3b096c4d049a993521b0450686e3226e26e4811950d29a20f54a4d8731138651144dd49a9941a1b8c360820b041e0adc4d4919507a926a68a381bf0dc644dc8118707112e025c04f81650aa2159437a86f30dde5334a86857306720fb487e85b307a60f3c292850f039a45940ba93b525a205ec0c1953b036208e474e81e9023a40ec9be877713520b5c3d9886d060a1d5435181411f6a3f661bd8fd88d830b44a6883d527f6283415b8565058e192c12e8a0d204606f42d3825f0e0629ac56b862d024239944368755027a041457e938f0d8253d657c859d160d53c612f870315ee41b456b53fb941a192c10785652a1a283481182b7058e543ca78825b0e0626144d181b50242399443688650eaa1e7c09e93fb266d53c64c88981131a2684a78862d05fe33da87ed0fd136d0f56a6883d4937b53d44de8998a9f354d4a7c54f584ba53d2a9ac25f2a6953d612f8afe937b096c4de50fd84b6264a811d4f5204643f2325c64b12da096c4b3553584ba2c0a4d4c6571cca18ac4d4551192de09744fe54f9933a096c4df54f5a04627021eac2d107a934867d08ff929ea3482a7bcfa11ff253d61d78fe087ab154450694cd2a1654342b983ed0a4a083c15b83d529ee429612f825d15ed0f569f38e7b07aa4292a75c08501414d660788444803f004400f80a09f873744a888f4a9a433e847fc8e7b0a620432462c2710bdd230e00593589183176469048bf918222fc45d88c31f862312a1dc6eb0dde50ea9fac2c71e9527964f482bb13c92fa60a490a8916722e415d88b292733d0c7a983791e71242649c82b91211283604e8be927ea54d42c986e30b4e2834a3b94ea941b4fd4a9a85930dc6169c50681cf29d753aca7a94f929ca3f3a506d3f52a6a164c37185a7056e432ca7a94f9272628329fac09d27ea2fa6a9a8be929ff) (ReplayFast.packedGroup 6 0x443210fc28f03ca087c3b885031a39578e18b86370ded31860488c60abc30174af05027a04e081aaf0c56106e94cae31e84669c2b14dc9954e0b9c4e382c1d68e14abbf17a42f286f6abbb06d40db89708bbb177c2ee86f6a2af19ec24c86a899c302b48ab48bf85fe22fa66ecce119ba06c2aedc6d90cad439e38590e6abb318cc3188522abaf1c2c41290e52619575619281930f7a1d44947522583860ae49229224aa971684aa555d385aa086a88cc71705a64462065c1c3019557467a78f57083e3ce297dc4c509e9032e97d80caab9f097c45c55cd824618ac38383250f7a1d4440a8867239a479c2118652ab971c5c0e7528f837a4a3a8b3d1671171572638492f2ab8f1c0c9798833106a219c429864f2b8b1b642e755c3857e211aae0c63508cd538e9f3915529c556fe6ca8f0b06fe3b8aaaacd292aa956f62ae86f6ab774d442b950fd8aae08427eccfb51fb2378a852d0a521f956e663d82550b76541aadbc71509f156d62f58027225a014412a55b383be095a6b3c44f1ace111a02bc05706e556c60e18322a7ef070c385917706451e362d782490f1a4266381909890a316b4381856b0b9e214442b881527ed56be97d80c8a7ef1ffc9fb55ad842256ae2ab8572ab53144c2b954a18a2e5282a60c51329813c1e14582830bc609e26cbcee506fe365a6fbcee51e0e10846fb55a780820d521d1c58b0745569626586c8a17b1c0c85e55a3a6fa08e2ad0c6170d91439e0e390e6ab3f1c5483055978a7210840719076a6d34da40f2557d867a565a5bcc091270e4b4c0134a9b95362de417e8bc096fb55f45be559d88563baaaabcbf117560bfc556538d8b8e4e3432750958a6e4252918c25d2461441611691048ab716242ad4db58a7236d28b1c18322c55236388948c9a43164c690545d837a555aa2cc713289950b631d9458a7bf18dca2e5337857a4cda921c695248546fe2d891bea72b1a3c9ca50bf8d1250b22c3c64127bd0f2e2c383ca877f13741df4801866642fa3cec4dd100107760ee879cab370f3c7d255998d7e0a2aacbc5590a4556560e884faa8db0704a3655938b0e0e8aac6c08d05d203dc0b1558b92ae43a2ac4cf5f021a395aac1c0531f4955fe71d8eeb1dc155b62a19324aad3068c2435541811e12040b153fd95de2bf417c8a729a1b1c2468693fcaa1f0be45c854efa9de22e2a82c7092b154dbe13691169a331c249b7914c8ab7156c68c53cb820a4f2aa7fc559079e16f2a11c1c1284553be8b89588a937560c8c14c8f837e323a1ccc07f073148d6008949aa03f078411c472f847a1cba775cc350a7200d491a4daf851636bc1424e4385160a841444ddb8a5a407a6dac5310a563a326bcc52d0a6614e47de4d739c8614dc29c8eea8287168c0a14d6d9b6a35b46b9841f1af136d66da842b0842376a6dacdbf084636d2a75c5d90c05539e7718f0f085637d28b1c03d086a546271cce3922c638daa70c5d70c05535e7778ee306f63652a6aceef1b2a0df4785549b8046078ca735493808e1c7aa04c2f92811523626284faa8f31b8c3779490a75714cc833538583c655027c6c5ed29d536b60188d6c9a4314c47e04ba19b5a3e3472e8f65005e4e1468d406f8dd61b8c03786c30c2e4eac11c824d0cb255a419d833d0b6a16ec8438ba1042a035ca1f8d20a8d33bbc77183791e154eaea34806f275551a637186ef292601bca8753b7aafe4eda5f4c1bb17d133163858cc5230950260a48c4695130af4a1549e593ca2a229dbd4e529c119563838655064948162998d2a93cb0afc4f250bda7fe15ac66950998ad6173a70dc6ef0ab2515ca834b6f838e06fc4634a17a1322dbc15f8a16921306fc0dc89ea8b93172448449439c36107c70448bf8296125485e406f813a01ba45cc70b0649043629c810c91670aec15f8a108b9322cc15f88b880df172405986590b7616e437190cb00de0f8c06b80d90b4641c404d8095046e53549c1946903f207eca77956d117e0b54470c617051522fe1f185930dd61b8c2d386ef29a2238410d82b7117e1b142f8941f11ae22ec48d890112861c2c0dc958c917f0d0424684bb28aa1c8c46b88bb128a251c4a183f1224a0414216406f8b9219642dd85b90dc6432c037807300ea4d8c2d19071012a08dcab693830412083477d8f4b1ee650fc18e891a80df15fc2e485bb210e19642dc823b01821bac37790c32492513c2d190710136025411b90f3270607e40fd94ef2ada0d04012851f091611a413c88bf240a188c14282b705aa082c9db894b129201bc4805205899e53725fccf091dc63bcc5fc8f04a2bf457c2e54a0d837e04ea2e4c6e30dde524c2d185c901ae2832873d205108d2836506857f0182535c2de83cf29a254140058043208a365487394788b93027437186ef292617226d7c0ef02351726a4694090136168ca4d8a0d0dc6432c2c985a729a241146d794ff0b91502637782c7290a5022a4dc09b0b462834a4686e3219653448228daf29fe564ca4d8c7d2811564e15b85932afe169cac8c70b2b060c926d7ca0d0182541410a804300ba36bc6ca94799c7a51e478545c98b9228c45e881c12b1f1c248b445c98b92539438291688b9328bc5a482bd0b915636082942a8b932d245d587030ad61722ac5cd0d09d948fe0da923e8b9339949c685c8a2f7071c38684ef1092))))) (q (q (q (ReplayFast.packedGroup 6 0x59dc3fe48c98ffa59dc86387fd119623240598a250c424c4a512c3c50166094c10e8a610ffa488c36186c9146219d43458689091a289452f814d013a27cc8878a51214d298686387fd078a232c46487130e2228c4530825f12fa02cc8d48255262607e43109136a18f1ff41e290c70e261c445188a6104be25f405991a904aa07e43079137813a476c36489f3091a443c3e250c7878a0c643fe86850d8640d669a85dc89c7138c9094a51a53a1d6a3feca650ffa29845288a31206a27cc25682ff251620c43ae90c6a06b40d4b37897ca06b40d404e89f2a06b29943fe937314c1294652892cf12f9294653287fd14c248bc5128a5110621d7496392ed13e529463fe8a6114a24b1c4f94a5194ca12b48a549578bce09e23fec7fd2ce225f23feca65078a02cc129821d21a228c48d48a4d144a0bec04e8a6513e659b48f290352aa5123e28585a4878b16ec528848f14621c2c1e28a650ffa27ccabb82ff12ae293425a91a314be4b0c9714957878a59cc53247fd891e28c41e28a650dd6169ca478a252ce60becb3e949b038659ea1e2c3c514c21bac37188cb11921ff426486c70d8a1504ab247fd8dd61b8c46588c90ffa559a411c1432b151ff62478a3113e616e446588c92a9a1ff44ab910e8ffb164c4f985a7234a097c037897c891f0f148688a60878b0f1453296750e121b8c247914d106a20ec81f87c310461ff45184823878a2994b3c86eb2306442417d89f3291e28923fed6790b76294437190cb2d01123e0dd81c713e644dc51843c5acf2169c24783c50b2654140e281c712fa488c51843c5acfe27cc24785bb14a21c2437185a720ea297c526818b245228920c5c38b0d0605348e384731046062c3fe83c4891f59fc4f986eb0dc6232c464848d0d8e1b142a0931521d2296491d848f14bd59fe0dd96790e121bac37185a711962324b3f9505229a164c41d87c32d0628c48c1910f11161b0c2f1814321d15a0e2dd8a5103761c24b3f914d106a40fcb3c92232d034bd44be567f89562932b3cd67f2cf22992b3fc6e32cfe25f412f944d146159feb3f89f326e75a049c1928b10761f0c418875d095a06ec0fc92ed144a48bc51882ff26e6221a976c14905fa4bb2b40c21d044e1ec4512567f8dc644dc518967d84be59ee04e897cacf301bcb3bc97d04be5164518567589522932b39c59d149959c6868825f146159be12f92c714614d862279361089559b653284b513e557a60ad84090909476e5268a31038e476c27688310eba0c7412d8a0926e728c404e89e5218f429c8638a252586297a8edc4e71462123425184ab26e6476c4f28157022e07240c240cd807257a2063c0c703160332ae2c7030f7a1efc43388532b8a195ab35c30f02421d92b34c1a305e5599e8a6842f101e20c2b32c701029612846235663815646b2239d14d247a11ca825c3af20954a8617c918502924a82172c6d305c95976b2e8a592cc31c5c1698328acbf164c1dc54738d1e51cab2ec2d1259e25d496389ef0e56295c38295e714b612b48a5883110ba597451082fd0f624c6c10e8c20acbb4b3c4ba922f21a62802aa9c6fd2aa5596e295837f0eb1457e8af914aa58f072c9635091a1224842133c5d905b2099ab2cc6170cdd595e31b867099a709742d7870919a65722b2ac921123a009ab29c13f248b06fc92256518a5a079ab27c583075157360df95ccac9b15bc2b88522ac971ba417956498a2e143c2b950399f1a40e414256478a5614d480d451d8a3a143c2d256458a3614342d256438a2214242b955b383c256ca9f5c31702524facb20c637056158fe13782aca0d71c1c091906b288558f617e8b76ac77388c7d98421201958e60df81c312f53d062d88f40ac6f552c3615635956a2ffc2568bfaac6714dc61694e09e9f036c7ab8f4f083e108c79c914f1bf558c6071842307fb175c1fe53718a864ce2905c03f014103f60ad80fc8adb14b49b8920b0ad9037e06f81e8a4f312b40dd9278ac5f572442495ceac5b055c0e684bd030958ae24c9020ac5301ac09d562781521da2b12c19d065d588e30c86090a45588618c85b90ded45d60dd9174ac3f15541b8561d8e2212ec27a560b8976418a0afc15f2c1557c601b95f0ac375814afb8488a4c7498c35656198ec205b2b0bcf8d20f158560e884f6a3bb1ab48ee9530864747741915613ac0a148c1cf8488a477177c2f0923aac23058434a82f2ac1f15549a545218a1e148431355f7867e1504afb560d97ce16745ec560b82b6009a836c2bd20d9477e8ef8320ac1348e419052fb8e224beab03c689091546ee0b091baa0cb4fc48329336ac0b1a343488522ac0714dc20d86a529c1580605a83dca2a714d48a955ff811e0ea2a5bc0110046046a006c00d296d18e62a986390a4557f601f80870141000e26e84d9000557ee38a84f4abf316042c184828ec704143b155f78b06148a2bec4dd09b201fc2be839cabeb08ec9b243978e2213d21a6c0170235000e3eb904d0fd61f1c1cb80030699454e20f834f22a60fde26c84db0bae0fdaaf9c0d509c957c60438026abdf021401355ed8102021c3c1439589ba13642bb8394a69f137426d934eabd7454c1fcc4d909b6038c1fc55e981e2009a99ad04d2669579e3898328873715dc1cd55e58a7207a268ec3c92bc11c9601680a101821c92281c4ad05fe) (ReplayFast.packedGroup 6 0x3f1c06b91971b9957be25d8c6e843f009400d802100265954270959f121a562c46a893503764c1c492833b067e0d04255891b09da20bc40e91c7126231bc34484bf091624ac1a2870907c649247708061043d567e03791a8ab1702742705577868a3e6aab3d03f106a4532ab2c1b72a9b4a2ca43c8310eba0f42a30c33d0682118a9b9c33f0682243c8dd8946a5af41048a5432f83360cba93ac1cb25ad138627092c726e50cae0e5832a9fc70ebc7f14483867e0d0493a8483034a1bac12954458dbe0cb2637c33f068231ba9e9c67d05fa41fa9c5c21d0f614e2619d833d1fba0dec7dc4dd784da0a12270c89f260e24942d680ab067624846eb893507d20714384937309c224ecb22859d095251147d3919727a513869838925068213849148931121a062e248818aa6e7008400980a0a32f0dec48d4dd79242006c19d8013067a0f9c48d9197127659142ce80771bad465e0108013232e02829aac4bd24794cf642b873f018d4c6617e931aa60f16ec98c51b586be4c1c8da5319867a0cfc05f83dea62b068c0ce8184a5c70cec1a092d9a0123ebc20f9016a53f0cec1a090091f5e108470f529d833613e291ec15724e93e4e1be8f92a477488cb2247db817e1f6a3bed29f0ef948de0a8810f0309489e31582bf23ce359432952138b3a54128edc1c121924b6499b51a589662aea7d2d2711f4a09528c2c6bd0d6e1bda6abc5411aad460617e94aea29f186c3375137abbe104a891c55d0c824d2a1c2c7090ad60e12887c4a722e9431e7d08ffb0856385a851c2fb263541fe25681bb2275417e2ae863526950e0e1a2838288ff11fc2264ec183a2567a6dacf1b008e448a6bcc57f0b021bda6adc5e10511039628380e49aaf43a4291858504a5354e35986b7089d353e35c86bd089d352638786709a7f15fc2c2917e9a63060c9154d15a4e2532468a4d25833e1b8c1294d15a0ba094267ac715232933ce115823899bb398c74084211bd92a560958a94874302e41d04cd19af236d473485271ccd333630386130a4532ee375825098af1c4c62b485f83c2014c19e80372bdd180e42f8602993b11d42254a7d8a3229f262dce99047a3ad2627c3af1ff1312e04b800c987f021411c4a2dacba28b21d0c3a10f050e661cc878b03b530de35f9548985b1c5431a8670973f02cc12a4a958c6a1192199c14b06652a4e38a93f2951719047604a7d845641ea530c58b08f60ea252fcc6122b20e92528c08b079a0e92512c5130a1615ca1d1c47b0745245e21f95a691930f241ba486983f20952430c695290d1ff60dc87e3ab9e1f0439f825f038648da3b7c4a71a251db68c080c68e5f06dc8fc4579896a46841e885930eb6489c11c447185f2461222ac2b904b656421e8c14905fa05c21c6c4a118950cce0dd849509da48f4238421f868a128c8a6883310621f8c3f89461070d07b67fb820f1e95076680985c32029011e0ec8ccd267a34fc0238d4f19e607b462d827f18ee356cb01853703e3334443041ed98ee0764666933d1a7e011c6a7841d19e605a4071803102161d1c3bb9318808f33cc0f68d5b03b2333499e8d3f008e34141998d570d46087c62d8c770bae108c0f84333808e350c682421fa716142c8a741f18a6e00c4616860283b331dc13180471a0a07640f8821f267e0a2210fccf3193a0b640238d050676002437683150dce115421f8d5706a641fc2998579267e141c287853f2c6e356c6a985d90d46153448b8d4883e307c46a781a10dce13e467981d9193a0b641318009062a069c18b83190626316c1448283030a05a42f882b7151629f45498a69052a071c386823d05aa0c946278a9483e3011c682844303e200b407f8d4f03421b9c27c8cf303b2327416c826300121bb418a83190626356c14286c50d4a0adc57a8b81173e289c11e870d2ca507c66a781a10dce13e467981d9193a0b6400481ad0dda0c540d781a7043e33741408d5b0d8a176441685370d4a1ddc5cf884b0f66180c253830483b333cc0238d05062a0c649c38d2503b200c462d823726fa355c284853303ce1dd4851914f1a9e1a9c82f41d986320c549c38d25046e355c2bb833719e6098c0238d0500120764299838d03d2353c3bd81ed1ab60a242ec876d0a9a4d546a941ed808e4cfc682404798ee07b46668cf303e200d40238d57068600240d681af0342069c03c8237193a0b6410f828119b907c60f88d5a84cf14ec2d241f198ee33cc0238d57046e32740f68ccd0bb200d429c882d05b21dc43bb82690f0a212c69f90df1a4a160c9af934d0ffa33d46a741ed868601ea023cc21068633cc0f6804706320c549c38d2518ee01e41c68c3683db00d463b404786320c540238d5b001207bc9be85110a1232ec2e18d530ae634c433283d10421011e6798c77006a011c20f8d3f267a33342ec85f10a62164c199800903b21bb418a86e706321a8c0f686c30ee21dd43ca90a303e234949c48c9d0af20b64133876f03e62bd2023c3150632011c64e93871a4a0ebc46440478a6200240d686f114a2289423288c9075e0ecc6988d251a9e00f404381830142030406b8c3f1976011c3ac872f06f6354c4348d1494a30d0c03c4a2581e223241d783b31a4a353c23a8435269a146420948c9987631da3fec41f084a34fc23a8d4e878b23241e287fd119702cc11b82528ffb)) (q (ReplayFast.packedGroup 6 0xe2c9aa8946804b0e440128515043e23bc198825d11410cc619880250a2a0edc0108013067a488c4a896450b3a3a1c7eb8de10a72012404e87248a2b009449f80250f32235c28a82f90b2e243a28ac0250042004c19e85148b2f00943cc85970042004c05088bb2b3e23ba45dc25b07211e662cb831b004a0e4419f90bf22fa251c4a4870d038e12448a6882f103a1e64487922911751e668e38941260e4fec2ccc09d1141165e01289510b2e1e649b9894705f648f424685988f3300944a88597072212742cc82fb121e1e6445dc25b11dd1e6619f8341260e523c4a086e9071651547f38e73128a0fc477545998682395c7be8f830a72060c85d84211bfd165e012802100260cf446b82ff0a2b395c7b48dab0a720124392450d867e0d04739846d1d010fce037917e8663009449f407f863a0edc38b8328804b165c19d833d0e46082c19d833d276a14e41f980250e46143428a807f1b4a07a43bb87a7066219142b9433187220cc4160407f86760cf49da853907e60094391839106f63d0c0f491f50eee19143d3859905810096146833d06761c8c1c8801b0a2a00941bd8798804b0cec19e93b50a720fcc012828d0e460e4400d85151b3601fc103820b043e3694198c31d1b5501fe1a08dd901d2176c19f8dcb067a370c0eb851b0662362c0f4804b0ee21c743cb879500fe31c41358d8f04760b5c9be402586760cf49da833f11760dec6e583411bb20cf419d87230a2a00d4012827d04f6378c6b685d7187638541d78645067205d2012c0350a720d0445d837b1bb20cf419d87230a3607a43bb884b004a09fc6f18dab083e175ca7087e90d32099c0ba4025806a14e445d837b1b4a07a43bc87cf0e920cfc6e583411bb20a34012851f04f246ec19d833d1aea43fcacb80e306a20ae408583ad075e0edc0b2951b02ea1cacacc84d091770a3419e833b0e460e4400d85150f33165c10582071e86087c2ccc31d1ed1165e19e833b0e4647d416a821087eb09b415782ad0dd259a21f9c02f006a361a1c8ce3d1b2a0cec19e94d71dc600bc777804906823c1429c88bb1d9e08442cb8df50b320a343cc894507223c3c20f8eea87230cec771853906823c1477581e904fe0fcc1fa877107223b2a2ccc01b0a2a2404103821f0572166245dc33b1dc614e46ca833d29ae3bbc02483411e0a0adc16a82c705a2419c775894b12020edc45d841f08421c1c0e1942a926b14c49dd49319b6e372c1d78de0925f3a24495c5350eb1249619f8341075a10647f349219dc6043471e491b9dc60ebc779490da4460eda47fc6e90dbe19b2476c70f292107de2a781f691ab0cec1a08769a24a3ed47128421201d138637486c2890707e410843b7867a13841db8925067e120c49d80b500de0f7a1dbc769076e0ef41f1489f892250f23b4c91b076e24d4270848312760cec19e833f2a4a2494490876911aa42fc498838b25ee3e64265834512551da649083b7126a246c19e84e1067e5494492821f11da02b42d884d7090624ec188851f004a006c19d8515068206ec25584ed105e1fdc1e3921106be24c449791bb18de12fc83f879904f224ac0a2820711fe0d143948e9f05263c7a1dbc4e1013a120c49d95ef1262248446a849f1236120c49d95ef1262138449081d1067a0cfc1db9525291a24947ce892a876f120c49d95ef126213844908711043e23b41f0892524220e2c3fc87f1076e0d146e684c512551386241893b09c224d4010801322fa0282270c483127613846378931043e23b444f802500360084009873d09225952270c89f043e23b424684e10e7a24d2270c483127657bc49884d9043e225c476889f01520c4424684c9098a235449581b7029603243b4873909c242c440e892f048e4084093821d121a4dbc47f507f867e0d04b034fef8c461b22241c4830b3a24827e3d21107161fe43f883b889073f1c49a907f091a3fbc241809d11a941fe7e389350906235491e8931092602747f7c21f11da16bc44f88971fbb0714a824f9d87163e727e3c48311aa3f1c26389210d3259142ce892b0906235419d8341030658ea7e3c9210d323f1cb22859d090623549aa8931093a087c476833f1fde0e2c49283e1113e225c48d86fd250e4e2499e4fc7890623549aa89311242127434c96450b3a3ffa270c11d28c1120e34c9645090624d40dd86ff124212d40b28699043e23b419d833d067e0d042d7859d09da3464418885d12364c6448691bb09a23f741bc8fb88907248410f88ed067a0cfc1a0848305fa24348dd8fc7124a48c4270889e9f8f24c449084b5043e23b41c5922121b5120e490821f11da0cf419f9231113e120c49284e187c25492241c21f11da16742d786fd096a0cec19f8341234624c48dd890d2aa621fc43e87ff10a646fc2e3891b06f23eca10fc33b067a0cfc1a0930709c2562c10f92cf124a235449d86fd232e3f1c486867d1242591425a859d234652bc498907f043a24d4241917f123612e4a1d892b125e0d141af8f969f8f465c10f84e12b164b3c49d9307124a2354012801b0042004c19f834123763f1c498519789c2562c10f92cf1276235428682fd121a46a4aa895729f8f468cb2a421f89c24b3cac588d5260e2494270821f0e222484af789310716127c6e684c512563e76490833b067e55dc48d4dcd86760cf419f95951f3a) (q (ReplayFast.packedGroup 6 0xafc15c88e311f1004e29081e300261abe15b8284802723ec00988e70cfa24ec47582fb0a421c2c0f18caf0512045c45888f3037e221c3dd885d0d5e12bc4784521927623ac4a088fb0a420bfc17d88cd0026239a290c94111f617c449d88eb0e1624fc466801311ce32bc33e86ab11021f0c29088870386225604e88948a4324ec47581e303be0adc14181171162148415c88e3804a238a49fc94111f617c449d88eb0e1606e449f88f50296128433d9262927f24ec47581b9128223ec2f8870b11aa239c0a4867d127e498a4a4c4a10351004e0f181e10025251e255911a9283251c46681e303c2445c4738149129224ec475870b116224ec47581b9128205ac3ae87bb06420afc30b88f8929324ec47581e303c2445c47382f9119a251e30b88f9116224ec47581bf057e027444a962f11ef45f447b4941820a252a49dc93b189e1c240e988f6927724ec4738941119a05244a388fb244622544a48c4f03a623dc61288f0989f251c86788fa928325044a3c949189e233437e89471276239c33e8caf0d5621ec4588945112a06f4637895111c6446449288f8995f16744784c6f92a2238c45882bd2cc223e2627c1651887251400f4c2b83be3a424a8c2c503c6077c15782ad0dc258924a5c62311e52526168893b11ce078c1428283129223ec17e88cd2232045c29049498c460caca5b494783c617c41688284928b0784911851d047125068a488fa85cb0b9414d493f896a23c249dc1e303c20bbc0cd944505e123560b088d489cb078c0f09116856b07444474131800a0c5c0988641056a13940419538865f1ba4370832f05e5208e0028822878f0d7c3fb8811078e1b649d249258c5a04843a887a110ce04f499b865301fe4b92487d4431aca4c22486c1831203021c8d7452b8a7214ac72048ef8e0232bc18f48d79de23bf41d68ee091ab078c0f0869505ed22ee24584850d121352450c1371b2918663858cd48c13001430486192625225e0df9167239921a62eb93291855211629a834e901307148fc48078b5e4244ac047978b5e1e5a3e6ce3b0ed63b823dac825239622323ccc6eb0d891e5e0f782488f0f0fc422cc459031e45423b9c62d0576194a3a5cf1320963bd23a3c6e90d891d0e15b872a8b930c3438185c88443137411047279eb63dc47b283ad1f151c96315947d20411ab6381856b20d91a0615f81bf2b9d19fe38382bf279517262d694988b3320f433f86810e4d165e12d82bb108d15de6dc8dc506f237922bac06f173d147e0e093a688b70df422d451ba28613aa19ac529066a215228ac5f108991436059886888db087413193a088d709b414143ff83de33821fec2bf27a10f9617e911c805700ac2948cfc844316c411043b7aa8620c21cdce33021a3b3200dc5db00350e461f183ed069702d41ef434186be46fa19fc70b04b6173a19ec5af04b6541219dd3572b6109ae1c590da843f18dc33641f78372052c0b741a98cf61c04356407f83521bda012c637055d006e07482d904d61e1c86f401382aa0bba003cf6906f23e12002c0250036004c002800700ee009403f820f214101fe012833b067a0cfa003c0250036004c03b8007067a009406b8fc8800f0094009801b0682083403b82b7043e001c77d8ea31cf600d4af287710f2e07dc14692e11ee601fc2e44007800e00921a0c0250026006c03b833d000a009419d833f81ae50fa198c4db09b20ffa010c1d70a6615dc97381e8800f035c012801b002601da002c02500420cec009833d067e0d0410f8331072239cc7408e6d01ae001471e83ad075e02847418e8702ca060c11b8ded19ba38c401980e302161d0c3a387850f9a351c8188e2d041a3a12002c02506620e4406b833f1ce6087c19d8341000e00140198ded07fa3a0c286910707ca201c40487eb1d0e4d2411b8e30800f0094198839101ae087c19d8341076e0ff474191070a1a0cfc739834b0f8e413c40183e52692001c718839b046e3a1a1fec02100261ed21f2c3411d020cfc739850d0aea0ff4723827f1d110ede01283310722035c1a08e81043e008419d80131bda3374071834b0fa21d2c621810a87230cc410f8eeb186a1de43e792f9124a30d43b98845082e009428f80210a360cec009833d0682035c050839111aa4a7c1db83af2c761afc65f82670c8a0f942108fd12666402a1f2ce0f266638821c8c925006a14e419f834103063e0c7f4900925c60ebc13f90151e5608dc13482d91d850cc610f8e7b1dd630d43bc87cf25f22494198839103063fd21c8c02100260e44050433186820cc47f843b7867e0d047f384211c210e4619f8fe1067e027446b833d2a4a2504627838b24764dcc7b982f9076d0cc62108e16843f0cec012801b21363e82012c21f127e0cec19e872323ea00941c8833b05aa0cc210fc33d0676087c39193e7072247d41f283ed07ce518c983889687cb0cf419d821f0e4647d401292ef076e0e447af831d05aa3ce2198cf3900fe3d7a10fc02506760e4410f88a107ca3e84198894707c657bc4a896450b3a3eca1f2c33d067e4c1c05a88ef07be096c1db92ef05510cc6198821f11420d0419d80251f520cfc7cd8391067a11ac1c5846d12823ebc983952511de0f8412d890d09a10cc62cc821f8676009419f8f9b0722008400980c11f42028410f930704ba23ba10fc94107ca) (ReplayFast.packedGroup 6 0x40ca013c005004d148e002852291bf15ac98748d58ad6171c36c864e85cb1ef43dc87a10f520b92469d05d14be564c94648d182464752467c0e10bb2077203fc1a700fd226e285889a8cbf070c32f48c784be4fda44ac701112922de17f894884d7127413548b58e02428a19fc5af067d22c617f9664915f071cb1748ad8e1a553a455c1c72c7122a60e195ce914f04a4b1f43a18b660e82451c0050476004c89643d3857a0f4a2d8c30f277d115e2d88456913b0bf44ae489b8a2652e244cc1b528dd224e37f8c9491230c6c4f24809836a46223fdc70728bd1bce15f93a88a4312a489c4293836a4322121c63128cd090615c902e803f1c1ca0940118de600442909149003e004c12e89a90025007e0f082390b26007c00981df1d563a441218241113a526c0088521038e45f445542418022148412081c503860a4a120c1df003e3a440f08eab0022148412087090e160a4a120c0130482090c875401f803e1bce04e80108d9f02d43c146af83861ce481f90b10f7e2234367865f84b20c9200fc0110a42452400f46598aca186219ec70910110a4e8be8932803f007c0088521002608ec0ef917d052653e463e8215067a0b1c030864b2a6e4af4360433d8a42078c19e4615a77a0bde15e892510650a4e008852122fa007c14989330e1231f416388f711f90a4e008852122fa078c0f0911703be31f410a82b7058e018417b88b90f7a1d4430a81e303be07847578ecb1d2a0b641498915258222d230ac9072c5e226200fc1e30a42007c19ec61705bb0b54142401f8aca0044290801303c607848be82f7003e0a1415b82dd0b5e096c19e401f8a4200448be856505ba14842f8801122fa0bdc2b2801304b6007a19ecc2129dd007e009801f0caa0afc4638cd311210b76009893319a6227200fc01312c6334c4564011803e148416e871103c20cf411c916b03a21c4426f80130476008c28781df0a2e00441f080d70fda54cc2b982110cbe40948b7811b00f2461219ec1e104720b740e885210e22077c10a80d72b2a523435f9234865b1c448fd42dd98860cb40f0801305ba24cc35785af0e1208e42c986591a3223dc2b28c7c865b0b7462188fd0a2e078426482c718fa0ce411c42dd83c60784290911705ba239c38686af002616bc12d901f0b2645a216ec2dd0c2a0cb44678c4311fa004c12d894712050cb630a81e303c2148488b832d11a20cf4621890a867b078c0f08521222e004c12d894712210cb60f181df065a3a5c19e82db0c2a1bcc357801f128a234c32c90a88de70cb4615825b00250cb619e86150d5e0cb400982410486135c18882db0e120a52357c1c7038a06ec4698945112518560f0801311be007c11c89450b2646ac49942dd867a078c0f08521222e004c4a886af1266245446f85af04b61c2c23887c312aa078c0ef8a8b12be136c0f08521222e2454009831128121234258849f12b62584344861512c618ac44182dd06591abe4a880130992407c2c986af11a624dc0dd85af1f9e2462357c1c7002616bc12d949a8cb3234c255891c867b148419e9223003d0cf619e801303c21abc49988df05f21962357c33d003e148400981e303be078411c85930d5e234c48e8149037616bc38484ab1a3241a42b280ff042a035c75f86bf05111abe2c9801303be071c35785af04b623d4ac880d725211abe00981e10cb3096c755433d83c60784290911711a224540f181e10a42445c48581bb03c607842909117002608e42c9891109560cf2264c1e303be0b3c012432d8026078c0ef81e11d623b1c11e8e9685ef2dbc49981c1116d004e00981df03c24e0c17b80130d5e13241f442f791e6004c37986af03c6077c0f086590bd6093c37785a70dc61bac05181a5033e1fec17b832d0e1222740e3889b1132135c451830f03c6077c0f08f1d1d6e23ac74d48a3913a226c45381e111aa0bec11c88af19ce228c85f818b11511bce00988b10bd61bbc3fd81e103be093c0cf86e30de60cb447e46f3802623cc45888f111f21c2447b81e103be093c0d585eb0dd61bcc37186af0632143c1088c7d27362464add91b52b8224b247bc1df056e0b5445b88f7126d23e62f581e103be093c0cf92ae91ef4af49de806110660854433956091e317ac0f081df049e067c37186af065a248a458c8f309ae004c35781df03c222c447b96630bd6093c37785a701461fec478890491ef22c412f88f583c6078476482d91d5922c600988f304be1abc0f088b1122608e42c9923291e7132400986af12b216b426e81e303be078432c85eb049e22ac37786e30dd6028c0d2819f0ff60bdc483891511e20cb449948f1861e078c0ef81e104be1c2c0e18ec91d5a3a4c475c2db052b0b74149829521e9239e46f82f91229235644e889b05f2224a466c4ad223522c60f181e105de0bc40d286eb2b65225617d95b08d5f02fc2dd95b28993004c32c85eb003e1b8c8b284c90a43147480f40138026235446688f7127623ac46a88cd0a421abc45881bf2c5e2252357c1e30d5d235600984e511ce148449d88eb0e16078c0dc814905f20a2414280ff056e0c843e0876102d5220634486c4802723ec49d88eb0026233417f81b90a42078c44093cf0f821d8414480ff11e2239c46a88f5094207da478c93b11d60bfc0dc88e3829205aa440c93b11d6078c0ef82b71162)))) (q (q (ReplayFast.packedGroup 6 0x2d56a39910a947f2d5451f8a0f057628a294fc27311cd31262f3828496ab312415c82bf16a94a465158bbb26122ed251dca41145227ac4588a3aa51b4dfc81888b3145540c68189376a49b0354926498b837a262a944c121268e4b3293cc5dd0cd949de91e8210a4c71014231525f808e1bda32bc7030cad49360678eab11cd348629a85391a423a3a91ec5571d9548ee81a8ef1089548d609b9596a4630eb47f652278dde1b8c33640cd819a01e407a52218c8224ca909c68f0d262582907c5552655481e37881ad08cd480e08980268f3723043cd932e959f011c56751fb88c6190a226d33b089947d63198206a397011c8e551e9a3aa3bcc0b151d581b203440d851cba3121bda335c2c91b1619aa4a5c015129547266f08fb306fe40626a4c637059235228e0c70f1d9146fe4a486f6a2a3109c4a1511d928610ac808494b8016252a271c4e30c7a148a5e8d11d17a92d265a4915117a146de5a08bad259628a28dac1c112d944ee252913aa0a303d48285031a0620af45a15197885610a47d7518d8ab20dd28c4c63f0c76148a8c2c15f091128563168a14a2d351b49d94f979b160a1a6decdbd27c63e5a736ce851cc60de473651679b0e3a141bf8e628b0b1614291515d9d560a1a8adc0f5089940ce8198f5ea16b202c85a5151857a28ba50dc6ef0dc616d450d5143834206bc06e514195ca0ae450451399f06109c6ff4f679eba3ddc1bc8f6699d333a40855137808e06c2896c9490cd544960cf9206a20f37848838f54a23f43d43748d48a23b2d2c15e8a32a20f04dc71151039176133a880c1ef001206c44788ecaa1eb185c38786c29297005c4a550eb834a43a60cf8184a1b71ba436f866aa19f06040bd81b0a19340d42f38288a18b00e414550bb863209342ab90b2a16b3d9c6d4837b1eb942ce2b990af929223ea854c6b92069428e3bd8c34a13f0b1c9b2509b9d5e081a848c0ef004d423e35086a71db541fe18a82731de6009a83dc9a5139a0aec4db448782be121a839c06f11f5416635386a5200d415e3768488a07b4c9ca70492d83c624b447380f3036140ee31a945692bf257c74b42ed85da08d20aec15d02b2009a819cdab06f63da2818c2b9057e2d82817c5af04ba4262813c2cf24b121269de88492b8540966408f8c909b0f1c42646398c724b42162c26d0589407e944918d22a108ce119815d23d13f8638891c89d3f12cc74f4fd180b201540d84fcd834a42d40bf85b307b938a61bf8eea9c3b14d48a04e0d82ee06c2702cb53057a28f24a1c9431c1a38742128e049c1b106420d8e0c9287250c7144c218c2230827cec67d05fa49e27c5c2d50cdd24ce16389329efb03643e948899112099a7b8c6ef0aba1b3c1ba4d35ab52189a21ec43d22a9338669a8ce08bbb34d42ee45599a6a15626bccd351af13d9669a91369eb734d48c249579a6a255a78ecd352c413c1669a93ea9deb34d4add4ef39a6a530a778cd352bbd3b2e69a90269d9334d4af14ec79a6a4d422f3cd350bcd3b0e69a92a88fa734d43e940f59a6a03d2482cd3512093afe69a920e9d6334d48804eaf9a6a440a365cd350d9523ee69a88fa9d5b34d483948f39a6a23ca755cd3520ad1bde69a86f6836334d40d84e9f8df65102544c10515113a6e0dc82f92c12447a74bc9490cd92b3e69a8ce106e9124e56784929d2743e431346038bae180a229c5170a450eae22983aa9d2314dca7549e793ce2ac2064c835207e0322744c2b916bd147e091851e8927300c55f84931571300e24a84ad180538b607f844889bf0c5426f87110d16156270ac35506a6002c84f4dd58952344a23fc47b08fd33de0df8cf69b9b12ecaca4db98dde1b8c2db85b31437362c33649e7a4062a5a3c3ca1b13ce0bec4f4432f90fe1f9c43d88150f0d0b16162832f271e0ac436f96249b1f12a43e24d8b8c36182c2914d6d81c610841fd46038a7200d420f86029acb320413c4d578b5e561a6a3c6350cd934660ef82150cca0842064c1c5019131c62508c7099fb12ac39e4ce58802118a671d22104d5338602d8dd490c305844304cdd82c21a54981841105e5335625484ec8b174d7c1d4858b0d8d334e05e8026999b064c0a04c5194fa08bc6288522995f027c04b88ea992b4f9487c4c71829645449e693d088e7052c0dd84728a2f145c2ab855500be009a637c6890d85313e37e859d2511310e0eb9368985712e427c819d2529309625492128f0306f4035915d213117762ab81df0a7a198483985dd0b1a148a2acc5592b790dae2a7804b047a0dac3c08c7096f30fc49134005800a2de2610c0051aad2dbe0028ccc94fb0014aa549e5800a49da4d4c0052ae1258e0028a7c819b00140664961800a59324afc0052c452576002961a92b70014af84959800a58da4aac0052c25254600296048c73001431c415f800a057a4a5c0052b69054e002815292930014aec4945800a47024a0c005270924fe0028ce4927700146714937800a4f1200cc005003124ce002951c925b0014a9c4923800a456a48ac0051f99244e002925e815f00140574911800a4c4a485c00525a91f4e00287d2920f00148744905800a4932481c005236d23f6002907a8d9700143654889800a222247dc005218923e600290ae91ef001485948f5800a423a479c00520b123c6002903a91d7001481e48e7800a) (ReplayFast.packedGroup 6 0x28d45a68ba304822f72230c5550aa6483ca078461240e067423b84f8aca72ad45d982f917195936778840ca6eb0d5c1454b7f850a4dd41454a27821e1b2a48dc91b1e1908c604382310b21044601e92bf0142044448949f594ee2bc417c8b028f0f1e1c4fa8a3305f2289a56acad516fd1cbe385872e9def0eb477b46978b1a1a5ab22c11705150dc6af08370ac8331ec1fa4f2f9dd63cbab1fc55507bd58e60f085891b15228676788a11be958de30e828aa3c33b1c29143718b0e0dc48f0855d056558be2dd962e9fd30ebc7f4562f817e095ab12d1ff0a4535ee7758d7aac471aec37b45898b1216347564605a1ea1ba447645ff9d56516a27fc60509fe17fab04c1bf117124ae024892aa4070464901558f8b5e563aaaec92307ad255e4ab955d04f12dfeb048b7f05fa2f5289cd1391ebd2e6e5ef8ba305fe2a9a5cacb95177a0be455f46639736198c5e582fd16f5435e86b8376ac432e9c5f382ff1551586e3088625120d48e691c8a4a9737198c17f82f917352e465dc8b9105f6301a6bccd7904cd29c62d785ad14e1584e7908fa91f36006c75d560995aa2a8a86bd0d70ab1581e35c86b323955816aa4871b1af157fe9e08efaabe3046caf7c0471d5549fe18b80f324fd579675595e381e60a0aa2ac0f3004d3eb6079828891af235ca7040f381e651527d5c6230515250e7d5894308523eb2aefc7152cad57667718df5084e3c22ae7c4bd25f9327664e844ea387470c81a440f88ea103a1c7c38f0e39326664c934b0b6e1b3aae6c2b70cdd56f62d794eeaaf703bcabd55bb862e18dc6bc4179a32a05e4915542b896a19f4a1555b58daa478a9bcc70f2259115651b8b0b169e11545d3536387924de49b155b38e2a19a2ad4cd790b494a8e38786c4a40f481c2714005a0ba580495186eb0009567e30b95998e1e3a5aacbcd152a9d564e2d091892b1701bc7ad54c9a992298437b557785d230c66188278aae318dc485501182aa4042ab5c3e32ac30f7caa7cc612c224e1aaa5c6eb0bde248aaa1c419201d54e625689ee9e1f0bfc5ba4ac79e1e3b8c2128f08952301bcaa8466395222b1c17d8a9c8cbb198c32e4fd3a0263ebc1bc8fd2aa6f3e84a99c10d1cf53b4649183dc9c6b38d40868ed0aa4b34fc8bf806f0b4954761028912aa3706d408284b31139538671d810d1dc1529e6048bbb05fe2af2247c519091d50ee227844b0972105298cc41726314d267428eeb1f611e2e0ed878b26913596225828901f6359420a4f7d81a23df2544c1b5151111ce24a847296f31c1c5bc432f89320cba304c0110c11313e37d94a688ab06fc22a48898b022222601c4ab1805279624e8c4e8ee71c1c3b9482389ca208a46fc70311bd1abe12c86ae8bd717ac4f249a9802226a24b1c50912c541ae15f906a9277190449d489b8a32226a488c011122123f600888fc8d1f1a3ca1d4233816e08ca6e6c7111b99530e00885229d5f07bc757433b836e0ceaa45c1b52915201e12d880684430c4411054a7857a529aa42c58326c111562d784548f6b09643da490ba90a242aa5ccbbb177a17e45d94c13982612bc56954b7a56a304c56154af8b1e4c9c00254999f5e3ed42148e06a92330ec7d0547d92a2134aa37c2c92c8151b65e98bb9095e2f1a8a8cbbd095a2a621dac3b52ad645327d6c41d22a23eb2a33c4d509a211e422551dd8df647724a2d48512893f7e5f98a41057e2eba7ddd1470435379e7dd8fdf06f6379a5a4c5452649285e50b8b48a8c3304c56984af15853a267448a4aa8bf0ae45b34f47875e3d1aa2ac0f7036151165258a1f149e1ec44f64c13896212d4609544182b2240aa1ec27305dd50ee13a82f0a85706e48ef541385f6477a91ccc071576525c5fd51df8e02477a7b6cf6d1f0e0ebc7af417397e22f6c556955717564f4425a923902e53da67c28e571b564f8c7b44cf18e0233c444354098d9231bc267444d889a0a225aacb55270d4fee4758464a7ef404c7418fd327c637729f5c2f91715456e0af802709a2456a9e7c09b012a23ac8ea952108c603e448153cb80ea239c47580f508d14e262528bbca23b07045155011811a08d27d5d011223a3eac4a152b589ce4ad49c453c581ea240a9dfc44701ea359a9ddcb4315f22ed45d18f4117614ea626a847708954e9e07a8f64a71358d425284a7157d4e1699d8288a6ff12a42558aa4876f1bfc1db914ca55f12a42518bca9cf3098c8f94e71a55e161a271c4e30ded39160f7800900a249247e843a59c8a39e47388e2f0036395204cc08f0749024e0498099004d4dde72b8c3b1ebd4dce7718c3b1c794da67708e3b11ae30ea9abc0111b154d56a7393519c7a4d1e7758ee2a67b06e41925333808e3ab28dcc1b523714cbe0878115004d0c7e383831ea65309d42914eaf80123aba010c3370041415e29b9066890b057c24241a7834e415a98cc4110ed1197632e931888ff11fc9af532782be57fa98ccd791b154c4e5d9917b17f54c3e38394088c7b0afcae645638c7a158a931c12b24c51bce09186f2a60f00445b786c2a6073aac07a844aa5ef0bc40b152e78a0e144c31352e391d623c488552d58d121b242658162a597151482252c18c3a353295ecc6f09a94abeaf0927a9faf378480c8e8727c63f5a954c4ab1a253c2e71e8d951e164f8c777510b8aa6190a4fac78713e9)) (q (ReplayFast.packedGroup 6 0x2f945a78241259a58843cf809d0f7222a44e3452583de002411b8d3d144e516c07680eb061247548614111882e09ec21a801b80363bacb098f5e8037006c72b4029882e08ec08882531226112c14481a500524cec75f8525113624047318fb51d7620e47cd49019dd60d3c739912b1c61226e6f68eeb1c0d208e9388b9f07cd1dfe41191f68bd3456463087da89472e9c12f89c688ab128c04082150bd208dc008917d0e22164c1638eb708aa07bc0048d3d007a0d34a8c909b0d6e391a397d0a529ce1cba2f4d2fb00223adc99544a3810245f438885a3002208540fc81fd1d6e4fac26282372a4a45641f3830928b6226a248c02f006635a2201c4b109462ab2040c23701010a96126909e82e707bc00481e1049607ec114945481030adc0088081013a05cc20191430922135432e82a4892302042d1952508064924879806f02e6027404d80110b26085475b909f2c02339c24882b701fe17a4a8c91031c8d17a65ec8be3174e2aa45c2870d09563a6a201c1730102027400882b707c603448ac8215213e100c1e684d5054b0a945ec8be717c62e9cb108d8e880702040b983e3042a00442c98eb722b2100c248ce431a7a1152201c0d901a202740f780090bfd05ce0408173013a105c201808102e64924879806f0c4616842d19143002212446a98d4f24760a248e5957b04f1124620b80c10226240c0218d850e4239fcb2d8e60879b123c07285412bee55441ef4173810202741e6821503de002406880e5002203641f191590136025488082d5213e05cc7bb8207002e124413e9467089d12460d1848f01ca0a24672849082e7027406082b701fe05cc9db8593056e427c16a8f691b66279c1548c8126be0f7a1e6c08107c601bc31185a10b46034404a83cd00f2112c14494851aa6353ca29855907bd0f36037862322b20274008827b0226445c481821501b203440f7909f00b200241ef91d5079a5504222440388063d72152cf831c8e17a44f34081842a07bc004801107da0204152877f0cba390c44dcd3d11351976072865d1955226e5d389c704be55fa3bfc3ed082e1dfc852957e8eff105c04082a5091e03941f6821503de002400891591b5257842018097013e0b5416381fb004e498c6b284918c865812201c9e72aae2e6c640849109a239f2152c0e5042a07bc004803d04f6289c46191af0efe279c6d49655054a081a040c2150102004415b8eb71c860a242018d3d1f11100e6a98d4f113652da040c215007a289c184811b144e240418488c303de002413d803d0b460fb420b9655058e04cc04090a5040e4e742af8f5b26d102068d78081118604442018910a6ff025c8adc09f004d3dde0f78009054e58147214f6babde516a75bc6b30d72183ca5b4a2783de00245134e5581b2456c8ea4d7f8eb235fa6d4c23b22b20fa46738e551d6e36a47bb8f6b005a14b49ea5151a6fe4542248c49109562aaaa60ceeb1dc923f68ac95e111fa530412745ef94fa23d42f7563583f20852ac7c1ef00114f9610a82cf1d954d561f68efaa5ef42949aa4f0f9146094a593c44f04f60bba4f3c9e727ca2c9c7874f6397620bfc5594b2785ae0bf44f34a718b5a16bc54d8a7105fe2c9a72dce5b1dd63d8a6d9d0e72b1e2bda6c2cd851dd636ca686d2f715ee34345d552f79a264bdc588562786fe372a686c5af1a19564e2d7884099a71a94b1940b98172334aa0aceeb1f4139f67d18eeb1cf91e663718798a6571314388888f282a11148e893eb033a044c3448685082a4cac1b69508913709ec44d4cd799ae0a223a3c6e10e8d550e3168c26aa1354241f3456386da158aa5bceaf14f90f3689883cc9d73154c7ad472f95522e9c585872f138d0e967ae83a51dd63ae2812c3170b46564a477c2fb11dd28c65188a6505fe27ca69ec289204a1da2696cd051a7a107c6964f8997c62e9c45789c69f073e247c153eb8022168c96cc8f50d892f86b108be0a53b5714b044fbfac8e14dc2968fbe9ebb39547758f5c85df0bc417786df25392f8696c8be7155212845f0481990324c2296cce591dd63d82723ce4725b14f969f58bae9c8f391c21296709c8f550c7da48b99c8e22e29c4cbff17660bec5c64f899f1210947af45e999023e3417882ef0bd24f9297bc5af2b214aae2519388a2e352dcb1a434d80160d324a1c27b204a250a7cfc0f92a813c7e18896269d030bec9554e47a2e2172a00dce811c6239cc00d8e4699cb119c67286e925ed3ae675c8f1f1f32006c7cf56738dd21bbc37884e2ace3106c7d45025a04a4cea6adcf8d1ab6104a048c09105d608d2a87cbb92a1e2aea245c9510915469695a91a5180d4e5e38293970e0a193ab37cc3f235d59b647a86c2ac4b2d345d182bb17b93afe75f9624acd32da415c8bc8accb0af415f8b44954736945518f38879b0f340d840bd8f06557405e8376ab2f2ef45b182b9149d3a267448bb89db72ebc52082b916ad1a5e17586969db33b6c76c86a11dad0f5609783d49eb33d747b583af1ef118560e086149e930244acb4f47830646ba551c37b1e850f5605e83d494ff224453f89e9057a2a8a79ec4a9076d3cd679e8f3507663d1a79ecf3d1eb20eb47a4565d836e25ea30fc1c503762592306c60d0c3e148ab2bc4c51fdd3cee04f809712893cd679d83b11e6959560ea8ef30141503e2c48238a40f) (q (ReplayFast.packedGroup 6 0x34a8c93fa8bfb31dc5f241eda82a39ea03dc07b00de07b203dc1ed00f617f463b943e8bfb17f40f68d3d0035180ea57868b270d17f663b81ec89f717f40f341ed803601ec0f683ed11fa50fa16ccc071df501ee16a807b00de006c0f6807b05b208dc00d80371346082400b890085b30aa4037935480f701ec00d82d901ae4902230c5d500350b6600d81eda2fa175203dc07b05b207b463b8efa83db006c15b820918ee3f240f68e7b1f423a8c2a580350a5a012c06f823d046e3af2189c01304b6246216cc3ed1df6006c1048251214a45242ea4251846e09420d7cee31c7a37d478484271dd5056e008830912b501ee16a831302b62f9400d807b00de13ea03dcbe50036074402981af1a0a319461a8771002232943ca8237012a240c03c807b191603341408ca3196e330c16c88c082b711840378461003601d418980530b42168c34c8d2d012a0354067801111ce033461086bf02b6330c6828c650c0632da696c46118ef035c00d4461a6aa0c4e00d80530b42168c104846121a2301c18981d109f606bc6828011012a240c06b807918ee03341408d2d1dd513ee38885a10b4600440ad916e86271c440088313214a056c41184fb04a9118600d820908c2301c5f28d3d80ea014c2d085a30022025448180d5019e0334610804702b530860298c211ee24fec64c4c21a6be4c9c8314c07ab0649c41544be5803623f602989a286270c4c18c90a488c3006c06b83ec82b71adc35e84e30ab24d2a00dc2d502b6006c61084608de31c44aca44619a7a056e47e8c0705aa011c47e84610a76056c1f0871129a215cc2a98f5b2a11100e17c825b15d9056e23080d101b214ec2b9855529a2145c9af84610136025400d853b0ae6056c10584030aa6155428994d10d3200441638be50de24ed47ec80470a6e3d6c0f390630eee4cec828884b082e3a446c2cd9b1e420dec7914d698e2245ba6a7c02d00d934fe397936491fb23f46a7801108c20c640598d3f046e025404d80d9042a45fcaa481fb1282240c755828891fb006c3918d650b4608dc47e4d2b808e35e2686c4dd2589118616a8d0d00361184610c53b0ae615549f34a37a0461c0c1638a3697c711145f1841488c311846038d0c88c3006c1f68d2b1a1a434429d82d50ae6155423094d697cb0b545f2828100f1118629d85730aa6144ca6887110b420044610804717ca3d6c9958461081a391caaa4d65a13e0852686cd0d1a9f353c00d4d53a6da3a726a7c215213e1c8a397d1590e5d34366868d3daa26006a1b9d5b9017602fc1b94d2b863200442d185a10e220f9c93885bb017e07f448888f521521b1427184bb10e134361f3823722b133966cb8f108e5f23f4af08507278d06b62199340803706b4603801a835b06b48be872e98431c447f0868903423b1a397c2d50e5e006c0d6853b0ae653442a98c2099af2a5c24f8ba898431c448b780471eb51cbe16a82370036082c0d694d104a21c4439786bf17ca068427c472f861243442c98c2125f61cba610d0d10b264cac184872fa8b61cba27dc19f09f5306e0cf84f8835b006c0d68c0784ce0b54b2146f18136025447592d108c6017c37893c4964f530471f492f980e127c60d4667ac86099a0d6c2d10359145e06892b68807139418a85a10a7608dc04a809b21e64e0c0d181a52492056448185172a4253fc85941ad8036082c20180c1035a199c4978b2697cb14ec35986b91de92f8e9ac844e925f0f8c20180d10022026c04a801b29a20ce42aa83df26be056c83185530aaa144c06880d90136025406092d117c2105c20489030086188c4974be1808e41420adc1a302b6145a333c6650cce15bc9f541ad8036100c29d86b70d7a06b48a18be2835b006c20186bf0d6e1af404d80950182034416a853b06723bd40d680091a0a01e463b851701e23bac29c8d2b17c12f8e16a8ef4925f24bc7da8e6320ae36da497ceeb125e361a5f0cde3083e3762593cea31cf63744a918fa08807100c00d83ed04160b54a6883390aa608dc5938251214a38ec7708efd1dd610942138f03050237ca5a7c3dd1f9a43a2593cf5b030601e251bd4f92046192c30a86c088070fb400d82370416164c15b82d5276e534412890a51a1a55fc20194e0938f3b2c10a49438daa5412480c8a3049d226e1268912907307ec013444d889a462c66b401b85a2006a064c0c909d111565d7825b16290bbe5ea825f13c1044612f8bb28037006c10a408184f6584200dc111003607bc00484550a3a020417781cd013a039432e82c7213e081c2638055079a14961f384f685df08dc088801b08aa0bbc060954904fa427c82d89e71ed10bbe07288c327d9044611b801b08aa0204088809d01ca0304163909f040e010c7b489e7190214941778b2712862f82292c9e71902134c20b93490a4a398c6db8fbf20cd1496775965b1b0d044600d845501020b1c072848f040e005c02a8059118607345138ec32ae900a627895a8803707f422a851d0102149420b80290c2209f461095f7033e092c05980bf07ce13dc219801a805307f40fc81fb0a3a020411b91592bc200a422781132406240c37283e709e900a611b915919ce1474040848f0222112c6b28289080a4cec48191ed07ce00a48c39060822308dc8ac8ce70221149616a81f903de002415b88390cba149241ccba7146e) (ReplayFast.packedGroup 6 0x4d4264ec3e3228e590c1338a252c92105c64e910b04ae113c9b08e610dee0aa47374c9d81a23272737c91b26e530461d88f9a958312746088ac09cd32ecc12d8b189ccf2d2c5e08f41179939565908adb19ee27fa6f7c25b15b5271e0e890c3138d360e1448d831bde35944898e39a78236226f7c21503c602cc0fd890304ee2444aff85438a86006a6efc4550b3a53626dec25b1645360e4898d829af708cc0134c658e4631946bd8e391dd64f8c76e4d8981823c2a6c1c0d901a208540ef8d8303f63eb44814d83858e0364068821503be08e414480f3145e016448147599dd61d646c18e8d1cde3624024965a9b7736f42e18f951b76547c7334dbd9f7a36f4734409181a21bdcab580910a2d361e7858fd71bbe4ebc2e1872100923f5264ec8eb07aa39525a8c6a5211e3c6234bcf130d463c522f3c5e70d2e1bda51ccd871bdd283e64e8c608bcb2d4451c8127141d117622e855d0bca190a6fbd2bd099d271e92489c6964f37dc5934e959b2a38f474a92051e193aa663082389d1f1a2c38886c28ab315641bb4e839dca3edc2e18fb8909b0aec873458d8b26159488f42ed815a2132046c08d00fe16341764e63aa5a2f1a729c25b14dd38be93b821a9c571ad437b4d219a423f026eec1df00ba009a6dbc4ad150936c600888f5254511a66c784689b4f369c3908e528d1f416c3474d8d8dce49426c3cdf906fe35aa3e5c2a92ad5167e297859f0f9642026a7d51326624f9a11ece2f1c5608f471d46739b1a437c6d843ab9bba19cc72f8d870756398a339c1e70ef21cd46a78db7187612061d99230875700bc1a8867300d9026623e809884af13445f140f998f6095cb179506811f03e404784810755149e29685290a4e3a3a6eecea91bba524c7414ee78ad65712347c68f0a4528be0d880f31d4522ae4558f10937f22ac51781bd137d38de0da965c9b3f08bc11c4a2f91563c445174a158c5628523a2c7d50e8936766cf83b31b39384e1d983af1c2514ae2958e370a5a3b9a202c01d080a4fea3e6ceff0f9a3bb27aec1f924e13cbea3692af17664aaca364f23837e070c4ba4d9397922f0c5a28a2d1b264c22788c1c52369364e89f93369af735ec6c94efd808e43224f4cf6f13d13bc6aaa8d530bf2408a763c04720693afe0238ef09d7b2dbc4a48f1c959b3abc103492f9456097c4b8429f82420a7a062c1bd01891aa637d86a883db385c0f68fa108423fc2249c92f09262aec569849d15991cce3998b7e982745c495a946d182648e275dcc4b1e8d300e2d090ae8cd71324335415b9186056a497cc03125d3ade0ef8eb69d470234abb4e9d859255c22b1c5b70ac502462c7809092c700444b14e7d83c642422c2c1e10b090a5618682949cd71bec9dc4e618d124ea2066c023019921362d6884c924b0af44924b718e062dc272bc68b25a9392651f91b69c8303648f44e3f83be42ea718c70311a919ae31b866a9beb078c83f4d3583be4402628c53d1a69162e043858a89cb1394628495d8a8225724acc01112b136ce38793069b5345045824d25865234941934d9b9cea06ac9524151830a05440ab84148c3f070430f48818e2212ec4404d9783f2161a4d7c25d135d1b2e0f780090d95363e37096729a7b09bc13885a3120e5472600cf2f1c9124fe8c4893e907308a441c4aa584be27622e3c7030b8d24be600892e953f44f454c4a71953e29c455243d98f060f642db83769a5b425477c4d0593b6097c5de4cc384be4eb265bc3ef18e132966b58df906fa37c254fc49f096a2f3a538c49d153d255e38888f523a1244e6a1801a91af097c54c489ba336006a37ace1f202e108c804465dabf216922f7c1fb113511860fd8912879b1d1c2f743a589ea449427b42d99fea3fec20d8ff080f7011c763401b8036083c01c4007800e3d7a01cc2d108c2027401c801104fa0a0400d82d508c201cc2a085f104120b6403d8593056e08dc06b809501aa033c4818079019a4e0caa493390cba0f3482d8417074a3d9c538895688c31bd416c943f08c2006c4e0803905021bd42a0820900f600dc11b89a300f22404027804d2672429486788d68deb006c03d82d90072270437a4957a83e2b5237ac011006e0f9c05c83cc84a302241ef403980f6094401c86f50dd61b8c163801b194a0a2411b92a7013a27044ab4ca58036004437a810f012e05dc0be890499473efcb238e6b0a52399a610c9c504be2e8a128c0390dea006c2ea801100e603546108ca3051100e600d825100e601ec28e803905120354651c0cf120601e40794c8b808e03d2128c03905a20b1c00d82d504120b6415b8c8b287e175412889a3214a01e4027804d26aa433c9154c8ba1120fb441183e7191658b4b2783df009a268a645c06125ee51a4360864b20460484a2e81410eaa1e8c9fc93368073004400d803902f3011c6104039803600e416882d9211201dc4a5804f009a322ca1f90a526aa05e42ea4c8b809a005c00883ed07ce0f7c2c183a9118624340ab81cd22ca1b9c4824c7797fa29145d98cf716b10f7605c83dc98cb3b9c7758e40984302549264c0785fe537a5f2c62d0bfb04849f042d98bfa006c104807b123215fcaa4939f05b1122e0af848a9233014cacd48c1a92239ea2fec5fd00362f9403a805300f6039428e837506ee1b3c2c19327008e025447595f2801b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x580454a960e8ea71bbc4a0954a8e4f3b3461d8e32888f035c9a29649144a590c10787270a760ce4a6885a50aa615542238c371a1e3d6a223d60100e601d40239087019e035448180f51d56121422394dc8e4f5924b218073041e08e406780d5120630e4af2471f928a2dfa27bc0470b1104fe06b8095027e239c7609648827f074409f84f68df33e9c7cc83b11f451bc61d98fe2827f1c7c920813f019e07441078eab01e60a1c3788ec118a11bc69a284171d8212e4b218f1b05d504fe03a820f013a1be42d0813f0de230dc6d746f98df2099a38fc6e722d51be676096428d1f54dc32ed0b91ff1171629d90af0671133e2aa88c8882b12fc7f744118972100461584f90dd250721e6c02d26090e064d3897119ee276212cca6f1312096454c437d80a64a02174c36d08cd0a9e5e48b4513761ab4516426594e22a7a12bc7050c2908865d686151681080e0db816c82c70b54002413f83a2523208fc4c50d91003637b82a721350016489811f000a082c168805b04f60adc0068239013a4924b2181630442451c09f4163a90243e45cf937c827f105c11c8f4905d5003613d82391e92027404a8011007a074406e80b1015e480c078800d0a221424245809109a65852006d0c3013a492409f40059226047c168805b056e08e40b1924904720274008803d04060d34a8c82210d9237dc26786e11176003430183730009088660984d51fe9080e10a8095007a044c6ee8e3882c7492410a809d012a09ec163801103a2271c8618e450a22480c09fc2e926fa584487c84d2823f016c08f813f042a451c00d413f81a20364755827b002200f404e89030a86006c11b811b00b2080c21f84390d1e0f3432e8e40823f047c168805b04f60b1c15b81630416034406c8eab002200f407f8095013a240c11c811b082e3d249db91471a4215941f18a252c8649c41ea937d05ae584412b8be3082a520487c8e570d86123428b81450df20d74110891b04ca04fc2f294c5294a508c4f5426584ca531c28f94a513e5099660b94a5159504fe9db813f142a195c73b886d2c32104209fc90f0f2a04fc4368e65168e096c56f4221a6e60eaca818cf920d22ada0b1c11f00b609ec10a80d101b23aac008803d012a240c11c8ddd03f603443e58d88823f016c06880d91d560b44008803d0182027448189130236010c20b837d0416451c690888f023e058c4f3957301823a546ef8e8720ce37820b1cda71dd635fa08fc0d900b60344755803d013a046c15b82c704f60b44008890312260df42b2820b228e590c4478e8d0472417420b80ff023e458c25c8265228e3484b2185651d1a4174481809d0442246c0b1937d05ae0e0451885c52c3e11443ca859d19d9171602180c12a424f3c0ba93b5023a28542ce871f14a61f7c52e4381a28e246c6908565012a3a343a9835d2c3e11449fd86290f2a04fc2e294750e4d04fe3aa87b7027e0e0401783af1e4a39cc1348fe68f2b4074806879b1e591d4ea9093cf02ea04742ce85c10e4e1d4c7338b0682c7027404a8e8d01b255cc5cf8e4115aa058c3c385a71c363e3c08e870302ea1d4c2ce8a9b288e2f32110c09d26e6529c38187952ae623045158a99176e052c11047958e0639043c3811d08991c9e2ce8b3904b62f521d5d52b177509967b69376823f03644478e8d20ba105c02182b709f21be436f86e3173e4df416b82f3231605143938d2101820eac110891b1cbe079c3b887770f2a1ecc507811f024209947968f2107663caa507c7590606096c8e68b3915ce1d5443693f08eb3167480e86a5202908869b994a70eb223047b18a9916862be45db81b50c5a048433d82208e4f1c9c9bb48c18eb2096c17f8a6e8ea7473483587530eaa214c43685c70ff62db2226c10927e221b43aa813d239a06d454c437d9d1a027401e80950472417406880d91d56046c20b80111206010c060821510723774447837d19463194391844c86fb030421f8d8701823f5c7b480c11e164fdc353875907623fac6e5837d1f891d666de8bbc889b53643ac8dba80b70b5402d4411955a532c4f88ad11542323c564409180221c44b36405b85a2360c8a3801b0472104404e93b701221234b2180110416159415b82c70512098c02d944f089a02d4938937d04e6240c1ea805f26320d7477d82a90d9e283ca7d8e631b26096c67c8b28889b590c8a39087218e0baea7b88c080b70a2404e93b70136025451291470022159406880d907c603cc938890304f228bc1ea805b05d64b8c98c8e610552145c37b8a0f0df253ec731914d19f220cc52a892516c910466c191470122006c6c1823901363a340e8964300220b1c1448411289e037484580b11bea4df2208c09b012a074451280d109e203cc13c957305d628bca6692e30ded02461688d83228e006c11c964301220ba404e801b0d920adc2278c131fe90ba6924809b00220744861959501ba4df436f92d3015d02466c19147003608e4b21820b08220f8c938937d013a1b2438d80d901a2026c04a8a2500220adc163828904e632741748a2f1206304c67092e31e120aa404844119b06590c746908701b203448a3801b04721b2404e8a2500220b1c14480f3120609e4ab9918b05d228bc670812f089a10443b48bf9078239a43938ac12c4250dc6f34e8d83a202d41f080dc9cdf1b6473b4e61a9ae) (ReplayFast.packedGroup 6 0x2124015810904b62adc1638d9714dd305e30b870f28112fe69388bb081bb04240908bf9251a2a645bb8b65172a305c06e832d176e595cb2991b90ea2126c0a4875f247d03760848c1717f243dc3818121251a2a640da8b65172a543c8a296531fde123406e4c1797f243dc32f89b90d5a2e8a32fc91316ca2e5403780110cbe1c4460b821b042207bc2ab8eb70012312453e4c1783a201d401182131d6e223c6d7465f96ca2e545fc90f7182e008c1098ba31d6e15ac32f4c1797f243dc41c8a2b16ca2e5438185a10b46004410d8211289e15940f7893f209204225fccb65172a00445fc90f51827168c2d0894905aa23b25fccb65172a1a14343861700220b544b090da90732a645bb950f07da28ac5b28b95277a20c43ae8149174615ac32f86232ca6129c91f465faa1e1c145b28b95002201bc515861502120b1ca0b828501de163408c951d15f216bc9f7859309c230fc499458da82e0b1c14280ef28b509662c6898904b20adc54c81c305aa0b1c4f690f715061c1c49287bd1151163654c8b65172a004424680d70136034406c806f13da06fc2c6950f09da20d4429865f14de0c641f98b9f107205cc7558b6da842224614486211221197e12d833f1a261594a14458d95322d945ca806f01b2034404d80d709e2131425d8355154e594c02393a70bfe1da486486210d6a185c4888ef514de096cadf425984b216345378211263e4a122c6c98915322d945ca91f10e7e215c32f8abd067e1c2c2c692868cbf2a644c491f1207e1efc383865f0d5f0afc4f64259953226240e18309151e2d945ca848d03de00241f684f3098a12ecb298ab909b205345b6825914de3c7c8f8811d0e721abc779881d1e8e40841458d5b156e185c83c889096db2d945ca84c52ca62a6400881f903fa2a0c5b690f705762fe431086bf0c1e26a429182390b1e2b025fcc4bb098a0a2c81c8f4e96db185c1218b7e96cb2d94a978a9896cb0bfcb1e449f893e3f1a5a7c44506ae11225a3c2d7270d2b562158e1c9597014c03b4ac99bc63ed41bf901a8edb097c3b688a895831a1c8e24a9f9fd2405254dc465152b00446574a718342027c04e821b0426014403b4a0fa18a01da01cc039043527ce6a18a0f0a8a188c4f94a5d920e5452507d5a523a521ce1258238834301fc0d086c90306027443995a505123e3411c919121e245543b482ea8e3f0044387856f0ae259b2347d48327790cae01381ff04f1068630b809d03410a3e0238a0e83435434b21853d0022451c0d0818300f2283a0d0d17d07da451c29e857300fe0684107855527ce1a3a0d0c53d0ae6155c108917d00fe36340d0853d0ae60fb48a385552a1a590c50a90bf1382188c6ad94dc834314f42b9855702fa05dc1088eb1134501fe008917d0b46168438f86bf0d721acc04e83ed1a86006c1958a550672534477a85531e3a581c03f81a1001233640c2827f1966332414786c094ab181c4b0471f813e1fb400d8097046e487452a8339144a154c2ab871e94ab1fb400d85a10b460044acc44fb9c763c0c6b984fa94633d2411c4a15969e421a270c6e109c1283e35d86b5206a47824f9c09f06b5271e0c186c8937729145ec8bfd13a61d4c5d9495b93722be45dd82df145512267058e131c120ec470140eb81d64752233c46708c61b8437484891ec924b60b1958f0429243e0b193670429234608a893316fd1bb637386ed0d891d4e12f87529193167478648c184be3b9c45448bb871645e22dfc5f1272d16662df859890d307bc5cf47df8c6e496a3c0c3f5271e1a4c10086df0cd7484c33545d9858e39d228fc5d901c233a2015c70d0382420c84b8cf911a200ac28f447b837e18ac15f8c2688df1c54764831707c20f6caca960108f631ec1fa90d685bf02a42d7825d0f01053ea0080e7983e0d0203ec2bf0e0618ac2d780a9037a0c4409184db0d024a6c3de87c10f721d4440a8199107a05048f3807d08de039c16f806300ce053a3e5c0611d191ede15f929c8ea706f40358707057e5754065451b815643541e3873889d7159433844478382146c09e40dd85ee13aa057c0af01b9008e03a84470ae24114011460184b6561419f449395b60ae44ff423d847a2ee40df8a4a847b071c88e402381ae008a066c5370a723cfa011c447019a027406a80cf0c3a3dac06a80cf00e601e401180f5027f0044481402380f2033c06a820f2bc6111c2b78023019a40ec04e8571027e01cc24981e312b608f2249c079088e083406a807300ea083c01281331de61e6a11ec61700e601d40f1848b09a2124c7fa40cd813a008c9cd84470ade04fc106820f019a025430040cd819a3bec03a88ff019e035499685ff086a3aac03987d3047a0044142895b230a328211ec4350c6a4aec476890309263a9400940cd819e035499685ff082e191411e903b019e03542ff841700e63aac06681e3120508f66b98f031c763b844348ef8819b03540678eab00e61f4c322802502663bcc9268013047a0334753460181aa033c03c892d050d033629b81e70eee212c30093230bae3c9a011c4470ae201cc03a80b501aa1d4c32d87b7003a008c06693fb2c1e182c76847b7888e083c00888e71b7257b23cac2b90e4d1d4e10784470ea601d403987950f3700440134795a44e57b23a9c0b500e6035400e80cd088e01d42b880230ea6)) (q (ReplayFast.packedGroup 6 0x24f61ed83e11b9a3182342d49f266d150e2a185a48c1b0784116929e863343f419c407f92260c644c28ba30e1624f42d185a114e22a9c0dc8ab929b2097c4e2807f215602cc5a68a35122204844aa85130d0a0c843de87510c1a2f743878ebd26f1183649e91d923722f6c5ec860d12ad2ae66a18e349523456410e92a0863326146a1801b063253645388ac08633350c00d8a711a86006c03f8985127a168c2d0810914a20a149bc826d2c4a0e6a03fc9851746164c2b2807f154e06e418c8b51172a2ae415b8b64863326145d1893d0b461684a6c825f0632271405989110a262a442e24b95930a2e8c03f8aa7037215942c98b511aae2c225b2c07f130a24f4084868b220a2d9410882759d6e155c142827514f92d9603f802325092d464c28ba300fe2a9c0dc8565127a16842c983191582561c2d385ad0b8a2f5c2ab9270958326143bf810895732e8c58494d92b79294675b8212930b26144e2859305a21cac5ed81c50e1208dc8fc8d251611261648992e08abb02cc488446588ca118c2ae837492ab0ae4a058b4c8e1b1c34382870717551c365f7870d175915b638586fd1779104e16a821281eb4d3423a851914a2104c93580f4880f101c4aa43cd809200b41e681e920ce15b40de87710e06358c99a49498792339a49dc53b29a215cc75c80e49257268c2ea804d009e433a07cc1ef0012230c02a8059219d015e63d962f00ae03e234bd47b2c7e15ca233c02719c223ac7c78466855b3b645a88696825b04b415648dd87663bda46ccb6b05722f2a453c5b5158120e666189848ec74e049bd4351810e4d8a08dc03d0236270401183508e4b462c90091928e2f4e4411a435181aa033c62985fe821705a42138033021643641a846af80a2084a32fceeb1afa39344958e508c8f058c10d459980de3122226c04702c510b60ae90f2880719f40da814909661d8a166c4af2aa5096625a9552843f1c5c166821e824b48b444541098056042417c80dd1455042650f80dd824a0adc06e802b036a0b5487b8703058e042417c8b83124a1ef41928b65172a100c3a993dd136607bc2ba40dd824a0b1c06e412596ca2e540088259024a168c2d0842d01ba197c8c48ba312b642aca3d925a885b2d945ca812504b243dc381802b00220be415f8599171a188c5c1856b085a0a2c14280ff0232225c2268d3d08051666015810504b243dc15f82f916ca2e5409281b5085a225c12f8403136615d40f781f925120422216cb65172a16842d18011023a048449f8108824b096487b8703005606d45b28b950b3217c43119653020a2a24084812505f20afc6b18b8f1b2e191c20188492a1d04962cc802b04b243dc2f88b65172a188cb2987031512042408281b516ee052409281f915f216bc21686472a1e129c3024647a1260cb4b0b4605a15a4442216cb770056594c08290f70e0606d45b28b95176a18ac3028bb7065a543c41c84a7222a599c2b59532824b2ddc2cc802b04b243dc2f88b65172a188cb29870315120424092860f0c42161c45385f50c8e1234a2d842c8c8f4f5c90b8646885b43dc5da802b2ca604145b28b95085a0fc45db832d1072385a323c587176a0acc0d181ab12222be42d78605176e1a24b1190628c0b0c3424d87248b3316645b28b9509c252042c6c0110516163414280ef047230fc618890303f62e7a2ccd66f05151636008828b1b820a14077890284b32d945ca801104b20d5e2d185a12b3d09665b28605172900ae5b28b9500562af41ab82590c090d5e015831785aa2af212cc01116ca2e542d0802b157a168c4a4870f0c2e09644c489ed00de2a6461d8a6f06322e7c899907280572a6412c898913da2d945ca802b1576074418b888f2ca50c5e4f68a99057e06fc3858357064a1ef4433863d156e0c5c36c86570ad62a9a1abca9904b226244f6870b16ca2e54037825b14de2e7c55381ef03f215ac1ab4317953227b40158abb151e2d945ca858d09762ae43418317098a594a2c6c25913122a644f6802b15762d946b48b9486af4124541431789b209644c489ed082e2d945ca8a9900562aec38881bf0e160c2c18b8a830c5a249441f431780de0c5c3208e2b0b19096654c8b65172a0d5c2cc8c1f15761c4432386af0d0e096436347258d06136439246af96ca2e5432383570d5e188412c86c88d5f2a642cc90f7183e2aec61c8b65172a191c1968ab909b22a3c34186490212595cb29825f13da18f449d8ab68c931c2c18582bb0c5a4c7445446479532166487b8c3904be070c2c986af2b2116665b28b950022304c54c825f0b322d945ca86170e3d16665b28b950c2e004432395a109c2166488f46478e1e185c2d185a1122644b22ccc48d2b660adc689950e86af2a640e18b65172a097c1ab90f70b3217c454c89ed057e309c31693f50211166654c8b65172a0d5c87b8c1f157630e412f870b03860c2c54788d911ba220455c84d90d0619242b3856913da0afc34095910f7216643238ffa8c931c2c18590530c3219247fd43579532097c30b82d506ae13ee38f911e86af185c16a828b0c8a00442d185a126f20d5c4b085d309f530ee0df8b65172a185c00885930b4616849bc85af04b61594a7782b9021255144b04c398b5e29bc2d68ab324e207e454182bb11521ef443387fb154d307e87b89ed00570afc3868b650c2a) (q (ReplayFast.packedGroup 6 0x2bb21dfc71500260274537893716464f443e087e705aa1c544ff81bf0616525c58c949521da011431a93f3163a587c58d8b17029619ec638918f077e3d0a49bc04705aa163430b806f0b42168c601856f225924b6023801306364e8c04e8a6f02125064591870f0b1a01bc34585a10b4646fa48bcadb285e2c6a128d38704a1243e023853d0d7e30dcaa885811d5a24ea480cead06711bc63788fe5075a3ffa462c4251c4922ae1bd951e913f1874b224893802218dc3c04887844e094c12781fb0dd6510417a4883a636227443a80ff0f5239e4143480d84be44223e9cbb30b3a2f2a3d2c3112b251e1e0fd89008f071994a864733987e4a1238fc71f2cca284c15d8a2c8e3f59a452c471d8a6614b478b46eda48a4732373c95528ba27a2083c0e1020d185635a86bb1d5d1796385933c88a30c3c680410b8766042a218c3c9210d10a6024854f194d10766ce8d9887f71e1c0828662876359ac43793f087271bd4214841d201d0ddea4c9197084e405a1b0c0471d610cde3528e2681cf039ca0342498b5e0922045c08b01720e9a010cfeb075e00847d841d781d6516a010c3b10042245c710402187624cfc80d8021201610c48e940219d0a3fac2f284230726175c071803103ae0cdc63580210ee21524401871d07f6010c228836106ee3f521d8cfeb0762404a301d24701ae180a306c4cb09863e32302c0d7125503b627886bb09a903ae07680eb0611180e08b85d48bcb2034b184599808e49322c6c61704e913262648b948af3078452e4405801e101228ac63b118912fe0238f7c8977011c3e9400986360022258c4a512ad127e01d8aca88e70564a1e4455937e139c45543db837638da07bc0f71d450dd60be80471c190b6e9f2821a852b0b6c14a40bd924602f218ac2372a4905c615e928881034fac364405b8012016c0b890a515ee536404e8cd717522a5c0a58a29010201bc1898ba52422127c3fc85930eba595c91f8ba68627025449e83db2c9e08e2040cba9013a2a5c0a58a29036a025426c85af06262ebc37e85790cf62dd418a8ce3174a3a34549924d130a2d041888a29175a18b42d88883047e1e94724405ba14a05c40e8800914520c4c04e8a9729b206d40d38baf0dfa15e45ba8315190258440b088610c1a38bc13e808100b5069e04a87111b9a1a2419684bb11020f8406b8d43003631b40d391c3296e0842110c1d11fc105c600490a502e22ebc04e8a9704422dd40a48375298a1c2451494d9294a03fc0828ba7097e188c7f78913051508860048171175e0dd434494c50e1228a4640823710c243d411043758012429404e8a97145253140e08709175212540a58375174e0414302437580122ea422a800916ea1a0c8528171175e027454b814b298a125451481c10e12135c57b85af062201bc31194d9113e13b42399069174a20bc1c480ff016a1e0c1a5883d0516035c487862905aa155419c837488ab00248528171175e027454b8ba90296531424a87091452188c83480ff130a0a2c5a082d50c2a2eb20b8c00902e22dd434c90a5145253140e08709013a2a5c25694d9229a1674418875d0fe20eec1dc8343071211545d484d1029619ec199816d247e3cf41f780ff0a2a2e9a22ac315190258448c591bb0c1a135421a843302c60a2a0b8d0a5001228a4a6281c10e12027454b857929b101160e884b92b6d0026852809d008a1154a79800929a60afc5a894df19ee536425a817129fa0b1c2164171a9e60afc0df88870f821d843de875100c205040c7817081230b1c73840458012024402285a31a86006c24440458122429402294f30012534c15f82a909c20dd418a8163085b036c2444375847216349be9643125902468528095013612c402294f30012534c15f82a906260184011807301aa033c06b842d0472138430189330f0616649be85110a1259b41ba80910dce4f2ca6285e52561166649b860d21f110b611b9025122610b4399821289630114852831300121b2437685a3012a350c00d828b249a1222022c0450962188ca6d44b1a14a0274a6f84b129b1011631190a5013a002402282810c42046c244d5ad0435011685294f3013a537ca6d8105008a53646a68e01063a37f400d827d091201e6aa78238808b1afc852809d29be00240228d4d055201e431086b50d763bd437b860f0976074492080d701a2086c10a93a7058e35940068eaf00b247ea022d0a529b60024a7980c1298a1c347118dff063a48648a28ded008a4eaa13ac2d509f50026004870f214a0c4c44982d505ba0a2c07780470136025492685990436084419582750e3d224e30b800988aa0024a6294d917ba17c460094f30b3a224a5eed0a505aa3004a79831305ba0a2c077809d01360254a2d88e7172a105c7dd8bdc9803429404e8b51980e1152004d0a508aa002417f809d29bd23ce32d8d8b1af2503a004c2d5214a2d440118e8d0ae215bc38a83131802196c10881ef001235e4a0788f298030b548528b51004615c42b794f30626084404e9071013602545ca820705160d3420b8bdd98020ae4a7e4b958c6e24ca5b2c1ef00123b2c7e88e9c96a30b545a846338c6619c25a8d0a51583086c0398ac104252d3610380951d392b0638a86712bbe47d255cc4ad2a992616163846a92af07048f746dd861e1bec31686dc92ab06d40db81b912d9) (ReplayFast.packedGroup 6 0x484187825f123e0ac40de80c51afa30cc1e887a30eaa040c09c81671b410f4610881ef043624bc090825f00724b345dd857127d2368c5dc83e7048602fc4884103837a1d540cc8139014a029c0818101188503164978121061e0ac401c83ab16ee03141149284818b05240de803922b22ec426e80ab0e521ce406243ab84664a120cac03909ba1b5c0ca8bb0865719c42b8895e862707e492c822912890bde01c81210246269c6cb89d48563235c4c4426580720884108804703fa004414582830436178c29e89071222092c11c8889120108fe0e684c7012e486c8ad4221944e08420fbcb7715322ee43d88bbc83bb2cf45418b5f0f622d8a088c11113a5069e23085ea832b43048ac416f97722ef45bb8a9901ce55920b1c0ff2791051e8a688310eba0f445bb40e7a2a22ee2057d2cf1455024617b8292807300e404880af28b22c8a057c09100725984a2690d105a24b1c59086e113fe2c7c1938a6f0526067441782570f522b6c16282b11cf22bb2048c0af04ba039c4c488a500724344b3089d712e22764a26945905a21b844ed832701220a4c0ce89a7105e0ac416287a904c647cc4d940e7a58e00e2057d2cf00710246945883310ce16bc41b882f095a135c38182bd23b618b4090940327e24c8482187a5088e15342b48679119d00e602381f707561d8c048870729da0afc07380af0c56048c01c8e69013a394ca45809b012a17c46d7815f02c500e601c87630c46051c0089417058e026c04a81130b3255146eb828506560842073c0e71cd21d8c0a380110c82026c04a8932828f011c0a38039012253b40fb83ab0e0e1d8c311809502be001410d82110aca07bc824415f808e00442cc80cf01aa3eb447340e780720244a7681f707560afc3838763082e039c0a38121013a33dc7298109228a2a2404d95030be23a3c0a7c9131b5d039e048876301ce100a0a3cdef0121039e0238039012207dc154864101ce129c24d95030e221bdc344815e8073024401c8dbc81cf05940fb83ab012253b433f942f0211024602380390ec607dc1d582a915f228ac5de809103a245f43888a99036a016c0738bb5111e39a4082814f028e063c0ca81211686190437b86750d121a2c5db8b7701ba126c0b7925d0eb5051e0fb83ab0ec62be4048805b055200e45de80e7176a053c8be8a99145607444478e69020a15ac0da87030622051c5db84d90296126c3b383b124c21d745a182b702de492c084414f83a228ac11f80ad27ba2ec45a181311d19051e3b18039177a088404840e794562be448e8123029e2ec40d3831281231d8c0fb823d2a062be42d78039177a28ac48e83ab0136025402d8fcf0ad6095c2c98b43126618a42df84e080731d8c0fb83ab00720244a81823d01ce2be418885af0812016c54c928b1066219c4178a2b123a135c37d8fcf0ad639ac9f88629187e2d0c04d893281cf0244a81876303ee14bc1d540918ec607dc1d5805b01ce53b404880af190e100a057c25b163502460fb8763015e039c1f084091ca60bfc048825b1ca9039e3b180e7013a2a62073c763015e016c5158af903ee0eac1f08bb101ce2ed405684dd0ad616bc48f86fb036a02449468b4327264f7431683b108a21a1434d859b0b2a1a740f9947f028e19dc0ee40af8ec600e40fb83ab0df60aa404d805b04ca247457c8a2b08122a640da80af1cd20d54a548105168611fc04a922088ff28ac2b58bb522d64f046b086e100460adc6e08d4e815f28ac0da856b123a1bec0578bb5024611fc0a7903117623a34b0095ed224624ca23fca2b288e41bc3e58bb0815f07448b593c10dc2008c20280ae881302743b142658ec60994201c09d1ca50996a7681f707560ff43de886700b6321c15f803904b61fec58d8adb058e49ec9e080db0b0e15842b9415f84b62c7201cc763092628ac04e8a99036a1a6428e80e5091e08dc2c981f707561bec04d8039002e11cc5bb80dd08064684734848d04ca044c204815f2bd2121c4ae937108fd00e604a88e70672350c01c452f813a096c4ff94b314dd124e3b1809d1ca6016c17f869901ca07dc1d5833904b615ac4ff82bf1caa0b1c7a9446b97764a342fe8b4287cb0b3c73841f7808e07dc1f2891d0ec616bc515846b0aca157c49b84930b2635e49f786350c6e540c9f993ba89270f9448e87630abe24dc16a846b004608442b78a2b013a14bc249950303a23a34af0809b012a2d9426481a32b824eea249d151092514be02385710ade367c479852e8abf11ac2b8856f0aca0f943b18a2b013a07dc2d7891d0e1e198438a950322a24fbc2c984931b3e14be99482dc89272a6406e8be916ed11ae1f28763013a0b5410d846b0e1e1c54a818a2b00c243b454c81b527fe20c43ae9151176622640c7923e88d71d8c16a821b00ea01cc1098b4d0abe19c21f2c25b03ed0efe16a889283ef004c57c805b0ec61c2c4ff809d05aa29bc1df8b1f115a24b44178831063a124c3d4875d03ee2c8c1e1c70f126d07de0df84ad03ee03fc081810508d62c64576861d11063e748f9852f10b50efe04e8a6f05aa27fc0df870b00261c541df8937063a124c5918637292a2c6408284b303ee1d7c3ad87510f521fdc40e83c316362a4c73843c393fe04140918a0d22c2018458e8e8d10c22c5c57685ad06be47943c583c283ef07dc1f28b1d10c2)))) (q (q (ReplayFast.packedGroup 6 0x65406e80e7024e001409280c5028e05aa0cac00501fa00e42308b6282d7001406e803908c22d0a0a3c14900724f443e087b9106e1d843d4880923ca08748ac917f27061bbc37185b903f22d845ac829316be30ac5ae8cb728ad049e01c82b71b2e40c2073c005018a037407e856d007227b45158a11149e0c2c7ae81f90812290c9c183c509ba16b410e8227143e19f48f287a90f561ee442193d10c560adc6cb8a46800b0374062800513da111c07e8a4f145604942b6803907a2287c07383c505aa02bca9f87c10f721d843d491e5043a4bb409381d11495039e146862d1166039c3dc953e81cf1ea401c91e5043a45648bf8a430b4e4b6a002c30f051a031406e80fd0ada00e40028a99177a039c0ca8bbb03de18b49389383173e2ec410e82270b4e13749748b7681cf037454c81b501fa2ef4062856d007207dc16a826503a22ee40738146800b00e40b5822b018a0ae406e80fd0ada06fc09283210f7a1e843a880050242004416a8291173e07bc0fe82971b16098c14380ff23990a462dd855b2ade008c109416b8572031406e80fd0ada06fc09283210f7a1e8401c938303de0a5c131917f0b6a16e400280111b160b72093c2d503b9049606280dd00720f440844005857206fc06280dd01fa15b401c83210f7a1ee443387a9000a49c49c18b9f043a089c2d381250c5a049c0b58a8f25b62aca0b5d1e50ff62e0a093c7fb17bd049655e8c0923ca2e4a002c2b9018a037407e856d037e0c843de87a10f821d840f78241052e2af46048263008e0a3401c80b3024a2e4c0a492ed101230145fe81d106ae0994104800481fb031406e803900220f44084829107e615d410e823703de07ec481858d01fa27b454c8241157903f6146928d00720e0451583c5143e111ca9f862d02921ef43e087b9053a1e843b087a9023a049c14c816b233e291c13180ff1492102c07e4381851a4a340da8121032a0904a9f8b930563052414e4195851a06545d1429d8f7a1ee43d087a928960a72148c0dd007203141e8810907e615d411b81f90b1a4a3459e8a83168628445b08149037254c43e08761214e05ac24681051fde2d62062c0dd018a0b1c22880dd052200e43bf8109018a0b1c16a82b104be0e02158c0dd052200e4158877f0212031449782d513722eec356807f187e4a1405091af007e37fc08284871cb6170c5d04291892611fc06e856d1a0a0ac4062803905aa24bc14889a713b226e41fe82ff04821ee40f79271042a0eac297429181ba11fc14880dd018a24bc16a825f17761ab4610452f934e26cc4ec89d10c5a343228ecbbb137241b45a14493818a00e4105896304ce121e06e80c5007255cc084820b24e2083c61f80a1118600fc61083e7216911fe16380c488c30b1c6cb44518522269a223c1b91455102601c82cf03f2218c0d880c481bb4b3c01c82d101b9100e30786210a450f460598011110d09960238039018a02cc13295e505ed0d5e30886250ab90bde114801111ce55bc04d81a684cb011c06280390166004412781fb03ba09941458eab1205099601c80c50166093c0f7917f0b6a0fcc39792cf015e05bc008961b2a1a55246a6821b2ae6042406b8f37240d077602380b3049e07ec8bf85b50b7200446c580950136240c4a0915c815f011c0b78039018a02cc00880af0e5607440d8928d03ba45fc12786ef0b7216d40fd8d8b292a025404d85ff12820a1a0eec047015e00e406281d1036202cc00882290456077401188e71d5603cc10980390e564a34008823383fa3e5a0eec0392116026c10881fb02e612fc14141b18166004492c81f924fe08a45cf88e72add02be01c80c50166004405792591eba07e4431927f04520f8c473908a815f02bc0b780c500724b3c8188e8903ee06c415c8b3d1506449c5ac823322fe087411b858d03b908ce30e9226836300e4967903103ee3a2438493b310621d740d841f7aae646a49d88314836300e49678a991d122ddc0d883f325da565a0d8c21d046e16340fb40af818a02bc0b780c5007206c45cf9383043a089c037944483630c6c0b780c5007200440fc81fd251a06c450d917e836300e410e8237044e1634a22419596864f745dd416f813a0316062803901bb4b1c933944d245e1b948d783091e0d031601c80c504ca03742da894b1345037601c80c504ca05bc06e821282df05bc53882672ae630fc4d1801112961bbca868a2511a20a2a0b7c047002203744b182130ade362c4e0809f13460a2c451804f02ee05f40d840dd83f6268a062c0470072004406295730efe08cc8f683ab01ca086c19c91af11e60a2a062c92f0072004406e80c5137205bca0581f91b2e50b4108896313aa01844b086f313b105be15880c5136605244dc870b125e0bdc06e86e7134e0ae419087bd05ca1d44131816f027a24bc07f8105050e1874088416f870226e2062c92f0072004412f80c51eba502c0fc8d97285a2ec44b18bb512c23084aad8bba818b0ac412f8b7702920c3449780dd0dce00e414880c502420654818876102723414404811102de187438a866f1a8e090c2b88bb51222136c05181988523097c5a1419585620524186892f01ba1ebc062903100720ae40ca81390ada341433e91e523e608741489159108216b45d841398022040e1ab858c818b24bc12f8b43018a01ac61040c5925e) (ReplayFast.packedGroup 6 0x19450081bf057e0ae45968add115a02741df8a7304d72bbc256948684a72804032801304a60afc15c8b2d15ba15bc2b8863707b1094e2b28a010342026c6d785f10c2e1a3c59641018dfa4baa034c02308990196009852f08364bbc57e826b00d20f840324069813a1c5449b83d10cc63dca032c52f083628b49778afd002609ac5d3809d153a2efc2a68bc300d20d7c1b98bb30e2a0744494892700ca5422034ca2d024602cc31486e90dde4e948d4825310262dec10e82370f56479487a8bca80cb0274032802305aa19c2032ceef016603046e180951ed601a403283cd1c1e09847e28101071e1e422a6c71503a218d4760854d2a1109ae297841b25de2f1c57e809d153a09ac2dd9159235208745bd85590f622f2a2acc55922b109ae297841b25de2bf404e826b07e6156611b8c1684d714bc20d92ef013a2a745e38bcb095a28b4297841b25de2f1c0e093ff105e20740b28bcb177e2f1c1f18bb30fa6135413593d31ffe2f145bd823719011536059809d0136025447593fb25a244dc23c95e10aea134a297d2cf0a5d150e2ce8b188a5f28b457e8703174e15ac1278b4527e24f7443581ef10a62e7c2ba85a70fa6171a127c0b303f20b1ca058b9f049e008cab7441ba59e2f221c9c3930dea389420d8e188a2b252c03b40f5842a427c10d4047808e03d2271c0470c0903ae02380ea88cf011c2334493808e191a243c047125511fe023893a88df011c2e2446d808e1562006c047001911ae02385e688a3011c717440f808e28ba205c047180500a6023802885b7011c16d4409808e5932200c047219d0ff6023963887cb011c98140f3808e03ca1ecc04720e50f4e023958a879b011ca6443c5808e4e9a1d5c047277d0e0602384e286af011c720430d808e48f2170c04723a90b76023918c855f011c7e8429d808e338214cc04712090a5e02388fa8527011c47b428d84be45ea132d295080255a2120c04702ee4cbc0be8ce083ef086c02381e118a216242b78d8a83af15446c541bb808e09342ee4195895a06ecaa64171884e23120b7cca51bd237c46fc8d6b0e3a0f320a3c1bd23ad049e10693e6824b044431b94950e2a07446e080b507c211bc1ec8f052b2a1bac2d985b72762103c6c585151245044654983e481fb070c3f140e78d1643d206ec04703ad030e0e081b5157502be85e856b1cdd00e6023871524f230b2002c005015e05bc06e80e7058e001401c81a1177a2eec37d809d0aca2e8c28e8a2a8073039c06e8039015e2eea01cc00502de00e4061822b122608e2061c2b701ba039c0888bbd0df6191409280050072004404e8543137203f45a1862d2ae62ddc0938bb91456027c0de81a7002e043c11f962d176652e45db947108d613640a6886f018659aa093c2571455049607380dd015e2eec06e80e70072001404e89b902222ef4375948f16ee19f418685bb176213742b685a701fa2d0c316883f125e06f4492411181ce001406e803922fa48a44f98bb916ee135c186816f00360adc04e87091372071408886ef0b4e1b8c37585b90b7616d4a4093d720ea36cc5d885f1091a2edc5dd80ab212e452c93e814d176a20bc41d835d0eca207408e94252891044606e803901ce00140b789f3003603f45a192bf022216345dd411181ce0374002917d177202744dc81c5022207bca018a2a8223039c06e800522fa2ee4384803924522ddc26b92711a2a09545d890bf014616b45db814d0d0616c451540fda81600e2073c0af000a037401c816f056e027449781bf154a1c1c07382c708a24b34090824102e2249482487a30f3e03fc41985650eaa21940a0877300c217c410a8913051255cc11c809f02e607340c086c927fe2e42073c0dd00720014057816f013a0b1c22880e703de258c9388aa50e0e24bc0df82b71cca0f4c43281a104ce3414ab9825f0a5d039e2b281ef015e0374002816f013a2a9449781bf056e039c08882c7042a045c2288061024205043a687550f3e21b406240e781ba0014057816f013a24bc5528707037e0adc163821500c21144090862d02824f843a687550be217e43cf886d1226341406286c9187e3d1a062d33725ca1dca057c2d502de001606e80fd000a049c2048a8316862d8c05793d10f721ea406240af856e02ba062c005024e102406280390f82039c0fb8b3c81cf1d8441b80fd000a049c2048b63018a03745a18a8301ce049401c814923ca202410e8b5922fe1bbc456949516bd049e0738005024a037407e856d0072049c0a3830d032a06d40a4826516862d8c5b092b316b619f41fe84db0c561f043dc819926421ea4939426581ce037406280fd024a00140938147032a06d42b680391eba07e45cf85a704ca1ea43d587b9051a2eec19082b710c606c2146c30d051a2ef45d88bb50cfa13743158842851b0afca984265818a00e40fc8b9f0dde4e0c10e814701ba03f4092800501ce049c0ca814905c2098c16382ae832b15b401c8a99157e2a0c55e8ab7037e3d7415f953109b618ac55992c50f71051e09380e7024a031406e8039028e07e49c18b9f044e2ddc5c98b8f0de60184163956e828f0014062803907a22cf2093c005018a00e409383d10072118459e4127832a03740738127000a049406280fd0ada00e40a38a99037e0c8454187b903f22a2c3d4846d270505ae10e93a0828f)) (q (ReplayFast.packedGroup 6 0x432267c02f006630a2264c099159d12061e484cf01320f8c279829c88ef138c6994453825e35746ac8c5d1a4e00cc215841b8586423443c440f89ba136c7c843f7825e35621f9cc910afa33ea1e0c47724bd0e160028cbc829f14d442290dd0f921404823412f9aba08dc0978cb5191a319c0a780d7185e00b44168771209a413c2be8cb1129232b46a183011951053e0978c671aba32d411b8c8d1a860e141f68ca9198230d429d8771209e15f4658935f11024ce2097c23709b6135c0a78d43003604bc64b8c7319fe30d43b8904f0afa347c2c18ce726be45641e094f92cc2579c33395348783350c00d888104ce54d2097cd4300360fb41f390d122b226f4a9a812f0422155c19c83958e2a351a097c3151346175409781a12b82199a0a7c14f01ae010c249414f829e010c69d414f98e635746778237192e026c04e96510ee21de43bb904f100620ac425857d1a3e160c0a784d909ae105c1fb8d2f269a34dc35284b709fe3a440b4864d1996316413d8cda870b350c6338ca9006a20b43b8904d209e15f46588949195a0de61bc934e86d71a54a5543158aaa008c1f68339041e417c980430189ba136c024837b06c90b0e1d783948583137426d836a853f12046088fb283cb2a7c7d740cd80d6051c39d813a80db01640ff840e8087008c6a1801b0422025404e809b25c222240368043046e34fc2ab83390022030429d838f22fe4ccc6d7841703ca392c0668f431e7222ac6d241e580b6197c766406d8aae132419c4043846e34fc2ab8339111207bc6a1801b25c2004401180c10a760c541c7917f08164ccc1039339091e010c02c838500da1c8402d8d9480db07943bb87b30f4e191406093e729ae036428b82e1063a4c04adb81450c521234145828516fe03fc13182d700da0b0c0da830083cb079c61a81e50a6e00b46df406d80da0a7c3bb8789186a19ca14fc7a70f660b0414f82c280db00b40f287790eee1cd43d387b300da0b0414fc301053e46740b6438fa44e15fc5b79550862b008c9da853b062a016c71e4385ab96008c060903300b61c846c8435b8042400a190cbcb01fa302a17bc1c32b5d0b4e3ed825084a7019400982d32aa90196500806504a60adc1698afd05722b7431b82f711da2cba17bc2f70aca004c4cb82d315fa2804129806505722b741df8aef112a1efc42985430b950bde0328a0104a60b4c57e82b915ba3524597870b0026265c1df8aef05f6225433e87bb10ba0bdc2f885430d550bde03295cd04a50b4eb30806484a7094c5958013132e280458595c900d606f441988350ea240fc0a082b18326051a135c2d32bcd094e1298afd03a64b7c032425980d6031a129c013132e2804585806b0ed908ce4b090e283bb3334065411b856e43ba032cb2d00ca2cac0ee8b2d16162cac00989970e0a4bcc4198867038a2804035838506ba046c3568b2924f62b7208dc013132e01ac08d870511be048c2f8916901fe0a2a0eec013132e1c14979883b0f86555457e95c314010196585806515fa2cb4395811b8026265c1658add0d5a2802032c013132e2c2c59687531401004e08d80650636004c1e880b3013a198c2ba8095013605646d7815f0416124a0acc6210c1e2442009c11b0166019412783d1013a004c1f9857500de087411b81ef0b1a026c0ac81d10e223dac0b98efd1121056618d93b70e3e31dca9f81592746295a0acc15916d22a14a5a8b6682b3048467b8b9905622b12009c0650236004c0ac809d06364edc1e8824f03ba08cc129831b04b20ae46db88d884b354e452d425380ca1c2c8a688310eba094c52d89ef25da2882129c31b057223645429487167d08cea2f8a5683bb027418d93b707a254fc3e0876103ba1f1456190a7172d077604e917082b302741e8824f0636056463b831b0e3e077452d89ef14421674a1541dd837e54fc3de87bb10ce21740ee82330ff62a1459f825916d508ce554960d170a2f9c25a88b483bb2e6456282591829056605981d105aa077411582f7052203ccaf78233173d046e0ac825302362cac16a8ac08237046c032825302b228040df809d14e622b49d182b915ba35241df826b165d046e032831b0642094c0ac809d05aa29cc10d811b05fe23841e043218642094c322815900ca0c6c04e82d527fa224c10d821323a6035c9b287cc864301941908b2b1632251c20d432180ca28040df91830f7e214c129871516320c84ac085ad164a0f84769432184a6004c2ce8937165d094e1298b2d161615ac0ac8ff7161615ac50080650f6e0afc1f181591ea60c8444d90188643074458c8065063605642ce802107823f8485b4253965a2c2c2b58a0100ca0afc0ac8ff707c22cac34785f101ae124a0acc0230aca01943858a01037e0c6c0098253056e0b54163844d165a2b742f8853d04fa194443787c32c120c8404e8a7327fa025404d82ff06b60f0400d860f21f2367c0d181a502b2114a129c0230026094c595838f0e2245f449b809b1b5e1884244438f8046094c5958e8d00ca2804597838f05722b741b88a0100ca2cbc1c782bf165a2c2c0118e8d164a0ae456e811116520d7c31b87150e1606fc04e83bf163234ac5398aef0b3a12d444e81371b8d0e3e0118e8d164a16b42b280650e16027458c8a730b3a331c9e8425380ca094c597838f2832106e04e8a72871f) (q (ReplayFast.packedGroup 6 0x2a643858005019629bc0158411a44a2a0a065c9ed00d6434454c870b000a02a4aeb80cb0aca0ae40b5d5df150500ae1678a99000a07e4012826304da2a3c0158895118e1ee455987a902d658ba207c0051e19030e0028abb018602ba1f2caa7056e1cac0028abb13da030c15e90bd150616bc1e6d26714dd0d3600290e685233ba48258ede825335d487f8dd8803b008c0eb838f001e4f0c0ef80d9003a0b84157830d010704a4481401d813a008c0eb844d2946077c00e85510dde020c04d8933040e0a441a68417244e0aa4730429183ae008c226828a83af003c0eb85b307c5075e011950d1a32075a00ec00f0046542c00e87831a320f8c2d98410803b008ca8586e30dde0072007c02303a2103c1f0800f05225784011838f889a0842148c0950136034400781d107c21bbc011838f244e592451294cd25a2084411d81fb052257bc481438f801e01a2148c1d10522004c1f2943a8523105c5f08768803b1134336400f8dde5434a4a83e103a21b8c27c878301a2003c04d8017003a0a443c3401d804654343c1949d0aa20f8429e838f2a0216f2007c78300461b8ca4e950d0aa214f404e86ef1206003c00e83cd1916122c49b84d2881f542c2078665089910462a886e30dde542c1959154881f56dc21e922685ef273c17b8bae87f34ed4018946a87ef111475f8be287e7152c6e243b18e0e0bda1d6c04d07bd065e0cb85d48747417411c439b805a36b21c2c03118d61de43a48771100658ccb1884a120f90e0637886f880db00bc002405580aa01b21bcc05b07350dde7d483af1fcd0dd63098607120e47021b2ccc329e10a8e15182ab04210d8606390412b910d4e109821b00a22b32000c0010f490d4600086dc868700041d843018002192214ac00105290b6e000921e85870004990429f800220fa0ccc0010331088e00087288343000441e417b8c1e1884491400d801a29c2074c72300b500360d0800d042a0a7c4f9801b013a30fc04f817b030200441b089c1004d003614f89f3003606040bd823901d21ad435d82230342027430a80f9001a092c0ac400d8412003416d82a8853f03a414090eb044602748a4917d0c2e056451b4223813a45f49aa40e981d229c20f2c1fb074505c68ac88d281d327cc04e822321e2452404e80e90446132c48984c3053e079411182890c1a1a640b28170853f5554002809714be53da111c9130d9103a60f289f301d20794144860d0ed107964e3801b022e34420b8ce3b1be634b4781412f8a563192074d49906ee05c470f402f853e0792001c53d1d8e148a000c353058634cc0008d59070a0ebc6939353047100060018d510002243c0974003858634cc1a183848003000468b8d330446000c0978353005e337c63c8d41246a317413f8ccf186a4dac074402f98f204bc2f0800306a600bc1a88d551aa20dfc2198365060235642a08cbf0c8a30d490687710a92413c2c2857d193d0d461a980031aaa0dfc0868343875a0ecc69389491ab1088e1a98d33000604bc6aa8c79068635041118350868704bc1a18351850231721a1c37f068638a420b842706ca0c0400d8d588587000468b400398820d4c63c800321461fba001cd330002345c1a88d270afa0b0c0014353825e341c2a2835284471084af5822286a741c4683434f80220902198c011007a0cc48b1951909f2090437092d086630734a8c4301926a4234161419786ea4a02000c197000235541bc87dd18f21dec9ad40039ab208dc64f4001825e000c2f080010583004448a818d0a22154c07283810d66497a0c6c9150a7a0ce41fb8522800300046ac400380020fe46a583f906a6340c0018c3d06021f5c3f587dd0e5a04bc11b8cb9193610a42be8c850662348a001c3f9046e083464d8c85058232e2000c3f91a82000401180030baa008c097818d138217d20c6c0232112004401b812f0a7a0d749688639034218d40f5400380020834011812f0866107c0978433082e0d4c26c84d71906342420787d90fae20a43f583f3250a059425b86a719d500062b283531a6600046838d33000614c41a783b303190d3e20b800307f204bc20884cf069e1f1c8268301187a10cc6224411825e110421d8d4480030d4c6838c41000600042988301209a1f1c43b83b307f235041b2cd51008e349a0cbc3531a0d063636d84dd031a065c36884d717b62f5c00283e1138a46f42e7400386a6341c1bd8c408003137426d8531075e0b0c001904f06ca1f1c0004353825e15141fc8353086e35021fcc12f262e341c1fc8417084210646998c5d1aa2060c06e43f988220fe4074812f18ba09fc6674411900a1f54180840f06f23104644820d1aa90e8e940821a84cb104437082648703150435c85a4853b00441c0409981320e8c27984f1053a0b72198c55703be0ce42c18a5504cd099636f826481d3176c074833087ef1604999412f87ee04bc6ac85c319790fde1fb91471aa90dd6027804d06e90fde20d8d0707ee107e6a88cbd0766001220dc41b1a0d0fce043808507e5106e6998d5d08ee3104017841b18ba114c20f915315aa35043e38475209a42dc18083c91a2d107e1bd837f1a2e12046aa441b988200bc0978d591a66357421a837b06fe345c6aa855522c6350420f841b1a4e24341e480d9099110d60978d591a6635748a98d41086a011c6938c79075e) (ReplayFast.packedGroup 6 0x3dc4098835520e2143c20241318262035c0118f4d00360d6a0afc0d7004604c40af835b046e10d47a6820905a24e0c02d44358262008c06b8efe82bf035c011815f1a860d6a0afc0d7004650fa098c56502be10d42ea80d7287e175406b81310d9e528403980cf01ae3dc464c80d5006e02544818c8b27f504c62ea856502be10d403980d701aa04c410480cf1f4a035c77d82d5055104c60398f3704263264af086cf1e6604c4a5f44358baa10d406b8efb0186035c10482d100b64e0c03482371ef110d606b85c31df5057e2ea9317012a057a202c405120510a698b8288884f02a40e1870b2b6218043dc856521621e5c10b42498b5e1ce439f90b110ae092492985ce884b26ac092928d14fe33f450b43e5821256221eed24b2c810f664e7825d162903a69b280e887a7086c1088557040d0f36140844c875b0f641ca4353845e0bc20ddc55706d206ec02d41b185a201a454b81b107a22a34484953f0f721ea404a8913154e08e410e919f15560d4c558859d0cfa33c42f8815f08990d4e484953f0f8220dc385832d09de2ab2034c0b307a2279c037815900d24afc0af8492836327ac15b82b903622a02191d25f21c60ff433641a98e020c8c0d440b5816a035c7b940b5aada491c1d68353016a0f9a1d6c0b507c63dca1d4cb4905150d4e9568732816b4c9428483ad016a180c06b89a30baa42241a983a92c5a0fb21d6d3250b76151429f83ac816b2d2405a90710a7e16ec1d6d39f05523b5205ad5ed007600449928509075a014c1e6802711d6127c05a86cf01aa36d21d6c0112c0227041ee437b800a3bea1b4c53d0ae50d4e02983ac8693185497341e58572269203dc36906921af435b86bf051601ec1a981e5042501ee35b85a100221af403d847f28f211ba1b4c3490d7e0da429d837b07090da62d0836886f7084c0ff8a0e86d3004435e86b72396551448a85230402084a1a4c0110d7a1adc35f85a10b463a5c23f83d30dde46244658352868f17a402d4297939a097c5d641db9eba2be206fc8e7019e03ca06dd0d32b91030e1b48da52142012e1b48da501b6076c992804b11fa24e2025c0db06d236940ed93251e72030c1f28f5506920d1c7a5820d052e3a647a1804b0a9e3b3c72780df046e316a0edc0c306d2369406d81db264a3ce20edc37b07ca3d5411b8e4f1d9e1cac75a8c3500b61dc411d91590f0a076c6738f4487cb0da46d283b31e96138c7a8437b87da3d2a1b4c0c301b601841b48f5308520f94ad68f391eaa3d2c1d78f4506f63d0c68e821086f7393c2148f3907ca3d547a5853906f622ac060842687cb0da47a983e505830b045128607091d0f961b48f531e9608dc2148f3900c210941bd82111e86155c444805d0672010c1f244259eae10a479c8e4f186a1de43e78eeb15aa1094ae88dfb22c63d42214c369228e3d4a213c3691ea60ebc1d98f451ea2021c1e5890d14c237ec999959d1ead0da62b28368883f28ac4b89663148500ce01a8490806300cc0188d8084cb12e413241b1a8a206c220dd0e5028d106603d85728823256c5d143e587da0f9c980871522b218dc56643d9a6ca06ec69f435b9dfe0d6c00243cda64a141c9a543858a76086a1bac1210dd9028601f80a11a8630fa19bc3370d4239741c28f80866f37fc351833686e33de43508f748683294c5e08c0f191e303218bcc7b042100661b88018862b0bfc46642eda63e345214bc555062a246419c93330bbe0b020e5c1cb24dd09562ce8004839f073c39583ea843300f4af78ddc83af30fc04f893283933ffc351900082d7048ca0d41418d6a1aec92f412d83fe04b2049c1c92436004404941259b52318c9a14111824606f4035851a818700147674025800a030c54c802513da0afc38381bf064a3b9c55340c382222a0c5538025024a26241f289ed01861c64a3b412582222a0c553802513da0b7c1e6411193da00943168aa7000a0af42b593dd0d5a195c0f7898910d6214c0888a6f016609542d3909882232a9c01282bd000a18b42b5865710d6214c2d79098804b0c5c0888a99000a27b40128a8305723b3a012c0250223598455e402595322af431b802511b600148bd8781021100ae90990e2804b2af455d802b05aa1c5446d8025156e18d46a38c2d1d822a4c8b7856f0ae2075c81d925f052e10cca3e4025954e434454c89ed000a00942b2816b0197048c0df82b90c5e58243de8751102a116c0a040258196098c4f690d1153206fc002802515060ae4b0487bd0c321e842d385af25e221a45374025954e27b409190d115321c2c38a8005004a07e453782ed27e62aca065caa721a22a6438589ed11b6001416a80cb05722a0c1278637022229bc55b8123043215942b7857107b204941768ab284332a9c4f690d11532032c15c8a8302222adc31b9495156a093c53782d5037e236c6a4812515660da422b40cb85aa2a9c4f690d1153206fc00296090f7a1f043df87510ffe214c0658a8302222adc091814100c20dd42b28219152629bc1a08ab286eb001430c833f0b4e143453740cb93da434454c80052c121ef43d081bf024249b414d8ab70db21964616402b95762af44c48aa721a22a6438589ed0e2a236c002802b0822032c53792251506577c31b856f0ae219b447a8374882327b48688a990e160014167841080570b5455f89ed21a2))))) (q (q (q (ReplayFast.packedGroup 6 0x3c615f80fc80db18dc30e82c92601006e1368985299e04b401e815d2c96242a00aca2705a200540bb80f0802b005400d91470c06085200dc18302fa13e497e809702ee006c11c806d24e2065c10a9643046a09ec815406d8306006c0bb83a300da003415b8281022e0ab4563832082ef005406b83cc81e30fb400a402d86e23dea00ac11705aa312c1688d3102fa0054078801102ee0a6401e82810482538c386932f055e060c15b844d005a23ac23383d5226e339c05188a31ee63fd47fd9059001a3bc417b402d82fa0054078801102ee0a6499782af21f6289410a4015850200440c1803d005a0054043848506f100b60878011030605dc0be82991cf63dcc6e88ff51ff60b647f8802d19a50de6043835529b90c8619089dc804f009c0fd85ea86bf391c688839286b7008c1f6435385a20a2a1a8c00b0f0d0d363498352806b00d41cd433d836a111a16ec5a1114d0a3e6728b26847b001498941e38a7a0a3a0d4c5a3081505e651f837882bf0fbc71640db8b3a12bc069d5b5293502be9b7863f0c76139203fc4a92a4d01d621188b680e7182c30d891080cb34a403280a908364a1a025c0451496001403f80732572012c5158a4f004a0bfc88d407380fe293c0258a2b01a601d417d8a1f044e27fc0578045047a292c27690d300e5034e057804b145601145258005223502be03f8a4f01a61a9c05740d380ea012c5158045149601fc52780d312e202bc17d8a1f044e0cf44ff40d3800a012c515804514960d348bd40af808a012c5158a4b000a45ea03ac04b145601fc52786fd00ea02744b880d301b646c405740db80ea01fc527809d01a625c40228a4b0d4e1cf405740d392e2012c0228a4b00fe293c0028a43083e4bd435392d680eb0114025823d1456292c0028075148616b4919949b069a25c203ac045149645644ff833d00e702744b8404ba59e01145258971009648bc06d404b808a292c03f8a4f143e012c0ca8024809701145258971038a001488c8a4d21de0adc1ad4045946a43440258971008a009403989ff00ea07bc515800501a61efc1af885305aa40bc52640d39456070c45e8005230622a415b81e3042605541fa9395249e258494640758b5e28ac002888d0f1e1cfc8f84073809600144b88efb07ce4344515807f149e495c9389159049a287c33e82fb112a1ee43d485d123590116025897121a228ac0228a45000a01fc52782ff0966442484287c08097001402583e11df5012e8688a2b008a291403f8a4f000a290c2d68efb013a0094259910905fe1eec662885d0aca15ac5268715009656fc70a94d48097074403a80d300e6491caf894e70be2438433a82dd28d10116022897121a228ac0e1807f149e00140af804b03522934946856b063e27fc30080a90f1a0bec0bc431f9eba073e1f38efa8353057c022897121a228ac0e1807f149e1bf400292ff004a442417f9177148606a44ff80bf039e331436a800524ae2a4450f41cf8aca182433741a9a1a228ac03f8a4f25fe0094002910902be01141af89708097057c022804a82bf0adc16a804512e2434451588c1149901161bd83e1008a28ac38c82d1039d01161bd83e1148616b4002834d008a009497f8a4d10a24264523885910a61f0c18f82b702bd01161a6830b06360dec1f08a430b5a01fc52786fd000a111c8848cc50f7215942b58a4d0e2a01148b78a49091a19ec0d481a10be218a4334434d80fe293c15ac2ff013a0092081c719219502be8ac89fe80ff22f41a68103056a0d345388025088e28ac0028a4d015e0d4403f83a902120f0c7478a11251a17c4aa143a9815e0d4403f9657148a0d345388025065a292424d814b056a28ac3858005188d0d46526835112e20ad41a68a71004a111c515856b080a042446386010752290c4ff8f5d251910161a88971149a0d3415a8a2b07864a3446043c3aa8a52f49b7863f09c902be526835112e20ad41a68a71004a111c515800514960f0c2b580af2b8e0a3494685f11bae04221e1c351149625c41a68a71056a28ac03f828d021255cc06dc0db13fd0ea64608a2a86bf1efc42987b921621f0439f870b0b5e2234986925510490d4645e83c3056a0d345388025088e22f40028a4d06a2292c1af928d049e27fc04a809b0b5e24cc85e86e10dd201fc36386c3267e24821afc3511496293415a834d14e20094223800506b702bc51a4351856a0d345388a4d004a111c51580051df60f845218a350b5a21442b58a47198a1864084924b25190d3615a8a2b000a0adc1a6917d004a17943df885305aa29341a8924107c2290c51a85ad21310d4648982d5149a0ad451582b7000a0d348be80250bca1f0439f8971065a595c5248a45093647c498789ff0efe287a1a6ca4b056a28ac15b834c856b001491190d126a9078e5158005143e042444a800d149d05e60f783f5143d057e1328a49000a0ad4527867b22120d440128a11255a49ec2c3820103fe31520adc0051df6451c0ad86030435056e1d4821a826346948b8410186be3f2a06fc0df0a7e4b049ba40dfa58219ba06ac5370a66401a04cc3c901320f8a067c59d020101e603c82b7004631f4067817901bd033e15b802318fa035403980cf01e6240a06fc079056e0a0a03cc131010e056c06182091226345403c80d503c6037a098c5d5006e01cc06b815f1932) (ReplayFast.packedGroup 6 0x23606b8fba8033005c0958464801f035c007844d00be085406b800f089a4c5c02f89130136025406881d102060f8406095e105020b5416382390ab600641a3812f082e57641a484f11a6a3b1c0d1808d0c86118c23c83c48033113402f8723013a03040348f68801f035c10d80190aae010c007808f851608e41fe83688033035c108400f87c2035c10895e10436010c0078fbb293a026c04a809d01a2074406e80eb2406009c00c82af00b2023c25c81f12b1a08e2047c1d1013a0374447810307c2035cadb931103c2023c0ba8f3505d605e20baca3f024a4a340ba94d70b3a096c5e841f188820a120f0c09d01ba074406b95b703c211120c1c8a302a644da06ac06b030501067d080d500824d7410940d58886244cad3843f082e10e47b9935d1ff6072406a85271cf63fc481e81e681ab39fc1bb80d503e10dde8028ffd2c063fca0e4d059039101060208efb1226082c9e0404180820d54221804106ee0e4410d811300a204fc74543918a7e56aa1bbc7ed0cdd0d6e01e8e7c8047008c1c7805f042103160df81212ab203121a3c0e904290d0e31386bb0d6a11b2195c4b501a50bb681489af15d10bae49c817f154509a64c3825f152d07a601a81e8846b3bec7e1864a83c705fc0f0c05f039f14f4ad641ad840a04a20b3c59d0952457a049c56f0cb6198402f81e109ee0caa02fc9130cca08e461f816705a2024c29e85730aa21554107820b2c86017c8a381cf104608d40f192e7082e06b40028e60835b244c33296430a7a15cc2a88167047230fc105805f041e155404982d1039e208c11a81e304fa584416b801107ce026c31c80d901a2451c843828105d6016c0ba93b507f2361429982690359078e00881e3242906b697383ab035a0dda175c665012614f42b985510aaa083cb21801100be244c1ad81e309a6105c73041cfa28e421c00893e7039e001402d8f592ae60e940f189e6839f073c7809241173656220b3c0930cca590c48983e30735024e04986650a7a082c13e85730aa2155448982391e920e441eb409385a20b1c332853d041649c4140827d0ae61554289820f2c86017c48985651d1a1b9c61f8239046a58448a38f490d2e028c0d28e93082e39841a383652046192c360903328d61c0c0b3834280bf19940068c510a7a15cc2a88555041e082cb2182811226451c02f81cd2c5a131c91b9315241e359a02fc2eb262a43ac176805f01260fb2175c41709823c6c1c882ea867f299c53b8a6b109a29e2018c0311bd50c7e0028d53096a0d92102c433008d077e1f48380824f049c29d850b0a125204270820b047230fc9be8b7f040a390c0aec03d1215049e29d9573024e155c285831f205a1b24284948118ae3a3c02d8efb03be0572093c5570a160c7c816853b0d921424a408e8f03be049c8f6815d87da0364068809b1a6a44c40ae805d07210c7e3458958824f155c093853f0b1a15ca093c20b024e0c7c0fc95730e5e08ac71f850b16fd0c7e093820b26ca13ec11c964307ba4df2173c571229d060e0e293b3030645a215ac2d5018508f6163858683a7244c06141b78296080a0adc1fd24e1037e1ed861f131501960328bd8815b17c47c5406583a602b44dd82d50096037c0e98bb3015a0014032831f0f2a2d62032c1d3176602b44e9806b0e16056c012825300ca575c0db85930aca447c5ff415b815a274c03581d317661c2c11e8953000a45f45ff82d5244a2d6431b8201171a4e2444a867d118e1f043dc8bf50e7e1ea40a388250322094c17385bb043a366a056c1d31766012c0df870b000a02b415b83250f7a219c16a82c717fa1fec5ac40ad802608f40028efb07c22fd40ad80ad067d056e0e98bb302b60ad45ff415b82b600140e9823d12a61c448be8109126e0f0c38f8726867f08f40028efb07c22fd40e98bb3009606fc00991830c021f042b2856b0ffe2ff48b98c2d17ed074e11e81d30206274a0e9c04b067e094c11e81d305be4b7c5fe433f847a074c93392df16b22ff4190c6ad009508f60029355047a2fec02581c1000a004c97785af217a2ff211ecbfb0e12012c9d9883510a62ecc190823d07aa0adc15c8b5907ea274c009833f0aca59641df938887eb0014060935487ab00148738bfa8727140c012435ba10e083218bc1a52411063619c860b03190a46b078316841b0a443a5417f82fe083c011819706b6121c2ea828b25fa543410680370046121c4d185d50726013c02681cd25fa3b0c11c964326f90d6e1ad817f004645f40e68267090e56dcb21435b804617520bfc20f02fe008c0cb82c1051505fe011817f0a7a083c0cb828a82ff083411c835b00464d14042928502fe590c0cb857328f6155424382ed942a0e020bfc023010a4a141ad93450ade0f541c082ed0b1e05fc5aa43d58046121a148c8dd052106d69e6889481231bec0da8090879b06fc40c8c2287533adc93841b784ba02a40db910905fe1f04213873f24d10e8e28485190b0655721b2c36510710e0677d838100090e6e8a390871df653dc00242338d1a1a441194393973e14521bcc5331bb50dc600892d8864300145d98bfd10922fea17bc52d20ed08061fa826d2912080481586930cd50b6633e88ee859320540b542adaace031a120c2bd17c9060e0c9912882634ad4a30813082fb06dc0674177822e58b207ec2bf0185)) (q (ReplayFast.packedGroup 6 0x26dc02181bd16ea546c441861d094502ce03d858c814701a402d802303f607f4004801101462eac0e6937f144e268c91b828b0436362c4878cf2814701a4004809b16ea00345d7867d136e010c0de8023000a167479e85f1013b289c145409b80d2016c01181fd0022026c1059573011a063401e828a8137026c4899534813701a4ab9805a8047104c16a8022813301a402d81f928160b1c0114095844e32eca47400984be0c6c00480990e16026c134809513621dfc9619573139e27242c982ff0719025618d809b04d2026404a8089139d025618d809b04d2052417c804301320024185809d056e0b1c16a953f134a02543e0812105ca066413180a316d9027604e81590c42185c05d89a309110276142828b01de00f40d394bb00f61e6204dc009002202744d8809b0009027604f808c813700344e7859d01320b5c33e82fb01360adc48982c705aa477c6788095091a12bc2f89385066d026e00689cf05f619f42ce831b00860264004809b007a043c08b81a709461bbc257831303ca477a04dc00d139e0bec33e831b00861c2c04c800905160a0c2f882630d5633c443a82bf05721ea414b89a505c608748134099863606fc021409584be0044004831b007a023414b89a520f626c404a8987001a273caaf8042812b0044004831b007a02344d882970c5a1c2c07f81b905f23a6ca98848d0f7a1ee43a88095034e044c02184a3024246e204ac5a70dc616e416189cf1352050c1b8408d844e11cc1a88d7a80f3491c10d406f97562d045d68257145101a603c8069011a5984037407980d2499c165872b00f10236868922f00f101be034809521a20fac5c38bef258e51641688e05155a2fc417e8f3080d35984046951103824b1ca2c82d1289a01bc1ec86e10dbe0c9c55c819b00d10236917808d12de28740e292c728b202644f5408d8382026c9179267258e51641689113011a3494557938b17e5026e917926716764b1ca2c8a8115722d5a04ccab914810256963945905a21cacb30944d064e1b8436f819b012a54441ec806f00f20654034c069271e0bcc131809904ba269404889cc81332c4c8ed8ad8812b49c47ae925703de02545208bf316e2500c5ab4095a2b2087493881ef1eba02545f78b87155a28f43d68b52812b456410e8f5d011a1ec45578a81222627aa046ca1d1712444c59d407993960974588406f930e097453640699362097457540439452097c4b7402382fe0842007c00b1cf6002c7b9807900c2010c03c806100de02349678099013a026c11c80b300d2008c030800f259e02540dd8dae80d301e4030808d0132027410d809500d2016a059c06f0472002c03c8061011a3e8404c84171dd602560058fa1186a1dd43c987770f66018406095131ff2003c061809529ed023698b9147092501e6046809d00f10266005837a812b0c74130859d04762d1c181408f92260c62046c00b1ba101be0058efa80b3250c1db405581321c8a007c05f0899002e00580d700861634007844d09260e3c09395ac801f002c06b80430b1a08e4068800f07c601bc31081e302b2122413e80f52a9e0d2a00ed5850b95002e04a809b01ae010c11c80d901a2004400783e30016008c00e820b0aae023caf784bb0432009c02a400b801e0f8c059809b01ae010c04e823901b20344967800b011a124c10a95d304360a0438d80590b7617bc77e8c8b1222189495a84d503b20a3a059c09b01ae010c04e823901b20344967800b011a003c05983e324e216ec0fd8173097e0a0c14482d50362082c38d8efd1222189495a84d503b256fa059c09501ae010c11c80d901a2003c1f180b3004600741058557011e12ec10c805580aa5582059c0d70086027411c821d001e4b3c9db800b09260854ae9821b01ea09f40f782c72a9e4ffc28b882f0b4e0aa48588245067d02c606e8a0a8087244c021821a80174b3c005408385fe0caa009c59d0095002e04e800f276e035c0418ad314c62f4c0098b372a5216bc0058059183a086c15f86588027035c009408381ae02c404180138166004c039838f03f604aa041c09d001e27c455093b701ae29dca6585af019e2b44ae980830aca2a1c15c8618819f003c4f882bf2b22167401240b1813a035c005801300b2086c10885570162081c067826f01d60da414340cf8016004c02c813f0163003c06b821103fe285c0614089819e001202cc09d011a035c06082b7122611342f8805f050209f40088239042a03d4aa780d90162240c02c82af01e60aa4044812f02de1c8c0b08105147503ce00785168163035c2268913047209f4aa7805f01ea0854163800f002e52fc28b4013801e1c6c04e808d01ae08ec0598011049e0f4450b8b7d0162244c226805f050208e410a8dff01b209340fd890319163b1c488862509aa04c40098f7f1d0502c606b842c8017035c16a95d3293a0844041800b034606740d58059061a240caf780f300e60a1a005c0d72ba6007416a8211293a15bc2b8809d001e04ac0058017016207ec02e804305c2145c0ba8d9f02c23c6a0bac2e101b20074046800f01ae0d5c7cf895108fa4ccc5a78e472be2295c73188a08257020c06b95d305aa0844a4e856f0ae2081c059891100e6240c13b82848107035c16a8211293a07fc041946f04de240a081c2d521d9037615c8ae6811b023406b93170899) (q (ReplayFast.packedGroup 6 0x2a40bf8249028d033601c846107a100e65d18b4305ca0114090812700722be405480050642033407f82d5185a05fc450432187a200e601c800505e3033c77d40399686049c5d1803906422eea01cc2e50b7649c48ac82d500710b96002800e853b15ac381829d10b221bcaed9098853b1d043ab814703264a3a13ac4ad290e452a09cc6170272244c13a4281acae003a133c41706bd00a601480bc846b0b3c3ef421f857e0f32100c2cf0401006e163801a80f7244c03d41ed92260e120d4c01706a103360de80cc834b05941fd419f858e120a01cc63500710576489957281cb244c07283390721023601e808c800f001c10d4141817a244c39540c9a0d2064406440bd8016244c0cf8211033e0504086856f12260b0491381a90a76099c99c848f261606941d183a11e6602f402e8d3f0c6a087c0ae8234834b003c0cf95e11a860f9a0cfc17f021905eea8980088283050408640118b7200420a0c17f011d04364898390821730fc1ad40e1a8e6493ca614085850a0d6c1454077944e0f8201ac3f31bc900ce12589108047244c019917d075600cc8be82cb0e22244c19686231a9a09f430b860f0c42008c02f803509fa4184a8984f50336067c1a190f9064e0f9485b94f6806b00cc489832d1d52244c019862322fa033c6a6805f00460a04310860f0c2e0b2c03b8723001200d413e83df034a43e448d90d107c901de8be83c90686485489a802f00ca042489c403582f6033a019c033001601343118d4d0502244c32e80052bb20192019c0230c46353413e860f0502017c005891319a2544c7b98f291c2e3fe47d08e7b01c2042c0868ff503da31d4a7b4023801a008a018c033006a00c2011c913047201dc165860f0c42017c48980850af2008c35a86bb02820a74320822b07e9008e042833f00ee188c6a6805f05ca4804011821485cb244c13e805f0d8e1c4410a82e50046553a172c00b070101de3118d4d04fa183c310805f122643e43458c952c220bc4445834d03460dec63083d7066e427c172856309be050403b43f5875630fc11c871704290fb6004800e87d7539c9a343e98e4600221f3d3e70011003e00793548023004450d4069801e01a2037c00f00dd0236008808c87c7003c75d41838022060a1f0c00f29750bb600782ec846b003c11a43dd801e482a18fc00f063d0e8e00883a281bf003c06f43db801e3a2a100c011040108ce008823287b3003c77840278022009a1ebc0110805006e008801a87ab003c212402b802200aa1e8c00f0821028600780a0832f003c0cb43c580224dfa0ebc01103ad000e008800282f700440bd43ab801e1cca11fc011047d0e96007851c87370044997408b8022022a1c8c00f2a6903e600780f886cb003c1b2438f8022101a1c6c00f25b90df6007852486f700442344379801e0df2153c00f054d0dde0078f2286e3003c22a4357801e0f6a1a5c011127d06a600881a88693003c4e04347801e354a19fc00f250902e600880b8866f00446c742ef801e0bba195c00f0c3d02f600880bc864f0044768431980224fea189c011264d0c360088db88613003c8d74303802229f217ac01112c10bce00795fc82a700440a942eb801e5772172c0112af90b8e00786c085c3003c4c142d3801e26aa165c00f11850abe007864a8553003ca7c4299802224ca14bc00f13450a4e0079022851f00444914287801e422213bc00f061109be008829884d3004447c426180220a4a12ec01111e1096e00888ea83ab003c0ea4255801e25d2127c00f131d093600789b4848b003c4b54219801e266a107c00f130107c6007898c83cb003c4d041e1801e26520efc00f13210766007899c83a3003c4b941c9801e25fa0ddc00f139d06c6007896e835f003c4c941ab801e27720ccc00f134d063600789d8830b003c4cc4179801e259a0bac00f133d05be007897a82d3003c4bb4159801e25a20a1c00f12f904fe00789ac8263003c4f0412f801e2592095c00f12d9049e00789b88227003c4e140f3801e276a075c00f13bd0366007897880ef003c0ef404d801e121a003c00f01a20824949800701a20a04007803700ee0134029804f041e244c8449285039a3b0c06c907128d206ba06cc5092731035e00785d4800f003c01b8077009a014c02780d10412083c89a800f0012244c13e82810472001c06b81cd1d860f9c51882d281af0d940508fd302d25032068c00f02fe4b72028c03700a1033e00783e680a305fc007807700a2104a003c0b5000d03060e68157097a02cc0c28117250502ce0c292370d963cea005c00b07d900b60e4802c8147087417a409b8aee02667ed837f1f25022638f80c280df26b44e182b912fd01a63578e8a80b714dc1bc4043858e030a004c00f0011008e0ac8eb710e500260348099004628fc061800900d202645a08023052e18b402d8011122655cc5ba8043152e00345d78005013e005404b806f039a58b45d4849d0b922e9405f927110e207ec1494043801201a404c8b4100860484489805b2ae62dd415b8023136e05240448baf00de0cb4b2b8ba90946126c8dc916d247d02260de808880470b54034805b004607f400480b301362ebc30b9659024e36c204dc069014609a40048043136e06f404d808916e902ce034800901662ebc12a8069001202cc5d786fd0146026c4f3848d04d2) (ReplayFast.packedGroup 6 0x1940258105000a4a341ba8b60814700e40828005057e308c38387c10dda1d840c7816c80fb0094082800500f9024e1cb84c500e60194002917d004a04e4246961d1d1e012c08290d100fb00e4084867f031a2e7405140738e2201cc3618397098a45f413b83e305120a2c163912e80e70e5cb0e82cf29ee45f4050406f817a1052031cc3f05ca5132013c2e305260abc12b82a8803f29040288bf1003e0adc3958027003e3f7c1df8eda804f007c0dd81bd00a22fc40048b8b004e2ac40318baf1fbe3b6c4f384710c6e1f04a4a8be7020a01ba031c05117e21d0c00f402780a2009c5f8401f80c60b4400f81bb001201ca031c01f037600240318073975e1c2c04e401f803e01cc5d7406380a21cac5f8401f812606ec031894f129a002438588a90f7a205443382b517e602cc00f8beb08f6087c03e91e72886175c3fe8334803f02cc5f382b517e6002404985af037622a43dc90b1111a07bc3de88670f421c2c054831100ce06f40288bf104ca08f45f68b570ee6048499b801f0dda088c294814b0a3d02ce15a8bf30012024c2d781bb11521ee4858888d03de1ef443387a125361c2c05481bd129e18f45f5823d16ae1dcc090933703e60c042fd86ed052a15ec467409381260ad45f9409380e62ebc0288bf100121edc04980271561024e2b481bb00e62ebc45487bd10ce1e843a88b1500c6018404991b9033e2d5c316877305364b34a7594ad03e9024e08e812102462d5c5f586410bb101ce02890d117e101be3b088e280a3139c1f64047801e009e006807321a20144037802702622f545f9870b00d602740988bf300d60adc15c8b73008e303c7ae8b390b5e575c3da85651899011e098806b037a044486a8c190e72365c2c390b107fe2ce2013c06f00a24344039800d004e044c5d782df0d5a2c1c5a5829d056e365c7ae834102222f32013c07301263bec006806f057e1c2c0df83251dce2f7c0a987b70aca009c2638be7018618f44898beb12362a541e4804708c5009e0398153001a06ec77d870b00de06fc19287c10e7e07340868097013e47c41068b15079648dc013409d837e0c943de875103b9024e03982f080df01cc77d80cf00e6003452081c921a228cc0288a650ad601bc15b82bb14323d7450580a92bae1e34030882680df003452081c921a228cc02888c114c90146039805100de164c03092ff05aa08e40068211144e07dc145406f80c201cc78689130422086c160809c80534bfc00680b30052296c03581aa8053003486880b300e64bfc04980eb039a1c540308efb1e1a07b4014806f00d628cc38589130422086c8cd81ef0582027c69c839529ce282c08781fb0266060a014c9130c6e56ec01440eb83a63c32049c2d50b2602cc030800d0422086c11c8557144e024c14540b380e601460288d94805300a41a581a3016501ce86881f9001a0d1c09f816b2c5a01cc075416b807a043c0d386e30b76033c8ca413f839a131c398921b013e05aa075c0eb045101ce67a82d5051601cc05f80ce81d70034185834705de1c2c12f81c901d606ac0df82bf01860574163824d027e001434189250c5a125c3f98821053e51242e08421077508a600683471bfe0c746fd8913000a05c47088e23075e381c8a3946483f308a4002800d02260d1c5e08261091a12f45e7830511762d2c3fc81f9103e02548e3824c84c300341a39165060a2d2c1639264845300345198113068e07347ae8b4b0452002435695b705dd08a6006834724e207ec8ac8229017e073425e8871013e0982182c00d146604841878113000a06f41a38bc10b5a02ac182848d097a2f3c45d838b0ff21e743f8814d049a089cb2f8238860b0034519811322ca1c5417786ad00110b96370829881270da404981f685af14f420c417198c205c2167cc610d7e08e20a9d147262e01a20a8c30505ae4cea034c069007e244c0078355208a091c284850b0142131c8759315039a1cc4224837d226e0544371815306de0c5a034c069043509365c0825f04990b0e0e6926e855b244c123424989560ab2123c015007a0f820b5c6e3034d04ee9a28068824f16cc2c840a38e160cea01cc039176a0b94093800501462eec0ed869922fa009419e804b024605ac40b881b10221f94429875710ca2e8c035856b2132237c1c3813b0b9616a42cf416b83b60b9401c8bb50096028c5dd91e707de05acb05929106ba049c0028ba307a204443568bb1168602fc2dd87db18c24a920b5c2e503b6066c0b5888f00c905ae0cd8039176a012c0518bbb05ca076c315816b1fc22eda0edc0a317762ef437d8039176a0b94002804517460f44428856b17623d741d24147897a3372051c0a3174503362b786328147049c09c8bbd00722ed4002804b037a048c2b680cd16860c3c31781db15f202a42d781470e7242c411181a10586091c0a2867501462dda0edc2e5024e001401c8bb5009604445d8806b03b6092438a85bb0dd207f40029159064608246ca4249824e001401c8bb5009604445d881db18f607ec2dd80bf05ca01ac38a925f0c6224442b8946907b636520edc127000a00e45da804b02222fe2066c127000a00e45da804b02222ec40ed8637059e049c09c82e5000a012c2b68715015216bc0a3873f10ae13ac2e7403985ca049c00280391746033409c93df059e012c2b68af9185a)))) (q (q (ReplayFast.packedGroup 6 0x1bfc27380bd0be20d4c4f1811927e2018c53340a994d6330c42489e280e301c4273800e80e301c400240a7852612b4aa682ed00360b8c12b82ae810315ac004407189ce02f40ca801304be01c4052829280e3139c05e8071010202961688c3f06120eac1a981e304350206574809100360b8a038c9fb09ce02f416889f9058a0b2c1d583d280271bfc04090cd20aa029c0529299095a03240e28cd510621fc441988150b3a059c7ee805907760ee400986d50b522b5421587c70fa2053c826904f10061cdc2f98855073a01c49848d6d0665028e0e281c10001019e505806713c5025627b828a812713dc11c408d8b3a007a045d6271f35001e0038864811312a402c407d820a01f2040c1c5049101f60de82b12c5101be58289fb04ae015e1638ad680270dfc1b04001811205bc38480bd0096000406c8081002605c479981d10b5a062cab98244802701bc0958013039201f4097808906ae012c02b816f09da20ec3e182af255211c404582b707aa0f0c122408b802604e40e440818112002a037c01328b20722009c04b011205bc03e812f017a015c00086990b3a01bc26893d31abe091491780810025022600181c921a201be025859d00ae000406c807d025e04ac17f88b123460abc04581d080af000406c807d025e1254250816f00060722009c00101b219ec03e8709025e46cc199882f07de068400996610285004e316862b02b241e40b4400180de072402b817900fa04bc000816f21a204ac17f80132355000602b806f0392022403e812f06562ae4122928b106e1bf40bc85af10c20564b3081430c5a0004046869f1f9e06c2046c05700de0724044807d025e0b4404681630515023603e812f0be21484025408980fa04bc09582af062901bea2c800302de01bc12a813900ae0abc095807d025e1dbc89082d310c2091202bc04b00ae072400180bd25860914044812b0e260ca40118c6e811301f4097800306ae05bc25584ed10621d74853406f800601ba02bc08d036201f4097804b096a1674044816f0dfa460410e809304ca12e40b4805722b207440678100812701f409782fd096a554c43f87f50b3a06c4a1a8254811b4b0c122408b8b7602fc37e807d025e45648d3821d23020912044c07d065604bc9618ab9048902062d7817880fb01f400681c880fb012c040816f0e121674254807d2232050c04482550bf213a4419883110ce217435486d30236194a044c07d023601f408b808d2232050c025808102de02242f8808b24ea0562046c67b0cfa036412284c10395022e316830f095216743848f3d0d52062443d88750f42068496485ad0b5e07bc0e8927102f1022608b835300fb012c040816f09521674095807d011620c442e88b5048a025412a81170c3a31a4689808d055d0206025800303921674868808b0e2a4bfc12a80a3095e022431a956301b202041f78a9a8117012c2ce81430dfa02a412a8117012601f404588350daa19ec33e88530b9a036412292c3055d024e0548255022e012c2ce812b0dfa0734263962d015e49bc06c8169048a127431582fb116a39646ff808110f6038c17b888527b5022e2ce8143025605bc1b8807d095201fc41d83b705f61f0c2f88245051209b4139815905a6165c42381790126022a057ca95039a131c11f9311255a0dbc06740a98096167404485f90d6221ec43e886710a638c40d840a382d202541228089082e012c25782cd10fe1f9cb1580d9097a06c48e983451ec10256046808902f20abc2d78095009612bc051884f01b1028e25e8ed6812b05e42d782af02de0dc4612804a811747ac1574089811602f409582fb048a105c34c804b01122322045c12b05f6091420b8699009602242ce808d02f202540258155249e027c05180b901160744403836b01b1028e23982371e19025620b82fb048a02340bc85af009616740e6830b0dfa3b0c04f8097152a09740b4814702b218bc06c867b05b5024e05d83c4811b055494b86eb206e09cc113809f1e1d02260aa924f055e02340ae80952ae60a2c0fe82691955020637e812b010204bc33d901f030e05140a68c7f23be091415782b7044e02548f59259035247fc0fe80b705a64d5c1cd828a81030bfc0a5901e80fb05bc1b88cd480cf324c025404983860c943de8867102a1d440919199288611ec10f91e7112e0124033856706ce1d1483e407b845a1e6a039c1c504e9001e1f88811103a1162001c003000e01ec1f14007800e008c00389130e2245f414486c3282e09dc89740078516188400186b50c2e1c4420c804d0435000e38880070d8e1a1c90a80032b45001e38880070b16020404986b30dd201cc067807d06060db4051807b000e1c442d18073019e01f414784090282244c09c82670111028e03e83030ac2244c38895470565024e2d18073019e01f4147871118360f7a040c07d0606244c09c87110d8a0b5c757821280fb1684388851307ae0202003c7110272220434482d712262942001c07300060cb444083a9019d000e001891300461b22001c17105ba01cc38880cf02b616ec0408003000d01ee311811f00f601cc06784c50e22220404087470f3213e41fb819d05d101ee2d1891326e901ce039807b072d01ce1cb80930d6a1314039806522fa009409c848d2c3a012c17584fd00fa028c05480af00464e3a054c0390e16) (ReplayFast.packedGroup 6 0x97c15782e3047201e40f082b9099a318479a4029804a029c020401f804a029c0398389003a007c0148051038e1c2c1298041000a16741a283b480e700742738025001a011c640822d02aa493cb08800b0d2a02f43928c5f098217b417a93c100830074273800b038e007c02884ed106a40fc3858d130082078402580a901a9014600e8029094a094c05380248053009400e831b001a011c00f870b03ca0d1c50590e701aa0ae407f898515cd009600e84e7017a0094073802900a201d40398a7a80eb007427380bd004a039c01480510a0612ac591405183ca12b41074029803a139c05e802501ce00a402881e5041e0864a0c82b702c2493c92182f50721014600e81c709da20ec3e1802511520efc0288a670572278a028c025077e007427380bd01ce140c0584029803a071c276883110ba1d74417881d004a139c05e80e7077e0144129807d03ca083c01480752af101f600f88310eba0144385825f00fe097c00f801d04a620d481f88330ea2140c03e8a0a80a30b5400f801d0e16187414580ff0052097c06a8a0b0a06278a014c1e5117e083a012c01d00e2011a00fc051003b00a45848029163e00a4022801d0106097c014801f0e1648940128013112a1f0439f808304be0962012c20115b500760148b1f0106007c0148025101a1ee43d482ff0e2a0b5409c824305ce0334a61801d23ca004c1df822f15b63acc15c8066803b0b5406682e7298600a45848083003e0bfc4638b17061a20343e087e704be070c10e8399231e2c74119839f24be049c31a859301a60074246856502065012041c02903c101b60c28265043100a601481d9035e0b5404182530c3a01b4081839503e2451c0bf800105220ae455140838052007c0ec8083041e1674000870b2a36525c12782b9077e07c2041c083035e167497f8253068a02b47c3919b1ebd02b618e82b480c301842284083835e1674041820f25fe094c00084af037e034c17d824f05aa05541df9395249e07c417a82b9185a22e40658184810716740dc80828053097c014800e8083094c1a28fa100823534051c2d5051500a600f8c9304be070c2ce802914da4bfc12989fd01b60bec00982d502aa0efcae79395249e2b6458782f5057230b44549591161a1ef436c82c88053007c649825f0386167409c80290146094c033810300da159453382b91171028e00f80291926097c0e1870b01b60bec00983bf00ff299c91289e28053097c0e1859d0e164bfc129834501b60bec00982d502aa0efcae79395249e0bd4616840d005228144fb8a030c5e0cbc056915680530b54129825f0e1601ac9128ae115be0fc41738fa906b2376200fc31b027200a40f28347003e070c8c187c114161cfc12c402982722cdc09c801f141600a409c801f03ca01ac53d82f90eda004c1df80dc80e712a41c94047814a004c0398347160e01fc0238a7a80ff0be44a38b2280e7028c05294e5002601fc059807314d502ce33e82fb0a0602ca03fc0a529ca004c33e82e100fd028e009867d014a02dc0ef80a305f601fe03f81e0816f0714009867d09ce022405280b704a6129405d82d529ea00e489d83b70be20a2c1f180bd0eb102ee17d910c816f0224053c2d5113d029600980a7016d02260528088816f02dc50580bb0122434450340bba8c64b7c88c8a0703662ae44f140b78006281c1358090814f029c05b945921a22cda05bd6610121029e96390d101be029c53b966100c502ce03f8024814f004c8688ab903b205f458f405990fa214c43d886711a9004e0098af300b2029457890d100262bcc4fc824f15d21d4c57540598026000c0378af08027004c09c8af480272bb40538af10e12093c0e2864511d22394254859d05aa02cc6128167002601642d485ab14d217c4294828b113e27e407f825301aa17dc28240b3acc20bb2054c137018d029e0018af528c60bb40538a6925fe094c5768aeb068a0b5417390711dc5029e574824f19262bb2044c063167101c609c806f80e2029c048806f018501c60538089000602f415b800d28b22c1453589fb024a1c0cae483c310622ba43ae8149015212342538070815348fc834825301fe3eaa053c31b014e0a4c0068a7901520adc09283c315e60be44a38b2081530c6c053829321cd029e0068089014e278c044831b014e0abc8bd88af05f20adc63183c313f1029e15f88ae814b02440318b07068e2124505409185a2139c05e90ef014902260ba806303ca51640ef800d041e1c0c044824f003607c412b80008113139c05e82f9029245d4887848d00e33fbc129406380c6028c0f080630b3a05d466a883b0f8601c410793d3049e02241628001012207c2044c06303be029c884407180c605d466a88330dfe4b1c0ef807101fa0002038c175058e000449281f080c7018c9638071160a018c457828d056e049417d8af3010309b4a678985025a0e6a038c0b3010201c403181c50d3201bc044825328721294a7a805881131a6408b828b03b653d42f88088810301c40e28849009612a42ce81671baa193402c4071815220cc433808100e102ce96380628153071466a800480e3097c03186ff0d32509c41a8853258e01c42f883d9022e01bc1454071a58e1a6432786d929ea171a031c1c50dfe01c453c80a914da15ac979883310ce018c9cb86d92a7a0092031c5f904a6)) (q (ReplayFast.packedGroup 6 0x9ec227844b05aa00b4b2182c71226005477d94d7050253fc22e800f09e212e42358238805b005407a872280530abc14982e30e064192012c029004a00541104025802a086c14582c10a7a08442ab8029013e00b401280f7047100b61558097053100a600a802904fe086c10885570bc614f4a6182c1047202540e7402980520054108821b0aae0b2c103402985160054108821b04e20a8c0ff8029021600ae00a808e8053005410d88ff244e0bd498080bd04620d6a012c20701c2005c783401f819e4f9a001c009001e3c34001808c803b0f24067401baada091c09d4015832e03441048913002a006c00580cf264a49c4284804d01ae08e4161937c8037005401d80d1058e244c0bf92cb248e016c0f387770f66035c026844902ca0a2405a802d02a10056068817f0412244c1a480150016033c938909d006e0a5c026823901ae02e402781cd0586094200acefb001250fc009c053052d0036a9d82251d41001e9db82a9068e0d94aa682ec8003001c8688007000600040ef8b07001a00e400a8b050026094ca1c84af004a2bdc2b5806b068a5044217880f0fc1004e00089fb00022bdc000803903be001c0018b07003a29ac0be8013002a2c14356801b15ad007600a80010072001c00194f5001a2c1c263811702ee2c0424e80e51c4d00560008af7001a077c00380150e9e009400f8253292a18d400e8afe804b00044fd401f8fc21d3c00081df007200340de806b2c520e0c00e811d06ba570457f4015802a12340008af70072001c00194f50eba1fc400f943304a5007e2468001001a077c00392ff097229ac0db8b00802b000457b80070e2a077c00689fb003e2bfc00e81230e9a1d3c00a87f115f60b5401295b70c3a040c1738243019a066c8a3838f17c500960008af70072001c00194f5160e50d4129401f8002077c00387150072000c58386352bf64bf427c80cf14d606740be95c100260f3c92f82d5005500760de806b2861005605583c6801b000457b8001002a2c1407f800d003a17c4051400d801a094c0008039068a001c0018b07095e53d443f87f50775007600682530002001c0018b0729ea03fc37e9157160258b4535810513f5005600682530002001c0018b070dfa17e457b856b29ea00e402c84af0d521b4c36a938c801b00044fd800d160a005457b800103be1ab402b40158002001c00194f5002a00345828af70ad6043480c4015800203fc4fd828b058203fc0038003000253d40bf9106801b03fc16a9636800f001c00680632cc2001c006869900c6000400a80a704a63cbc4fd94f5007212c441887f128662bda00ac001000e003434c804700c60efc56b82d503be1bfc53584ad251620c43ae89fb03aa048400a82530c3a0a2c57b80ff00d645a200ad23f11320514030400d800e00040068071160d0036b308091000f000458180a52cc200a450382d1058a2b8c15e80c280030004006801d003e281a000c00d0636000c00a800700020abc50581c3004a278c0e684c7022e05dc9378045140a004c511859d093a0bec8f14025801a0004001816500cd0056006801d1411001e0068007002a23040004015801a27f2003c01d0636049415b8253002a17e4006800113fa15ac01289e30182281424c806f140618ac00388de804b1c2c40682ff0bf21ef43dd886710ba193c3698e9e802b000c505800d802a003400181e5003a2ce43a98b14801b005400e801f004a01040068a768083007400f81d900521a043e087610f7a219c3d087510636005401282bf055202f40b283b10322064c8dc82531fde1234842820313ea03fc4c280c515c5005600e801f002a076401487531621005602880151926010200ac0150086014412f81bf003a01243a98a79098e045c59082c30b3a3a040094049803a2c4c00a804300a2097c38582bf0d021eec42e8a6d098e045c16180af00260bec4f2966300922c6a00ac04300a201b400a807304ca1d4c15f825f0e1605dc53a80f1009101ce3a98b0e80db01446498b1d0086099425c8051101a1ef440a87511926097c0df806d057e2c6c23d812323ce04f42f8815e80db0074590404380a200741298043192652c4590404384a6014412f81bf00da005415f85f90c7a309c314862d0086299c5708adf2c5a045404b833106310056028825f037e007418d8a79166607340ab84bd2c5a48dc04b8a27002a2c841378217018216742b28125117101b6028825f003a1c2c0368a7900e62b949128b1280e7007412f82c700de2cc40398081002501ce0da962a80df0b1c12f942f2126004c13182fb0efa2252036c49900a2097c0df870b057e1a042fc863d05b21eec613801310ba18b48ab859d122d01460df801d0e1605d415f805104a652c42fc820f00da086433d8b79093247740c282fb049e50bc0f081f10b3a249443d915680db58b407f8015189e03040f84051803a05d415f80512c121eec42e806f041e01cc0368c87035d01ce03788b1041d01be0e684c702ee045c10c81e124de12742ce88b50025014600e8175057e0c6c0df80050b3a01441b281cd098e05dc08b821924de127433d94130025014617f801d02ea0afc67b80c3058e07c2020c01d16421d4c5844029803e2cd2012c089166d007e0378088803b007418d8025001a011c100939505aa007c0aa84e7017a029c92782f50052) (q (ReplayFast.packedGroup 5 0x867998000803f07ec000401d8496000200bc22b000100560018e3c801b16ec00040059cf6000e001800d002a00141608284802b000c00b8015042200f403b40178006003414140058006005410d40039226091c00189131e1a00740028c350ee21e1400f82c705aa0b4400680150066017c10a91c907d205ec0748eeb082e58ec2f0845d004607ac218802f1f0e005c152824b00420604200845f17c1008607683c109a500764898003081d00160018913003e3eca001c2ad003e244c00a8003006617c401180051262005400f80310d9a000c012803300460b5402f82c71b5600ac00e85f1000a008477581ad002a007c01886cd0ee21de43e78003004a00cc011805f05aa0b1c6d5802b003a17c400280211dd6105c1d7802705a200340f58f1b2c22069404383a7077a10c43bb87b30e924134489841d1bca371401a81070b861dac1b1880108f60c1a010c3af002a00b40458020805b033c02a83c90135009e02f801f002a35dc6b78055040a04a47754005858e0b5416882b7000a012c2b68039013a06fc0cc82410319007616a82c7002a007c01886cd004a000c0198dab004600ac4898d71003a3724011801f05aa00546e980271dd6105c21081eb269a373a013c05f2a25007600a801f00621b343bc87cf004a00cc02f951325f1000e00a801f00621b343bc87cf058e0b541688913056e009401380330be2017c01b8f85004600ac01680210006015400e402d802a4be4002802d147100de00a8025003e00c436687790f9e244c1bf80031a35009e013803300be3fda019c00d0511009e00a801f0aca009a016d2f9009600e409a806b0caa063200ec01d013100ae3bc87cf07661a9c97c804b01e62d8c3568c08804b0034012805f0511009e0bd8efa804b007c7d8801f0b863b8a00fc913048e003421440179e5a3b146858fec801b005c0069147002a4f6200bc00d23a600348a38015042a086c48982a1002e08e413e8069007e09ec16a844901f64cec05085ef0586009a00bc239187e00fc05080f90302005c0b98716802f09cc03d400d805609f44898d21004a00b410582c705aa09ecab9933b0ed20094938823b002a289413c80171016003400f8eea805700b40128015042207f401585e30a7a0b0467994c2805700b414580ef004a005410881fb007a042c0d38011005500b600a821b12260094ab98015043609ec13e80252c6a4cec3b4844b122633440f487771096151c10a82390066174c03280032a2e2b243f491c8804b009413e827b005a00241f5402d804a0b5416882c704f609f415b800104c600b42b2802929ce00dc15385af06ee186201bc02504fa) (ReplayFast.packedGroup 4 0xc8a380150012000401e8007000a023c0118c3f069e0f82002c17f0007000c00082ad0435000e00a800900020de400d802c8003000400381e300020a2c10580070006023c51291470aca0d4c16380150012008c144826300520094013802b2676006413c400382fe000600a80090002086c10a82c7005e000c01c805d18f6578469f800d003a005c0198005004200fc179825b06aa0c4c20091fd1e3500160008215002a002400195e1043600e4006803318f600bc00591d3015e0f72000c015001200041c68913069208e442f931700590006002838d050e003cab6907123a6002c02682390a120f740008289006207348e7400f802a0024009802c800f001c0048014800f0b54b308391228e001c0088037001e034401a8210801f001c1c88011006615bc05e823902fe0ff4108801f0109001e1c885710ade451c00382432986003c38a86372b76024c98040078722451c003800f82fe003c1084007817a04e41df863703ae001a01ac023075a0a42007d5f50045001e0078035000d00a611d8028800f08ec0034001827e0002001c00329d100e611d8d64806f08d400040118022000201ac23b063d00ce95f8000806308ec808402f8006459a016c0031cd900ae1b98000804f49c40004025aae60002011c0032769)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35405 : (runProg 6 (evenMask 217) (s35405,get4 s35405 0) p35405).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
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
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z739 := (m.upC 14 0 [6, 46] (by decide))
  have Z741 := (m.lowC 14 0 [15, 12, 10, 6, 30, 46] (by decide))
  have Z742 := (m.upC 14 1 [15, 12] (by decide))
  have Z743 := (m.upC 14 1 [15, 10] (by decide))
  have Z744 := (m.upC 14 1 [15, 6] (by decide))
  have Z745 := (m.upC 14 1 [15, 30] (by decide))
  have Z747 := (m.upC 14 1 [12, 10] (by decide))
  have Z748 := (m.upC 14 1 [12, 6] (by decide))
  have Z749 := (m.upC 14 1 [12, 30] (by decide))
  have Z750 := (m.upC 14 1 [12, 46] (by decide))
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
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1330 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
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
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2353 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2371 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2400 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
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
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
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
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4321 := (m.poolC true [22, 28] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4585 := (m.poolC true [35, 61] [16] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [22, 26, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [22, 44, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5919 := (m.poolC false [34] [30, 46] 1 0 (by decide))
  have Z5931 := (m.poolC false [40] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 36] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6326 := (m.poolC false [20, 40] [30] 1 0 (by decide))
  have Z6327 := (m.poolC false [20, 40] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6379 := (m.poolC false [23, 40] [46] 0 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6431 := (m.poolC false [24, 43] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6462 := (m.poolC false [27, 36] [30] 1 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 40] [30] 1 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 57] [30] 1 0 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6666 := (m.poolC false [40, 53] [30] 1 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6693 := (m.poolC false [45, 53] [30] 0 0 (by decide))
  have Z6694 := (m.poolC false [45, 53] [30] 1 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [18, 43, 45] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 40, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 43, 45] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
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
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h40 h44 h56 h70 h76 h82 h84 h86 h88 h90 h94 h100 h102 h108 h120
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s35405 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3688,(R Z7829 u40 40),(R u1 Z3 1)⟩,⟨(R u84 Z952 84),(R Z4959 u76 76),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2110,(R Z5807 u102 102),Z2110,Z2110⟩,⟨(R Z2989 u26 26),(R Z7124 u94 94),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3879,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R u90 Z1330 90),(R Z5117 u100 100),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2339,(R Z6230 u82 82),Z2339,Z2339⟩,⟨(R u63 Z3139 63),(R (R (R Z7278 u44 44) u82 82) u108 108),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z460,(R Z4432 u100 100),Z460,Z460⟩,⟨(R (R Z1521 u22 22) u26 26),Z5459,(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u49 Z2515 49),Z6546,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3268 63),(R (R Z7550 u40 40) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u70 Z712 70),Z4753,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5662,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),(R Z6754 u82 82),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3505,(R Z7721 u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3737,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z1045 u22 22),(R Z4995 u76 76),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2145,Z5931,Z2145,Z2145⟩,⟨(R u90 Z3009 90),(R (R Z7164 u44 44) u108 108),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R (R u70 Z295 70) u102 102),(R Z4012 u100 100),(R (R u70 Z295 70) u102 102),(R (R u70 Z295 70) u102 102)⟩,⟨Z1369,Z5144,Z1369,Z1369⟩,⟨Z2358,Z6346,Z2358,Z2358⟩,⟨Z3194,(R (R Z7357 u44 44) u108 108),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z518 15),(R Z4520 u102 102),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,(R Z5479 u102 102),Z1629,Z1629⟩,⟨(R u113 Z2538 113),Z6606,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3320,(R (R Z7592 u44 44) u108 108),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z745 79),Z4812,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1913,Z5707,Z1913,Z1913⟩,⟨(R u86 Z2788 86),(R Z6818 u94 94),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3575,(R (R (R Z7749 u40 40) u44 44) u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3773,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1141,(R (R Z5020 u76 76) u100 100),Z1141,Z1141⟩,⟨Z2181,(R (R Z6011 u44 44) u108 108),Z2181,Z2181⟩,⟨(R u127 Z3063 127),(R (R Z7212 u82 82) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z353,(R Z4092 u76 76),Z353,Z353⟩,⟨(R (R Z1416 u20 20) u26 26),Z5173,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨Z2381,(R Z6391 u88 88),Z2381,Z2381⟩,⟨Z3224,(R Z7473 u40 40),Z3224,Z3224⟩⟩,⟨⟨(R Z590 u44 44),(R Z4560 u100 100),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5598 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2572 113),(R (R Z6655 u44 44) u108 108),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3399,(R Z7653 u40 40),Z3399,Z3399⟩⟩,⟨⟨(R u15 Z765 15),Z4857,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1990,Z5731,Z1990,Z1990⟩,⟨(R u56 Z2863 56),(R Z6849 u40 40),(R u56 Z2863 56),(R u56 Z2863 56)⟩,⟨Z3618,Z7768,Z3618,Z3618⟩⟩⟩,⟨⟨⟨Z141,Z3849,Z141,Z141⟩,⟨(R (R Z1203 u20 20) u22 22),(R Z5052 u76 76),(R (R Z1203 u20 20) u22 22),(R (R Z1203 u20 20) u22 22)⟩,⟨(R Z2236 u108 108),Z6162,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3108,(R (R Z7250 u40 40) u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u1 Z414 1),Z4184,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1468,Z5438,Z1468,Z1468⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z6476 u44 44) u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3249 127),(R (R Z7524 u40 40) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z660 79),Z4694,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1785,(R Z5623 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2636 113),Z6694,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3456,(R Z7693 u94 94),Z3456,Z3456⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z4903,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2065,(R Z5769 u100 100),Z2065,Z2065⟩,⟨(R u113 Z2946 113),(R (R Z6876 u44 44) u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3653,(R (R (R Z7798 u40 40) u44 44) u108 108),Z3653,Z3653⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3703,(R (R Z7833 u44 44) u108 108),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),(R Z4964 u76 76),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z2116,(R Z5816 u102 102),Z2116,Z2116⟩,⟨Z2994,Z7133,Z2994,Z2994⟩⟩,⟨⟨(R u65 Z232 65),Z3883,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R (R u90 (R Z1339 u82 82) 90) u94 94),Z5125,(R (R u90 (R Z1339 u82 82) 90) u94 94),(R (R u90 (R Z1339 u82 82) 90) u94 94)⟩,⟨Z2345,(R (R Z6275 u44 44) u108 108),Z2345,Z2345⟩,⟨(R u127 Z3153 127),(R (R (R Z7286 u44 44) u82 82) u108 108),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z483 u26 26),Z4464,(R Z483 u26 26),(R Z483 u26 26)⟩,⟨Z1553,(R (R Z5464 u100 100) u102 102),Z1553,Z1553⟩,⟨(R u113 Z2526 113),Z6555,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u56 Z3272 56) 63),(R (R (R Z7557 u44 44) u88 88) u108 108),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4759 u102 102),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1871,(R Z5670 u100 100),Z1871,Z1871⟩,⟨(R u113 Z2739 113),(R Z6762 u82 82),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3522,(R (R (R Z7726 u44 44) u94 94) u108 108),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z35,Z3746,Z35,Z35⟩,⟨(R u86 Z1052 86),(R (R Z5002 u76 76) u100 100),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2155,Z5959,Z2155,Z2155⟩,⟨Z3018,Z7169,Z3018,Z3018⟩⟩,⟨⟨(R u15 Z308 15),Z4030,(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1381,(R Z5150 u100 100),Z1381,Z1381⟩,⟨Z2362,(R Z6363 u88 88),Z2362,Z2362⟩,⟨Z3198,(R (R Z7388 u44 44) u108 108),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z550 79),Z4527,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R (R Z1654 u88 88) u94 94),Z5488,(R (R Z1654 u88 88) u94 94),(R (R Z1654 u88 88) u94 94)⟩,⟨(R u49 Z2543 49),Z6622,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3325,(R (R (R Z7613 u40 40) u44 44) u108 108),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z750 79),Z4832,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1922 u102 102),(R Z5712 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u63 (R u56 Z2808 56) 63),(R (R Z6832 u40 40) u94 94),(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3589,(R (R Z7754 u44 44) u108 108),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3813,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1154,(R (R Z5024 u76 76) u102 102),Z1154,Z1154⟩,⟨(R Z2185 u108 108),Z6022,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3075,(R (R Z7227 u82 82) u94 94),Z3075,Z3075⟩⟩,⟨⟨(R (R Z377 u6 6) u40 40),(R Z4114 u76 76),(R (R Z377 u6 6) u40 40),(R (R Z377 u6 6) u40 40)⟩,⟨(R u90 Z1424 90),Z5179,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨Z2390,(R Z6422 u40 40),Z2390,Z2390⟩,⟨(R Z3228 u94 94),(R (R Z7494 u40 40) u88 88),(R Z3228 u94 94),(R Z3228 u94 94)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4576 u100 100),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1725,Z5604,Z1725,Z1725⟩,⟨Z2594,Z6666,Z2594,Z2594⟩,⟨Z3418,Z7665,Z3418,Z3418⟩⟩,⟨⟨(R u79 Z786 79),(R Z4863 u100 100),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z2004,Z5736,Z2004,Z2004⟩,⟨(R u56 Z2881 56),(R Z6856 u40 40),(R u56 Z2881 56),(R u56 Z2881 56)⟩,⟨Z3633,(R (R (R Z7777 u40 40) u44 44) u108 108),Z3633,Z3633⟩⟩⟩,⟨⟨⟨Z156,Z3861,Z156,Z156⟩,⟨(R Z1259 u26 26),Z5090,(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2241,(R Z6182 u82 82),Z2241,Z2241⟩,⟨(R Z3118 u108 108),(R Z7255 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u1 Z426 1),Z4323,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1490,Z5443,Z1490,Z1490⟩,⟨(R (R Z2475 u40 40) u44 44),(R Z6494 u94 94),(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨(R u127 Z3253 127),(R Z7529 u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z690,(R Z4738 u76 76),Z690,Z690⟩,⟨Z1789,Z5636,Z1789,Z1789⟩,⟨(R u56 Z2658 56),(R Z6731 u82 82),(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3463,(R (R (R Z7700 u44 44) u94 94) u108 108),Z3463,Z3463⟩⟩,⟨⟨(R (R Z887 u20 20) u22 22),(R Z4910 u76 76),(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R (R Z2080 u102 102) u120 120),(R Z5777 u100 100),(R (R Z2080 u102 102) u120 120),(R (R Z2080 u102 102) u120 120)⟩,⟨(R u113 Z2955 113),(R (R Z7039 u82 82) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3661,(R (R Z7808 u44 44) u108 108),Z3661,Z3661⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3716,Z7839,(R u65 Z22 65)⟩,⟨(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R Z4982 u76 76) u102 102),(R (R u84 (R Z1017 u82 82) 84) u88 88),(R (R u84 (R Z1017 u82 82) 84) u88 88)⟩,⟨Z2133,Z5846,Z2133,Z2133⟩,⟨(R u90 Z3001 90),(R (R Z7147 u44 44) u108 108),(R u90 Z3001 90),(R u90 Z3001 90)⟩⟩,⟨⟨(R u65 Z239 65),(R Z3974 u76 76),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1345,Z5131,Z1345,Z1345⟩,⟨Z2350,Z6311,Z2350,Z2350⟩,⟨(R u127 Z3164 127),(R (R Z7309 u88 88) u94 94),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z492,(R Z4478 u102 102),Z492,Z492⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5469 u100 100),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2530 113),Z6570,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3293 127),(R Z7561 u88 88),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4802,(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1879,(R Z5676 u102 102),Z1879,Z1879⟩,⟨Z2750,(R (R Z6795 u88 88) u94 94),Z2750,Z2750⟩,⟨Z3545,(R (R Z7736 u44 44) u108 108),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3759,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u86 Z1059 86),(R Z5010 u76 76),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2167,Z5978,Z2167,Z2167⟩,⟨(R u127 Z3045 127),(R (R (R Z7197 u44 44) u82 82) u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z331 79),(R Z4062 u76 76),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1390,(R Z5156 u100 100),Z1390,Z1390⟩,⟨Z2366,(R Z6371 u88 88),Z2366,Z2366⟩,⟨Z3203,(R Z7412 u94 94),Z3203,Z3203⟩⟩,⟨⟨(R u79 Z557 79),Z4536,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1659,Z5497,Z1659,Z1659⟩,⟨(R u49 Z2547 49),(R (R (R Z6634 u40 40) u44 44) u108 108),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3352,(R (R Z7636 u40 40) u94 94),Z3352,Z3352⟩⟩,⟨⟨(R u79 Z757 79),(R Z4839 u100 100),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1932,(R Z5717 u102 102),Z1932,Z1932⟩,⟨(R u63 Z2826 63),Z6840,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3596,(R (R Z7760 u44 44) u108 108),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3828,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1177 u88 88),(R Z5034 u76 76),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2189,(R Z6114 u88 88),Z2189,Z2189⟩,⟨Z3093,(R Z7237 u82 82),Z3093,Z3093⟩⟩,⟨⟨(R u70 Z383 70),Z4142,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨(R u90 (R u84 Z1431 84) 90),Z5188,(R u90 (R u84 Z1431 84) 90),(R u90 (R u84 Z1431 84) 90)⟩,⟨(R Z2398 u102 102),Z6438,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u63 Z3235 63),(R (R Z7512 u88 88) u94 94),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4588 u100 100),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1737,(R Z5611 u100 100),Z1737,Z1737⟩,⟨(R u113 Z2621 113),(R (R Z6675 u44 44) u108 108),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3434,(R (R Z7678 u44 44) u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u79 Z793 79),(R Z4868 u102 102),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z2010,Z5748,Z2010,Z2010⟩,⟨(R u56 (R Z2885 u40 40) 56),(R (R (R Z6864 u40 40) u44 44) u108 108),(R u56 (R Z2885 u40 40) 56),(R u56 (R Z2885 u40 40) 56)⟩,⟨Z3641,(R (R Z7782 u44 44) u108 108),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3866,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u90 Z1265 90),Z5094,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2318,(R Z6202 u82 82),Z2318,Z2318⟩,⟨(R Z3122 u108 108),(R (R Z7265 u40 40) u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4334 u102 102),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R Z1495 u94 94),Z5450,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2494,(R Z6510 u94 94),Z2494,Z2494⟩,⟨(R u127 Z3259 127),(R (R Z7539 u40 40) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R Z695 u6 6),(R (R Z4742 u76 76) u102 102),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨(R Z1812 u100 100),Z5649,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u84 Z2688 84),(R Z6741 u40 40),(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3488,(R Z7710 u94 94),Z3488,Z3488⟩⟩,⟨⟨Z934,(R Z4917 u76 76),Z934,Z934⟩,⟨Z2084,(R Z5785 u100 100),Z2084,Z2084⟩,⟨Z2965,(R Z7086 u88 88),Z2965,Z2965⟩,⟨Z3672,(R (R (R Z7818 u40 40) u44 44) u108 108),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3722,(R (R Z7846 u44 44) u108 108),(R u65 Z26 65)⟩,⟨(R (R u84 Z1021 84) u88 88),(R Z4990 u76 76),(R (R u84 Z1021 84) u88 88),(R (R u84 Z1021 84) u88 88)⟩,⟨Z2141,Z5862,Z2141,Z2141⟩,⟨Z3005,(R (R Z7158 u44 44) u108 108),Z3005,Z3005⟩⟩,⟨⟨(R u70 Z284 70),Z3998,(R u70 Z284 70),(R u70 Z284 70)⟩,⟨Z1363,(R Z5139 u102 102),Z1363,Z1363⟩,⟨Z2354,Z6326,Z2354,Z2354⟩,⟨Z3177,(R (R Z7338 u44 44) u108 108),Z3177,Z3177⟩⟩,⟨⟨(R u90 Z505 90),(R Z4514 u100 100),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5474 u102 102),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2534 113),Z6586,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3300 127),(R Z7566 u88 88),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4807,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1894,Z5691,Z1894,Z1894⟩,⟨Z2761,Z6808,Z2761,Z2761⟩,⟨Z3559,(R Z7741 u40 40),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3763,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R Z5015 u76 76) u100 100),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u94 94)⟩,⟨Z2171,Z5998,Z2171,Z2171⟩,⟨(R u127 Z3056 127),(R (R Z7206 u82 82) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z341 79),(R Z4080 u76 76),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1400,(R Z5160 u102 102),Z1400,Z1400⟩,⟨Z2375,(R Z6379 u88 88),Z2375,Z2375⟩,⟨Z3214,(R Z7446 u40 40),Z3214,Z3214⟩⟩,⟨⟨Z586,Z4548,Z586,Z586⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5508,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u49 Z2551 49),(R Z6642 u40 40),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3392,(R (R Z7647 u44 44) u108 108),Z3392,Z3392⟩⟩,⟨⟨(R u15 Z761 15),(R Z4850 u102 102),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R Z1948 u6 6) u40 40),(R Z5721 u102 102),(R (R Z1948 u6 6) u40 40),(R (R Z1948 u6 6) u40 40)⟩,⟨(R u127 Z2850 127),Z6844,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3614,Z7764,Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3832,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1190,(R Z5040 u76 76),Z1190,Z1190⟩,⟨(R Z2212 u44 44),(R Z6143 u40 40),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z3097 u44 44),(R (R Z7244 u82 82) u94 94),(R Z3097 u44 44),(R Z3097 u44 44)⟩⟩,⟨⟨(R u70 Z394 70),(R Z4153 u102 102),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1452,(R Z5433 u100 100),Z1452,Z1452⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z6466 u40 40),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3241 63),(R (R Z7520 u88 88) u94 94),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u79 Z656 79),Z4634,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R Z1762 u100 100),(R Z5618 u102 102),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2632 113),(R (R Z6683 u44 44) u108 108),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3445,Z7683,Z3445,Z3445⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z4874 u102 102),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2025,(R (R Z5754 u100 100) u102 102),Z2025,Z2025⟩,⟨(R u49 Z2921 49),(R (R Z6869 u44 44) u108 108),(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3647,(R (R Z7790 u44 44) u108 108),Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z194,Z3875,Z194,Z194⟩,⟨Z1287,Z5100,Z1287,Z1287⟩,⟨Z2328,(R (R (R Z6215 u44 44) u82 82) u108 108),Z2328,Z2328⟩,⟨(R u63 Z3126 63),(R (R Z7272 u40 40) u82 82),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4362,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1503,(R Z5455 u102 102),Z1503,Z1503⟩,⟨(R Z2503 u108 108),Z6538,(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3264,(R (R Z7546 u40 40) u88 88),Z3264,Z3264⟩⟩,⟨⟨Z704,(R Z4746 u76 76),Z704,Z704⟩,⟨Z1821,Z5655,Z1821,Z1821⟩,⟨(R u49 Z2707 49),Z6747,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3495,(R (R Z7716 u40 40) u94 94),Z3495,Z3495⟩⟩,⟨⟨(R u84 Z948 84),(R Z4954 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z2105,(R Z5797 u102 102),Z2105,Z2105⟩,⟨Z2977,(R Z7092 u88 88),Z2977,Z2977⟩,⟨Z3682,(R (R (R Z7825 u40 40) u44 44) u108 108),Z3682,Z3682⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3697,(R Z7830 u40 40),(R u1 Z4 1)⟩,⟨(R u84 Z953 84),(R Z4960 u76 76),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2112,(R Z5810 u102 102),Z2112,Z2112⟩,⟨(R Z2990 u26 26),Z7129,(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3880,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u94 94),(R Z5118 u102 102),(R (R u90 (R Z1335 u82 82) 90) u94 94),(R (R u90 (R Z1335 u82 82) 90) u94 94)⟩,⟨Z2342,Z6255,Z2342,Z2342⟩,⟨(R u63 Z3140 63),(R (R (R Z7283 u44 44) u82 82) u108 108),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z470,(R Z4434 u102 102),Z470,Z470⟩,⟨(R (R Z1522 u22 22) u26 26),Z5460,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2518 49),Z6547,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 (R u56 Z3269 56) 63),(R (R Z7551 u40 40) u88 88),(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨(R u70 Z715 70),Z4756,(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R (R Z1840 u40 40) u44 44),(R (R Z5663 u100 100) u102 102),(R (R Z1840 u40 40) u44 44),(R (R Z1840 u40 40) u44 44)⟩,⟨(R u113 Z2732 113),(R Z6756 u82 82),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3506,(R (R (R Z7723 u44 44) u94 94) u108 108),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3738,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1046 u22 22),(R Z4997 u76 76),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2146,(R (R Z5935 u44 44) u108 108),Z2146,Z2146⟩,⟨(R u90 Z3010 90),(R (R Z7165 u44 44) u108 108),(R u90 Z3010 90),(R u90 Z3010 90)⟩⟩,⟨⟨Z300,(R Z4014 u102 102),Z300,Z300⟩,⟨Z1371,Z5146,Z1371,Z1371⟩,⟨Z2359,(R Z6350 u88 88),Z2359,Z2359⟩,⟨Z3195,(R (R (R Z7378 u40 40) u44 44) u108 108),Z3195,Z3195⟩⟩,⟨⟨(R u15 Z519 15),Z4522,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1630,(R Z5480 u102 102),Z1630,Z1630⟩,⟨(R u113 Z2540 113),Z6607,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3321,(R (R Z7600 u44 44) u108 108),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z747 79),Z4827,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R Z1918 u102 102),(R (R Z5708 u100 100) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u86 Z2797 86),(R Z6822 u40 40),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3578,(R Z7750 u40 40),Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z88,Z3774,Z88,Z88⟩,⟨Z1142,(R (R Z5021 u76 76) u102 102),Z1142,Z1142⟩,⟨Z2182,Z6014,Z2182,Z2182⟩,⟨Z3068,(R (R Z7214 u82 82) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z359,(R Z4100 u76 76),Z359,Z359⟩,⟨(R (R Z1420 u20 20) u26 26),Z5174,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨Z2384,(R Z6398 u88 88),Z2384,Z2384⟩,⟨(R Z3225 u94 94),(R (R Z7479 u44 44) u108 108),(R Z3225 u94 94),(R Z3225 u94 94)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4564 u100 100),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1712,(R Z5599 u102 102),Z1712,Z1712⟩,⟨(R u113 Z2573 113),Z6658,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3412,(R (R Z7655 u44 44) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u15 Z766 15),Z4858,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1998 u40 40),Z5732,(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨(R u56 Z2872 56),(R (R Z6851 u44 44) u108 108),(R u56 Z2872 56),(R u56 Z2872 56)⟩,⟨Z3619,(R Z7769 u40 40),Z3619,Z3619⟩⟩⟩,⟨⟨⟨Z146,Z3854,Z146,Z146⟩,⟨Z1235,(R Z5053 u76 76),Z1235,Z1235⟩,⟨(R Z2237 u108 108),(R Z6174 u82 82),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3110,(R (R (R Z7252 u44 44) u82 82) u108 108),Z3110,Z3110⟩⟩,⟨⟨(R u1 Z415 1),Z4318,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1469,Z5439,Z1469,Z1469⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6478,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3250 127),(R (R (R Z7526 u44 44) u88 88) u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z669,Z4714,Z669,Z669⟩,⟨Z1786,(R Z5624 u102 102),Z1786,Z1786⟩,⟨Z2645,Z6702,Z2645,Z2645⟩,⟨Z3458,(R Z7694 u94 94),Z3458,Z3458⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z4906 u76 76),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R (R Z2077 u100 100) u102 102) u120 120),(R Z5770 u100 100),(R (R (R Z2077 u100 100) u102 102) u120 120),(R (R (R Z2077 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2947 113),(R (R Z6877 u44 44) u108 108),(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3654,(R Z7799 u40 40),Z3654,Z3654⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3704,(R (R Z7834 u44 44) u108 108),(R u65 Z19 65)⟩,⟨(R u84 Z1005 84),(R Z4965 u76 76),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨Z2122,Z5822,Z2122,Z2122⟩,⟨(R u90 Z2995 90),Z7135,(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u65 Z233 65),Z3884,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u94 94),Z5127,(R (R u90 (R Z1340 u82 82) 90) u94 94),(R (R u90 (R Z1340 u82 82) 90) u94 94)⟩,⟨Z2347,(R Z6294 u88 88),Z2347,Z2347⟩,⟨(R u127 Z3154 127),(R Z7288 u82 82),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z484 u26 26),Z4470,(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5466 u100 100),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2527 113),Z6558,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 (R u56 Z3273 56) 63),(R (R (R Z7558 u44 44) u88 88) u108 108),(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4764,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1873,(R Z5671 u100 100),Z1873,Z1873⟩,⟨(R u113 Z2743 113),(R (R Z6774 u44 44) u108 108),(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3524,(R Z7728 u94 94),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3747,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u86 Z1053 86),(R (R Z5003 u76 76) u102 102),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2156,(R Z5962 u82 82),Z2156,Z2156⟩,⟨(R u63 Z3024 63),(R (R Z7181 u40 40) u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u15 Z309 15),Z4034,(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1382,(R Z5152 u100 100),Z1382,Z1382⟩,⟨Z2363,(R Z6366 u88 88),Z2363,Z2363⟩,⟨Z3199,(R (R Z7400 u88 88) u94 94),Z3199,Z3199⟩⟩,⟨⟨(R u79 Z551 79),Z4528,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1655 u94 94),Z5490,(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u49 Z2544 49),Z6626,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3326,(R (R Z7623 u44 44) u108 108),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z751 79),Z4836,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1923,(R Z5713 u100 100),Z1923,Z1923⟩,⟨(R u63 (R u56 Z2811 56) 63),(R (R (R Z6834 u44 44) u94 94) u108 108),(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3591,Z7755,Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3823,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1167,(R (R Z5025 u76 76) u102 102),Z1167,Z1167⟩,⟨(R Z2186 u108 108),Z6026,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3082,(R Z7228 u82 82),Z3082,Z3082⟩⟩,⟨⟨(R Z378 u40 40),(R Z4116 u76 76),(R Z378 u40 40),(R Z378 u40 40)⟩,⟨(R u84 Z1425 84),Z5181,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2393,(R Z6423 u40 40),Z2393,Z2393⟩,⟨(R Z3229 u94 94),(R (R (R Z7496 u44 44) u88 88) u108 108),(R Z3229 u94 94),(R Z3229 u94 94)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4584 u100 100),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1734,Z5607,Z1734,Z1734⟩,⟨(R u49 Z2597 49),Z6667,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3420,(R (R (R Z7668 u40 40) u44 44) u108 108),Z3420,Z3420⟩⟩,⟨⟨(R u79 Z787 79),(R Z4864 u100 100),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z2006,Z5737,Z2006,Z2006⟩,⟨(R u56 (R Z2882 u40 40) 56),(R (R Z6858 u44 44) u108 108),(R u56 (R Z2882 u40 40) 56),(R u56 (R Z2882 u40 40) 56)⟩,⟨Z3635,(R Z7778 u40 40),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z159,Z3862,Z159,Z159⟩,⟨(R Z1260 u26 26),Z5091,(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2295,(R (R Z6190 u82 82) u94 94),Z2295,Z2295⟩,⟨Z3119,(R Z7256 u82 82),Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),Z4326,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1491,(R Z5444 u100 100),Z1491,Z1491⟩,⟨(R Z2477 u44 44),(R Z6495 u94 94),(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R u127 Z3254 127),(R Z7530 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R Z692 u6 6),(R Z4739 u76 76),(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1791,Z5637,Z1791,Z1791⟩,⟨(R u56 Z2664 56),(R Z6734 u88 88),(R u56 Z2664 56),(R u56 Z2664 56)⟩,⟨Z3464,(R (R Z7705 u40 40) u94 94),Z3464,Z3464⟩⟩,⟨⟨(R (R Z888 u20 20) u26 26),(R (R Z4911 u76 76) u100 100),(R (R Z888 u20 20) u26 26),(R (R Z888 u20 20) u26 26)⟩,⟨(R (R Z2081 u100 100) u120 120),(R Z5778 u100 100),(R (R Z2081 u100 100) u120 120),(R (R Z2081 u100 100) u120 120)⟩,⟨(R u113 Z2956 113),(R Z7043 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3665,(R (R Z7809 u44 44) u108 108),Z3665,Z3665⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3718,(R (R Z7843 u44 44) u108 108),(R u65 Z23 65)⟩,⟨(R (R u84 (R Z1018 u82 82) 84) u88 88),(R Z4984 u76 76),(R (R u84 (R Z1018 u82 82) 84) u88 88),(R (R u84 (R Z1018 u82 82) 84) u88 88)⟩,⟨Z2134,Z5849,Z2134,Z2134⟩,⟨Z3002,Z7148,Z3002,Z3002⟩⟩,⟨⟨(R u70 Z275 70),Z3978,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1355,Z5134,Z1355,Z1355⟩,⟨Z2351,Z6314,Z2351,Z2351⟩,⟨(R u127 Z3165 127),(R (R Z7313 u40 40) u88 88),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u90 Z495 90),Z4482,(R u90 Z495 90),(R u90 Z495 90)⟩,⟨(R u127 (R u79 Z1589 79) 127),(R Z5471 u100 100),(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2531 113),Z6578,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3294 127),(R Z7562 u88 88),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4803 u100 100),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1880,(R Z5678 u102 102),Z1880,Z1880⟩,⟨Z2753,(R Z6796 u88 88),Z2753,Z2753⟩,⟨Z3547,Z7737,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3760,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1063,(R Z5011 u76 76),Z1063,Z1063⟩,⟨Z2168,Z5983,Z2168,Z2168⟩,⟨(R u127 Z3049 127),(R (R Z7203 u82 82) u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4072 u76 76),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1392,(R Z5157 u102 102),Z1392,Z1392⟩,⟨Z2367,(R (R Z6374 u40 40) u88 88),Z2367,Z2367⟩,⟨Z3208,(R Z7423 u94 94),Z3208,Z3208⟩⟩,⟨⟨(R Z562 u76 76),Z4538,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5501,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2548 49),(R (R (R Z6635 u40 40) u44 44) u108 108),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3355,(R (R (R Z7638 u44 44) u94 94) u108 108),Z3355,Z3355⟩⟩,⟨⟨Z758,(R Z4840 u102 102),Z758,Z758⟩,⟨Z1941,(R Z5718 u102 102),Z1941,Z1941⟩,⟨(R u127 Z2846 127),(R Z6841 u40 40),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3602,(R (R Z7761 u44 44) u108 108),Z3602,Z3602⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3829,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1179 u88 88),(R Z5035 u76 76),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2203,Z6130,Z2203,Z2203⟩,⟨(R Z3094 u44 44),(R (R Z7238 u82 82) u94 94),(R Z3094 u44 44),(R Z3094 u44 44)⟩⟩,⟨⟨Z386,Z4146,Z386,Z386⟩,⟨(R u90 Z1433 90),Z5189,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R Z2399 u102 102),Z6442,(R Z2399 u102 102),(R Z2399 u102 102)⟩,⟨(R u63 Z3237 63),(R (R (R Z7515 u40 40) u88 88) u94 94),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4594 u102 102),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R (R Z1759 u100 100) u102 102),(R Z5613 u100 100),(R (R Z1759 u100 100) u102 102),(R (R Z1759 u100 100) u102 102)⟩,⟨(R u113 Z2622 113),(R (R Z6678 u44 44) u108 108),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3436,(R (R Z7679 u44 44) u108 108),Z3436,Z3436⟩⟩,⟨⟨(R u79 Z794 79),(R Z4869 u102 102),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z2013,Z5749,Z2013,Z2013⟩,⟨Z2912,(R Z6865 u40 40),Z2912,Z2912⟩,⟨Z3642,(R (R Z7787 u44 44) u108 108),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u84 Z173 84),Z3868,(R u84 Z173 84),(R u84 Z173 84)⟩,⟨(R u90 Z1267 90),Z5095,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2319,(R (R Z6207 u40 40) u82 82),Z2319,Z2319⟩,⟨(R Z3123 u108 108),(R (R (R Z7267 u44 44) u82 82) u108 108),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),Z4342,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1496 u94 94),Z5452,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2495,(R (R (R Z6514 u44 44) u94 94) u108 108),Z2495,Z2495⟩,⟨(R u127 Z3260 127),(R (R (R Z7541 u44 44) u88 88) u108 108),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R Z696 u6 6),(R Z4743 u76 76),(R Z696 u6 6),(R Z696 u6 6)⟩,⟨(R Z1813 u100 100),Z5652,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2694 u100 100) u120 120),Z6742,(R (R Z2694 u100 100) u120 120),(R (R Z2694 u100 100) u120 120)⟩,⟨Z3489,(R (R (R (R Z7713 u40 40) u44 44) u94 94) u108 108),Z3489,Z3489⟩⟩,⟨⟨Z935,(R Z4919 u76 76),Z935,Z935⟩,⟨Z2086,(R Z5788 u100 100),Z2086,Z2086⟩,⟨Z2966,(R (R Z7088 u40 40) u88 88),Z2966,Z2966⟩,⟨Z3674,(R Z7820 u40 40),Z3674,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3724,(R (R Z7847 u44 44) u108 108),(R u65 Z27 65)⟩,⟨(R (R u84 (R Z1022 u82 82) 84) u88 88),(R Z4991 u76 76),(R (R u84 (R Z1022 u82 82) 84) u88 88),(R (R u84 (R Z1022 u82 82) 84) u88 88)⟩,⟨Z2142,Z5865,Z2142,Z2142⟩,⟨(R u90 Z3006 90),Z7159,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u86 (R u70 Z285 70) 86),Z4002,(R u86 (R u70 Z285 70) 86),(R u86 (R u70 Z285 70) 86)⟩,⟨Z1364,Z5140,Z1364,Z1364⟩,⟨Z2355,Z6327,Z2355,Z2355⟩,⟨Z3182,(R (R Z7346 u40 40) u94 94),Z3182,Z3182⟩⟩,⟨⟨(R Z507 u76 76),(R Z4516 u100 100),(R Z507 u76 76),(R Z507 u76 76)⟩,⟨Z1606,(R Z5475 u102 102),Z1606,Z1606⟩,⟨(R u113 Z2535 113),Z6594,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R Z3316 u120 120),(R (R Z7573 u44 44) u108 108),(R Z3316 u120 120),(R Z3316 u120 120)⟩⟩,⟨⟨(R u79 Z742 79),Z4808,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1896,Z5692,Z1896,Z1896⟩,⟨(R u56 Z2764 56),(R (R Z6813 u44 44) u108 108),(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3560,(R (R Z7743 u44 44) u108 108),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3764,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1129,(R (R Z5016 u76 76) u100 100),Z1129,Z1129⟩,⟨Z2172,Z6006,Z2172,Z2172⟩,⟨(R u127 Z3057 127),(R (R (R Z7208 u40 40) u82 82) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4084 u76 76) u100 100),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨Z1401,(R Z5161 u102 102),Z1401,Z1401⟩,⟨Z2377,(R (R (R Z6382 u44 44) u88 88) u108 108),Z2377,Z2377⟩,⟨Z3215,(R (R Z7448 u44 44) u108 108),Z3215,Z3215⟩⟩,⟨⟨(R Z587 u44 44),Z4552,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5588 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2568 113),(R Z6643 u40 40),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3394,Z7648,Z3394,Z3394⟩⟩,⟨⟨(R u15 Z762 15),Z4852,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R (R Z1950 u6 6) u40 40),(R Z5723 u102 102),(R (R Z1950 u6 6) u40 40),(R (R Z1950 u6 6) u40 40)⟩,⟨(R u127 Z2852 127),Z6845,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3615,Z7765,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3842,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u56 Z1191 56),(R Z5041 u76 76),(R u56 Z1191 56),(R u56 Z1191 56)⟩,⟨(R Z2214 u44 44),(R (R Z6150 u44 44) u108 108),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3099,(R (R Z7245 u82 82) u94 94),Z3099,Z3099⟩⟩,⟨⟨Z397,(R Z4154 u102 102),Z397,Z397⟩,⟨Z1464,(R Z5434 u102 102),Z1464,Z1464⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6467 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3244 63),(R (R Z7521 u88 88) u94 94),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R u79 Z657 79),Z4658,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R Z1763 u102 102),(R Z5619 u102 102),(R Z1763 u102 102),(R Z1763 u102 102)⟩,⟨(R u113 Z2633 113),(R (R Z6686 u44 44) u108 108),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3451,(R Z7689 u94 94),Z3451,Z3451⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z4875 u102 102),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2027,(R (R Z5757 u100 100) u102 102),Z2027,Z2027⟩,⟨(R u49 Z2932 49),Z6873,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3649,Z7791,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3876,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u90 Z1317 90),Z5101,(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨Z2329,(R Z6218 u82 82),Z2329,Z2329⟩,⟨(R u63 Z3127 63),(R (R (R (R Z7273 u40 40) u44 44) u82 82) u108 108),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4366,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1504,Z5456,Z1504,Z1504⟩,⟨Z2504,Z6539,Z2504,Z2504⟩,⟨(R u63 Z3265 63),(R (R (R (R Z7547 u40 40) u44 44) u88 88) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u70 Z706 70),(R Z4747 u76 76),(R u70 Z706 70),(R u70 Z706 70)⟩,⟨Z1822,Z5656,Z1822,Z1822⟩,⟨(R u49 Z2718 49),(R (R Z6750 u82 82) u88 88),(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3496,(R (R Z7717 u40 40) u94 94),Z3496,Z3496⟩⟩,⟨⟨(R u84 Z949 84),(R Z4955 u76 76),(R u84 Z949 84),(R u84 Z949 84)⟩,⟨Z2107,(R Z5798 u102 102),Z2107,Z2107⟩,⟨Z2979,(R (R Z7113 u44 44) u108 108),Z2979,Z2979⟩,⟨Z3683,(R (R (R Z7826 u40 40) u44 44) u108 108),Z3683,Z3683⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3699,(R Z7831 u40 40),(R u1 Z5 1)⟩,⟨Z960,(R Z4961 u76 76),Z960,Z960⟩,⟨Z2113,(R Z5812 u102 102),Z2113,Z2113⟩,⟨(R Z2991 u26 26),Z7131,(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3881,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u94 94),Z5120,(R (R u90 (R Z1336 u82 82) 90) u94 94),(R (R u90 (R Z1336 u82 82) 90) u94 94)⟩,⟨Z2343,Z6271,Z2343,Z2343⟩,⟨(R u127 Z3151 127),(R (R (R Z7284 u44 44) u82 82) u108 108),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z472,Z4438,Z472,Z472⟩,⟨(R (R Z1525 u22 22) u26 26),Z5462,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2524 49),(R (R Z6550 u44 44) u108 108),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3270 63),(R (R (R Z7552 u44 44) u88 88) u108 108),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R Z720 u94 94),Z4757,(R Z720 u94 94),(R Z720 u94 94)⟩,⟨(R (R Z1843 u40 40) u44 44),(R Z5665 u100 100),(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2733 113),(R (R Z6757 u40 40) u82 82),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3517,(R (R (R Z7724 u44 44) u94 94) u108 108),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3739,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1048 u22 22),(R Z5000 u76 76),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2153,Z5943,Z2153,Z2153⟩,⟨(R u90 Z3011 90),(R (R Z7166 u44 44) u108 108),(R u90 Z3011 90),(R u90 Z3011 90)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4015 u102 102),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1375,Z5147,Z1375,Z1375⟩,⟨Z2360,(R (R Z6358 u88 88) u94 94),Z2360,Z2360⟩,⟨Z3196,(R Z7379 u40 40),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z525 15),Z4524,(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1631,Z5481,Z1631,Z1631⟩,⟨Z2541,(R (R Z6610 u44 44) u108 108),Z2541,Z2541⟩,⟨Z3322,(R (R Z7607 u44 44) u108 108),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z748 79),(R Z4828 u100 100),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R Z1919 u102 102),(R Z5709 u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R (R Z2800 u102 102) u120 120),(R (R Z6824 u44 44) u108 108),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3579,(R Z7751 u40 40),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3794,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1151,(R (R Z5022 u76 76) u102 102),Z1151,Z1151⟩,⟨(R Z2183 u108 108),Z6015,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3071,(R (R Z7220 u40 40) u82 82),Z3071,Z3071⟩⟩,⟨⟨(R (R Z375 u6 6) u40 40),(R Z4104 u76 76),(R (R Z375 u6 6) u40 40),(R (R Z375 u6 6) u40 40)⟩,⟨(R u90 Z1421 90),Z5176,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨Z2386,Z6410,Z2386,Z2386⟩,⟨(R Z3226 u94 94),(R (R Z7481 u44 44) u108 108),(R Z3226 u94 94),(R Z3226 u94 94)⟩⟩,⟨⟨Z618,(R Z4568 u100 100),Z618,Z618⟩,⟨Z1723,Z5601,Z1723,Z1723⟩,⟨(R u113 Z2575 113),Z6659,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3413,(R (R Z7662 u44 44) u108 108),Z3413,Z3413⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z4859 u100 100) u102 102),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨(R Z2001 u40 40),Z5733,(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u56 Z2874 56),Z6852,(R u56 Z2874 56),(R u56 Z2874 56)⟩,⟨Z3620,(R (R Z7771 u44 44) u108 108),Z3620,Z3620⟩⟩⟩,⟨⟨⟨Z150,Z3858,Z150,Z150⟩,⟨(R Z1256 u26 26),(R Z5056 u76 76),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R Z2238 u108 108),(R (R Z6178 u82 82) u88 88),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3112,(R Z7253 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z420 1),Z4321,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1470,Z5441,Z1470,Z1470⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6482,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3251 127),(R Z7527 u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z671,(R Z4733 u76 76),Z671,Z671⟩,⟨Z1787,Z5632,Z1787,Z1787⟩,⟨Z2647,Z6706,Z2647,Z2647⟩,⟨Z3460,(R Z7695 u94 94),Z3460,Z3460⟩⟩,⟨⟨(R (R (R Z885 u20 20) u22 22) u26 26),(R Z4908 u76 76),(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R (R Z2078 u100 100) u102 102),(R Z5772 u100 100),(R (R Z2078 u100 100) u102 102),(R (R Z2078 u100 100) u102 102)⟩,⟨(R u113 Z2952 113),Z6878,(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3656,(R Z7801 u40 40),Z3656,Z3656⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3706,(R (R Z7835 u44 44) u108 108),(R u65 Z20 65)⟩,⟨(R u84 Z1006 84),(R Z4980 u76 76),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨Z2130,Z5827,Z2130,Z2130⟩,⟨Z2997,Z7136,Z2997,Z2997⟩⟩,⟨⟨(R u65 Z237 65),Z3885,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1341,(R Z5128 u100 100),Z1341,Z1341⟩,⟨Z2348,(R Z6295 u88 88),Z2348,Z2348⟩,⟨(R u127 Z3162 127),(R Z7290 u82 82),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z485 u26 26),Z4472,(R Z485 u26 26),(R Z485 u26 26)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5467 u100 100),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2528 113),Z6562,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3274 63),(R (R (R Z7559 u44 44) u88 88) u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4800,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1874,(R Z5673 u102 102),Z1874,Z1874⟩,⟨(R u113 Z2744 113),Z6783,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3536,(R Z7730 u94 94),Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3756,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u86 Z1057 86),(R Z5005 u76 76),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R Z2159 u44 44),Z5970,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u63 Z3025 63),(R (R (R Z7183 u44 44) u82 82) u108 108),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u15 Z320 15),Z4042,(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1388,(R Z5153 u100 100),Z1388,Z1388⟩,⟨Z2364,(R Z6367 u88 88),Z2364,Z2364⟩,⟨Z3200,(R (R Z7404 u40 40) u88 88),Z3200,Z3200⟩⟩,⟨⟨(R u79 Z555 79),Z4530,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R Z1656 u88 88) u94 94),Z5492,(R (R Z1656 u88 88) u94 94),(R (R Z1656 u88 88) u94 94)⟩,⟨(R u49 Z2545 49),(R Z6630 u40 40),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3328,(R (R Z7625 u44 44) u108 108),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z752 79),Z4837,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1929,(R Z5715 u100 100),Z1929,Z1929⟩,⟨(R u63 (R u56 Z2814 56) 63),(R Z6837 u94 94),(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3593,Z7758,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3826,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1168,(R (R Z5027 u76 76) u102 102),Z1168,Z1168⟩,⟨Z2187,(R Z6102 u82 82),Z2187,Z2187⟩,⟨Z3086,(R Z7229 u82 82),Z3086,Z3086⟩⟩,⟨⟨(R (R Z379 u6 6) u40 40),Z4130,(R (R Z379 u6 6) u40 40),(R (R Z379 u6 6) u40 40)⟩,⟨Z1427,Z5183,Z1427,Z1427⟩,⟨(R Z2395 u102 102),(R (R Z6430 u44 44) u108 108),(R Z2395 u102 102),(R Z2395 u102 102)⟩,⟨(R u63 Z3233 63),(R Z7502 u88 88),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4585 u100 100),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1735,(R (R Z5608 u100 100) u102 102),Z1735,Z1735⟩,⟨(R u49 Z2598 49),Z6670,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3432,(R Z7670 u40 40),Z3432,Z3432⟩⟩,⟨⟨(R u79 Z788 79),(R Z4866 u100 100),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨(R u56 (R Z2883 u40 40) 56),Z6859,(R u56 (R Z2883 u40 40) 56),(R u56 (R Z2883 u40 40) 56)⟩,⟨Z3637,(R Z7779 u40 40),Z3637,Z3637⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3863,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u90 Z1262 90),(R Z5092 u100 100),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2300,(R Z6194 u82 82),Z2300,Z2300⟩,⟨(R Z3120 u108 108),(R (R (R Z7260 u44 44) u82 82) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4328,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1493,(R Z5445 u102 102),Z1493,Z1493⟩,⟨(R Z2478 u40 40),(R Z6498 u94 94),(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u127 Z3256 127),(R (R Z7532 u40 40) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R Z693 u6 6),(R Z4740 u76 76),(R Z693 u6 6),(R Z693 u6 6)⟩,⟨Z1808,Z5642,Z1808,Z1808⟩,⟨(R Z2671 u20 20),Z6738,(R Z2671 u20 20),(R Z2671 u20 20)⟩,⟨Z3465,(R (R (R Z7707 u44 44) u94 94) u108 108),Z3465,Z3465⟩⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R (R Z4912 u76 76) u102 102),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R (R (R Z2082 u100 100) u102 102) u120 120),(R Z5782 u100 100),(R (R (R Z2082 u100 100) u102 102) u120 120),(R (R (R Z2082 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2958 113),(R (R (R Z7048 u44 44) u82 82) u108 108),(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3668,(R (R Z7810 u44 44) u108 108),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3719,(R (R Z7844 u44 44) u108 108),(R u65 Z24 65)⟩,⟨(R (R u84 (R Z1019 u82 82) 84) u88 88),(R Z4985 u76 76),(R (R u84 (R Z1019 u82 82) 84) u88 88),(R (R u84 (R Z1019 u82 82) 84) u88 88)⟩,⟨Z2135,Z5852,Z2135,Z2135⟩,⟨Z3003,Z7150,Z3003,Z3003⟩⟩,⟨⟨(R u86 (R u70 Z276 70) 86),Z3990,(R u86 (R u70 Z276 70) 86),(R u86 (R u70 Z276 70) 86)⟩,⟨Z1356,Z5136,Z1356,Z1356⟩,⟨Z2352,(R Z6322 u40 40),Z2352,Z2352⟩,⟨(R u127 Z3166 127),(R (R (R Z7315 u44 44) u88 88) u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4498,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5472 u100 100),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2532 113),(R (R Z6582 u44 44) u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3296 127),(R Z7563 u88 88),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨(R u15 Z737 15),(R Z4804 u102 102),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z1892,(R Z5679 u102 102),Z1892,Z1892⟩,⟨(R u56 Z2755 56),(R (R (R Z6801 u44 44) u88 88) u108 108),(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3553,Z7738,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3761,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1075,(R (R (R Z5012 u76 76) u100 100) u102 102),Z1075,Z1075⟩,⟨Z2169,Z5990,Z2169,Z2169⟩,⟨(R u127 Z3050 127),(R (R (R Z7204 u82 82) u88 88) u94 94),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u79 Z335 79),(R Z4074 u76 76),(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1393,(R Z5158 u102 102),Z1393,Z1393⟩,⟨Z2368,(R (R Z6375 u40 40) u88 88),Z2368,Z2368⟩,⟨Z3209,(R (R Z7429 u44 44) u108 108),Z3209,Z3209⟩⟩,⟨⟨Z576,Z4540,Z576,Z576⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5504,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 Z2549 49),(R (R (R Z6636 u40 40) u44 44) u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3357,Z7644,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z759 15),Z4848,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1945 u40 40),(R Z5719 u102 102),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u127 Z2847 127),Z6842,(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3604,(R (R Z7762 u44 44) u108 108),Z3604,Z3604⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3830,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1180 u88 88),(R Z5036 u76 76),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2204,Z6134,Z2204,Z2204⟩,⟨(R Z3095 u44 44),(R (R (R Z7241 u40 40) u82 82) u94 94),(R Z3095 u44 44),(R Z3095 u44 44)⟩⟩,⟨⟨(R u70 Z390 70),Z4148,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨(R u90 (R u84 Z1435 84) 90),Z5192,(R u90 (R u84 Z1435 84) 90),(R u90 (R u84 Z1435 84) 90)⟩,⟨(R Z2400 u102 102),Z6454,(R Z2400 u102 102),(R Z2400 u102 102)⟩,⟨(R u63 Z3238 63),(R (R (R (R Z7517 u44 44) u88 88) u94 94) u108 108),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4606 u102 102),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R (R Z1760 u100 100) u102 102),(R Z5615 u100 100),(R (R Z1760 u100 100) u102 102),(R (R Z1760 u100 100) u102 102)⟩,⟨(R u113 Z2623 113),(R (R Z6679 u44 44) u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3437,(R (R Z7680 u44 44) u108 108),Z3437,Z3437⟩⟩,⟨⟨(R Z810 u76 76),(R Z4870 u102 102),(R Z810 u76 76),(R Z810 u76 76)⟩,⟨Z2015,Z5752,Z2015,Z2015⟩,⟨(R u49 Z2914 49),(R Z6866 u40 40),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3644,(R (R Z7788 u44 44) u108 108),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3873,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u90 Z1268 90),Z5096,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2326,(R Z6210 u82 82),Z2326,Z2326⟩,⟨Z3124,(R Z7268 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),Z4350,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1497 u94 94),Z5453,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R Z2501 u108 108),(R Z6522 u94 94),(R Z2501 u108 108),(R Z2501 u108 108)⟩,⟨(R u127 Z3261 127),(R Z7542 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R Z697 u6 6),(R Z4744 u76 76),(R Z697 u6 6),(R Z697 u6 6)⟩,⟨(R Z1814 u100 100),(R Z5653 u100 100),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2700,(R (R Z6743 u44 44) u108 108),Z2700,Z2700⟩,⟨Z3491,(R (R Z7714 u40 40) u94 94),Z3491,Z3491⟩⟩,⟨⟨(R Z940 u20 20),(R Z4920 u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z2087,(R Z5789 u102 102),Z2087,Z2087⟩,⟨Z2968,(R (R (R Z7090 u44 44) u88 88) u108 108),Z2968,Z2968⟩,⟨Z3677,(R (R (R Z7823 u40 40) u44 44) u108 108),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3733,(R (R Z7848 u44 44) u108 108),(R u65 Z28 65)⟩,⟨Z1023,(R (R Z4992 u76 76) u100 100),Z1023,Z1023⟩,⟨Z2143,Z5871,Z2143,Z2143⟩,⟨(R u90 Z3007 90),Z7162,(R u90 Z3007 90),(R u90 Z3007 90)⟩⟩,⟨⟨(R u86 (R u70 Z287 70) 86),Z4006,(R u86 (R u70 Z287 70) 86),(R u86 (R u70 Z287 70) 86)⟩,⟨Z1366,Z5141,Z1366,Z1366⟩,⟨Z2356,(R (R Z6330 u44 44) u108 108),Z2356,Z2356⟩,⟨Z3185,(R (R (R Z7348 u44 44) u94 94) u108 108),Z3185,Z3185⟩⟩,⟨⟨Z512,(R Z4518 u102 102),Z512,Z512⟩,⟨Z1617,(R Z5476 u102 102),Z1617,Z1617⟩,⟨(R u113 Z2536 113),Z6598,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3317,(R (R Z7581 u40 40) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z743 79),Z4809,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1897,Z5700,Z1897,Z1897⟩,⟨(R u56 Z2767 56),Z6814,(R u56 Z2767 56),(R u56 Z2767 56)⟩,⟨Z3561,Z7744,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3765,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1130,(R (R Z5017 u76 76) u100 100),Z1130,Z1130⟩,⟨Z2179,Z6007,Z2179,Z2179⟩,⟨(R u127 Z3061 127),(R (R (R (R Z7210 u44 44) u82 82) u88 88) u108 108),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4086 u76 76) u102 102),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1404,(R Z5163 u102 102),Z1404,Z1404⟩,⟨Z2378,(R (R (R Z6383 u44 44) u88 88) u108 108),Z2378,Z2378⟩,⟨Z3217,(R (R (R Z7469 u40 40) u44 44) u108 108),Z3217,Z3217⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4554 u100 100) u102 102),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5589 u102 102),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2569 113),(R Z6650 u40 40),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3395,Z7650,Z3395,Z3395⟩⟩,⟨⟨(R u15 Z763 15),Z4853,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1977,(R Z5724 u102 102),Z1977,Z1977⟩,⟨(R Z2855 u120 120),Z6846,(R Z2855 u120 120),(R Z2855 u120 120)⟩,⟨Z3616,Z7766,Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3847,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u56 Z1192 56),(R Z5046 u76 76),(R u56 Z1192 56),(R u56 Z1192 56)⟩,⟨Z2229,(R (R Z6151 u44 44) u108 108),Z2229,Z2229⟩,⟨Z3101,(R (R Z7246 u82 82) u94 94),Z3101,Z3101⟩⟩,⟨⟨(R Z404 u88 88),(R Z4155 u102 102),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1465,Z5436,Z1465,Z1465⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z6474 u44 44) u108 108),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3247 63),(R Z7522 u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z658 79),Z4668,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1765,(R Z5620 u102 102),Z1765,Z1765⟩,⟨(R u113 Z2634 113),(R (R Z6687 u44 44) u108 108),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3452,(R (R Z7690 u40 40) u94 94),Z3452,Z3452⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z4888,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2028,(R (R Z5759 u100 100) u102 102),Z2028,Z2028⟩,⟨(R u113 Z2940 113),(R (R Z6874 u44 44) u108 108),(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3651,Z7792,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z211 1),Z3877,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u90 Z1318 90),Z5115,(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨Z2330,(R Z6222 u82 82),Z2330,Z2330⟩,⟨(R u63 Z3128 63),(R (R Z7274 u40 40) u82 82),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4426,Z455,Z455⟩,⟨Z1510,Z5457,Z1510,Z1510⟩,⟨(R Z2505 u108 108),(R Z6542 u40 40),(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 (R u56 Z3266 56) 63),(R (R Z7548 u40 40) u88 88),(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨(R u70 Z708 70),(R Z4749 u76 76),(R u70 Z708 70),(R u70 Z708 70)⟩,⟨Z1828,Z5659,Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R Z6752 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3498,(R (R (R Z7718 u44 44) u94 94) u108 108),Z3498,Z3498⟩⟩,⟨⟨(R u84 Z950 84),(R (R Z4956 u76 76) u100 100),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z2108,(R Z5800 u102 102),Z2108,Z2108⟩,⟨(R Z2987 u26 26),Z7114,(R Z2987 u26 26),(R Z2987 u26 26)⟩,⟨Z3684,(R Z7827 u40 40),Z3684,Z3684⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3701,(R Z7832 u40 40),(R u1 Z12 1)⟩,⟨Z969,(R Z4962 u76 76),Z969,Z969⟩,⟨Z2115,(R Z5813 u102 102),Z2115,Z2115⟩,⟨Z2992,(R (R Z7132 u44 44) u108 108),Z2992,Z2992⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3882,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R u90 (R Z1338 u82 82) 90),Z5123,(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2344,(R (R Z6274 u44 44) u108 108),Z2344,Z2344⟩,⟨(R u127 Z3152 127),(R (R (R Z7285 u44 44) u82 82) u108 108),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4454,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1526 u22 22) u26 26),Z5463,(R (R Z1526 u22 22) u26 26),(R (R Z1526 u22 22) u26 26)⟩,⟨(R u113 Z2525 113),(R (R Z6551 u44 44) u108 108),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3271 63),(R Z7553 u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z726 15),(R Z4758 u100 100),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5668 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2738 113),(R (R (R Z6759 u44 44) u82 82) u108 108),(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3521,(R (R (R Z7725 u44 44) u94 94) u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3741,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u86 Z1051 86),(R Z5001 u76 76),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨Z2154,Z5958,Z2154,Z2154⟩,⟨Z3012,Z7168,Z3012,Z3012⟩⟩,⟨⟨(R u15 Z305 15),Z4018,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1376,(R (R Z5148 u100 100) u102 102),Z1376,Z1376⟩,⟨Z2361,(R Z6362 u88 88),Z2361,Z2361⟩,⟨Z3197,(R Z7382 u40 40),Z3197,Z3197⟩⟩,⟨⟨(R u15 Z531 15),Z4525,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1653 u88 88) u94 94),Z5487,(R (R Z1653 u88 88) u94 94),(R (R Z1653 u88 88) u94 94)⟩,⟨(R u49 Z2542 49),(R (R Z6611 u44 44) u108 108),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3324,(R Z7612 u40 40),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z749 79),(R Z4829 u102 102),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1920 u102 102),(R Z5710 u100 100),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2806,(R Z6829 u94 94),Z2806,Z2806⟩,⟨Z3585,(R Z7752 u40 40),Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3810,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1153,(R (R Z5023 u76 76) u102 102),Z1153,Z1153⟩,⟨(R Z2184 u108 108),Z6018,(R Z2184 u108 108),(R Z2184 u108 108)⟩,⟨Z3073,(R (R (R Z7222 u44 44) u82 82) u108 108),Z3073,Z3073⟩⟩,⟨⟨(R (R Z376 u6 6) u40 40),(R Z4106 u76 76),(R (R Z376 u6 6) u40 40),(R (R Z376 u6 6) u40 40)⟩,⟨(R u90 (R u84 Z1422 84) 90),Z5177,(R u90 (R u84 Z1422 84) 90),(R u90 (R u84 Z1422 84) 90)⟩,⟨Z2387,Z6414,Z2387,Z2387⟩,⟨(R Z3227 u94 94),(R (R Z7490 u88 88) u94 94),(R Z3227 u94 94),(R Z3227 u94 94)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4572 u100 100),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1724,Z5602,Z1724,Z1724⟩,⟨(R Z2593 u82 82),Z6662,(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3417,Z7663,Z3417,Z3417⟩⟩,⟨⟨(R u15 Z768 15),(R Z4861 u100 100),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R Z2002 u40 40),Z5734,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u56 (R Z2880 u40 40) 56),Z6854,(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩,⟨Z3632,Z7772,Z3632,Z3632⟩⟩⟩,⟨⟨⟨Z152,Z3860,Z152,Z152⟩,⟨(R Z1257 u26 26),Z5089,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2240 u108 108),(R (R Z6179 u82 82) u88 88),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3115,(R Z7254 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u1 Z424 1),Z4322,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨Z1471,Z5442,Z1471,Z1471⟩,⟨Z2454,Z6486,Z2454,Z2454⟩,⟨(R u127 Z3252 127),(R Z7528 u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z677,(R Z4736 u76 76),Z677,Z677⟩,⟨Z1788,Z5634,Z1788,Z1788⟩,⟨(R u56 Z2652 56),Z6710,(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3462,(R (R Z7698 u40 40) u94 94),Z3462,Z3462⟩⟩,⟨⟨(R (R (R Z886 u20 20) u22 22) u26 26),(R Z4909 u76 76),(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R (R (R Z2079 u100 100) u102 102) u120 120),(R Z5773 u100 100),(R (R (R Z2079 u100 100) u102 102) u120 120),(R (R (R Z2079 u100 100) u102 102) u120 120)⟩,⟨(R u113 Z2953 113),Z6880,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3658,(R (R Z7803 u44 44) u108 108),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3708,(R (R Z7836 u44 44) u108 108),(R u65 Z21 65)⟩,⟨(R u84 Z1016 84),(R (R Z4981 u76 76) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2131,Z5837,Z2131,Z2131⟩,⟨(R u90 Z2998 90),(R (R Z7140 u44 44) u108 108),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u65 Z238 65),Z3886,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1343,(R Z5129 u102 102),Z1343,Z1343⟩,⟨Z2349,Z6310,Z2349,Z2349⟩,⟨(R u127 Z3163 127),(R Z7292 u82 82),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u90 Z491 90),(R Z4476 u100 100),(R u90 Z491 90),(R u90 Z491 90)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5468 u100 100),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2529 113),Z6566,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3291 127),(R (R (R Z7560 u44 44) u88 88) u108 108),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4801,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1875,(R Z5674 u102 102),Z1875,Z1875⟩,⟨(R u113 Z2745 113),(R (R Z6788 u44 44) u108 108),(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3542,(R Z7734 u40 40),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3758,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u86 Z1058 86),(R Z5008 u76 76),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R Z2162 u44 44),(R Z5975 u88 88),(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u63 Z3037 63),(R (R Z7195 u40 40) u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4046,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1389,(R Z5155 u100 100),Z1389,Z1389⟩,⟨Z2365,(R Z6370 u88 88),Z2365,Z2365⟩,⟨Z3201,(R (R (R Z7406 u44 44) u88 88) u108 108),Z3201,Z3201⟩⟩,⟨⟨(R u79 Z556 79),Z4532,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1657 u88 88),Z5493,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u49 Z2546 49),(R Z6631 u40 40),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3351,(R Z7633 u94 94),Z3351,Z3351⟩⟩,⟨⟨(R u79 Z754 79),Z4838,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1930,(R Z5716 u100 100),Z1930,Z1930⟩,⟨(R u63 (R u56 Z2815 56) 63),Z6839,(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3595,(R (R Z7759 u44 44) u108 108),Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3827,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z1176 u88 88),(R (R Z5028 u76 76) u102 102),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2188 u108 108),Z6110,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨(R Z3092 u44 44),(R (R (R Z7233 u44 44) u82 82) u108 108),(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u70 Z380 70),Z4138,(R u70 Z380 70),(R u70 Z380 70)⟩,⟨(R u84 Z1429 84),Z5186,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2396 u102 102),(R (R Z6431 u44 44) u108 108),(R Z2396 u102 102),(R Z2396 u102 102)⟩,⟨(R u63 Z3234 63),(R (R (R Z7507 u44 44) u88 88) u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z643,(R Z4587 u100 100),Z643,Z643⟩,⟨Z1736,(R Z5610 u100 100),Z1736,Z1736⟩,⟨(R u49 Z2610 49),(R (R Z6674 u44 44) u108 108),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3433,(R (R Z7673 u44 44) u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u79 Z792 79),(R Z4867 u100 100),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨Z2009,Z5746,Z2009,Z2009⟩,⟨(R u56 (R Z2884 u40 40) 56),(R Z6863 u40 40),(R u56 (R Z2884 u40 40) 56),(R u56 (R Z2884 u40 40) 56)⟩,⟨Z3639,(R Z7780 u40 40),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3864,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u90 Z1264 90),(R Z5093 u102 102),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2314,(R Z6198 u82 82),Z2314,Z2314⟩,⟨(R Z3121 u108 108),(R Z7263 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4332 u100 100),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1494 u94 94),Z5447,(R Z1494 u94 94),(R Z1494 u94 94)⟩,⟨(R (R Z2479 u40 40) u44 44),(R (R Z6507 u40 40) u94 94),(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R u127 Z3257 127),(R (R (R Z7534 u44 44) u88 88) u108 108),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z694,(R (R Z4741 u76 76) u100 100),Z694,Z694⟩,⟨Z1809,Z5648,Z1809,Z1809⟩,⟨(R u84 Z2682 84),Z6740,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3467,(R Z7708 u94 94),Z3467,Z3467⟩⟩,⟨⟨Z917,(R Z4914 u76 76),Z917,Z917⟩,⟨Z2083,(R Z5784 u100 100),Z2083,Z2083⟩,⟨Z2961,(R Z7085 u88 88),Z2961,Z2961⟩,⟨Z3670,Z7813,Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3721,(R (R Z7845 u44 44) u108 108),(R u65 Z25 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R Z4987 u76 76),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2136,Z5858,Z2136,Z2136⟩,⟨(R u90 Z3004 90),(R (R (R Z7153 u40 40) u44 44) u108 108),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u86 (R u70 Z281 70) 86),Z3992,(R u86 (R u70 Z281 70) 86),(R u86 (R u70 Z281 70) 86)⟩,⟨Z1362,(R Z5138 u100 100),Z1362,Z1362⟩,⟨Z2353,(R Z6323 u40 40),Z2353,Z2353⟩,⟨Z3175,(R Z7321 u94 94),Z3175,Z3175⟩⟩,⟨⟨(R u90 Z504 90),Z4511,(R u90 Z504 90),(R u90 Z504 90)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5473 u102 102),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2533 113),(R (R Z6583 u44 44) u108 108),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3297 127),(R Z7564 u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4806,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1893,Z5689,Z1893,Z1893⟩,⟨(R u56 Z2756 56),(R Z6802 u88 88),(R u56 Z2756 56),(R u56 Z2756 56)⟩,⟨Z3557,Z7739,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3762,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u86 (R u70 Z1112 70) 86),(R (R Z5014 u76 76) u100 100),(R u86 (R u70 Z1112 70) 86),(R u86 (R u70 Z1112 70) 86)⟩,⟨Z2170,Z5994,Z2170,Z2170⟩,⟨(R u127 Z3051 127),(R (R Z7205 u82 82) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4078 u76 76),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨Z1394,(R Z5159 u102 102),Z1394,Z1394⟩,⟨Z2371,(R Z6378 u88 88),Z2371,Z2371⟩,⟨Z3211,(R (R Z7437 u40 40) u94 94),Z3211,Z3211⟩⟩,⟨⟨Z579,Z4546,Z579,Z579⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5505,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u49 Z2550 49),(R Z6639 u40 40),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3359,(R Z7645 u40 40),Z3359,Z3359⟩⟩,⟨⟨(R u15 Z760 15),(R Z4849 u100 100),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R Z1946 u6 6) u40 40),(R Z5720 u102 102),(R (R Z1946 u6 6) u40 40),(R (R Z1946 u6 6) u40 40)⟩,⟨(R u127 Z2849 127),(R (R Z6843 u44 44) u108 108),(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3613,Z7763,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3831,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1181,(R Z5038 u76 76),Z1181,Z1181⟩,⟨(R Z2211 u44 44),Z6138,(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z3096 u44 44),(R (R (R (R Z7243 u44 44) u82 82) u94 94) u108 108),(R Z3096 u44 44),(R Z3096 u44 44)⟩⟩,⟨⟨(R u70 Z392 70),(R Z4152 u100 100),(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1447,Z5432,Z1447,Z1447⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6462,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3239 63),(R (R Z7518 u88 88) u94 94),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4616 u102 102),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5616 u100 100),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨(R u113 Z2624 113),(R (R Z6682 u44 44) u108 108),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3439,(R (R Z7681 u44 44) u108 108),Z3439,Z3439⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),(R Z4872 u102 102),(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2024,(R (R Z5753 u100 100) u102 102),Z2024,Z2024⟩,⟨(R u49 Z2920 49),(R Z6867 u40 40),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3645,(R (R Z7789 u44 44) u108 108),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3874,(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨(R u90 Z1271 90),Z5098,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2327,(R (R (R Z6214 u44 44) u82 82) u108 108),Z2327,Z2327⟩,⟨(R u63 Z3125 63),(R Z7270 u82 82),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4354,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1499,(R Z5454 u100 100),Z1499,Z1499⟩,⟨(R Z2502 u108 108),Z6534,(R Z2502 u108 108),(R Z2502 u108 108)⟩,⟨(R u127 Z3263 127),(R Z7544 u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u70 Z702 70),(R Z4745 u76 76),(R u70 Z702 70),(R u70 Z702 70)⟩,⟨(R Z1815 u100 100),(R Z5654 u102 102),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2706 49),Z6744,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3493,(R (R Z7715 u40 40) u94 94),Z3493,Z3493⟩⟩,⟨⟨(R Z941 u20 20),(R Z4953 u76 76),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z2104,(R Z5796 u102 102),Z2104,Z2104⟩,⟨Z2971,(R Z7091 u88 88),Z2971,Z2971⟩,⟨Z3680,(R (R (R Z7824 u40 40) u44 44) u108 108),Z3680,Z3680⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3735,Z7852,(R u65 Z29 65)⟩,⟨(R Z1044 u22 22),(R (R Z4993 u76 76) u102 102),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2144,Z5919,Z2144,Z2144⟩,⟨Z3008,(R (R Z7163 u44 44) u108 108),Z3008,Z3008⟩⟩,⟨⟨(R u86 (R u70 Z290 70) 86),Z4008,(R u86 (R u70 Z290 70) 86),(R u86 (R u70 Z290 70) 86)⟩,⟨Z1367,Z5143,Z1367,Z1367⟩,⟨Z2357,(R (R Z6331 u44 44) u108 108),Z2357,Z2357⟩,⟨Z3186,(R Z7355 u40 40),Z3186,Z3186⟩⟩,⟨⟨(R u15 Z513 15),(R Z4519 u102 102),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1628,(R Z5477 u102 102),Z1628,Z1628⟩,⟨(R u113 Z2537 113),(R Z6603 u40 40),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3318,(R Z7590 u40 40),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z744 79),Z4811,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1911,Z5704,Z1911,Z1911⟩,⟨(R Z2778 u22 22),Z6816,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3572,(R Z7748 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3767,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1135,(R (R Z5019 u76 76) u100 100),Z1135,Z1135⟩,⟨Z2180,(R (R Z6010 u44 44) u108 108),Z2180,Z2180⟩,⟨(R u127 Z3062 127),(R (R Z7211 u82 82) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4088 u76 76) u102 102),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨Z1413,(R Z5164 u102 102),Z1413,Z1413⟩,⟨Z2380,(R Z6386 u88 88),Z2380,Z2380⟩,⟨Z3220,(R Z7470 u40 40),Z3220,Z3220⟩⟩,⟨⟨(R Z589 u44 44),(R (R Z4556 u100 100) u102 102),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5591,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2570 113),(R (R Z6654 u44 44) u108 108),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3397,Z7651,Z3397,Z3397⟩⟩,⟨⟨(R u15 Z764 15),Z4855,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨Z1989,Z5725,Z1989,Z1989⟩,⟨(R u56 Z2860 56),Z6847,(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3617,Z7767,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z139,Z3848,Z139,Z139⟩,⟨(R u56 Z1202 56),(R Z5049 u76 76),(R u56 Z1202 56),(R u56 Z1202 56)⟩,⟨Z2230,Z6158,Z2230,Z2230⟩,⟨Z3106,(R Z7249 u82 82),Z3106,Z3106⟩⟩,⟨⟨Z406,Z4174,Z406,Z406⟩,⟨Z1467,Z5437,Z1467,Z1467⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R Z6475 u44 44) u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3248 127),(R Z7523 u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4678,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1770,(R Z5621 u102 102),Z1770,Z1770⟩,⟨(R u113 Z2635 113),Z6693,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3454,(R (R (R Z7692 u44 44) u94 94) u108 108),Z3454,Z3454⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),Z4897,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2029,(R (R Z5760 u100 100) u102 102),Z2029,Z2029⟩,⟨(R u113 Z2943 113),(R (R Z6875 u44 44) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3652,Z7793,Z3652,Z3652⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3878,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u90 Z1324 90),Z5116,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2338,(R Z6226 u82 82),Z2338,Z2338⟩,⟨(R u63 Z3137 63),(R (R Z7275 u40 40) u82 82),(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z459,Z4428,Z459,Z459⟩,⟨Z1516,Z5458,Z1516,Z1516⟩,⟨(R u49 Z2511 49),(R Z6543 u40 40),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3267 63),(R (R Z7549 u40 40) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z710,(R Z4750 u76 76),Z710,Z710⟩,⟨Z1834,Z5661,Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R (R Z6753 u82 82) u94 94),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3500,(R Z7719 u94 94),Z3500,Z3500⟩⟩,⟨⟨(R u84 Z951 84),(R (R Z4957 u76 76) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2109,(R Z5801 u102 102),Z2109,Z2109⟩,⟨(R Z2988 u26 26),(R (R (R Z7123 u44 44) u94 94) u108 108),(R Z2988 u26 26),(R Z2988 u26 26)⟩,⟨Z3686,(R Z7828 u40 40),Z3686,Z3686⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35405 ok35405)
