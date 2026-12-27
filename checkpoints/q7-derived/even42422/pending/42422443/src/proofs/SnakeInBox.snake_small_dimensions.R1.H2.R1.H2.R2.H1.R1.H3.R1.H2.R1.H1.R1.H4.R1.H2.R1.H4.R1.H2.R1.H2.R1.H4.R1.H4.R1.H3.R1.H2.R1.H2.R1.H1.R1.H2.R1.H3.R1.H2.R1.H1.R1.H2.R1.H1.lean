import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s33423 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3350935) (lf 936856486041649194) (lf 90117)) (node (lf 1269903) (lf 105557411594264) (lf 1269903) (lf 1269903)) (node (lf 118211393151111) (lf 1135009369000722484) (lf 118211393151111) (lf 118211393151111)) (node (lf 16040943819) (lf 129757339123820) (lf 16040943819) (lf 16040943819))) (node (node (lf 92368171745412) (lf 3482023) (lf 129756868476976) (lf 92368171745412)) (node (lf 129205167055019) (lf 864776894657429532) (lf 129205167055019) (lf 129205167055019)) (node (lf 16174948559) (lf 8043744303011894837332) (lf 16174948559) (lf 16174948559)) (node (lf 16443662515) (lf 7305757404690416893960) (lf 16443662515) (lf 16443662515))) (node (node (lf 114908697043081) (lf 136352529055796) (lf 118760409989188) (lf 114908697043081)) (node (lf 133053122240658) (lf 9297942731852075089960) (lf 133053122240658) (lf 133053122240658)) (node (lf 9003002018649834291348) (lf 1004400583371014164) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 16980598971) (lf 9002812825677532119052) (lf 16980598971) (lf 16980598971))) (node (node (lf 2214797321) (lf 9150368766067990708240) (lf 2214797321) (lf 2214797321)) (node (lf 1548349) (lf 927847081589604396) (lf 1548349) (lf 1548349)) (node (lf 1827023) (lf 1004418177570586674) (lf 1827023) (lf 1827023)) (node (lf 3219847) (lf 8117414150532183326740) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3244363) (lf 891810587452260400) (lf 1597587)) (node (lf 4362346513) (lf 1116988373152940056) (lf 4362346513) (lf 4362346513)) (node (lf 12175328519691862294538) (lf 1135023662652096564) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177963) (lf 7231754255613330292744) (lf 16175177963) (lf 16175177963))) (node (node (lf 13624500363) (lf 3539325) (lf 891810589734125618) (lf 13624500363)) (node (lf 1433647) (lf 837755296490618908) (lf 1433647) (lf 1433647)) (node (lf 133605092925651) (lf 1004384089891045384) (lf 133605092925651) (lf 133605092925651)) (node (lf 112434676557187077582258228) (lf 936857583271591944) (lf 112434676557187077582258228) (lf 112434676557187077582258228))) (node (node (lf 14161191059) (lf 837748699420622864) (lf 1098987168515031110) (lf 14161191059)) (node (lf 65424633258023) (lf 9150449844055423057960) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798002144061571222) (lf 1004410480183771174) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 114852675792889672658419772) (lf 8707754992490189996044) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14698111115) (lf 7822257235954015617040) (lf 14698111115) (lf 14698111115)) (node (lf 68723839311901) (lf 1080983764853276716) (lf 68723839311901) (lf 68723839311901)) (node (lf 1876163) (lf 1004411581708681284) (lf 1876163) (lf 1876163)) (node (lf 3440913) (lf 945870280889876500) (lf 3440913) (lf 3440913)))) (node (node (node (lf 13221666949) (lf 3424599) (lf 1098981670956531760) (lf 13221666949)) (node (lf 1368103) (lf 927843783054671896) (lf 1368103) (lf 1368103)) (node (lf 14832771269) (lf 8043735279319965663286) (lf 14832771269) (lf 14832771269)) (node (lf 16175194287) (lf 9002677715489687502856) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 1116999919636250640) (lf 972886383780216892) (lf 10537279629)) (node (lf 26941189365777) (lf 7822284264148849655836) (lf 26941189365777) (lf 26941189365777)) (node (lf 46734814781461) (lf 122604674154504) (lf 46734814781461) (lf 46734814781461)) (node (lf 8121147479) (lf 990866691792273416) (lf 8121147479) (lf 8121147479))) (node (node (lf 46732801187861) (lf 9150287701274697891856) (lf 1098999269853921372) (lf 46732801187861)) (node (lf 3691323417) (lf 864786790262095916) (lf 3691323417) (lf 3691323417)) (node (lf 138003542139091) (lf 1004406082405629994) (lf 138003542139091) (lf 138003542139091)) (node (lf 1139548161054572732) (lf 747678905225494548) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 86322065875085) (lf 9150566924451595370512) (lf 86322065875085) (lf 86322065875085)) (node (lf 516151) (lf 7822257252446690033710) (lf 516151) (lf 516151)) (node (lf 16443547845) (lf 1004418178912763974) (lf 16443547845) (lf 16443547845)) (node (lf 3440927) (lf 1098959680724336660) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1122313) (lf 3228003) (lf 1098987168514752560) (lf 1122313)) (node (lf 3288670247) (lf 1135024762163740696) (lf 3288670247) (lf 3288670247)) (node (lf 61028197556295) (lf 7896161332227578953792) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323209264) (lf 909801896485978120) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 13892706439) (lf 13086654508) (lf 7453376426261984362564) (lf 13892706439)) (node (lf 62125695639569) (lf 783718697226567720) (lf 62125695639569) (lf 62125695639569)) (node (lf 134704470319253) (lf 909832137485139980) (lf 134704470319253) (lf 134704470319253)) (node (lf 13872528070710259515496) (lf 7231889365801174908940) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 1677910035) (lf 819734300642869264) (lf 1677910035) (lf 1677910035)) (node (lf 94902964506261946789871642) (lf 136347495333932) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8389369885) (lf 111063492804656) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 945837291111579668) (lf 2023615) (lf 2023615))) (node (node (lf 8117414157133615939732) (lf 1116978477548142616) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 1614019) (lf 9150548926545760272430) (lf 1614019) (lf 1614019)) (node (lf 7584161895) (lf 1099000918181838922) (lf 7584161895) (lf 7584161895)) (node (lf 3506479) (lf 1062940778773151782) (lf 3506479) (lf 3506479))))) (node (node (node (node (lf 90119) (lf 3522881) (lf 936857585553293354) (lf 90119)) (node (lf 1826967) (lf 119852807585816) (lf 1826967) (lf 1826967)) (node (lf 1035945575395639430) (lf 981890277923356724) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15772246187) (lf 1062972122370768988) (lf 15772246187) (lf 15772246187))) (node (node (lf 2885787659) (lf 3277173) (lf 1098999263142838320) (lf 2885787659)) (node (lf 128655344099466) (lf 981870486713892892) (lf 128655344099466) (lf 128655344099466)) (node (lf 1728595) (lf 9298140914424935563348) (lf 1728595) (lf 1728595)) (node (lf 16846315699) (lf 8117414143935113560072) (lf 16846315699) (lf 16846315699))) (node (node (lf 936828446616682632) (lf 1080971125838446656) (lf 1062957271447568452) (lf 936828446616682632)) (node (lf 3557187605) (lf 981877083783725096) (lf 3557187605) (lf 3557187605)) (node (lf 1540278906820018198) (lf 1004413777510744084) (lf 1540278906820018198) (lf 1540278906820018198)) (node (lf 16846250171) (lf 972880883000770572) (lf 16846250171) (lf 16846250171))) (node (node (lf 1946378251) (lf 927820693310439440) (lf 1946378251) (lf 1946378251)) (node (lf 68723839311931) (lf 1080969471201902636) (lf 68723839311931) (lf 68723839311931)) (node (lf 193522637176864) (lf 1098983324385181746) (lf 193522637176864) (lf 193522637176864)) (node (lf 3293443) (lf 7305793440084505690132) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3359055) (lf 990889780730806320) (lf 1409359877)) (node (lf 12953329821) (lf 105557411659800) (lf 12953329821) (lf 12953329821)) (node (lf 15772377291) (lf 1117024657037197364) (lf 15772377291) (lf 15772377291)) (node (lf 16980517101) (lf 8707493781512778776584) (lf 16980517101) (lf 16980517101))) (node (node (lf 15944059559941) (lf 3441023) (lf 118759202029618) (lf 15944059559941)) (node (lf 91277957943850287122137102) (lf 1080949679992504348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 133604958691475) (lf 860285394489851912) (lf 133604958691475) (lf 133604958691475)) (node (lf 139104933028083) (lf 9002902895471056437256) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 14161240211) (lf 963849490866044944) (lf 1062964974739882066) (lf 14161240211)) (node (lf 855784546461073558) (lf 8043735271623384268840) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 136354006221012) (lf 1004418176765280294) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245805) (lf 990906276626792460) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 33537051025421) (lf 7822284257551779889168) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570745373) (lf 1135043453861691436) (lf 68723570745373) (lf 68723570745373)) (node (lf 1990891) (lf 122609506746436) (lf 1990891) (lf 1990891)) (node (lf 3178773) (lf 1062963871201722388) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4764803079) (lf 3391835) (lf 945863679390810160) (lf 4764803079)) (node (lf 100617059377319) (lf 963875879145439256) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832771213) (lf 8043744286519220420662) (lf 14832771213) (lf 14832771213)) (node (lf 16040911023) (lf 765686706665242632) (lf 16040911023) (lf 16040911023))) (node (node (lf 1140973579) (lf 107214061027352) (lf 118761215983676) (lf 1140973579)) (node (lf 62125695688745) (lf 7822347314543632957468) (lf 62125695688745) (lf 62125695688745)) (node (lf 64327672045589) (lf 1004384090159480844) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130803) (lf 9003074032256896827400) (lf 16712130803) (lf 16712130803))) (node (node (lf 83418980840614172431630340) (lf 756683905725431824) (lf 1098999263142936668) (lf 83418980840614172431630340)) (node (lf 4362510361) (lf 981880382318559276) (lf 4362510361) (lf 4362510361)) (node (lf 9224371956933029675162) (lf 1004411579963850794) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1056887) (lf 6567806583544469602324) (lf 1056887) (lf 1056887))) (node (node (lf 121508719730843) (lf 9298275985030361579536) (lf 121508719730843) (lf 121508719730843)) (node (lf 1564855) (lf 7822284274044454305838) (lf 1564855) (lf 1564855)) (node (lf 7449944167) (lf 122608834904134) (lf 7449944167) (lf 7449944167)) (node (lf 3162407) (lf 891803990382477350) (lf 3162407) (lf 3162407)))) (node (node (node (lf 1677795335) (lf 3211625) (lf 115462680231984) (lf 1677795335)) (node (lf 57727112241161) (lf 1135043453861691416) (lf 57727112241161) (lf 57727112241161)) (node (lf 1504262753983447054) (lf 9298113881832055013440) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16175186156) (lf 990866690986606600) (lf 16175186156) (lf 16175186156))) (node (node (lf 9346855575561) (lf 113262784528428) (lf 891820485338775620) (lf 9346855575561)) (node (lf 91882494582086001678942224) (lf 864783491727196200) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 134704738771141) (lf 122610043158540) (lf 134704738771141) (lf 134704738771141)) (node (lf 136905708437720) (lf 801717702841729036) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691175955) (lf 954842291477250064) (lf 3691175955) (lf 3691175955)) (node (lf 94905178124557991190806554) (lf 954863182198259756) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 139103053766869) (lf 122609640030256) (lf 139103053766869) (lf 139103053766869)) (node (lf 8658067577) (lf 1062930883168043028) (lf 8658067577) (lf 8658067577))) (node (node (lf 270363) (lf 92362466721816) (lf 270363) (lf 270363)) (node (lf 1613893) (lf 837769590141796404) (lf 1613893) (lf 1613893)) (node (lf 8121098345) (lf 13960208488) (lf 8121098345) (lf 8121098345)) (node (lf 3244337) (lf 882798990016774186) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227973) (lf 114360618647594) (lf 77978150488493595035746308)) (node (lf 1318945) (lf 95661001654296) (lf 1318945) (lf 1318945)) (node (lf 7047012361) (lf 954876376337989684) (lf 7047012361) (lf 7047012361)) (node (lf 62129722662957) (lf 134153237332072) (lf 62129722662957) (lf 62129722662957))) (node (node (lf 9597722763) (lf 3424633) (lf 7231970451485188653106) (lf 9597722763)) (node (lf 59926672416811) (lf 783712100559470620) (lf 59926672416811) (lf 59926672416811)) (node (lf 63228026216531) (lf 9298239996915272777818) (lf 63228026216531) (lf 63228026216531)) (node (lf 66528306159701) (lf 7305793433487435923464) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 1204243) (lf 1117012562409111587) (lf 118761216065606) (lf 1204243)) (node (lf 64324987412501) (lf 7084369471799921393704) (lf 64324987412501) (lf 64324987412501)) (node (lf 135804250415315) (lf 1004423673115541524) (lf 135804250415315) (lf 135804250415315)) (node (lf 68727732084829) (lf 936856484028383244) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 6107389979) (lf 1080943082922737680) (lf 6107389979) (lf 6107389979)) (node (lf 33539064438813) (lf 1080977167783411756) (lf 33539064438813) (lf 33539064438813)) (node (lf 942181) (lf 1004413780195098684) (lf 942181) (lf 942181)) (node (lf 3211529) (lf 8117450179329202356244) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4630683653) (lf 3162451) (lf 882808885621522480) (lf 4630683653)) (node (lf 352291) (lf 119852807651352) (lf 352291) (lf 352291)) (node (lf 14832771275) (lf 7600923349557583544374) (lf 14832771275) (lf 14832771275)) (node (lf 7584211051) (lf 6936642379230459625480) (lf 7584211051) (lf 7584211051))) (node (node (lf 9887652997286160605194) (lf 107212047581200) (lf 9003074055346641010738) (lf 9887652997286160605194)) (node (lf 131403384971407) (lf 7822239228152575868956) (lf 131403384971407) (lf 131403384971407)) (node (lf 8929188018558074372242) (lf 891817738707189768) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139104933028053) (lf 1062963870396416008) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 15944596496403) (lf 1134986279256260624) (lf 134154378182760) (lf 15944596496403)) (node (lf 9076653868811560468630) (lf 8855419032465845207080) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 16644776148) (lf 122606687420454) (lf 16644776148) (lf 16644776148)) (node (lf 139105067180221) (lf 9002956940865608237068) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 51131384569877) (lf 9150449830861283524624) (lf 51131384569877) (lf 51131384569877)) (node (lf 139101174472861) (lf 954858784151732270) (lf 139101174472861) (lf 139101174472861)) (node (lf 7315726437) (lf 107764958167108) (lf 7315726437) (lf 7315726437)) (node (lf 3424537) (lf 9002956945263654748180) (lf 3424537) (lf 3424537)))) (node (node (node (lf 11208302727) (lf 3408225) (lf 1062957271447273520) (lf 11208302727)) (node (lf 127005875314855) (lf 954876376337989656) (lf 127005875314855) (lf 127005875314855)) (node (lf 15906611341) (lf 8855301948771138011194) (lf 15906611341) (lf 15906611341)) (node (lf 62129856913457) (lf 936842190108573704) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 5301985295) (lf 131954482479128) (lf 945859282820808764) (lf 5301985295)) (node (lf 35737416605737) (lf 9150539909450900865052) (lf 35737416605737) (lf 35737416605737)) (node (lf 121510599237843) (lf 122604942131212) (lf 121510599237843) (lf 121510599237843)) (node (lf 16577880279) (lf 936830095748923404) (lf 16577880279) (lf 16577880279))) (node (node (lf 117108525670533) (lf 7600815242275805528080) (lf 117108525670533) (lf 117108525670533)) (node (lf 8120606745) (lf 100059182432300) (lf 8120606745) (lf 8120606745)) (node (lf 6241869909) (lf 122606955855914) (lf 6241869909) (lf 6241869909)) (node (lf 974959) (lf 972870987932844052) (lf 974959) (lf 974959))) (node (node (lf 103914654638221) (lf 85765396856856) (lf 103914654638221) (lf 103914654638221)) (node (lf 96718788228421268288176160) (lf 9150449847353957941294) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 7986798631) (lf 114362766843978) (lf 7986798631) (lf 7986798631)) (node (lf 3326247) (lf 9002812839971183280166) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1677860873) (lf 3195245) (lf 129756331606064) (lf 1677860873)) (node (lf 11342766217) (lf 7084306414808068325404) (lf 11342766217) (lf 11342766217)) (node (lf 131405666967751) (lf 8855419045659984740416) (lf 131405666967751) (lf 131405666967751)) (node (lf 1990771) (lf 6936777487219280986120) (lf 1990771) (lf 1990771))) (node (node (lf 10035172900632860393480) (lf 131954482479148) (lf 118761216049220) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 1116985074618040360) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 121510330671253) (lf 1062954524816015372) (lf 121510330671253) (lf 121510330671253)) (node (lf 8389615731) (lf 114358604922892) (lf 8389615731) (lf 8389615731))) (node (node (lf 14429642899) (lf 1116971880478507024) (lf 14429642899) (lf 14429642899)) (node (lf 103916399583387) (lf 1116992771199516716) (lf 103916399583387) (lf 103916399583387)) (node (lf 139103053766813) (lf 134153237332016) (lf 139103053766813) (lf 139103053766813)) (node (lf 8658034801) (lf 8707664924895688933396) (lf 8658034801) (lf 8658034801))) (node (node (lf 188431) (lf 981877083783626776) (lf 188431) (lf 188431)) (node (lf 1630279) (lf 981884780365135924) (lf 1630279) (lf 1630279)) (node (lf 108807751488355205487820840) (lf 122610043732050) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326259) (lf 93465468076074) (lf 3326259) (lf 3326259))))) (node (node (node (node (lf 1597573) (lf 3162439) (lf 1098971775352242218) (lf 1597573)) (node (lf 270365) (lf 927837185984806936) (lf 270365) (lf 270365)) (node (lf 180326886834184) (lf 963886874261880884) (lf 180326886834184) (lf 180326886834184)) (node (lf 13429788193594314407980) (lf 5460866824533992112136) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 11476787339) (lf 3375485) (lf 7305793456577180106802) (lf 11476787339)) (node (lf 33538393350157) (lf 7895990175650529263644) (lf 33538393350157) (lf 33538393350157)) (node (lf 102158438002440724053245970) (lf 14966128703) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 66528306045013) (lf 8117450172732132589576) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 5570453523) (lf 79167790186512) (lf 118760544206918) (lf 5570453523)) (node (lf 64325524299797) (lf 7600923341861002149928) (lf 64325524299797) (lf 64325524299797)) (node (lf 135804116164807) (lf 860280998456541222) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727329366077) (lf 8707745985290935238668) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14698127515) (lf 7822239221555506102288) (lf 14698127515) (lf 14698127515)) (node (lf 35738221977629) (lf 1117009263874179116) (lf 35738221977629) (lf 35738221977629)) (node (lf 106994141370981130044981282) (lf 1062954528037240892) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3293453) (lf 936857584076898324) (lf 3293453) (lf 3293453)))) (node (node (node (lf 13221568645) (lf 3342675) (lf 118759872757808) (lf 13221568645)) (node (lf 1867944) (lf 864791188308672536) (lf 1867944) (lf 1867944)) (node (lf 13624713357) (lf 9150449851752004452406) (lf 13624713357) (lf 13624713357)) (node (lf 7449731119) (lf 972858892499451912) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731940491) (lf 107212047810576) (lf 972885284268572732) (lf 9731940491)) (node (lf 1071961176664227982) (lf 7600896313666168111132) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 51132995625029) (lf 118760074706952) (lf 51132995625029) (lf 51132995625029)) (node (lf 1135043461982863572) (lf 990910674404868104) (lf 1135043461982863572) (lf 1135043461982863572))) (node (node (lf 29139004497941) (lf 702640710196887568) (lf 1098997070428012626) (lf 29139004497941)) (node (lf 8120623157) (lf 9298275998224501112872) (lf 8120623157) (lf 8120623157)) (node (lf 50033349713947) (lf 1099000915765919782) (lf 50033349713947) (lf 50033349713947)) (node (lf 139104664395965) (lf 9003001976861882023948) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 85837127663781805736280084) (lf 8855391997673941401616) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 138551150198940) (lf 7084369475098456277038) (lf 138551150198940) (lf 138551150198940)) (node (lf 7315693637) (lf 1099000917779185732) (lf 7315693637) (lf 7315693637)) (node (lf 3490077) (lf 1098997066267262996) (lf 3490077) (lf 3490077)))) (node (node (node (lf 11208417415) (lf 3514795) (lf 118760543928368) (lf 11208417415)) (node (lf 1035923583082487942) (lf 1117009263874179096) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 1062970472298791052) (lf 7822347334334842257472) (lf 1062970472298791052) (lf 1062970472298791052)) (node (lf 70926084153393) (lf 801715503818473480) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 13892722831) (lf 878307491728326696) (lf 990895279094595644) (lf 13892722831)) (node (lf 62126769446957) (lf 9150566931048665137180) (lf 62126769446957) (lf 62126769446957)) (node (lf 134705007206611) (lf 882810539720867852) (lf 134705007206611) (lf 134705007206611)) (node (lf 16577650871) (lf 747674507178983436) (lf 16577650871) (lf 16577650871))) (node (node (lf 116558232961156) (lf 9150341744470226436112) (lf 116558232961156) (lf 116558232961156)) (node (lf 8120508441) (lf 116553870114860) (lf 8120508441) (lf 8120508441)) (node (lf 51133398294557) (lf 107756703440944) (lf 51133398294557) (lf 51133398294557)) (node (lf 2056415) (lf 846758097833033748) (lf 2056415) (lf 2056415))) (node (node (lf 121508719730837) (lf 954848888546885656) (lf 121508719730837) (lf 121508719730837)) (node (lf 565315) (lf 8043735274921919152174) (lf 565315) (lf 565315)) (node (lf 16577781959) (lf 1004423676739420234) (lf 16577781959) (lf 16577781959)) (node (lf 3309867) (lf 936857585284857894) (lf 3309867) (lf 3309867)))) (node (node (node (lf 92918464454791) (lf 3342701) (lf 1062964968028782640) (lf 92918464454791)) (node (lf 58827831894059) (lf 783712100156801052) (lf 58827831894059) (lf 58827831894059)) (node (lf 8191291231262545068174) (lf 9298239982621621616704) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7718199347) (lf 972875385174114312) (lf 7718199347) (lf 7718199347))) (node (node (lf 10035244966473436856328) (lf 105557411659811) (lf 972892981386952772) (lf 10035244966473436856328)) (node (lf 133602945163411) (lf 7600842277067709333544) (lf 133602945163411) (lf 133602945163411)) (node (lf 8117540287063797563540) (lf 1004393986301149204) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8255135803) (lf 76972793659404) (lf 8255135803) (lf 8255135803))) (node (node (lf 963870385950048390) (lf 6862972500923845558288) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 9224227824150620029098) (lf 954865381221548076) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 16980353181) (lf 1004410480989077554) (lf 16980353181) (lf 16980353181)) (node (lf 1056833) (lf 7453331363877431509012) (lf 1056833) (lf 1056833))) (node (node (lf 1319055) (lf 95660598984728) (lf 1319055) (lf 1319055)) (node (lf 5839052807) (lf 864793387331960884) (lf 5839052807) (lf 5839052807)) (node (lf 16040960235) (lf 1099000918718709842) (lf 16040960235) (lf 16040960235)) (node (lf 3391803) (lf 936852087995072554) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 155653) (lf 3375425) (lf 882798992432857130) (lf 155653)) (node (lf 1564827) (lf 113254932512792) (lf 1564827) (lf 1564827)) (node (lf 1035945575865442498) (lf 927847081589604404) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 16040943787) (lf 134155385634932) (lf 16040943787) (lf 16040943787))) (node (node (lf 92368641532038) (lf 3506545) (lf 134154915053616) (lf 92368641532038)) (node (lf 102266259726474) (lf 927827290380140572) (lf 102266259726474) (lf 102266259726474)) (node (lf 14027448465) (lf 8855401042256591503444) (lf 14027448465) (lf 14027448465)) (node (lf 16577880275) (lf 936852085713371144) (lf 16577880275) (lf 16577880275))) (node (node (lf 114909770817677) (lf 1080971125167358006) (lf 1062968272469459012) (lf 114909770817677)) (node (lf 133053390676114) (lf 819747494782468136) (lf 133053390676114) (lf 133053390676114)) (node (lf 1761367) (lf 1004406080929234964) (lf 1761367) (lf 1761367)) (node (lf 16846315739) (lf 7231970430594467725324) (lf 16846315739) (lf 16846315739))) (node (node (lf 10330320810210796666888) (lf 819734300642934800) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 35738222026805) (lf 954868679756480556) (lf 35738222026805) (lf 35738222026805)) (node (lf 23623368796) (lf 122610043469874) (lf 23623368796) (lf 23623368796)) (node (lf 3227907) (lf 846758100785922068) (lf 3227907) (lf 3227907)))) (node (node (node (lf 873778601320824964) (lf 3260747) (lf 114361155076144) (lf 873778601320824964)) (node (lf 270353) (lf 1135002771930857496) (lf 270353) (lf 270353)) (node (lf 14698537163) (lf 1117010363385823284) (lf 14698537163) (lf 14698537163)) (node (lf 16980484331) (lf 7305541231908302716936) (lf 16980484331) (lf 16980484331))) (node (node (lf 7453250302387237781643) (lf 3359103) (lf 9002902918560800620594) (lf 7453250302387237781643)) (node (lf 26941189349415) (lf 864776894657495068) (lf 26941189349415) (lf 26941189349415)) (node (lf 118211795902611) (lf 1004393985495842824) (lf 118211795902611) (lf 118211795902611)) (node (lf 112434528969722038816768052) (lf 972886380290555912) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 12013723795) (lf 864770297587499024) (lf 9003074066341757288518) (lf 12013723795)) (node (lf 93696104730988573316399126) (lf 9298023796645367906344) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 9076798002144061472918) (lf 1004411579695415334) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 114852675792889672658288700) (lf 9002902897670079692812) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 14698373275) (lf 8855274904083629555728) (lf 14698373275) (lf 14698373275)) (node (lf 33538661785629) (lf 1135026961187029036) (lf 33538661785629) (lf 33538661785629)) (node (lf 1925351) (lf 909834889686761540) (lf 1925351) (lf 1925351)) (node (lf 3457297) (lf 118761215655956) (lf 3457297) (lf 3457297)))) (node (node (node (lf 1613957) (lf 3473751) (lf 891820483057057840) (lf 1613957)) (node (lf 88859811120685952419553314) (lf 954865381221548056) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 15906513093) (lf 8855392018564662329398) (lf 15906513093) (lf 15906513093)) (node (lf 16040943823) (lf 747672308155727880) (lf 16040943823) (lf 16040943823))) (node (node (lf 10537246853) (lf 2953076760) (lf 891816087292264508) (lf 10537246853)) (node (lf 62125695688749) (lf 8855301932278463594524) (lf 62125695688749) (lf 62125695688749)) (node (lf 64327135158293) (lf 1062954524547579912) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147447) (lf 9003001974662858768392) (lf 8121147447) (lf 8121147447))) (node (node (lf 83417800140907063963435012) (lf 9297861653864642740240) (lf 129756868477032) (lf 83417800140907063963435012)) (node (lf 8120623145) (lf 927837185984806956) (lf 8120623145) (lf 8120623145)) (node (lf 138003407855819) (lf 882810541734133802) (lf 138003407855819) (lf 138003407855819)) (node (lf 1139548160517701820) (lf 6567788569145960087572) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 103914386186389) (lf 9298140877041540218896) (lf 103914386186389) (lf 103914386186389)) (node (lf 516143) (lf 8855274920576303972398) (lf 516143) (lf 516143)) (node (lf 2007269) (lf 122610043633734) (lf 2007269) (lf 2007269)) (node (lf 3473695) (lf 9003074038853966594068) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13745036271623) (lf 3260771) (lf 114362765885488) (lf 13745036271623)) (node (lf 57727649128487) (lf 1117012562409111576) (lf 57727649128487) (lf 57727649128487)) (node (lf 43435743043599) (lf 8043735284817523802176) (lf 43435743043599) (lf 43435743043599)) (node (lf 13577380161132188991536) (lf 114358336487432) (lf 13577380161132188991536) (lf 13577380161132188991536))) (node (node (lf 13892968591) (lf 105557411594275) (lf 936857587298123844) (lf 13892968591)) (node (lf 62126769446929) (lf 92362466754600) (lf 62126769446929) (lf 62126769446929)) (node (lf 121510599237829) (lf 1004413776973873164) (lf 121510599237829) (lf 121510599237829)) (node (lf 136905775554777) (lf 7305676342096147333132) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 1677910023) (lf 837748699420786704) (lf 1677910023) (lf 1677910023)) (node (lf 94905178124558541550665770) (lf 138546787024940) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 68725718556701) (lf 122609103093808) (lf 68725718556701) (lf 68725718556701)) (node (lf 1958111) (lf 118757188304916) (lf 1958111) (lf 1958111))) (node (node (lf 8117414157133615939724) (lf 1134992876326060056) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1630403) (lf 9150666020136072118318) (lf 1630403) (lf 1630403)) (node (lf 8121032807) (lf 122609641062482) (lf 8121032807) (lf 8121032807)) (node (lf 3522863) (lf 1098969576328986662) (lf 3522863) (lf 3522863))))) (node (node (node (node (lf 155655) (lf 3547567) (lf 891806191687614506) (lf 155655)) (node (lf 1564815) (lf 131948911886360) (lf 1564815) (lf 1564815)) (node (lf 8486466157489704943750) (lf 1080969471201902644) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1941613) (lf 1099000919389798492) (lf 1941613) (lf 1941613))) (node (node (lf 5033271307) (lf 3309941) (lf 129749620686896) (lf 5033271307)) (node (lf 1053944579064422538) (lf 1080949679992438812) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 50033618231379) (lf 9150666041026793046100) (lf 50033618231379) (lf 50033618231379)) (node (lf 16309182643) (lf 846751503716155400) (lf 16309182643) (lf 16309182643))) (node (node (lf 936836693155233932) (lf 1080980466318344227) (lf 1098986069003403332) (lf 936836693155233932)) (node (lf 7852171315) (lf 1080956277062271016) (lf 7852171315) (lf 7852171315)) (node (lf 1540295949585891350) (lf 122609506353172) (lf 1540295949585891350) (lf 1540295949585891350)) (node (lf 16846119099) (lf 846753702739410956) (lf 16846119099) (lf 16846119099))) (node (node (lf 3959660571) (lf 954842291477315600) (lf 3959660571) (lf 3959660571)) (node (lf 33539064504365) (lf 1116998268757737516) (lf 33539064504365) (lf 33539064504365)) (node (lf 23623368736) (lf 1099000916571226162) (lf 23623368736) (lf 23623368736)) (node (lf 3318163) (lf 936856484565254164) (lf 3318163) (lf 3318163)))) (node (node (node (lf 4630585349) (lf 3440975) (lf 97863514603568) (lf 4630585349)) (node (lf 12953329809) (lf 113254932578328) (lf 12953329809) (lf 12953329809)) (node (lf 14698504331) (lf 1135039055815114804) (lf 14698504331) (lf 14698504331)) (node (lf 16980484325) (lf 9002641686692668473352) (lf 16980484325) (lf 16980484325))) (node (node (lf 24740957921293) (lf 3473791) (lf 1098997068280528946) (lf 24740957921293)) (node (lf 91277957943849737030778894) (lf 1116978477548339228) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 133605092909203) (lf 1004400582565707784) (lf 133605092909203) (lf 133605092909203)) (node (lf 136905641320661) (lf 909801898499457032) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 14161436819) (lf 981863889643962384) (lf 1098993771758911570) (lf 14161436819)) (node (lf 1107989974220161190) (lf 8855392010868080934952) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564376788) (lf 122610043371558) (lf 14564376788) (lf 14564376788)) (node (lf 139105067245789) (lf 114358605381644) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 18143888187405) (lf 7896071233846752313360) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115557187741) (lf 819750793317351470) (lf 106115557187741) (lf 106115557187741)) (node (lf 1990851) (lf 1004418178778546244) (lf 1990851) (lf 1990851)) (node (lf 3277077) (lf 1098992668220751892) (lf 3277077) (lf 3277077)))) (node (node (node (lf 4765048839) (lf 3244381) (lf 118760409694256) (lf 4765048839)) (node (lf 96218610196615) (lf 1080969471201902616) (lf 96218610196615) (lf 96218610196615)) (node (lf 15906513037) (lf 9150666024534118629430) (lf 15906513037) (lf 15906513037)) (node (lf 16040714415) (lf 6936741458422261956616) (lf 16040714415) (lf 16040714415))) (node (node (lf 1140973575) (lf 113254932439064) (lf 990906279848017980) (lf 1140973575)) (node (lf 35737416622097) (lf 8043708243428550230044) (lf 35737416622097) (lf 35737416622097)) (node (lf 64327135043605) (lf 860278797688422412) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130791) (lf 666609713886167052) (lf 16712130791) (lf 16712130791))) (node (node (lf 83418980840616371454885892) (lf 6715371526736136437776) (lf 1099008059235991656) (lf 83418980840616371454885892)) (node (lf 8120705077) (lf 1080959575597105196) (lf 8120705077) (lf 8120705077)) (node (lf 9224371956933029609626) (lf 1004413778987139114) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1056879) (lf 6936741465019331723284) (lf 1056879) (lf 1056879))) (node (node (lf 88521223348365) (lf 756690501989793816) (lf 88521223348365) (lf 88521223348365)) (node (lf 1564847) (lf 7896071250339426730030) (lf 1564847) (lf 1564847)) (node (lf 7986815079) (lf 1062958376529264710) (lf 7986815079) (lf 7986815079)) (node (lf 3211559) (lf 114360349753382) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13745036271621) (lf 3228009) (lf 14497218608) (lf 13745036271621)) (node (lf 3288670217) (lf 756690502258327580) (lf 3288670217) (lf 3288670217)) (node (lf 114912858300615) (lf 8855401031261475225664) (lf 114912858300615) (lf 114912858300615)) (node (lf 132507124990160) (lf 74773770403848) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 26939175854093) (lf 116561319460908) (lf 8707755023276515573828) (lf 26939175854093)) (node (lf 91882494649641645356941328) (lf 927833887449907240) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 119311307415701) (lf 1004423672578670604) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712122584) (lf 846753699786522636) (lf 16712122584) (lf 16712122584))) (node (node (lf 5838659603) (lf 963849490866208784) (lf 5838659603) (lf 5838659603)) (node (lf 103916399648939) (lf 963870381587218476) (lf 103916399648939) (lf 103916399648939)) (node (lf 121510733455517) (lf 14967046192) (lf 121510733455517) (lf 121510733455517)) (node (lf 8658067569) (lf 1098959680723877908) (lf 8658067569) (lf 8658067569))) (node (node (lf 270351) (lf 819747494782369816) (lf 270351) (lf 270351)) (node (lf 11953940565910645915652) (lf 864791188308672564) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 66528037642281) (lf 14966980712) (lf 66528037642281) (lf 66528037642281)) (node (lf 3162419) (lf 891806189405732906) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 1106053) (lf 3260741) (lf 1062963872678117418) (lf 1106053)) (node (lf 2214830105) (lf 819750793317302296) (lf 2214830105) (lf 2214830105)) (node (lf 7046995977) (lf 981897974504865844) (lf 7046995977) (lf 7046995977)) (node (lf 68727060930605) (lf 134155384815720) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403029131) (lf 3449251) (lf 846774593460338738) (lf 10403029131)) (node (lf 33538124898317) (lf 6715398554930970476572) (lf 33538124898317) (lf 33538124898317)) (node (lf 50033618214931) (lf 9298276025712291807322) (lf 50033618214931) (lf 50033618214931)) (node (lf 66528306159669) (lf 936856483759947784) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 1812111379) (lf 1117024662070427760) (lf 114362497695814) (lf 1812111379)) (node (lf 4094074901) (lf 9150404808059149271080) (lf 4094074901) (lf 4094074901)) (node (lf 119311441748119) (lf 122605479460884) (lf 119311441748119) (lf 119311441748119)) (node (lf 70926889558125) (lf 7748515293456293724172) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 10537361555) (lf 1116971880478572560) (lf 10537361555) (lf 10537361555)) (node (lf 68723570860077) (lf 1117005965339246636) (lf 68723570860077) (lf 68723570860077)) (node (lf 876647) (lf 122609506680892) (lf 876647) (lf 876647)) (node (lf 3178765) (lf 882786897804951572) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9463472261) (lf 3227987) (lf 909830483788398640) (lf 9463472261)) (node (lf 417827) (lf 131948911951896) (lf 417827) (lf 417827)) (node (lf 15906513099) (lf 7822284278442500816950) (lf 15906513099) (lf 15906513099)) (node (lf 7584211047) (lf 7231790284410349322248) (lf 7584211047) (lf 7584211047))) (node (node (lf 9887652997285959254020) (lf 79167790276624) (lf 7305793462074738245692) (lf 9887652997285959254020)) (node (lf 855780147877691534) (lf 8043600157037493141532) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8929206032956583854226) (lf 1004411577682149384) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 136905641205973) (lf 972892977360420872) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 46730922074131) (lf 6198808649475800924176) (lf 1099008065410072684) (lf 46730922074131)) (node (lf 4362526773) (lf 9150566937645734903848) (lf 4362526773) (lf 4362526773)) (node (lf 1794139) (lf 1062954526560845862) (lf 1794139) (lf 1794139)) (node (lf 139105067049149) (lf 118756651892748) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 51131384569869) (lf 9298023783451228373008) (lf 51131384569869) (lf 51131384569869)) (node (lf 105565801365660) (lf 981880382318608430) (lf 105565801365660) (lf 105565801365660)) (node (lf 7852597349) (lf 122608700686404) (lf 7852597349) (lf 7852597349)) (node (lf 3375389) (lf 990910675210174484) (lf 3375389) (lf 3375389)))) (node (node (node (lf 13355786375) (lf 3440993) (lf 1098986069003108400) (lf 13355786375)) (node (lf 100617059360903) (lf 1080977167783411736) (lf 100617059360903) (lf 100617059360903)) (node (lf 1062970472298791108) (lf 9298023806540972556346) (lf 1062970472298791108) (lf 1062970472298791108)) (node (lf 70926084186217) (lf 972870987127537672) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 9731956875) (lf 107212853051420) (lf 9002956967253887303740) (lf 9731956875)) (node (lf 26941055115281) (lf 9298113862040845713436) (lf 26941055115281) (lf 26941055115281)) (node (lf 119311307530437) (lf 1004400582834143244) (lf 119311307530437) (lf 119311307530437)) (node (lf 16577880247) (lf 8117234002149041668108) (lf 16577880247) (lf 16577880247))) (node (node (lf 85771907383428) (lf 7822176171160722800656) (lf 85771907383428) (lf 85771907383428)) (node (lf 4362412057) (lf 102258474123308) (lf 4362412057) (lf 4362412057)) (node (lf 8389369947) (lf 1062954526829281322) (lf 8389369947) (lf 8389369947)) (node (lf 14093889000144529899582) (lf 765693307493105684) (lf 14093889000144529899582) (lf 14093889000144529899582))) (node (node (lf 121508719763613) (lf 819740897712504856) (lf 121508719763613) (lf 121508719763613)) (node (lf 12953567420) (lf 9298023799943902789678) (lf 12953567420) (lf 12953567420)) (node (lf 6912794663) (lf 122609506795594) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 846767996390572070) (lf 3162411) (lf 3162411)))) (node (node (node (lf 2751602697) (lf 3244397) (lf 134154378182704) (lf 2751602697)) (node (lf 11342758024) (lf 7822176177757792567324) (lf 11342758024) (lf 11342758024)) (node (lf 114912858267791) (lf 9150566950839874437184) (lf 114912858267791) (lf 114912858267791)) (node (lf 7852679251) (lf 7231925392399170682888) (lf 7852679251) (lf 7852679251))) (node (node (lf 10035244958226898321416) (lf 136352529055788) (lf 114362363478084) (lf 10035244958226898321416)) (node (lf 92487031319405306755432466) (lf 1134999473395957800) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 134705007206549) (lf 1062972117002059788) (lf 134705007206549) (lf 134705007206549)) (node (lf 8389615723) (lf 945832893065068556) (lf 8389615723) (lf 8389615723))) (node (node (lf 12282159239) (lf 1134986279256424464) (lf 12282159239) (lf 12282159239)) (node (lf 138001394393259) (lf 1135007169977434156) (lf 138001394393259) (lf 138001394393259)) (node (lf 16980353237) (lf 134155384815664) (lf 16980353237) (lf 16980353237)) (node (lf 1056889) (lf 9002812830075578630164) (lf 1056889) (lf 1056889))) (node (node (lf 10551816850932691550222) (lf 1080956277062172696) (lf 10551816850932691550222) (lf 10551816850932691550222)) (node (lf 5839118407) (lf 1080963973643681844) (lf 5839118407) (lf 5839118407)) (node (lf 7315742795) (lf 1004423677276291154) (lf 7315742795) (lf 7315742795)) (node (lf 3424567) (lf 1098971775351783466) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1138823) (lf 3424585) (lf 9003074050948594499626) (lf 1138823)) (node (lf 2214797329) (lf 954858784151683096) (lf 2214797329) (lf 2214797329)) (node (lf 1663051) (lf 981901273039798324) (lf 1663051) (lf 1663051)) (node (lf 13429788191944845590572) (lf 6272523563778688778248) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 13624270987) (lf 3391869) (lf 882803390479368242) (lf 13624270987)) (node (lf 59927477755949) (lf 8855220867485170778140) (lf 59927477755949) (lf 59927477755949)) (node (lf 102158438020455122562727954) (lf 860264503768612872) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 66528305913909) (lf 882780300735184904) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 10134659219) (lf 783705503086870544) (lf 990900776652734534) (lf 10134659219)) (node (lf 1499191) (lf 7822284270745919422504) (lf 1499191) (lf 1499191)) (node (lf 118211661586583) (lf 105014500917286) (lf 118211661586583) (lf 118211661586583)) (node (lf 68727329235005) (lf 9002893890470824935436) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 12550627475) (lf 8855256889685120040976) (lf 12550627475) (lf 12550627475)) (node (lf 68723839311925) (lf 1135023662652096556) (lf 68723839311925) (lf 68723839311925)) (node (lf 1892581) (lf 1062972120223285308) (lf 1892581) (lf 1892581)) (node (lf 3326221) (lf 8117459186528457113620) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10000375941) (lf 3424597) (lf 990895278289027120) (lf 10000375941)) (node (lf 15302197380) (lf 954863182198259736) (lf 15302197380) (lf 15302197380)) (node (lf 15906611403) (lf 9298023804341949300790) (lf 15906611403) (lf 15906611403)) (node (lf 16175194347) (lf 8117233999950018412552) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537246859) (lf 878301992559493136) (lf 882808888037507132) (lf 10537246859)) (node (lf 8781505959233624260750) (lf 7822257242551085383708) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 64327672045651) (lf 122610043125768) (lf 64327672045651) (lf 64327672045651)) (node (lf 1117027414004498644) (lf 118756383457288) (lf 1117027414004498644) (lf 1117027414004498644))) (node (node (lf 46731190542357) (lf 7084252365015470014480) (lf 990907373722501202) (lf 46731190542357)) (node (lf 4362526761) (lf 95661001654316) (lf 4362526761) (lf 4362526761)) (node (lf 12765696388745191374874) (lf 105014769352746) (lf 12765696388745191374874) (lf 12765696388745191374874)) (node (lf 139104127525053) (lf 1062926485121990668) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 85837127663781805736280076) (lf 9150539902853831098384) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 138551351550108) (lf 8855256906177794457646) (lf 138551351550108) (lf 138551351550108)) (node (lf 7852564549) (lf 909835989198389318) (lf 7852564549) (lf 7852564549)) (node (lf 3522845) (lf 990873288862040084) (lf 3522845) (lf 3522845)))) (node (node (node (lf 13355901063) (lf 3539297) (lf 990900775847247920) (lf 13355901063)) (node (lf 1035927981128999046) (lf 1135023662652096536) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1062970471896088716) (lf 8855365002464456196160) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 13577380161132323242088) (lf 846751500763267080) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 11745222795) (lf 107214061027372) (lf 1062952873401057340) (lf 11745222795)) (node (lf 62125695672337) (lf 9298140883638609985564) (lf 62125695672337) (lf 62125695672337)) (node (lf 121510330785941) (lf 1004410478438940684) (lf 121510330785941) (lf 121510330785941)) (node (lf 2039929) (lf 747674510937079820) (lf 2039929) (lf 2039929))) (node (node (lf 954848892909928580) (lf 9297915697060171284496) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11511308769138041061416) (lf 117653515960364) (lf 11511308769138041061416) (lf 11511308769138041061416)) (node (lf 68725718605853) (lf 107764957872176) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056383) (lf 882786895388868628) (lf 2056383) (lf 2056383))) (node (node (lf 121508719730829) (lf 963856087935844376) (lf 121508719730829) (lf 121508719730829)) (node (lf 581699) (lf 8855392014166615818286) (lf 581699) (lf 581699)) (node (lf 16577781927) (lf 111063493050442) (lf 16577781927) (lf 16577781927)) (node (lf 3359023) (lf 114360350212134) (lf 3359023) (lf 3359023)))) (node (node (node (lf 92918464454789) (lf 3285391) (lf 1098993765584617520) (lf 92918464454789)) (node (lf 90068884478223274941366282) (lf 85765396987932) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8781650092566125297806) (lf 9298276011418640646208) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16577896691) (lf 801715507442368520) (lf 16577896691) (lf 16577896691))) (node (node (lf 79724190736521) (lf 105557613084724) (lf 945863680867319876) (lf 79724190736521)) (node (lf 133603213598867) (lf 8043564134837543878696) (lf 133603213598867) (lf 133603213598867)) (node (lf 9003002018649834406036) (lf 1004396185324437524) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16980599027) (lf 1062926485121531916) (lf 16980599027) (lf 16980599027))) (node (node (lf 1677910037) (lf 7084333429808762830864) (lf 1677910037) (lf 1677910037)) (node (lf 9224227824150620029082) (lf 1080966172666970156) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135028616763703452) (lf 891817741525762098) (lf 1135028616763703452) (lf 1135028616763703452)) (node (lf 3162371) (lf 936852086518677524) (lf 3162371) (lf 3162371))) (node (node (lf 1564833) (lf 3490021400) (lf 1564833) (lf 1564833)) (node (lf 47834057990151) (lf 954865381221548084) (lf 47834057990151) (lf 47834057990151)) (node (lf 16846266603) (lf 122610312216668) (lf 16846266603) (lf 16846266603)) (node (lf 3440955) (lf 846770195413827626) (lf 3440955) (lf 3440955)))))) (node (node (node (node (node (lf 286725) (lf 3473729) (lf 8707746001783609655338) (lf 286725)) (node (lf 1826971) (lf 116553870049304) (lf 1826971) (lf 1826971)) (node (lf 963883583311200390) (lf 954868679756480564) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 16846250187) (lf 120959097700444) (lf 16846250187) (lf 16846250187))) (node (node (lf 92368641532036) (lf 3539313) (lf 120953259130928) (lf 92368641532036)) (node (lf 128655344124075) (lf 954848888547016732) (lf 128655344124075) (lf 128655344124075)) (node (lf 16174948497) (lf 8855419056655101018196) (lf 16174948497) (lf 16174948497)) (node (lf 16577880243) (lf 7748479262460251439112) (lf 16577880243) (lf 16577880243))) (node (node (lf 114909770817673) (lf 954868679756480547) (lf 1098997069488488516) (lf 114909770817673)) (node (lf 1089973376620322962) (lf 864783491727261736) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 65426781003847) (lf 1004410478975811604) (lf 65426781003847) (lf 65426781003847)) (node (lf 16846315707) (lf 7305757406889440149516) (lf 16846315707) (lf 16846315707))) (node (node (lf 1269787) (lf 837748699420852240) (lf 1269787) (lf 1269787)) (node (lf 35738222026797) (lf 963875879145439276) (lf 35738222026797) (lf 35738222026797)) (node (lf 23623073824) (lf 1004423675128807474) (lf 23623073824) (lf 23623073824)) (node (lf 3260675) (lf 8707709960891962720276) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3293515) (lf 945853783786012720) (lf 1089541)) (node (lf 532513) (lf 100059182432280) (lf 532513) (lf 532513)) (node (lf 15772278987) (lf 1117012562409111604) (lf 15772278987) (lf 15772278987)) (node (lf 139104396091621) (lf 8117197971152999383048) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1155085) (lf 3383707) (lf 1098992670234017842) (lf 1155085)) (node (lf 26941189316623) (lf 954848888547082268) (lf 26941189316623) (lf 26941189316623)) (node (lf 133605361361107) (lf 860280996443275272) (lf 133605361361107) (lf 133605361361107)) (node (lf 112434676543674628493180980) (lf 8117459179931387346952) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 14161207443) (lf 927820693310210064) (lf 990902975675990090) (lf 14161207443)) (node (lf 100617327796375) (lf 8855364989270316662824) (lf 100617327796375) (lf 100617327796375)) (node (lf 9076798001593970114710) (lf 1004413778718703654) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 114852675792889672121417788) (lf 909804097522712588) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1286173) (lf 9150422809263519252496) (lf 1286173) (lf 1286173)) (node (lf 68723570810925) (lf 1117024657037197356) (lf 68723570810925) (lf 68723570810925)) (node (lf 1990887) (lf 1004413780731969604) (lf 1990887) (lf 1990887)) (node (lf 3490065) (lf 990906277163663380) (lf 3490065) (lf 3490065)))) (node (node (node (lf 1105927) (lf 3539287) (lf 909834881834975280) (lf 1105927)) (node (lf 88859811084653856798556166) (lf 927847081589604376) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 14027366541) (lf 9150539923744552026166) (lf 14027366541) (lf 14027366541)) (node (lf 16040943791) (lf 6936723444023752441864) (lf 16040943791) (lf 16040943791))) (node (node (lf 702640716170477700) (lf 4496654360) (lf 8707755018878469062716) (lf 702640716170477700)) (node (lf 35737416622121) (lf 9150449837458353291292) (lf 35737416622121) (lf 35737416622121)) (node (lf 64327672045637) (lf 1098983321566609416) (lf 64327672045637) (lf 64327672045637)) (node (lf 7986896951) (lf 1062924286098735112) (lf 7986896951) (lf 7986896951))) (node (node (lf 83418980732527781374738436) (lf 756683905188560912) (lf 134154915053672) (lf 83418980732527781374738436)) (node (lf 8120623129) (lf 954858784151683116) (lf 8120623129) (lf 8120623129)) (node (lf 9224371956933029675210) (lf 1004410480452206634) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1139544861982818492) (lf 6936723450620822208532) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 121506572230805) (lf 9150666003643397701648) (lf 121506572230805) (lf 121506572230805)) (node (lf 1581247) (lf 9150422825756193669166) (lf 1581247) (lf 1581247)) (node (lf 1876165) (lf 1004423676470984774) (lf 1876165) (lf 1876165)) (node (lf 3490079) (lf 846767993437683750) (lf 3490079) (lf 3490079)))) (node (node (node (lf 22541129293831) (lf 3309923) (lf 111057654333488) (lf 22541129293831)) (node (lf 2751782921) (lf 1135026961187029016) (lf 2751782921) (lf 2751782921)) (node (lf 1504262753983479878) (lf 8855392024062220468288) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 132507192107217) (lf 945830694041813000) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 7600842263877932630150) (lf 105557613084716) (lf 972886384317087812) (lf 7600842263877932630150)) (node (lf 91880723694654925561987088) (lf 819747494782402600) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 134705007239381) (lf 114362028228620) (lf 134705007239381) (lf 134705007239381)) (node (lf 136905708437720) (lf 765688909446594572) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 3691192343) (lf 864770297587662864) (lf 3691192343) (lf 3691192343)) (node (lf 94905178124558541550665754) (lf 864791188308672556) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492372788973043740) (lf 13960208432) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 1958079) (lf 990873288056373268) (lf 1958079) (lf 1958079))) (node (node (lf 8117414155484147122316) (lf 92361929850904) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1663171) (lf 9298239972726016966702) (lf 1663171) (lf 1663171)) (node (lf 7584161893) (lf 14967046352) (lf 7584161893) (lf 7584161893)) (node (lf 3178801) (lf 9003074048749571244070) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 155659) (lf 3178821) (lf 9002902914162754109482) (lf 155659)) (node (lf 1826959) (lf 136347495268376) (lf 1826959) (lf 1826959)) (node (lf 7047012421) (lf 1116998268757737524) (lf 7047012421) (lf 7047012421)) (node (lf 68727060930667) (lf 129755190755432) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 2885902347) (lf 3342709) (lf 134148204068912) (lf 2885902347)) (node (lf 33538393350187) (lf 1116978477548273692) (lf 33538393350187) (lf 33538393350187)) (node (lf 63228026200147) (lf 9298239993616737894484) (lf 63228026200147) (lf 63228026200147)) (node (lf 9224480056519836713138) (lf 8707709954294892953608) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 936836693155233928) (lf 1135023662652096547) (lf 9003074065242245660740) (lf 936836693155233928)) (node (lf 33538661834773) (lf 1116985074618105896) (lf 33538661834773) (lf 33538661834773)) (node (lf 1540295949585793046) (lf 1004418175557320724) (lf 1540295949585793046) (lf 1540295949585793046)) (node (lf 9298289549712696230074) (lf 8707709956493916209164) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 6107144219) (lf 963849490866274320) (lf 6107144219) (lf 6107144219)) (node (lf 33539064504349) (lf 1135012667535654956) (lf 33539064504349) (lf 33539064504349)) (node (lf 843877) (lf 882810542942093372) (lf 843877) (lf 843877)) (node (lf 3326211) (lf 7748515297854340235284) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 1062947375842476080) (lf 1409392645)) (node (lf 105563922071696) (lf 116553870114840) (lf 105563922071696) (lf 105563922071696)) (node (lf 8634058124478159274122) (lf 1135043453861691444) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1135039063399416036) (lf 6272559592575707807752) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9887580933094851559428) (lf 3506559) (lf 1062947375842918450) (lf 9887580933094851559428)) (node (lf 96218744414351) (lf 1134992876326256668) (lf 96218744414351) (lf 96218744414351)) (node (lf 8929206034056162730178) (lf 882810539452432392) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 139104664576213) (lf 118761215557640) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 7748434236364146507923) (lf 1080943082922508304) (lf 14497218664) (lf 7748434236364146507923)) (node (lf 1107989974220161174) (lf 9298113868637915480104) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 136354006221012) (lf 1004423674323501094) (lf 136354006221012) (lf 136354006221012)) (node (lf 139105067245757) (lf 1062963870664851468) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 33537050976269) (lf 8043645186436697161744) (lf 33537050976269) (lf 33537050976269)) (node (lf 139101174472891) (lf 864786790262145070) (lf 139101174472891) (lf 139101174472891)) (node (lf 1089999768121016514) (lf 122610043617348) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3293461) (lf 8117513229723985657876) (lf 3293461) (lf 3293461)))) (node (node (node (lf 9597689991) (lf 3318163) (lf 990899676335603760) (lf 9597689991)) (node (lf 127005338443943) (lf 1116998268757737496) (lf 127005338443943) (lf 127005338443943)) (node (lf 15906611397) (lf 7600923351756606799930) (lf 15906611397) (lf 15906611397)) (node (lf 8855513644349823500462) (lf 7231889363602151653384) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 3154255887) (lf 113254932701208) (lf 114361826607164) (lf 3154255887)) (node (lf 62126769446959) (lf 8043735265026314502172) (lf 62126769446959) (lf 62126769446959)) (node (lf 12544308438262509879316) (lf 1004393985764278284) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712130775) (lf 6936642381429482881036) (lf 16712130775) (lf 16712130775))) (node (node (lf 83418980840616371656237060) (lf 6862945479326081286160) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3557105689) (lf 1116988373152940076) (lf 3557105689) (lf 3557105689)) (node (lf 9224371956382669815962) (lf 1004418177033715754) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007735) (lf 7231889370199221420052) (lf 1007735) (lf 1007735))) (node (node (lf 103914654638229) (lf 85764859985944) (lf 103914654638229) (lf 103914654638229)) (node (lf 1581121) (lf 8043645202929371578414) (lf 1581121) (lf 1581121)) (node (lf 7047274567) (lf 1062972120894373958) (lf 7047274567) (lf 7047274567)) (node (lf 3227943) (lf 91266444820518) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1677795333) (lf 3309929) (lf 120960238452784) (lf 1677795333)) (node (lf 7046832169) (lf 6420223628153316507676) (lf 7046832169) (lf 7046832169)) (node (lf 131405666967755) (lf 9150548936441364922432) (lf 131405666967755) (lf 131405666967755)) (node (lf 16175186128) (lf 1062924286098276360) (lf 16175186128) (lf 16175186128))) (node (node (lf 26939175837705) (lf 117660831105068) (lf 9002902928456405270596) (lf 26939175837705)) (node (lf 1466419) (lf 954855485616783400) (lf 1466419) (lf 1466419)) (node (lf 134704738771093) (lf 105012756545548) (lf 134704738771093) (lf 134704738771093)) (node (lf 16712106200) (lf 882782497342357516) (lf 16712106200) (lf 16712106200))) (node (node (lf 5838921751) (lf 981863889644126224) (lf 5838921751) (lf 5838921751)) (node (lf 103916399648923) (lf 981884780365135916) (lf 103916399648923) (lf 103916399648923)) (node (lf 16980353243) (lf 122610311200816) (lf 16980353243) (lf 16980353243)) (node (lf 1056893) (lf 6936777493816350752788) (lf 1056893) (lf 1056893))) (node (node (lf 221207) (lf 864783491727163416) (lf 221207) (lf 221207)) (node (lf 14295801989) (lf 954863182198259764) (lf 14295801989) (lf 14295801989)) (node (lf 7584161833) (lf 129756332286060) (lf 7584161833) (lf 7584161833)) (node (lf 3277107) (lf 118758664699946) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1138821) (lf 3293509) (lf 9002956957358282653738) (lf 1138821)) (node (lf 2214830097) (lf 837765192095219736) (lf 2214830097) (lf 2214830097)) (node (lf 180324605132808) (lf 1117005965339246644) (lf 180324605132808) (lf 180324605132808)) (node (lf 13429788193594314408036) (lf 1099008059235991615) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 11476770955) (lf 3187075) (lf 8707709977384637136946) (lf 11476770955)) (node (lf 59927477723179) (lf 7084333436405832597532) (lf 59927477723179) (lf 59927477723179)) (node (lf 102158438020456222141603906) (lf 9298276037806919712880) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 68727597867093) (lf 7748515291257270468616) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 3422724115) (lf 702640708586242064) (lf 1098992671576195142) (lf 3422724115)) (node (lf 7852236853) (lf 7822257249148155150376) (lf 7852236853) (lf 7852236853)) (node (lf 135804250415303) (lf 1062972117538930708) (lf 135804250415303) (lf 135804250415303)) (node (lf 70926889558109) (lf 8117450174931155845132) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 10537361547) (lf 1134986279256490000) (lf 10537361547) (lf 10537361547)) (node (lf 68723570860061) (lf 981901273039798316) (lf 68723570860061) (lf 68723570860061)) (node (lf 942183) (lf 1004418178241675324) (lf 942183) (lf 942183)) (node (lf 3195149) (lf 8707745989688981749780) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10000343173) (lf 3277139) (lf 114361826246704) (lf 10000343173)) (node (lf 15369314437) (lf 136347495333912) (lf 15369314437) (lf 15369314437)) (node (lf 14027415693) (lf 8043645207327418089526) (lf 14027415693) (lf 14027415693)) (node (lf 7584211023) (lf 7305577260705321746440) (lf 7584211023) (lf 7584211023))) (node (node (lf 9887652997286160605188) (lf 79169333854224) (lf 936856487249608764) (lf 9887652997286160605188)) (node (lf 1071961176664260774) (lf 9150404801462079504412) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 8929206034056095482002) (lf 909832137216704520) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 139104664461525) (lf 8117513223126915891208) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 29139004465171) (lf 702640709660016656) (lf 990910679370924114) (lf 29139004465171)) (node (lf 3691421737) (lf 9150666016837537234984) (lf 3691421737) (lf 3691421737)) (node (lf 51133398278219) (lf 1062972118746890278) (lf 51133398278219) (lf 51133398278219)) (node (lf 139104664527069) (lf 1062968268711362572) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 85835946946058649289785356) (lf 9150512881256066826256) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 138551351550138) (lf 1080959575597154350) (lf 138551351550138) (lf 138551351550138)) (node (lf 7047258181) (lf 1062957277017636932) (lf 7047258181) (lf 7047258181)) (node (lf 3391773) (lf 118757188763668) (lf 3391773) (lf 3391773)))) (node (node (node (lf 11208351879) (lf 3473761) (lf 114362497417264) (lf 11208351879)) (node (lf 819750800968704134) (lf 981901273039798296) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 990906280788394124) (lf 8043735281518988918842) (lf 990906280788394124) (lf 990906280788394124)) (node (lf 62129722695729) (lf 765686710423339016) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 9731956871) (lf 954848888546943004) (lf 118759873118268) (lf 9731956871)) (node (lf 62125695672361) (lf 8043744272225569259548) (lf 62125695672361) (lf 62125695672361)) (node (lf 134704738771155) (lf 860290892316508172) (lf 134704738771155) (lf 134704738771155)) (node (lf 16577781975) (lf 666609717644263436) (lf 16577781975) (lf 16577781975))) (node (node (lf 954848892909928580) (lf 7895963147455695224848) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 8120705065) (lf 105557411659820) (lf 8120705065) (lf 8120705065)) (node (lf 6241869853) (lf 1099000916034355242) (lf 6241869853) (lf 6241869853)) (node (lf 2056439) (lf 9002776801278559600660) (lf 2056439) (lf 2056439))) (node (node (lf 103914386137229) (lf 864776894657298456) (lf 103914386137229) (lf 103914386137229)) (node (lf 106115624304800) (lf 9150512897748741242926) (lf 106115624304800) (lf 106115624304800)) (node (lf 16040911047) (lf 1004418179181199434) (lf 16040911047) (lf 16040911047)) (node (lf 3195179) (lf 936856485773213734) (lf 3195179) (lf 3195179)))) (node (node (node (lf 2751668233) (lf 3260781) (lf 990907372917112880) (lf 2751668233)) (node (lf 1400875) (lf 8855193845887406506012) (lf 1400875) (lf 1400875)) (node (lf 131405532717255) (lf 9298140903429819285568) (lf 131405532717255) (lf 131405532717255)) (node (lf 7852679219) (lf 7305712368694143107080) (lf 7852679219) (lf 7852679219))) (node (node (lf 10035244966473436872716) (lf 138551552344108) (lf 1062963874422947908) (lf 10035244966473436872716)) (node (lf 102816619585683) (lf 783718697629237288) (lf 102816619585683) (lf 102816619585683)) (node (lf 134704470204565) (lf 1099000914021089292) (lf 134704470204565) (lf 134704470204565)) (node (lf 8389615707) (lf 118756651433996) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429642887) (lf 783705503489703952) (lf 14429642887) (lf 14429642887)) (node (lf 138001260109979) (lf 864793387331960876) (lf 138001260109979) (lf 138001260109979)) (node (lf 14832803997) (lf 1004406082942500914) (lf 14832803997) (lf 14832803997)) (node (lf 1056881) (lf 7231970434992514236436) (lf 1056881) (lf 1056881))) (node (node (lf 1319067) (lf 1116985074618007576) (lf 1319067) (lf 1319067)) (node (lf 6912860231) (lf 1116992771199516724) (lf 6912860231) (lf 6912860231)) (node (lf 7315742763) (lf 122609640210514) (lf 7315742763) (lf 7315742763)) (node (lf 3309881) (lf 9002812842170206535722) (lf 3309881) (lf 3309881))))) (node (node (node (node (lf 1204359) (lf 3457353) (lf 846774590507466800) (lf 1204359)) (node (lf 4362346521) (lf 981880382318559256) (lf 4362346521) (lf 4362346521)) (node (lf 12175256455500754599946) (lf 1080980466318344244) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13429788193594314358828) (lf 630578717843881992) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 11476885643) (lf 3416479) (lf 8707746006181656166450) (lf 11476885643)) (node (lf 59926672416781) (lf 9150368772665060474908) (lf 59926672416781) (lf 59926672416781)) (node (lf 102158438020456222074355730) (lf 1004379691844468744) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 68727329169461) (lf 8707745983091911983112) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 10403094675) (lf 79168327057424) (lf 8707854103567829532742) (lf 10403094675)) (node (lf 3691405351) (lf 7896071247040891846696) (lf 3691405351) (lf 3691405351)) (node (lf 9076798002144061571270) (lf 860285396503117862) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68726792364093) (lf 8117459182130410602508) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14698111123) (lf 9150404794865009737744) (lf 14698111123) (lf 14698111123)) (node (lf 35738221912093) (lf 1080981565829988396) (lf 35738221912093) (lf 35738221912093)) (node (lf 1925349) (lf 1099000917242314812) (lf 1925349) (lf 1925349)) (node (lf 3375377) (lf 891794097059708948) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1155205) (lf 3359063) (lf 103361072824368) (lf 1155205)) (node (lf 15302197380) (lf 1080963973643681816) (lf 15302197380) (lf 15302197380)) (node (lf 14832722061) (lf 8043708257722201391158) (lf 14832722061) (lf 14832722061)) (node (lf 16175194343) (lf 666607518621007880) (lf 16175194343) (lf 16175194343))) (node (node (lf 86321394720901) (lf 878307490117713936) (lf 8707746011679214305340) (lf 86321394720901)) (node (lf 26941189365801) (lf 8855274910680699322396) (lf 26941189365801) (lf 26941189365801)) (node (lf 51132995624981) (lf 1004423672310235144) (lf 51132995624981) (lf 51132995624981)) (node (lf 1135041812513980628) (lf 1062968268442927112) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 29138736029701) (lf 7822122127965194256400) (lf 1098993765584797778) (lf 29138736029701)) (node (lf 4362526745) (lf 819750793317302316) (lf 4362526745) (lf 4362526745)) (node (lf 12765696388745191309338) (lf 860285396771553322) (lf 12765696388745191309338) (lf 12765696388745191309338)) (node (lf 1139548161054703836) (lf 1098955282677825548) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 85837127663780156267462668) (lf 9298113855443775946768) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 532543) (lf 9150404811357684154414) (lf 532543) (lf 532543)) (node (lf 16443613413) (lf 114362498408518) (lf 16443613413) (lf 16443613413)) (node (lf 3359007) (lf 9003001981259928535060) (lf 3359007) (lf 3359007)))) (node (node (node (lf 13356032135) (lf 3162467) (lf 108858631045168) (lf 13356032135)) (node (lf 1035927981531652230) (lf 981902372551442456) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1062970472298741900) (lf 9150512907644345892928) (lf 1062970472298741900) (lf 1062970472298741900)) (node (lf 13577312605488510992432) (lf 882780298319101960) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 13892706443) (lf 3490021411) (lf 1098981670956892220) (lf 13892706443)) (node (lf 35737416572945) (lf 9298239962830412316700) (lf 35737416572945) (lf 35737416572945)) (node (lf 134704470319301) (lf 891817738975625228) (lf 134704470319301) (lf 134704470319301)) (node (lf 8121147509) (lf 765688905688498188) (lf 8121147509) (lf 8121147509))) (node (node (lf 116558702747780) (lf 783705503087034384) (lf 116558702747780) (lf 116558702747780)) (node (lf 1531963) (lf 119852807651372) (lf 1531963) (lf 1531963)) (node (lf 8389369941) (lf 122608700391472) (lf 8389369941) (lf 8389369941)) (node (lf 2023663) (lf 891794094777827348) (lf 2023663) (lf 2023663))) (node (node (lf 6936696433977169445004) (lf 981870486713761816) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 614467) (lf 9150539919346505515054) (lf 614467) (lf 614467)) (node (lf 15503777959) (lf 122609103339594) (lf 15503777959) (lf 15503777959)) (node (lf 3408175) (lf 9002956955159259398182) (lf 3408175) (lf 3408175)))) (node (node (node (lf 756683911430455428) (lf 3375473) (lf 120960775323696) (lf 756683911430455428)) (node (lf 90068884532266470469812234) (lf 819740897712635932) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8781650092566125265038) (lf 8043735292514105196622) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16846332147) (lf 9002812823478508863496) (lf 16846332147) (lf 16846332147))) (node (node (lf 114908697059465) (lf 113254932578339) (lf 8707809066472044118084) (lf 114908697059465)) (node (lf 102266796662930) (lf 8855220874082240544808) (lf 102266796662930) (lf 102266796662930)) (node (lf 9002984002601856041108) (lf 105013292957716) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16980599019) (lf 1098955282677366796) (lf 16980599019) (lf 16980599019))) (node (node (lf 1677910025) (lf 7822203192758487072784) (lf 1677910025) (lf 1677910025)) (node (lf 9224227824150619963546) (lf 1116994970222805036) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1827035) (lf 1004411580500721714) (lf 1827035) (lf 1827035)) (node (lf 3187075) (lf 7748479269057321205780) (lf 3187075) (lf 3187075))) (node (node (lf 1826977) (lf 100059182366744) (lf 1826977) (lf 1826977)) (node (lf 56630687883271) (lf 1080966172666970164) (lf 56630687883271) (lf 56630687883271)) (node (lf 15906726091) (lf 14497079400) (lf 15906726091) (lf 15906726091)) (node (lf 3506491) (lf 8707709972986590625834) (lf 3506491) (lf 3506491)))))) (node (node (node (node (node (lf 548869) (lf 3506497) (lf 9002893906963499352106) (lf 548869)) (node (lf 1237135) (lf 117653515894808) (lf 1237135) (lf 1237135)) (node (lf 1035941177349128326) (lf 963875879145439284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 16846250155) (lf 122610311299164) (lf 16846250155) (lf 16846250155))) (node (node (lf 1138699) (lf 3178869) (lf 1062970465587003440) (lf 1138699)) (node (lf 128654538793098) (lf 963856087935975452) (lf 128654538793098) (lf 128654538793098)) (node (lf 131955422773392) (lf 9150566961834990714964) (lf 131955422773392) (lf 131955422773392)) (node (lf 16846315731) (lf 972880882732335112) (lf 16846315731) (lf 16846315731))) (node (node (lf 720655664502898824) (lf 954868679756505152) (lf 990899677141106756) (lf 720655664502898824)) (node (lf 4094074931) (lf 954855485616848936) (lf 4094074931) (lf 4094074931)) (node (lf 47834326425623) (lf 1004411578487455764) (lf 47834326425623) (lf 47834326425623)) (node (lf 16846250203) (lf 936852085981806604) (lf 16846250203) (lf 16846250203))) (node (node (lf 1946378259) (lf 864770297587728400) (lf 1946378259) (lf 1946378259)) (node (lf 35738222026781) (lf 981890277923356716) (lf 35738222026781) (lf 35738222026781)) (node (lf 193522637176864) (lf 1062954527366152242) (lf 193522637176864) (lf 193522637176864)) (node (lf 3285391) (lf 9002857866071852417044) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3342667) (lf 118759201587248) (lf 872488965)) (node (lf 10805813393) (lf 102258474123288) (lf 10805813393) (lf 10805813393)) (node (lf 13893197963) (lf 1135026961187029044) (lf 13893197963) (lf 13893197963)) (node (lf 16175177957) (lf 630578721601978376) (lf 16175177957) (lf 16175177957))) (node (node (lf 15944059559947) (lf 3408255) (lf 945853785262669874) (lf 15944059559947)) (node (lf 91277957943850287122169870) (lf 981870486713958428) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 120410819158163) (lf 105012487651336) (lf 120410819158163) (lf 120410819158163)) (node (lf 112434676557187076642734132) (lf 8707754990291166740488) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 12013756563) (lf 954842291477086224) (lf 1062960569982451786) (lf 12013756563)) (node (lf 135801968418983) (lf 7896161319033439420456) (lf 135801968418983) (lf 135801968418983)) (node (lf 136903762043093) (lf 122609506500646) (lf 136903762043093) (lf 136903762043093)) (node (lf 114852675792886373586534460) (lf 118761215590412) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 15944730714125) (lf 7600923328666862616592) (lf 15944730714125) (lf 15944730714125)) (node (lf 68723570810909) (lf 1135039055815114796) (lf 68723570810909) (lf 68723570810909)) (node (lf 1892547) (lf 114362364190788) (lf 1892547) (lf 1892547)) (node (lf 3522833) (lf 114359142252564) (lf 3522833) (lf 3522833)))) (node (node (node (lf 2617319431) (lf 3359067) (lf 114362363183152) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 954868679756480536) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15906611409) (lf 9298113876334496874550) (lf 15906611409) (lf 15906611409)) (node (lf 16040911055) (lf 747672311913824264) (lf 16040911055) (lf 16040911055))) (node (node (lf 1171471) (lf 13086588952) (lf 909830485801779260) (lf 1171471)) (node (lf 26941189333009) (lf 9298023790048298139676) (lf 26941189333009) (lf 26941189333009)) (node (lf 51132995510293) (lf 1099000913752653832) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986667575) (lf 1098953083654569992) (lf 7986667575) (lf 7986667575))) (node (node (lf 83418980840616371656237074) (lf 6420223621556246741008) (lf 1099008065946943596) (lf 83418980840616371656237074)) (node (lf 4362510377) (lf 963865983540641836) (lf 4362510377) (lf 4362510377)) (node (lf 8191345281055680184474) (lf 891817740988891178) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056891) (lf 765693303735009300) (lf 1056891) (lf 1056891))) (node (node (lf 103914386186381) (lf 9298239956233342550032) (lf 103914386186381) (lf 103914386186381)) (node (lf 1564859) (lf 7600923345159537033262) (lf 1564859) (lf 1564859)) (node (lf 1892455) (lf 108864469794886) (lf 1892455) (lf 1892455)) (node (lf 3522847) (lf 882796790993518630) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1140924423) (lf 3342691) (lf 1098989367538040880) (lf 1140924423)) (node (lf 7046766631) (lf 1117024657037197336) (lf 7046766631) (lf 7046766631)) (node (lf 1504262753983479822) (lf 9150539929242110165056) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 132507124990160) (lf 118756382998536) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 1187857) (lf 107215269134380) (lf 8117459212916736180292) (lf 1187857)) (node (lf 91882494649641645491191848) (lf 837761893560320040) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 121510599237781) (lf 1004418175020449804) (lf 121510599237781) (lf 121510599237781)) (node (lf 16712122612) (lf 8707628891700623392780) (lf 16712122612) (lf 16712122612))) (node (node (lf 5838675991) (lf 927820693310373904) (lf 5838675991) (lf 5838675991)) (node (lf 94905178124558541550600218) (lf 927841584031383596) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 14832853205) (lf 14966980656) (lf 14832853205) (lf 14832853205)) (node (lf 1126035162746568894) (lf 81370840170516) (lf 1126035162746568894) (lf 1126035162746568894))) (node (node (lf 8117414157133615890572) (lf 783718697226534936) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1728707) (lf 9298276001523035996206) (lf 1728707) (lf 1728707)) (node (lf 62129454227497) (lf 122610312151132) (lf 62129454227497) (lf 62129454227497)) (node (lf 3211569) (lf 801734195516145706) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 286739) (lf 3195205) (lf 118761215836202) (lf 286739)) (node (lf 8191210140627507527822) (lf 138546786959384) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 4765294601) (lf 1135012667535654964) (lf 4765294601) (lf 4765294601)) (node (lf 68727060930661) (lf 129757338239080) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5033517067) (lf 3252619) (lf 1099008059235991600) (lf 5033517067)) (node (lf 26941055131661) (lf 1134992876326191132) (lf 26941055131661) (lf 26941055131661)) (node (lf 50033483997203) (lf 9150666042126304673878) (lf 50033483997203) (lf 50033483997203)) (node (lf 2007157) (lf 9002857859474782650376) (lf 2007157) (lf 2007157))) (node (node (lf 936836693155217544) (lf 1080981565829988387) (lf 909835983359918150) (lf 936836693155217544)) (node (lf 64325524299827) (lf 1134999473396023336) (lf 64325524299827) (lf 64325524299827)) (node (lf 119311441748167) (lf 122610043224084) (lf 119311441748167) (lf 119311441748167)) (node (lf 2072701) (lf 7305793435686459179020) (lf 2072701) (lf 2072701))) (node (node (lf 3959644179) (lf 981863889644191760) (lf 3959644179) (lf 3959644179)) (node (lf 68723570860085) (lf 954876376337989676) (lf 68723570860085) (lf 68723570860085)) (node (lf 876645) (lf 1004410481660166204) (lf 876645) (lf 876645)) (node (lf 3350935) (lf 972885281584218132) (lf 3350935) (lf 3350935)))) (node (node (node (lf 4630618117) (lf 3490127) (lf 1098976173398310960) (lf 4630618117)) (node (lf 319523) (lf 117653515960344) (lf 319523) (lf 319523)) (node (lf 14027415749) (lf 7822257256844736544822) (lf 14027415749) (lf 14027415749)) (node (lf 1957999) (lf 666607514862911496) (lf 1957999) (lf 1957999))) (node (node (lf 9887652990688889487364) (lf 3539327) (lf 1098976173398753330) (lf 9887652990688889487364)) (node (lf 131403384971431) (lf 7084369465202851627036) (lf 131403384971431) (lf 131403384971431)) (node (lf 8043744303020015894674) (lf 1004410478170505224) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139104933028069) (lf 114358336946184) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 1220629) (lf 1116971880478343184) (lf 129756331606120) (lf 1220629)) (node (lf 1107989974220062870) (lf 8855401018067335692328) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16644776150) (lf 105014501376038) (lf 16644776150) (lf 16644776150)) (node (lf 139105067180253) (lf 945832894541742092) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 8855301925681393827856) (lf 51129237020685) (lf 51129237020685)) (node (lf 139100906021021) (lf 927837185984856110) (lf 139100906021021) (lf 139100906021021)) (node (lf 1876069) (lf 1004423676336767044) (lf 1876069) (lf 1876069)) (node (lf 3326229) (lf 945837292588253204) (lf 3326229) (lf 3326229)))) (node (node (node (lf 10134560903) (lf 3375457) (lf 107759119401008) (lf 10134560903)) (node (lf 100616656707719) (lf 1135012667535654936) (lf 100616656707719) (lf 100616656707719)) (node (lf 15906414733) (lf 7822284280641524072506) (lf 15906414733) (lf 15906414733)) (node (lf 1974385) (lf 7305676339897124077576) (lf 1974385) (lf 1974385))) (node (node (lf 5301739535) (lf 116561319460888) (lf 1062963873886076988) (lf 5301739535)) (node (lf 62125695688721) (lf 8855392004271011168284) (lf 62125695688721) (lf 62125695688721)) (node (lf 12544308438262509764628) (lf 860280996711710732) (lf 12544308438262509764628) (lf 12544308438262509764628)) (node (lf 16712130743) (lf 7231790286609372577804) (lf 16712130743) (lf 16712130743))) (node (node (lf 117108525670547) (lf 7084306408210998558736) (lf 117108525670547) (lf 117108525670547)) (node (lf 8120606761) (lf 1135002771930857516) (lf 8120606761) (lf 8120606761)) (node (lf 1810525) (lf 122610043404330) (lf 1810525) (lf 1810525)) (node (lf 1007727) (lf 936842190913880084) (lf 1007727) (lf 1007727))) (node (node (lf 121506840682645) (lf 783712100156669976) (lf 121506840682645) (lf 121506840682645)) (node (lf 4362575921) (lf 8855301942174068244526) (lf 4362575921) (lf 4362575921)) (node (lf 7047274535) (lf 1099000917913403462) (lf 7047274535) (lf 7047274535)) (node (lf 3309863) (lf 1098969576328527910) (lf 3309863) (lf 3309863)))) (node (node (node (lf 22541666230281) (lf 3178861) (lf 13959495728) (lf 22541666230281)) (node (lf 7046766601) (lf 756690502795198492) (lf 7046766601) (lf 7046766601)) (node (lf 114912858300559) (lf 9298122889031309770816) (lf 114912858300559) (lf 114912858300559)) (node (lf 16175169744) (lf 1098953083654111240) (lf 16175169744) (lf 16175169744))) (node (node (lf 82208726765350394861289480) (lf 119852807585827) (lf 909834883848290372) (lf 82208726765350394861289480)) (node (lf 32439284441139) (lf 1080956277062205480) (lf 32439284441139) (lf 32439284441139)) (node (lf 134705007206597) (lf 122604942589964) (lf 134705007206597) (lf 134705007206597)) (node (lf 2056315) (lf 891789696731316236) (lf 2056315) (lf 2056315))) (node (node (lf 12282159251) (lf 1080943082922672144) (lf 12282159251) (lf 12282159251)) (node (lf 138001394393267) (lf 1080963973643681836) (lf 138001394393267) (lf 138001394393267)) (node (lf 14832853149) (lf 12818645040) (lf 14832853149) (lf 14832853149)) (node (lf 8658067521) (lf 801722104512135188) (lf 8658067521) (lf 8658067521))) (node (node (lf 221199) (lf 954855485616750616) (lf 221199) (lf 221199)) (node (lf 1026937276495052932) (lf 963870381587218484) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 8121032745) (lf 134155385569396) (lf 8121032745) (lf 8121032745)) (node (lf 3309875) (lf 990885382684278826) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1204357) (lf 3342661) (lf 1062942977796407338) (lf 1204357)) (node (lf 4362346525) (lf 864786790262095896) (lf 4362346525) (lf 4362346525)) (node (lf 180326886850568) (lf 1135020364117164084) (lf 180326886850568) (lf 180326886850568)) (node (lf 13429734148749317144620) (lf 1099008066416705644) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 13624254603) (lf 3219847) (lf 9002857882564526833714) (lf 13624254603)) (node (lf 59926403964941) (lf 7822203199355556839452) (lf 59926403964941) (lf 59926403964941)) (node (lf 102157552558725185994768402) (lf 14967046207) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 68727597867061) (lf 972885280778911752) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 5570207763) (lf 756683904919994384) (lf 9002956972751445442630) (lf 5570207763)) (node (lf 7852171285) (lf 8855274917277769089064) (lf 7852171285) (lf 7852171285)) (node (lf 119311441649815) (lf 1099000914557960212) (lf 119311441649815) (lf 119311441649815)) (node (lf 68727329366109) (lf 882782499758440460) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12550643867) (lf 7084369458605781860368) (lf 12550643867) (lf 12550643867)) (node (lf 35738221977645) (lf 1080980466318344236) (lf 35738221977645) (lf 35738221977645)) (node (lf 942187) (lf 1004423675799896124) (lf 942187) (lf 942187)) (node (lf 3244301) (lf 9002893894868871446548) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122437) (lf 3293523) (lf 945859281344233520) (lf 1122437)) (node (lf 1376388) (lf 138546787024920) (lf 1376388) (lf 1376388)) (node (lf 15906463941) (lf 8855301946572114755638) (lf 15906463941) (lf 15906463941)) (node (lf 7584210991) (lf 936830095480487944) (lf 7584210991) (lf 7584210991))) (node (node (lf 86321394720907) (lf 107212047745040) (lf 7748515319844572790844) (lf 86321394720907)) (node (lf 1071961176664260750) (lf 7084387479601361141788) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 1744981) (lf 114362028195848) (lf 1744981) (lf 1744981)) (node (lf 1135043461982863588) (lf 9002956938666584981512) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 15944596496389) (lf 6420169578360718196752) (lf 118761349513298) (lf 15944596496389)) (node (lf 3691421721) (lf 9298239969427482083368) (lf 3691421721) (lf 3691421721)) (node (lf 67626072694859) (lf 1098983323579875366) (lf 67626072694859) (lf 67626072694859)) (node (lf 139104664527037) (lf 990868890815528972) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 85837127537679366701088780) (lf 8043735258429244735504) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1135012671898730652) (lf 1116988373152989230) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 7852630117) (lf 1062972120760156228) (lf 7852630117) (lf 7852630117)) (node (lf 3473693) (lf 1062968269248233492) (lf 3473693) (lf 3473693)))) (node (node (node (lf 13355835527) (lf 3490145) (lf 945864778902454320) (lf 13355835527)) (node (lf 1035927981531660455) (lf 1080980466318344216) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 1062963874826322060) (lf 8855392020763685584954) (lf 1062963874826322060) (lf 1062963874826322060)) (node (lf 70926084186161) (lf 8707628889501600137224) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 11745239183) (lf 954848888547205148) (lf 1062968271932588092) (lf 11745239183)) (node (lf 35737416605713) (lf 8855419025868775440412) (lf 35737416605713) (lf 35737416605713)) (node (lf 119311307530389) (lf 1004406080392364044) (lf 119311307530389) (lf 119311307530389)) (node (lf 16577781943) (lf 9002677717688710758412) (lf 16577781943) (lf 16577781943))) (node (node (lf 116558702747794) (lf 8855193839290336739344) (lf 116558702747794) (lf 116558702747794)) (node (lf 8120705049) (lf 113254932578348) (lf 8120705049) (lf 8120705049)) (node (lf 68725718605909) (lf 122608163455024) (lf 68725718605909) (lf 68725718605909)) (node (lf 2056431) (lf 801722100888240148) (lf 2056431) (lf 2056431))) (node (node (lf 121506572181645) (lf 927827290380009496) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953567392) (lf 9298086850338686091310) (lf 12953567392) (lf 12953567392)) (node (lf 16040911015) (lf 122610043666506) (lf 16040911015) (lf 16040911015)) (node (lf 3244331) (lf 882796793409601574) (lf 3244331) (lf 3244331)))) (node (node (node (lf 79790579942186610048679940) (lf 3309933) (lf 115455700910128) (lf 79790579942186610048679940)) (node (lf 32438747504683) (lf 9150341751067296202780) (lf 32438747504683) (lf 32438747504683)) (node (lf 113813078204559) (lf 9150666030031676768320) (lf 113813078204559) (lf 113813078204559)) (node (lf 7986896947) (lf 7748434226463977652232) (lf 7986896947) (lf 7986896947))) (node (node (lf 10035244966473436872712) (lf 107214061076526) (lf 1098992671441977412) (lf 10035244966473436872712)) (node (lf 133603213631667) (lf 7084333443002902364200) (lf 133603213631667) (lf 133603213631667)) (node (lf 9003002018649834406084) (lf 860278798225293332) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8389615675) (lf 990868890009862156) (lf 8389615675) (lf 8389615675))) (node (node (lf 14429905047) (lf 6715398548333900709904) (lf 14429905047) (lf 14429905047)) (node (lf 7010609527555859234970) (lf 927843783054671916) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 139103053717661) (lf 882810542271004722) (lf 139103053717661) (lf 139103053717661)) (node (lf 8657969217) (lf 7305757411287486660628) (lf 8657969217) (lf 8657969217))) (node (node (lf 1319063) (lf 1134999473395925016) (lf 1319063) (lf 1319063)) (node (lf 5302181895) (lf 1135007169977434164) (lf 5302181895) (lf 5302181895)) (node (lf 7181262891) (lf 1062972121699680338) (lf 7181262891) (lf 7181262891)) (node (lf 3359035) (lf 7231970447087142141994) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 1204363) (lf 3162443) (lf 882803388063301680) (lf 1204363)) (node (lf 270361) (lf 1080959575597105176) (lf 270361) (lf 270361)) (node (lf 12175328513094792527882) (lf 1117009263874179124) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 139104396091627) (lf 6936606350433440595976) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 13624369291) (lf 3506557) (lf 9002893911361545863218) (lf 13624369291)) (node (lf 59927477723149) (lf 819740897712701468) (lf 59927477723149) (lf 59927477723149)) (node (lf 120410953392339) (lf 860268901815189512) (lf 120410953392339) (lf 120410953392339)) (node (lf 112434676557187077582389332) (lf 9002893888271801679880) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 12013707411) (lf 819734300642705424) (lf 1062958370959196230) (lf 12013707411)) (node (lf 7986405415) (lf 8855301938875533361192) (lf 7986405415) (lf 7986405415)) (node (lf 8191327264458147414166) (lf 860290894061338662) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 114852675792889672658419804) (lf 891789699013197836) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 12550627467) (lf 7084387473004291375120) (lf 12550627467) (lf 12550627467)) (node (lf 68723839311917) (lf 1117010363385823276) (lf 68723839311917) (lf 68723839311917)) (node (lf 1990885) (lf 891820491177246788) (lf 1990885) (lf 1990885)) (node (lf 3408145) (lf 9002902902068126203924) (lf 3408145) (lf 3408145)))) (node (node (node (lf 1220741) (lf 3408215) (lf 1062952873400696880) (lf 1220741)) (node (lf 1867908) (lf 1116992771199516696) (lf 1867908) (lf 1867908)) (node (lf 15906463885) (lf 7896161326730020814902) (lf 15906463885) (lf 15906463885)) (node (lf 16175194319) (lf 8707529810309797806088) (lf 16175194319) (lf 16175194319))) (node (node (lf 9731940485) (lf 1080971122617221136) (lf 9002893916859104002108) (lf 9731940485)) (node (lf 35737416622125) (lf 7600923335263932383260) (lf 35737416622125) (lf 35737416622125)) (node (lf 64327135158341) (lf 105012488110088) (lf 64327135158341) (lf 64327135158341)) (node (lf 1135043461982748884) (lf 1098997065461956616) (lf 1135043461982748884) (lf 1135043461982748884))) (node (node (lf 46732801155093) (lf 8855139796094808195088) (lf 120960775422044) (lf 46732801155093)) (node (lf 8120705079) (lf 837765192095219756) (lf 8120705079) (lf 8120705079)) (node (lf 121510733439179) (lf 860290894329774122) (lf 121510733439179) (lf 121510733439179)) (node (lf 1139548161054703804) (lf 9003074034455920082956) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 85837127663781805736230924) (lf 9150548910053085855760) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 516155) (lf 7084387489496965791790) (lf 516155) (lf 516155)) (node (lf 1941733) (lf 122609506762822) (lf 1941733) (lf 1941733)) (node (lf 3408159) (lf 1062930883168501780) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7305658333200028598407) (lf 3195235) (lf 1062958370958917680) (lf 7305658333200028598407)) (node (lf 1384489) (lf 1117010363385823256) (lf 1384489) (lf 1384489)) (node (lf 1695823) (lf 9298086860234290741312) (lf 1695823) (lf 1695823)) (node (lf 13577380161132323242032) (lf 891787497708060680) (lf 13577380161132323242032) (lf 13577380161132323242032))) (node (node (lf 11745222791) (lf 4496719916) (lf 9003074060844199149628) (lf 11745222791)) (node (lf 62126769446953) (lf 9298275991627431346204) (lf 62126769446953) (lf 62126769446953)) (node (lf 117112149942421) (lf 1004411577950584844) (lf 117112149942421) (lf 117112149942421)) (node (lf 8121131113) (lf 6936741460621285212172) (lf 8121131113) (lf 8121131113))) (node (node (lf 1237015) (lf 79168327221264) (lf 1237015) (lf 1237015)) (node (lf 33539064487979) (lf 131948911951916) (lf 33539064487979) (lf 33539064487979)) (node (lf 6241820701) (lf 108864469516336) (lf 6241820701) (lf 6241820701)) (node (lf 2023647) (lf 114359141793812) (lf 2023647) (lf 2023647))) (node (node (lf 8117288054694580748428) (lf 1080949679992307736) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 680003) (lf 9298113871936450363438) (lf 680003) (lf 680003)) (node (lf 1108016365720617126) (lf 1062972121162809418) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3457327) (lf 118758396723238) (lf 3457327) (lf 3457327)))) (node (node (node (lf 79174032212100) (lf 3457393) (lf 14496366640) (lf 79174032212100)) (node (lf 102816082649227) (lf 837755296490553372) (lf 102816082649227) (lf 102816082649227)) (node (lf 8781650092016033906830) (lf 9150666037728258162766) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16443662547) (lf 7231970428395444469768) (lf 16443662547) (lf 16443662547))) (node (node (lf 88520417976457) (lf 116553870237748) (lf 990910678431400004) (lf 88520417976457)) (node (lf 133053390700723) (lf 9150368779262130241576) (lf 133053390700723) (lf 133053390700723)) (node (lf 9003002017000365523092) (lf 122605479002132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16980599003) (lf 801717706465624076) (lf 16980599003) (lf 16980599003))) (node (node (lf 1677893641) (lf 8855220860888101011472) (lf 1677893641) (lf 1677893641)) (node (lf 9224227823600260169882) (lf 1135009369000722476) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827031) (lf 114362028539954) (lf 1827031) (lf 1827031)) (node (lf 3195139) (lf 972880883537641492) (lf 3195139) (lf 3195139))) (node (node (lf 1269911) (lf 102258474057752) (lf 1269911) (lf 1269911)) (node (lf 98531217821735768159698950) (lf 1116994970222805044) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 15906726059) (lf 14967046248) (lf 15906726059) (lf 15906726059)) (node (lf 3522875) (lf 7305793452179133595690) (lf 3522875) (lf 3522875)))))))
set_option maxRecDepth 524288 in
private def p33423 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x15f42a645498afa15222a3c57d0a8d152e2be854a88170f8c205528f8b7e47fa926c3e7249948162e19204a51b08a490851a78afe469a8dbc3c9236d4a2e0609212a513221c351528790a61ec644987b080fb035c03e47bf8f7e07ca3f9c8930fe54a163208668a507095412b801324e54a0640a888aa4ff1eb444545db8bb61b9a93ec61f0c4a16b2205c05d0bba102a93dc0df01b6008a93cc2d305aa26ba258c3e7096149de1ce855f24cd49d61e580d70c3949ce2cd823aa4e3062c0dc526f8996130c87d526d8ee6157c92e926b843249a642d81b90f77202c3dd41b783720a7c0db5267844a479a932d265128a0b644ab526585ae0b8c5775263891614ea930c70106f147be8f781b687df00e41f7525f8c7a18ec2d648919126224292ec2190abe161a92dcc6518d6122c63852598eaa1cf2258c68b0961434e7c390d3098242fa92bd0531ed6130483d44b1825612c28f3c7790b0e479c8b3525587ca18242d6437b878e0dea929c121096549462bf852ca49f014412d524d8afa15fc256524b8bb6175c3b342f184660bc2924c2cf17a1491e380837aa48b0f9c2584677819a0aa22e8c5d10cee0c842cc82470f1e219a921c227075e15e48b4437d878e0df2920c3c70e020df28b4c19703c53c3630480a105113bee3b486970e450ae61e582b89dcf0f148b44edf8b8608fa76ecedd1dce3b7c1488f0c9dcf45341468ee69dbb3b7477582951df53ff614c8ffca47f0ad491ec6490c8a16b291dc231011209f2872d23b2202104487247d3852e1f4a91dc413081e446291cc32d04b948de216846d08b948d68c68792a463458c918923317d60d5c5fa5233867a0d146065231a2c628d4512833f145148be01f8152a45b1d54375522b8ed61c8a914c3c70cfa1a041bf5227805e488a912c231011e09f2911c5b907d51f4e2dc85f507b208c4044802f04fa1f4c1f54815909a20523edc5c50fb548862e186b68f5b21343d6521f807a08da90ec3590d45486e01e823ea43316f439b86b6a42f1ce48eac4e50d7145b61ec81af2356475475ac8170f5f20043d747db808608ea3ebceb51d8612fc74c47a38bba45b2362c141037105a611187750c6e0f0c066835d109e215445288810f7a1f6c45187a310fe485415480f501ee197c33082750b9e011c04480270bea16c413e87d90fae2134447878910c21f340088599048e05a436281f30ea60614377837ca42b18dc1e182cf019a0a9a909c0d7021548461d883d487a31db41de8225073e0f42907c6370c26197a906c7750b11482e11583d4a31716dc8c552098df61d9a903c3e30b0215fc20547eb811e09ea087c8950fd5042608781f90211481601f823ca4070b2416f897aa40304ac25a42f9804645cc17c832ca3ff00f411d51fd8afe45d40118193041d47ee45287daa3f316240db91f790a247d644e87b4a31f463c41446fb8dfa1bec2d651f38456035c08651f18c0219321ebc3c507ad47be0f780f4a3db063429e51eb8c6e0b24330447b8b02038c23d51e98e0612942a451e7900e215e42c8856a3cb00ec08e8022a3c71be40c88364a3c30f1c38491df8c761d9a8eec57d078e1c2c3b351db8d621d028ecc68b02560c028ebc0d70456041a0f3c67b0b5a1b2c35d41e583ca07d40f351c98b32472430d51d58622132c08a814a8b4f02742d385a30516066c0114791912e1e428e9c1d502a547463808766a39f1c5c30d51cd8b42166c20351cb8c2e16648e4c86f112a21728e3c6550c2d471638b84c90d49470e2f98616a38317d414b8616a37f00dc03f51bd818a07040e5820ea3770dc410751b9902221ce4478872a367074407f80c48fa746cc3e947878f0e222435251b78db205dc19651b58b3e0dac18151b3912a20328d8c01b002a01fa8d7c01b002a46b6080807ea35716ec01884cb07d546a626181170295469e36c81770a41469610c81f30b0e1ef4452884ea3470f7c339811709351eae43d87aa903f207c44a8792a34313b40ab519f8902467631f866aa33707e40fb82b90eba0cba30ec6410571057637f854882af057400b8156810b02540624083810a004c04146198c3a163c30c5199823a054a8cbc5f30c35047608e811b041d46563f58895110d11ee325847a856f0f2c15b51938b02192c23f51918b0211ea3e8c5c322151e3e3c787d0a307460c3e9518f914a21f240cc895103d1df63be8818a31b22543e9518b8e32186a434c0c5003e054a41ac78710691e063c088688fdb1e1c3f651898b8a08fa8c3c61b230b207c8c1c89510dd1f2e44b87ca904b17142df910885670f2c159478b8f1620928c0c7cb112e1f523e4c8950f9145fe1f083eea2fb03e48bdc85522f322043d15177844e02f40ef517582e205d4011517382e605bc01143d5878a0f528b8c6ff033215228b7c0cd059603da8b6c05d04b545ae1d5916984520f5244cc7f7114a22628b3c3bd07a1459608f83008d7f01e403d802281df02ac07746b98d7e167c35c5163a2c645941a88339147145968b18c39066e29328b1c34b06660d2451f4ffd853a0a3c7fe51618716313a8afc11f22bb1a04180515b83ee07fc0f151598b661b7c34f515783f208040f14ea3881a104c75151558b4a0bdc12e5153823e008c2d5830292f30b341718978a2a3015402c820ea29f0b341718980a29b0a7c14d82951db9) (ReplayFast.packedGroup 6 0x1c943ddc7bb114106460c886f906cd4bf61688b60a5f7014412c52f98b7e08e297bc1990a954bd60c6855b25e71bd429e52f18846152a968c21925a14b7696e8466a58b109c05148a9884611ea43ec6f7115218dc13b887d23f61fdc96282a6a5df030408552ed843628d2975c42325d3068c385854aa5cf1d74291466386ce09d415b465d8cc61d2c32e52c38432162293cc217247f1ddc8b34667961a0e0493c923f076230345b082d10ef208948b388070f4a4b0c4c992e70c5201cc07b880b019e2edc60a86410902199a973d2c3132649e491f83b1181a0e045868b6105a208943bc9167100a21fc40187f7100e1e941d78bff185201cc2f680f901ee1984331829703de1d3c1b352c3a4f248fc1d88579075e2ffc11380c1258618a424287db08b94b0e6068381044a2c345b082d10ef2459c402887f100647ec61492e70216120c96152e7818e035c5db863704ee0a9a972c7a5100d4b8e06b82b6a5c31de48b352df806e08f296ec41b08b54b6e31592d98d6a1cf2968d293259f47dc0dd52cb81ae4aea91fcaab24f22c3451a92cb132601bc91f92cf0abe155460f8c2501064b4296ac0cf08cd4b462a78e67243e14bc70e849f035e0574717819d245d4b3e58692792596264c91f8a3500de2aac96880831cd14b2e51a8aab04322c3496a854f259649e496792d78c5608e2967c7db259d4b2e2428483185230542f68775259618d49648660a5ab2c3403a8aab043249e496892d525ae48cc73452d7961a4b2c61486290cdd4b5624284830b0a30a460a88550bda1dd4965863510fe1982969c18b03754b4610c858504320e0442891f506a630341d68bff031606e409d8573183d4b3e90f845ca59b18d41f98468910b202444252cb85aa2d82964d2bf0b1549e693c8b0d146a0d4c94c8c0ca58f0fcc20b52c583de0d9a961cc150bda18d433052c18b124afe42b8882a57b1e9c07b5279955630b41dd856124f14aee32082b6a4f32c3451a8aab042630b493c876d0b0e21548bc83d70456264c94d8b60a573192c15b52b78c720aa295ac0f70f4e1982959c5c304714ac607c87b7a2f21eda944c83125114abe37a853aa55b161c955c7252553222442852a7a5264a968bd80f6a54720543e252a1819a03da94fc4e702ad4a763c6884ea53701bc05580f8a53308a41eb5297809a013c10752958f121f128bed17d2525219e0f98866a51703d432f87a78f4e22122ccc87b0b3149e61eb822b132648fe1698b60a46f033c07b5233806e08da911c76d0ac2161a907c4bf1eb5480e70e8e6d052e39228fccef921160a5c7f851df90fe197a8e7c641056947163ff885aa37b09d41b351b382561a2c181519b9cda16e472e516f8e4616dc3924169878e05a28b6c03b23790f961f2923685f30f2417c45d1845e1742457c3cb247d22b610c91f891571dcc2c348a98ed6483a452c5b7238922762db91ce81df0854077489b84524a2a44bc2d124f1225637e91de8cef0f0c33b4893866e48ca447c2e1240522061ec922290b300c48b647eb8bee1faa426c1fb233520be01991b2854f0f0c153427d846209f213dc23104f5202e110916e848f08bc1234243845e090a122c22f04890aa61e182a8883f0f7420f432387820c8a1b1c3bf06c50aae1e182aa85e708cc17943eb87b20faa24cc3df09310ffe1ed83fe892b0f7c24a449d87be127224bc3df092d1f0640587c09013202c40447ff90161ffa3f1c80b0fc51e9e40587a683e721640f947b990b21ee2400c859105d1e9642c87a480232004008479b90021e6a3f8c8010fe11e2642687888f3321343cc4837909a20da43fc88110fd20b6440882c903b220440e47df91021f7a41dc8931075210644988409037224c40d4889913a226a424c89d10911fe644e87f890c72294431478d914a1e32423c8a5108d20f6452883c9053229441447f7914a1fda43dc87b1111212e447884a9043223c41047e9911e1fa23cbc88f0f2d1f9e44b87e690bb225442e477b912a1dea418c89510611d4e4558752914f22bc3a948a3914e1d4a433c8ad0ea52196454875290c7228c3a9459990c61662430c8610b31217e42f859890bb21742cc47c790ce16623e2c8650b3107ce3e281f28f871f0c0f947c18f8e07ca3dec7c103e51e363de81f280231e3400847898f1200423c2c78500211e0e3c180108eff1dfc008477b8ef600423dac2190b12214444e87b5031606e444d86f70e46213c45287f706220d92930c42d08d611721b4c3bf06d10d861df836086cb0efc1b24367877e0d9a20ec3dd083910861ee842089370f7c24d43ef878e49821f0c3e107dd05762be815ca48f0f1c92352438182490a929c3e724a54a4e111920ca44b17dc91252918456484a900c68b240146ae1ec91aaa39b014c8e651e3877e478a8f4c57d23d118761e5861ca2e315c48b847d18b8a1f4215ac3cb05690aee1e582ba88ff160423f45458afa1512216c3e5085911e62c0847888fb160423e432b87920caa197c3c9065d0cc61e48330895b0f9c256437f878e0dfa1bcc3c706f10dde1e38376896b0f9c25a44af87ce12ba204c3e3081114962bf85248a4715fc29145218afe1482194c3c906510cb61e4832ca2d70f1c8b5440787c6101a201c3e3080510161f1840489670f9c259451d8afe147228fc57f0a3d0f4e1e283d28a9b)) (q (ReplayFast.packedGroup 6 0xd940af82ed06594c260c6853aa5db092415a82b30eba4bb297ec24905724bb6103832ea573177402e8408985b038c95c4c298f36205a606c27d008e2ffe3c487d8826b04d49844bb780c209041394b61806a4a5c0114b0d84020432555c39d25d9240630491908ccf176420443d187a2264c55582270cce4c8460692fd161a2d8415f82d9176e30a406b861d04e20432333c9931556089c1e886671202359c6b2903516c24c84606839f070a30b45ff81970e020dec9209367016e02f49ac828701ae043410792970246008a9b3c701032e0dec113810922d207742bb803526cb047c0ac4aab9326199c555920b181a2d8415f82d105b22edc5868c2901ae1874124923095572aac5b053638b3a16a435d52ff850e0a0c30492fea6c316741434aab9556264c1e88667241640d41ce8c0ca6bf00dc9adc5bf047d4d5e4248850a5db459c0dd87b9100d305606780f49327264c1e88667264230345b082d7206a0e741cf8385155630b45ff819724824d5c04a9359050e30548f3c6410cd930569908c0d132630a43338b6107a20b5c81a839d15560e145ff8197073e30b49209357012a4d6414380a50ef24bb48f380c326b6182c21f847b182a4d7631a80cf25154d6e76f8744a6b3167490d535787a22d8433382d7206a0e74555839f185a4bb4778829f20e2479c315934303c94d562ba86b8913f213c2c543d187a2121444f534b84a60bd401147ed8326065435f478582c6058417887ed0f092fd60c58bf4a62f064c0ca8022913f227c10f8a34913f30a498b9355113e30325fac39517e94c5e614931715560f4406082270cce4d5c6068b6123ce45a49a58bfea6af0f44113866707a94c5e98b8c28a6ab0f44333920aa62f0f443338b61241630341ce9316a6a71d4428647a78bda01cc32e87a701f14d468bc87c2a68f090419752b58bda01cc95a5337832e4902612c637019a213c42a91fb22f221fc90a934701e9308e3aa8742983f1e6c43c43d187a2264c61186671dce4cda1e8c9931846307c5b086671dce30343bc92ed184a0f441c28c2d17fe1c0433391e70c521d0a1e8c77907a1479e2a7857923ce0e7c61653458da21d9a993c63908cd1a163428766a62b18e41534c25a5da4c6a60fcc1f18521dd44c992ed264d307e4c992ed1852308c33380a516c24c54616928d0af230340f2934526962ffc0cb8701269e10cc315854b184a154460f8151047d4d3e3a2934d807e3b7a9a5cb610eea0e1498d53498b86010411f5347852e197a9a2d1e7053e421c3159343807e08fa98acb6118521dd44c992ed268630341e8d31507a14d0e61186671dcd4d0601780b2a67f014c03f533b8cf61aea99ac3a10ede459a995c8531036105a93bc76d0b11308e6118aaaa3d7215443f9179109e47ec17080cd0c6e47ac33b826901ed308e4c99321181a1de410a8667267630b49958629267e16246118bff0e021d0c2b98c1f266a49dc5b0533f8cce153c2aa87430dfe3092611c387267630b4314821510b6202497082cb18454cae995839d16c14cae4c98c2905c61de410a932aa67708541d08561266a479a990c66707a505a61678168a63b1d5c1be521383162fd637b836690fb17fc1424667a642303443e8bf5263a089c33389010182484c084810b176e01e403d820101a6008c5b082bf2676077c836814f0242307c83484bb097241cc823933d8b8245fa99dcbf5263a089c43e80c124262edc9908c0d146a08745b082bf0702153c8f3487d90fa121498e5339903a215298ec993263a4c8499bcc0d266b0b5c5b0533384920cbc103861ca63b4c84606877904464c72432c86526632104286532d80e203da331c0c703de198a43ecc290eea2fd443e83b1181a08941c08b6105b24caa978c19925e121f66168c29265a21f460682250eea4c546068381247e227e16c8b6090fb1dd45fa8b610c26227c1d58bff0dee0f140608227070221f41618bb701ae475c0308a35043e162c42988510f6222243928553184a15f40cc820f03be226e0af812f030521f65fa8b610c260eac5ff8775070221f45db889b0906305451a8635043e4cbe964865e913f2fd41d58bff0dee0e042a78725113e215c2c1532d98521dd41c0899304464c8460682e326574c5491f5321a5322fd2986c0c302a2077a955c77525564a4a8cfc0ab26412fd6986919f18522fd4314931f890a19ba8cfcb61263e0b648cf8c0ca6530acc15c864505114c7e5558381263e467e9858bf48f431ec43d04bf593264c349948c2916c218a48cf8c15019e2fd41608c23a50a2eda5fad30d15562d840558215070203d43ce91790fee215440292e1181a0eb45ff8a35077e062c3c6815f02ce05946118bf50b161b64196874705da0d92994caab16c20b6c3ba80ab042a4c9e51a932580e203e4991d17b0b154c8616d80cd04ee03d490a91fb0f394c7e98b8c0ca63b0e0498dd31525c14c668b9832ea62f1ddc10b9279262b201c42b858aa6270344234530f8ac24b42986cc2d15560eec5b08a35261e4c32988c70b0a994c3e2b0876d015608641c0858910a221548fa9179037607bc03880f0a61b264c985c22b07ad4c260c381b8a5a3086416d80ab25264b4442a81ef22f203d2983c3f3260b1b1c0b6850ca6070b8c8f352d58c6a4b52980c2cb019a4b968b392e501e94bfe0d1854a9143) (ReplayFast.packedGroup 6 0xa74a0f8d469b7716c418693e504be505c65294490086171465c8d5f0caa0a7430b4cb98b621734208917f194e32e432a85f0998b0c349f2825f282e21dc43887990f02329402185c528925074a2685b10caa0a7466285cd0be232e48bf4cc5861a505c6588d4701da0a2c057808b1b7532e62088cc509d232e2a0ec8710f0221dc3cc886f231a0c349f2941701120a5c13d80af283a51366af944b8822329aa0ec5b104be0f241e28655059603b461b941d0be20ce46055445a88a21daa23cdc7288e36c42218de8a88f0c349f29417288e110c65b84111b79512664d841119b9511e652830ca88b1e64a0f54438fb21e64a01425584aa0c326e3c30d27ca0c34a0b8dc728455106a19830ca5070f241e5825f250550fe16782e3142d371e18694170826103c6e3543d8cfe4912a1dc717232d50be1e483cb13f2508619e8b3c9b4713b40ac4ca99a860a2c6d14ca5a82e367c9f2942e84af0d141ab8b6484ab0f241e582550026095a64fd4350b8608fc9f28ca72866329410581fb07960f1401f803d193e326c0839421051e32a4184943992be50de59d82cb16a950d61e48761078a49ce373923084af0f241e5927304ad50ce1e383c90796504e1429413050550c66cf942f882232b29f2c27127c950b657082cb15d105560ec8154a85704049ca542985c60b3c5e4542790f61a8a9f6d3ed1605331636f8cc4a84b16a435b5423997e10346585421878e0f241e582ff05fa169400e825ca83f0224057541da82e0f241e585c70b9a09740288cb0a5170b6c945428b878e0f2c30480a10515506e2fa885c83e703440f95419923e0cfc491541787920f2ca0ac5dd00ba0972a09c5a300360972a08c0530811503e04785f70841503604580b2a80b143c29551ad80a646b2a00c0490f114ffe5dc8345142d4ff663b8345186d487622586689a6f0f1c1e593fc9a67010c697c5c522fd347e5c5833d16e134661e383cb10f933de90e81489997052493f86a2861b346467b8ccb0619346e60582cb17690c361868d1b1a661d941e483c51a5e19a432a8bf318160cf45194d1d8b62471a665c3c707920c2418b8d1c861b0f1c1e28d37076a34dca048ccb19ee0f1c0fd8203078a347c0ee81ad27fe0f1c1e4830c9a6f33dc1e383c92802347ca02830d86320c3468ecd371a3a502e34082fea80b50246658cf72802347c0d681fb040607741e2940515455006a0483c703f6080c1e2873b28015016a0483c703f6080c68f940503ba2a841c28a7aa81316fc90d5405878e0e1c1ce8b529a3300fc68c935b1a65346668c934d1a6e0f241e393831a3a1d6c1e2860b280a347c39f830f0e32303c55683871801501668c83c7078a0eca68cd34d07920f1c9c18d1d007e1d6c1e583c5047e16742df82851a663464a0281d90e7a0ed2a03cc1f016550163058d370eb60f1c68f873f061e1c641af8c00a8070224059540183be0eca9ffcaa315420e2455653fd812a0a0a9fdc1af15494fe633c811909314fde0908158a7eb170427483e0a7e701048bf53f18b820f829f7c6750d454fb69f6833b068228a29f6c9e9067a2c129f5c6df07a14fa63b086e6a7cf00dc2e1823ca7cb0f241e5805104a94e5e31b939690c70efc37b8862a7c71ddc11082e325c912ae2d2840709561492342c6890d091c9637b8724a64f0344993538b8eba19a29bdc5530dea1db410c9223074e4dea421c223019e4e2c2c5483d8182089c0f1482d819e210c41e882d109e11a43a593d2a7c3068c3858548a7bf1ac4374537d8eda4df29eec0d301aa008a9edc18b27b31bdc1b253d78eda154c2c453d5842a213c42a878d22f2069c0784c15844630529e9c2230b15484e1d4827724254f461d4839516f5228e2b081ba8ff31fe445153cfa0ba103c82747538cb621fc3a953cda5521c9a450c3951141479604a91e4a59f08640c68555259e161a9e5d3c91746155454753c98aa6158454453c782ee14924f1c55313c5446637a92ac82530fcc88c41258252049410753c58bda105a9e1c03901014f0637a855724554efe1e38197041d4ef60cb837ca7770664214854a94c729a42a98a62a77315d4986819300454ede12482ba92030a1c3218900a76b192c071847ca58b065406e92c4a767073408e53b1812a4ebe2ff8286a66f0ebc99b52e1844a4b829d6c197248d4bfe21581a325fe0df29d5c0cf042a4ea691193a7a2f603d29aec77504464d729d2c0df04a60ae29a8d35101e94e8e111932301ed4e8601980c4a5634ac40da529d82ce4a742c5539f808e091a9b9c64b26e54e763038288a73704e410981b8a7331bd43925397859e197a9cac03500fd4e4e0b78328a7230acc13f9172a71f4a5c03f538d85ea49ea9c5c467271320b442a41938326053c0ef538785de0d929c2c55d043e4df29c1c11f05f94e060bb85228fbb22243ee537f85c20b6c578537d8b0e4dee9548722a6f3033c0668bd4a6ef12d427f5353905220f49a98468a55b1db49565375a4f60ae29b9c0e305714dc623d8f0d185910ae21581a10a954dbe01a807f266300740a9482ba66220aa3dbc0f70f6e06e23ddc7bb03754db62b392eaa5571fe43ee48a183161bdc45081ba8f7b1ec43de51df8c260b6c3b69293255621543a791dea6d7011c2e79294a6d30b3c5a65367807603123dac5610f694c861df87f70f1a))) (q (q (ReplayFast.packedGroup 6 0x205a532c57d15a615546444a2f8afa1604433c0a10c1210b2389c7390af51b7634083028a0f10cc6f54505805a045c1ef84c11d6a489a010c0210a9e1b746ff9455096e139c27184d109ca29946898db31bea384c08b867323562034418849b0dea14146ee91ed087610f44238e0f19de213c38981ab0b0d14160108dff28aa29942688df509ca384c33984e71a26045c25b84e31b6646ac40688310936063436e86f5103200c41ec8a2f193215fc2c08deb0892111c6778e0f0356022c3898dbb0a0a37242058d31080a08bc022877a8a0b141c282846308c2219aa27c01b0189511e2bf852a94cb12dc27384e309a213946898db31bea384c01891ab022e3ad236ec02128be15e436e8a651a265174707854f0b0237ac2188449088237746778db30be600b404585b9288e0fac4ec8a51102e20440d6879b10e6465c30a92d10c6a513aa2fc6dd14ca344c0108a5b288e37ac2208db28dbb008436e84e51bfd1b765328d131c2600846ff83170db929960108a6509ce37fa532ca2f0afa4e7c6fa945f14ca122c52d545f804215e40ab46dd896e138c2688db31bea00c42dd81170ce61b72a2ec021088e37aaa2bd21103bd49fe0fe8205230e50240ef52118b86486a531c015047d29861b583b494bf15f452f4a358afe15f49004a318afe15f42c08403080a168c00d842c93bb461c3a9d34d0e791be602084eb02b11b760a4927f0d490086010875913ba1d0439e875f0dce384c7038c990ea628d436e87730df11d4e18b94571a251be6305857d0b0228c4515855513a20ebc3148a2714661be431a875293bb1d7c01086e71c26381c2be8a6313ba154c34b8a3093bb07f451b834b07ae293a010c02113b9278e4f185550ac2299252fca550aaa27624eece070afe15f451885530aa228dc51686b10a5e37fa010ce0713ba008417cc5c314c100860fe875f0afa278c2e1921b19de06bc68991a1245e00fc375801f0042007491082f914bb0f5c8b149dd9c0e29740fe857d0b86486c677934d1a2606bc4ee855113b21ac44f0834b07ae275252ec75903fa081452e81e328121d0a52eca5d14be1abc530d34d28bd297e2bf852d1bfd29761d883af04121d7c35886b50d5a48c4a2f832d029e0c0a517c57f03fa15f4a2a8a5d28b6381c2aa855313b62984a2e86b114be28bc1a592111491517e0fe82052436077aa2ec7590afe1d7c373874114be0ec4517834b1491516ea2a857f0ebe37fc27294598dce14ba98ac0d12629515e3ac868f230e1cf2a2ac57f0a5637faa29c107090d5146225873ca89f1dd40568dc704320a7495f8588a89b18a43344eb59d6a0512a25c4850cd9512608b86732529511e26584c11c264f1c6fa54418eea4a4c95fd2bf0cc150c63cb8782a8473834677408180a20202a0ec2a30489502e09084b4a73f15fc2be939ea7cb047c91753c78cfe49329cfc121095d48061f39200a507337c2058ccca30f16fc9a14e1180a61012706c57f0b02103466f8413080a014c64e47278eda1c9a702cad31bfb154c5664ded8e16068c1be4cb18be616e465849e393c627726f4c04b0489376e2cb849a9ba30dac7864dcb906e1fba6e3c08b015d36f629886cd0a5536ee045841f8be6107a6d8c5f5052e48ea6d3c7010e7d367e2e7939e9acb1f2c3bf4839907235863d781489abf1b649e34d47811617cc8c3841e9a77046433c849a99e316f435e4ced9a6e350a672cbff2449338600682f299bb17d430d4ccf87122d5243ac87b10e9330e0a58cbf8f56204c1f54cb98a6a126a65bc77b0f5132d62fa861699630fac656d1b90c2d32a625f83ea994b0f1c1e4940a993f0cfc1ab8a1285cf0a8c1734c9b897e1a8a438c6df0d4521b62fa889c90d7022c29a8420861b007c182428b89aa1baa12ac30d04aa21b41458ced27ca009c65f428b861a4f9412a886d061a505c145802728910a2e186825510da32a42e28c9b282e32c41f4828b0c1600943b2820b03f6041c3348ca72506195465c886b10e6351c2f98cb490db09541869417193e21b4015942290db21b464f828b061a505c6528d9f088a21c2652cc9f061a505ca188411088a32da438c20b03f6369c2e2810d1aca21c48ff4c9fa7ca0c32145c255061a4f941458c9f194a32a6654802b004e3362654ccad005e326a652c30d27ca110c65b802719c9327e678802719850a2e654830d051600ac64f428b994a0c3212ac30d1b8e0a2c12a8ca9194b32946d84ca9888a113c6f64255861a505c12a93e5289a35ba12ac28b04aa371c1869417041607ec9f28871021a1114a188db090e321b443885f50be632a422284391ba121c601e830d27ca1d94305866904be505c2d8865519ba333c30b88710f0232942e28445197236f2667c3cb078a331616082d7179d21b66d884451bd10a2e12a8dc7061a511c9f2828b1b6232fc6b78e0d19da010c2e280ed053a37a4220842f1c0a376c2f9808b015e1e6c43c889d1c2245fc2748dfc85171d941868669041607ec9f28107198a21b42fa85f3199e338469d828b1ac1338632a8cb4999f333c1458ce0996b0c349f28cdd01da32b465b842f196933761e483c5135e266c1998990998b0c34a0b8dcb0822330a436c30d27ca33146dd886d0f323374a258d478b620c3432a861705220a74a198cce99bb0c349f294171962357ca208cdd01da) (ReplayFast.packedGroup 6 0x1c00080050afe36946ae85c90be6195414e91c710de206442e84210ce612442468db909e6320a3dbc4f1004a34ba2f1cdb709e234ba1fdc16b09ba0fec2f18e010f33139ca2345e3a30e137229cc0871952022c0448d4a89270fac247cc2901650fee26e816b00421d8c30586690a720fec25b84f109e637846b98db90caa0a7465843fb9942178c24783fb0caa511c6b5448f8be616c42c08d69053a471c43b87991b8e039c2438de287f700fc1fd8edf1ae50fee2f9808b07ba16c42bf857d053a471c3db886f10ee21cc40c87991b7610846e380b301da06942bd870f091e0fac4858c830922124c1fd91c90f06171c2e48045240e11046df448f8b6215fc245848f091a243c3c191c9008a171c2e785cd240e36cc6598d2304e248122f1cca10afe07f42be8dd51ac6378432a8cfb07aa36441e7925a8a731d8c3058669004205ac26e8ca10a72178c64b8dd51ac619546e984411b4a12fc5cb4c97804216c465087b7192e01060208d2e992f17cc04583dd0d1e1d8c3058669004216c42bf8c971b5617246ae86730caa471c437881910ba1084485848b121d1ede2f9808b0afa205c408879b1a11178e29c84dd02d60a7414f8d5703b233e229cc16b09ba139c2f18539053a35aa2f1c5f31bad14e60b584dd09e212dc01085b1194214e46ea8d631b4a0f7c32a8cad244d14e63af868f02d6137427386e509e212dc3b1860b0cd20084650854f014a08340fe85811b5a32c429c865500c2514c6b3453981161a3c2d885e31962203440b88110caa20643cd88731ad236ec2108dc70166462c29c80cf042a1eda684c8730166186c0d2870f0af533ee0ec857d09e61c4a67cc15709b932a62ff82889943136c9cf4c978afe1d7c2f18c878a561b922f1c3eb096e49446d68e03195237c226ec16b0bc61374682840d0041178e2f1816a9223193c24345e38042341c8f68ca109ba104c68244dd8882342a0b5c02109ba05ac6888d090bc634144888d07187b47b42098ca09223103468248658afe16042e785cd19f2102c68347bd8f7a321a2f1cd170042178c68747bd8aaa2b422f1c5b309be343433984bb1a161ef468385cd0bc51ef62bf85810806171c2f1c00f088617cc68a44df8afe15f4269917e82d7137467d8c3d0f7a178c38a84df00421d7c372857d192e380c6f885351222381c0b545e399f6137461e87bd09be00844328dff1c0616cc6f88673096e00842f1800f1c0f17cc70084431bc937fe70187590afa37c425d85351bca110c39e924d1c0137d636f8e0290cb1b6c27592508f7b375c38ac4eb288d0fee24983fb0ef51c463de81828b97033c9d1400f8a6a0f7443588230f1620d43e2800f093517262bf85810b9e173424acd21081636820b5c4bb0a6a19cc2d983dd10d6208c3c5887b106a1f1434f8495093617242e585cd0e221c540b588649bbb15fc2c08d2b0816370a6d9c57f0b0234e42058dce9a0715fc2be940a99f733ec6818c3c9aa315fc2974d0389d637ea680d1ed1b8933eea238dfa99df15fc2c085cf0b9a13d6696840b1b89137626e934d09e917dea238dac8b1f17fc31644f5a88e343a26ec0a5004207f410284b709ea344468481df011633bc68a858f19f6137468285b5005e0fac40688170f3602cc0d985f71a0533ee68880a503fa08140ef8d0d0a6a15f454481b32792340c39b8ba28b1f13d46888d0919de34546d9880d1a2202940fe820503be33bc68a8ddd0e6e16f425b83b91aa234342c78d0106d633ec1478cfe8b1f14d469d8833104221ac2c7823f004a010c1f58d049b6736cc6eecd03053233fa6d9c0a503fa08140ef8d090bee34426b0c5351a7517de39b8831103212dc1dc8d511a1a14d44358d3b0bee34041b58cfa9aa313546874cef8afe15f46778d0d0cfe12d4689c0171dbd33be2f983dd096e21ac40c880d244e34142e08d6089eb13d461ed187092d2b563408507823e0c0a24bc0a508b50086a348021269a344a010cc3d28da36cc24b8cef005e515425b946928b6381c6ff84d51bea045c28383eb101a205c40c88310f36126c01085971aa221ac56a4507a8aa51a461e849728b637fc26a8df5022e381ca368db319de12dc2c785910b72126c7078833104221ac2838ddc9983170c6e44021892e33bc044823128da36cc01783d928d200840d78117280602b43bd829700c6383c6608deb8b7a372601b823e987b51b46d9849719de00bca2a84b728d237fc26a84e509da37d47038d130a6a06bc6ee8a2f0a0e35447078c13852e500c6148880892f5154a348dff09aa13946fa8e071826125c29a946e982751a4a2a8dff09da344c010817f198200cc03f81011bd5125ea3494551bfe13b4689802102fe330424b82090ebe15f42c0805300a2372419783f3187a0cdc6094497892e51be6ee84351bd5125ea368db328d251546ff84ed1a26139470384d51bea045c25b8535092e518c707844b1bd551b6a2a946909d237fa56aca2f1bb92b2e29a8acb07e62b52a35c783104236eaa34cdff28cf15fc3af9458a8cb135c9cf54638be620cc41a8821102610840008880a8c31674144545f80a6481a926c717191145fe257924d002e167c8bf545d89ba4f1a8f6c57f0b0238423c3c78710253ad637392509c27169418044df89be4e7a6b0c043047d34c626983e090db0a5c4364c999ac2)) (q (ReplayFast.packedGroup 6 0x11a230bcdbb0be6117c4888616994702541444ca18eae1cf2335c4850cd532760c68bf0837308640dc4bf1843206ea565c67505e114b624a81fd040a2fc4296945d193a33a46f88005025e32840ef80051bf606bc2bf857d0b0237942178acb1bad32862208de4993b2fc42968c97888a379264ac117197132462bf857d0cfe12d261ec2e101ed1ade34086b697e32fbc296c52d001e125443b8411195d2fbe27494468bef1dcc967400f800e125400785f687c314d46ed886a801f2fbc69483e11a56102c5f884e909c634e469685b30ce6349c2228ccd085e110c6928d350be6003a5f8d4471a552fbe695849509be17de2068d208a5b103424a43e187c217dc25b8bef0a5a36b25f7c4b7099614b470145f78bee0f8425b8495278e10346d545f787c212dc26085f687c3171425b83e1092a12dc208944719752f962648e02932712f46f8452d8afe1d7c373852c892b1254487c043231112564c9890f08261252534c3af0e8112562bf85810929264e8f68d231326166c13892de93271d7ca2f8d23000e21dc6d986e712170c5c9f545c989861a8a205c5c70b9e17342e4890f28be001c2e785cd0b92243c2058d2310ee0c5c6d9487784e24f9a432c01d060117262e685cf1bba219420985c890cb17342e7857f10ca36cc274852a90cb102c3dbc317000d1c5601b80808b1b1ac41dd440b8e2a173c2e6857f10ee28d42c6890f000e00a420581171325102e2bf85811a52102c6e0458d8afe1d7ca2c8877121621945f785c9146a17348f68dc117ca29a408b85cf0b9a15fc297852b0d661394677858d029606bc90d87b68b1b163465f4bef89d21d7c9f88eb497cb17342e784b70982130c2e493f11b6529a62e785cd23da348c003827100621f6c2e448778b9e17342e382090ebe0cb4485886510ee348c534802917ca32ca534c5cf0b9a21dc69182090ebe0cb42e38a6917cb09c49274a69921621942e685cf10ee35f408a857f121e264e295817f0b9a173c2c68595096e104c0a485c90f5a13a444588711b6521de2e38876921f15fc2c08cb30816328a485c57f28ce13b429548778afe160420147b78afe16049414799812a0a1a246c57d0b02025c216400789e2123400384491a1513c6003848d03ae055c003848d089213c46df857f0b02100c3a9c59b268513c600384e709e213ce010840d1b5912360038005091a3322248c1d902ad123601082090ebe12341978ccd09e61b9c67a86df092213cc67a8ca119ce00fc3a98c45063a334c08f815b07a2076418a8cd68ea712fc6978cda89e73284673857f0afa13cc67d915f19ae334c183831d17e22fbc2458bec8bc7088c8be449189e2383466d448d8b0215fc2058cdf091a33cc01087630ebe334413686690caa124413892050dce33d436f8b34891b508c2268cda808308c42d8941a800f1d6400380410ea61232248c411193912360208007000a12349a6849103fa33d470b8e0b0e3a36740ea83d7077512460fe83d70bc61c5c38d8cf30922366a2f1cceb1c121c646cb849183aa0eea246c041000e00143b18669007e00840fe875f0afa3b7c37383d70bc612346688d730dbe324c63d855515be03045348349132512360fe83d7091a195470b86df17520b6463d448d8bc607f41eb8763041a15f45d38c91192a31e424885511bea0afc646946509d62f942468a2f056d178e7048d6d1c16195436f8c948923155456e448d83fa116c24681d5018219541ea8ba7138e0b5c63c448d9bbe14d46fb40419a22001c68a80411a2e1c5c3ac873d000a332424685550922030468a80210ec607f467f86690caa2e9c4e382d707ae31e2248cd1500421d8c67f86690caa2b72246cd1500421d8c2be8cff0cd21954648416b82d62b72020c00524223322003c005230e50246644005800a001c21991871a15001e0108007000a1234682842f1a15001e0108491000a01040038ca10bc61edc3cc8df08f6f19cc9a687991c05178e2f184311b51178e51787b71a9e178c27386db24a11ede1ec8ca10b6208c42fa87991be24d3470184bf244e203438a885c8bc716c46a784e70bc64d346aa45e3994235341ec857d097e489c409887b0d3e1c3c38c857b03b23502003c041145e001c6a28a2f004210345188d4887f71c5c34f40078082008400383fb0ce2340c2f18e031b5a19c46818df10cf2360c56a8dfb09720d743e943fb800e01040108dad07f61c562e785cd1bb90fee2d887b71bf5001e14b8231008200842d88a2f28ca178c43b87151b560f7c1fd886f000e357238ac021008251942f188770b621c543db8671269a37e425c86790fa6362c1ae850690ef00842e785cd269a36ca3dbc02f07b217d414b823110c221748e48797101a500c2b192268e2b4d3470545e38bea08c42d885e307b213746778df3097e19cc95192268bc717d414b82310b6236ac2e48daf07be1c5c33991c889bb0f64262886d2372489a020d349008213ac7019349008213ac0108df50ebe4d2427586e50eb213c439e80210ec619a42178de71ace1c5c32a8c94892300840028d15146237342068e010e2a36da246cc3d081a341a1fdc5f5231a21746d886790ce60d746bc8ad51b7105ae2aa8c90800f36dc6a285f5238d00160b584dd07f6461c01087630cd200bc0128ca10bc600146d584411bc500163db85b1005e) (q (ReplayFast.packedGroup 6 0x3efc04b9017062e00c426583eb224e257c40682cf231a1faa748d14b22be502c748912ea8b708dc01f80371f7e3b1418b826b15c5457e4af82e316a93a463ab86971d22457a56ecadd28b5519609c8a0aa8bf0d145b7545b8b8651563ae94538dce4fae5d2928396be0d44505524f840e041a875c411082643aa56ec5c30eba1b9c56e930b250617a49278b8a9d23112439e4add8b861d743738e9127d60f5c0fb8add04e20cbc2f4942387a2508c5064add8b8a170c748875d0dce09cca2386df15b9511e1e893e7141a0924a11c33716e14fae2e1875d0dce4b6c325940b090e4faaa0dc6df228d502e5c593f185c625c2748c75d0dce3a42926c3d7249a20ba9f5c6df22654f9e9b48970a7b72d3c1678972a7a32cec167895e90d3075443453c9803e03129ddc75716aa2e2c34b869b22be2e0c986c5730e794a7698682cd25394c362f48b4ca60338fc2098f94a5b74b6c16782cd12c94b6e5a082e312b9457e5c682e312e53b265aa869d17053a468af82e10bd625c256ed10d08263b22538ce9114e22b74148829b053a0f4c2ce87570eba170c39f86e721ba3c2c7fd8095050e0abc96d930d26014b6e14d829d1e160f4c16c82db0c264b6c86689b3020209ca56ece9115ba29c284ac249065d2b761e987570eba170c39f86e715ba2e2484a8ba495bb170c3ae86e715ba0f4c1e78b8b266b2d541a88a0095bb0f4c56e8b8d17520d2c5b14add8b8643742e2859f0c1a2b74171933495bb433486e871721b211247858431218e022c85d802f15ba371c3c9879b1032205c2108d610a6612dc25f925321a102d609f8a8481630b8449a4001816a000405853a385ae0b4c58f52db85b20b6c30982d512b6482c5914fe19fc2259416f89449fc30b841718ae89fb7089c06081069c1f2bcc170897295bb437485d8f83219a1c5c01891ab21b2205c22484310f363c2c6e390c694e33a4486d85c307a61d5c39f85a10eca1d8c8a58315079e29c45aa8add181e0a6414682db05860e4c1d48f3b202e261c96d8bf91546025415782270562065c139820f06f6048c35f4a71879e0f4c3ab873f27460a641468f3b202e3f6c7f082611c1e29c29d1c3cf0eba1b9c5c58ae9270b0d64500534981ae0aca99acb8b0d2e2d52992c85510fe196a748c5c31d221d74373865507a64c0e981930da61a0d2c1a48a66a61b0f441ab8a32a60731dc605835114954c0663c8c770d2e302a97fcb5f0692282a978c96f25cb0b2c5a5509586962d7a748c5c31d221d7437387570e7e0f4c84a8add05b24a0c1d285e918f54b6e5d683a517a542563ae86e707a616842cf875721be1b7c1369265046a0f441858317212a3e1408f850706023424011819f06fa09fc9518c77057e2f8a951c2d905862f42932cb3505b22c82748c75d0b861b9c3ab873f07a649947489283253a0e6c2f48ba8a53b17a45c5529b855e1932941c5e907a1488e9118b7fa5060e6c1c18b7ea5072dd41c78b8ca4cb437c36f925197160f44927c349141932de53c82cd1501052e65b814aa49b006c03f522783ea0804083522396c62d4c1c4839516aa3b9c53d5207844e07728e8c40d1e09471e0298406a32f19d408a82f2a313104c7144add95ba0e941cf83a915523b9c6054add98560e8c1cb8add1dce31e28bfc64b1a213a463ab85c30e7e3a428bec4711a2145c62098f029fb716742cd8fda94e32c8c1d48a70a2bf17a45785119807e08da889c4131e31438e1138106a02704545654ff985ba2e22748cba71d222d7c1cd83a7171245ac5454e91974e2dec74883891dce2e227edc2af04b23ad600d82869d232a2c9e88ba69c2f385c14d828d2025385e86782911ff1383e06092651dce2c7c4a782db15d1383610f929c984b0b6c6124e0784364c923d3c2e10f4d380611092e49bff085494d43e58c020f92438c5b310e1159625c856487f716dc1fd4ddf8aa64462451c219114537763b693849bb71c2c97f4dd584424c023dac38f0f6920ce10c88329993088c6644c9d8aaa327264ac4bd192937361e391d09b7f00bc1f54db78b72465a0f9c3c303e536ce2ba930c9b3f15cc96d4d9d87524c3a6cbc2232605350614b8d409a1305cc6844cb9873a32e26bec2691b3d35ce1ca93da9adb15bc9dd4d6b842e4cd26b3c2192445358e2b792f09ac30f6491347eb84621faa278c12f09e135762be91709aaf40441518fda9aab07d4100810a9a9f0ed46a6c3bb032e0dfa6a5c01924bd35262e2921a9a8302242fa827a82ab00fc0aa4d39823a056a69ac03502b134be36c93809a57025404882b69a5316249c484689a4f06642a44d25807201fa691c05b080934860ff81f703bd12ae00e8171095534562ba856f096534462ea84069a17015c1074d09849e0cba683cbc717a61db44214cfb844e03541074cf99a0e33e467d841121e533e667c8e929a0f341c67c8e909a0f33ec8714d03a22a10348984cff8b9e091267dc413081e444a67cceaf081a3a82679c685060533be2c080d9041d212e1f185dd0df520ce2aa85868acb14d46b08565109620ca568c9e1027e2b42673c55f1f65337e66f8ce7180a04e45234ce7828204ec5144cdf93aa2a8c09f8ac099af122c2ac8fac99a350243374ccd8c8616b2664c2cf019a4e9c9494aab84321de45554cbf8c261dac32f4cb985b249e2656c0cf0c6a) (ReplayFast.packedGroup 6 0x527c7fc54f1843e25c45b88b93151a1dd42c583c102ca033c42993d50f62060aa77c75d0dcd4f9e9f394ed85860b6c4c05469a8d253ae16182db12ed2b4609c8ad0a5df089c97754e9a9d2292a415c82b08d153a616b892ca9cf033ca6354e58916142aa71c357067a312aa70c22719dd1fe63fc8362a64b087c99250f7998a4b6a804d009081a4002681cd0321ed1b060b386c0a5a708641c892d2a48b152c2a2819d24891b061f986c10a19537e3ba858aa1cb17a49924e97a1ca3a5a9ccccc525b625bc972d2e5171142b69cc9489215a2e241628b4aa9bb0e8c56148698b7e21a2a6dca0129b327e41668a0aa9af535c16182d9142d535e52582bf143d5356707820ea64b1dd4992858aa9a70d2419e8b50a9a314c424f852ea99f2d041ab89f8a99b05dc1974ee39c363b8c2088ee4a227139c2484e299c52444c79d54ab9e7652ac78c54cb97020b8c4b353a185c62e04a658b84a71f106c2324f219e7638a42088f2096d74e3c8d88ee727412d9e5b38b6b29970fcc656511f87a60f5c11483b89d8b3b14884840f223d53263ab83af0e85531e111858b298b45ec0784de98ba637a2a61cb6505c6258296ec8571002160c2c5854f03d64b721b6c12706d9530635986e4a73352248568aee8f7706343dd9398837b06f40f481bea5b31d5c2a7855f25b152ae2068f20a4db050493653018a4a12242664ff99ff22c2a7dfd3011f7d528e2b08d6723ee06faa4fcb5f05a626427fccae305b62522058cff905aa02c27fcc93305b629aa164d3a305922bbc4b782c716953f8644b8fe115de3fe44b747b58eda1ed28bfc40701be0aca538d49900ba45fa434c869293e528c53883d703ee4c2c3ae85c304e21b9c197938d93060b6ca554a71a946527c4348a710eba170c01b82710dce48c4a538e0f271951f6298852f09a214929c6c5a10b3e1d74426832f271a51f419554bf85b20b6c4d454bb85b20b6c4d854af83361afaa51d233293f21a4a4f930b294609cc3ae85c30dce52eca558249295d52f65f182c1138952ee16d82c313060924a5cc98112ea0d4448d4983a972260c48e8339123d260e1a28351130552e64ce83d1066e24baa51d4a3293d52ce4ac82db1669528e985875d0b861b9ca5194b305a652de4f994b5966a0d4458554b392ae27141ac892ca9470b6c16a8959122e0d444a4549fa9461d742e186e724ca527c16c82d513da52c61a88b04a95f524ca4894af05820d444e254af86a22f8aa56c937123604e44ba54aba9560f445f98345146552aea558351067228f2a55cc4b066e299aa54c3d1131e17dc49c4cc5998a0b6416d82c312f5529ea5392a385b20b0c95154a38eba170c37382732946529412494a7a916529c15f834b17c5529e525835118ed52963ae9272a9470b64161923104924a8e9518a1729430d445d6549fa93e0b441ac8a4aa93f27cc1ab8b1ea4cb499416882d518ed2c8e16c82d50c262c8aa38c09328e152764e282d718ed4e3e8d8803328e246c43b28763006620bc9c75495809e14929d1d49505b60b0c16a8946912f4e8c44b82d905b6253aa4dc56d0e795226a4482d905860b5457b5489a9122c7c15f8afca933017412c54979d7e451420991049d473f0c14e8ed69d2f3aec7518e969c1f080470782b29d533aa4763840d1d3d5256a4a8957057a25faa4ac2c105a62bf2a49c92d0582287aa48c99105822ed29c8c05b0a2e10221b6c36d06054e369c6820727214e363b287630eba083c9c68330a91f302c16b8990a91b1cf40ed83b2a917302c15f8bb4998b33144d782bf12fd522616882bd179d4e8e9d1889712ad521e6cf8926a90b3ea432a8fa6a9070fcc5ce54818ee651fe10f858aa89f004ca27547d82de0c0aa3dd3d127ce0d44a36547986922ba2a3bc35115c551c60e380c4859351c416482e112b951d6167807113f151ce8dc8880a30346041225471928a0b3c57051b580e246d296cd2d915d951be238805d080d51b648c82cf13f151a659e82cf12c1519e50082cd13f1516e99c8b8aa8a70cfc4fe5339859a2d3277fd3390b15383e1b8809d26512b761b8828890d31d742e1945310d2170c538859f0eba1b9ca2d83d7261607dc56e8e0f1dfe0d4448c82cf13f20ce484a89fc9dff1d749e89095224d383e1e893e7141a0cdc84a8b7095bb08dc90f912f002e00fc01b8add1c1e3bfc1a78944a8b7170ca2d946713f60d2c500546786a21d743738e90a8b7170c3ae86e7141a1d74373945587a20d245c55447a3ea21442c4540b87e614329bfca0105c62462707cec71c7a1a5c1888e0f1cf6474e1d68302a36b01d44a24eff85c203b479e8eff0d2e0c0c1d68af2a25f4dfc4b84eff9e7a3b541888efea15b42b416682df15c142b657482c916812b7657182df05920b845aa8b3b23ae257a434c8690b861954a2a48698b8629c43ae8add0dce4fac2e1875d0dce452c2d0859f0b3a166ca2d823510d24c2c748830b062e42b47df811f0a0e4f7418091b506da474c68492ed02a6008c3268227014611b40854e9187a22d541ab89fa90d316bc41285c322961d74373945b046a167c4348f3b1d220f5c0fb912f065e09c4a2382491d8a4f4407693bb86a22462897d12706160c5c85691651f7d449e1e889fb068a2d42748d15f28160d2c9dd48698eba1b9c8a58e9107ae08a443480c5010a))))) (q (q (q (ReplayFast.packedGroup 6 0x20aa4a6c94d05a20af45e8494d95fe0afc59047d18a5e1f44298494b8f3224a61438099020d230e99a8357069627ea434c4d30a490c86a8788690cde0c8424288688fa3127c6af432190d2190419087d11186261c4af82bf12e9230e3e8832110d2230c320892b0c7e24a2495c91b057e248a494c3490eba269c4bd80d1125226cc1a8892b136124a610f862f0eda162c429884f107620a423483f107e626ac1a889b1125226a409f855d0d3a133419b84891abe265a494c75d0a4e5302461c965069224623e8c32110d219043e888c305ae0b045d64925827606f2461c8690c820c84a1b87d1864221a432087d111860b5c1608bd10c820b5c1608a170eba24944958bd2924b01c432082d7058218fc5e380cf04361d5c317870f074a1db4a898d0727a62a5420d885522f203c414e8ddf179a06642b7854a91871f44434864106421e7c3ae8929118624941658b8b12571abc373492990d2189c111863f0c82167c317875d0eda249416580cd17022e2c03893d31086544c427885508362a04414917908d203c41f883f3014a2e1419b86e716ca17046af91b708b604ac68a492586922d022b8c57125ed1f4619088690c821f4416b82c1118b0d4450b48c3969e0b2c5c647d186a21e7e4fc82cb140102cea1880b28d370dac14244978dee4c82190c79f064221a431f862f0eba189c34d891d1312279c10f80d107a20fd4429884f108220a4360932708d2263420d83f107a60f5c1c081f70452148c292853128fa127c269849729511a6e434863f06421e7c3e8892501a2279c34d929912291a6e497869b0ee61d5c317875d0432162c427882908d20fc41f9892907ae07dc29185250a62127c6cf892b26f624c234dc7570d2e1a6ca4389308fa34a6443483210f3e1f441a8864107a6230c2ce87571b3e252c1d68ad10a62055c14289a504ee3d42461c32110d21e7c31f87d106a20f5c10883d3070218bc4f38941136a272409c80d114da544a3e8c95f2776279c4b8479f90d2190419089e729711bc609c951086430c8416088690c7e190431786f11422286411189e7019e28843b9858b109e2144414888908d21e7c3e894c7053a0a6405589cf22d64a3450a950114451f4620784110fa11e7e3ab86970d36288c6cf8a1a8de34a6410d886906420b0431f86410eae01c437889e7153a0f449bc83a3015604e446280f11b3e1e7c4618bdc918b086c1d180ab0272544c5eb8be7019e53bc07886b30f3e2f7c461d1f50abe06f2378c07105820d443b98a91175e02aca7343f58ee6162a190d29910d218fc19089fb129a033432783f513ce28321fac9cd140618bc3ae877310864f4c429884f10a220ec414888908d20fc41fa83f3140e255446288c30b5e1d5c6cf86f1141d255636d8a050a62157c34d8141099a122428e46f1a79a15841d38efb0be61bc48e54321929a0334190886912aa18fc4f383d10c4e2d5c038862f0eba1b6c3b9834527a6531c4218b5110a6029420d8d0910820f5c68886c103ee2d6c69785250a6251f4269845a92ab4a644a688690436033431f875706a225545708d9f016a252c54683d307020eb45cc8b7d0abe062c57cd2690b092b865d489e78b8653ba4aac071043618bc3ae876d2a264f4c5418a8d10a6213ca7783d70dd620ec414868f0d6607dc2958469016a2a141f8855d26012546a3e845a929b21a432089f9167601c410d8641129a4a6453c494daa260d445a78b4d12971abca77432190d219041908825904a252c4a682d1057a25ea4a6c965058a25724a5c825128a251c15f894e904b209416982dd058e2d02412d42d05ae0b0457b432190d21904570832105a60af448d834d2a190c8657088690c7e19044f38917128e25444128ee722d64a341c0894d160209dc1904933a022104c80043218dee0344317875d043e1db42c5884f23f61fdc414886305560d8c234824106420bb41f9894b12aa05dc198482590d22b844f38083104a189c320950d122e24cc10981390eae544c4ad8d9f12a6055c2af8e371c7e38ec14e84491c31209648b893304261904a8681390746251c31f895101a21d5c3178af912b6367c4a9855f0b0a213c428882923ea11a441281be95f3245c499821302720e8c5364aeb8d3a3eaa536c76d0ac2528c6948825853a103c208882493cf1904a86863f0582279c57c807115d64a645364aeb819e086c3ab862f074602ac09c80f10f3a1e7c41491f508ce06fc0da841b0a9e06140c6854b15f52b8694c88690c825424570834d2a152b8643486270c82542404189e5128a2b848da821b019a19bc4f28a6b027218fc57586270eae18bca898af325b2367c2c28157109e38ec71e8829088211a42068e32aa2704e41d38d670ac2214c42887b123ea060c0f681b8aa230e9ca51550f8c4e21a2a86d50d05a60af44ba550d92920b0457a4b0196020b044ad550b92320b1c4fc550992be2b8c1638b3aaa0f2bc44b882c716994f363b98697279954160b6850aa79b15846b383a7279953e6a7c8a74938f2cdc16989c6aa075414a818aa8aa0b04e409d8c1caa0704fc56740b5aa0602d453d5503827204ec5ac55018dee1c82935d26b0b1153fea5e8ba4a9fb4f44a7dc2c305b625d2a7cca8b05a624faa59d12f05aa52ca59ac773166953de54f813b17d953d68fb8bf0a9e72cd416989c4a93f) (ReplayFast.packedGroup 6 0x492c6af8d1f0b590df610f8757037206f40f68185014a060c1be80610c0624a2047c1f703ea1dd492e885123ea213c41491fb10a61ec42af813b043e43dc08983210eca1d5c3b1862f0eba0d2419b8b4111ce238c4728b3d065a0cbc120924b0d8a2be417b85ad0c86180c5c0924101a24c4c9938381055606e40de8135011e48940f687d90306009ca0046c583160e343625475822643dc65b89670276321c44f877524ba2144444855f074e1a741dd81570e4e19547c1546d844e516aa34c7570aee1ab439e545b81b20304241810aa86f12942118544967b2cf41668b64a7b700ec0a951cb8bf218b25a1c2cd168544463018798a1ef4c2c0df4d1f8c863442666cb870ade349a5a3cb47059a2e12643cb8d059a2d3a57ccb75059a2cfa575c1bf02264c2c461945a92d70b3453c4967968a0b345c1489f96aa13661668b3a837f193c089875d21ee227c1eb81f709b251a419681bf0d0253ba26cc1131a3e51b20dfc1130c9e43dca3681bf12d6059c1eb82110eea162c427882910a61ec41148af903ee0c843b287570ec61d74197924b190e190ca7e8139030651d44ae896701a24b320dfc1130c9e43dca36889f037e0f5c1148af903ee1d7429386e90a424f7c27084d927b653f42b081391f6525ae5a382cf12d520b63238ccc837f044c32790f728da1d7441683d7042207dc11483d307021dd457c855f0276497442988510f6247d40dc81bf03162bac0f6818301da258ca7e833728d20bdc1964d1f866e53f257cca79059e24d2575caeb113e1d7429586ea95d7044c32790f728da1dd41e983d7045208442c588530f622bac1c08af895d7193c08990f705920f5c1e9822903ee0c843b287570ec61d74684832d065e492c6438643090e34446af812b23a64f6c416946d29fa02d40ab86bd15d5321e45b85ad059e236a44fc11328f520b65a282cf12d1044e190864b0c921904897811311e248f44168c87113e347c5ce8a0b0c824c2c5c4821d0c962e443bc858b10a621048e5930716dd227e320889e990f44bc089882d064244443208a0b0c824c2c5c4948711e248f43ae943704920cac3408c86a90f19049858b890eba4724a2fca0b286f0cf45b751118c82044c897889fa86e282a416c64102260c848979111141619044b7821b11e248f43258b910c9218bca1b8d1f173a14360b380cf07e620b4234850d10521d2444f4d1f8eba347aa1bc641174a517c99088c2a22319040898a0b290e044c320864b17221924a1b8b9d07e6121c2019110a90f044c3208a0b0a5650de89781130c821d748e48b6f02261904963c33716bd4a1e2af813b0b0a2386943818287ef0e9c540436991c216b2094c07b047d044e094912f06420fdc0898a0106d2445619989fa86d31914324875d24d244544fe411387ee044c094912f06420da419e92c69a3f149c68f52c7864204a408983f7225e4eec1b4c21f29be192c3ae8019247a0da4a6991cb8eba445612491cb06550da642788290fee214c4208b8116ca09248e49349065e0cac5c2827502be0bb417b92cd28162dd40f7874d06d1006600c823e87ef044c89786450c92192c190875d222a0894a6f88531036521c1fb833f14190fde93489fd286e0fdc5018a0d00c2281c2f492c6a90f44549d0c35726f70d241e851158252280419081130252239c91e8b8b0c962e04324912f0c8a1d7410f83f510a621043608b8504ae0fde124943702ee471c1988b671abd044e094937f0c96044c1718129044a537c3ae8649225e190424383210c8a4dec42787f710520fdc19e94c287ef532c12491c906564bb4201896b05da1a0417b827507e64b3488a896322be07bc18a8360822704a432594cb0eea44bc317875d11c623944b28223019e4f4c4218853109e21543d8882922f24e8465683f726fe01c4078808b2392530c1e081650f1a060c08993d5005a02ca8e4c24929991a6634c91c8a86f035c124921b047e041c00a81f726520bdc1985431849209caa16c54d170d4f36a698b6527770cdc5aa537b916e0b8c47385ac9a3f128428ec5210a3a05d4203425784ae347a97bd21b02112d9e1f3868b0b5904a689793210c8a192432583210c5e04a498583d703ee4bdc5b38a0313fa49a448c80cf26f620ac503537b8eba149433f86e696cf0f5c108930b0eea162c429884f108220a49bd8b6712ce2584983896a96cf2d9c19b8b5b260e2d5a9bdc3d704221dd42c588530f620f4c1c0822903ee4c2c3ae85230a4e2be605a8af9030601c44b0833712bd2be60f6816514fa2be45b44129a25e1904324864b26f6100c29793bb1406283450385e902514eee297932126160f5c2438229225a44442f4841129e14dee32483210c8a192c3ae933587ae07dc97b85250a460f9c29884a10b594c861eb93018492213297bc40725b3004c11f5269918e16b2474c8e90b5923ae47585aca3971a0437351b5894214c2897c3210471400605a89fb140a05044e64f518cfe1aea45bc8b70b593bee1f88d289c6f44bc5d24d1592e20b2c5a64d07802609725eec627263d0396072820e8ff315b42a542ef85de1fe25ebd4f50b092be610c855f15f12e6604c8286960344b4878840d22212bee09f8a7295c304fc09d8a9095a347d40dc4a6d81a220ae0b6882a93cf1a741e8495587a20d5c5d643638dee0d8a415c3f30d8e)) (q (ReplayFast.packedGroup 6 0x1474985864b0c8231fc19086450c9200e4317875d29e6271499080cf189620ac99a8c8e8a3b0844190803905b2147432194bb0252224c61c436986d21492321d30b04221474990877500720b6c325821f06421914324875d136a26742c5885310824c1c99a89be8a3b00e4320811326164992108c211112e1474320834506ae30da28ed12f0c860c8409442118c860c8401c82d9112e08441a8834517d604a6124812904e5084610f83f510a6210416c82d50c92192c317875d04222c642f490e5247a1b043058b23053a2c7428e8ca10ae6234c298912c8a3b19fc35685310a39234e22485730a623cca44bd30b0c87087c320864b0072121c45f88970c86234c1a8948e91a700e431782d905b617a4872912d0c16184c14e82910a6226cc795901128d2234601e8084917f190401c912f26424e3245ecffd1db92136157884c91771d5c39f84510e8122de00c923c8f3f0c8411f46438c8200e41908643247a1e7c45b82db12060d1446848b791760d14458479f92260b6c46046438c824c8491e864312120b5c45f464385b20b6c45e421185aa0b6446c41f39ff20b54a4f40b1816253e2089d4b329e5023e4e382d505b6256a01cc32103e600e4108863d0c7e18ec089862f0eba1bac37385270d561ac4321926911d2023c3cf821f0eda2be2388cd4b047d0846190811303e600e489782110c7a18fc31d875d0dd614ac38888b713fa445450048b78c7618fc31e875d0dd614ac388821127991c463ae8d09236e05dc6888b670a49143619b8b64842318f431f863b0c5e1d7498583d729de084437587110d56149c93488b711d21434321471187a60e043ae86eb07ae08a40fb81f529de4c2c29588d30e2223aa469c75d0d5219fc1dc852524523ad42034711a4d222dc2d68ad111a5190e476925e811f236c92f4039811e282c01c930b168e2e2201cc08f1686282c4788113169607cc190875d059225bc10d92e5019a01c41eb81f704522a2c01c86470c8616b435586e90a4e2e740b3871117234b1c5b7471196960f0c684832f065a45545af8b7b0272062c3884039969618bc3ae8b9100722dbc5368b9d16d7149c3754039890e2e444b78a0b07ae07dc03887650eae1d8c3ae8d09065e3444925864d23e217e46668b6b00fe00e422b4ccd9d5a3a8429394829687023c5a18cb7a616321e97f8b8896fb1754a374af987e62be42c54b4786922d7a5a1c08f172e282c089896f25ca0f5c11483d315162cf61c08ad18abe04ec10d80710b0a4a1c42881ed15a12be69c4931291eb16942d4864c83e707cc47a88c3141923d60f988f528a92bae3409246929715e43148ca0925324a453d838716a524a61cc838314fd23d60f988c291e70bdc92f4173865a0cac0b9825891cf067c14348c78d5a1d5c46348e5840e04320c9c0c10aea04240858d550326077c01a93dc91c7081c08548c78c524c320f9d30b03e51e7e47a85ac86d346d429141f3822607cc4618368892f1e7c48c43699a2a2e2a0f9c08f02260c843ae83692a0e2d345d288f312e22834066863b0c7e18f492f822307ae0f4c0fb822907022a34a118b930786342419682ed16ce0bdc5be818b092e2e7c0b38e0d03e61d1c3fe836486d3231c4af88c707a60f5c0fb81f50422023c190912716be18f431f863b07021d7419682ed16ce0da43b987570c5e2d5c5a9884307ea106c427854d0fee478c5ae436985ee0da2463c3d307020f5c0fb81f504221dcc04783210eae18bc3ae835114162464463863b0c7e18f492f8a031086162c20d884f06721fdc4fe832d05da2d9c17b854d13fe478c504437d8c521cf2047c113011e43dca3341bf96862e02047c11321ee227c089864f21ee42b41be821f011e1dd42c5884f105206fc113875d06920cdc59e8d0928b6044c87b8b4115d61d745c08d1101a24b345a3852727010df687b8113113e044c87b8967043e023c3ba858b10a61ec40df8aeb06421d7409f837d06920cdc5a08b3d11c6060c03082270dce486c11f9343244e077439c917691c7044c32790f7215a1d74684821f011e1dd42c5884f23f606fc113862f03e2057c0b3832d065e2d1c12082ab04ea4cdc8d98d5f28b6344224bc4071abd0df608990f712ce04fc10f808f0eea162c428888910a620ec3d8884f037e089c3ab8c870aba1a741a484cd11ce122419b8b3d06fa060c03084970702488c9de86031295125e9e08ccc86fb044c87b8c87043e1d740f881ed12522be45bf8496811f023c08990f7113e2bac3ae837d0d621b9a1bec11321ee32dc09c821f0eea06fc317875d190e0eec2b083a70b0e214c427885106920cdc3d891fb23ea2d0459e81b903de06340c58b8715f237b41be827503ee4d1c155408f822643dc65b821f0eea06fc317875d12ce04ec2af925d10a6213c42887b123f620a48fa9475113e055c1a483370d8a023c5a088e311ca2cf468f81b9037a04d40f781ed031202940c18061004e041c10380d9065e2e041209313264e0aac0248ce49a3f044c87b821f0abe1dd492e885123ea04ec44f86c515f20cdc59e834911ce2d04427882910a620ec57583210eae0c1c18a84cd091224a468f8b810c8e190c2d686a905ee3dca68fc3c30eea034499391a5083606140c6942c9253044c32790f7215a1d7468483210eca1d5c3b1815f02ce0cb41978b4705ee) (ReplayFast.packedGroup 6 0x1ffe3ff8844978b06342aa81b8976b1ddc32f4bb3a41e3d825d7d07f0dbe420a5a3c40f1e3d2d0e3ba932e964704ec6734b1d844a1de498d4b19884611e2473c3ef11ce491a586c531094614ba55ec6f5031a156c29d4ab5956a0cf44f04a9d9ace47145fa45698ad21cf250ed1b31abd25de025824692b725dc4ad4a15a85231941658bda939326a44dc82cd12f9271e112858a9303222438f497793020b8c4bb49c1a98a16224dfc11f27b526ee1668936825704ac25949b1937626fc4d88351124526fe1a4834b125d26ee1e8898706ae24724c0c981186d26d602b8524934b0b3c54a499d806601fa4adc99712b6266a4c1c98328320d5c1a28996930726c4497833d133926061678bb892ef0b2c5dd495b859a25da4a6c94d12e9255668d82e3059e2eb24a6c991059a261a498c931129a31dc1658be2929b453c9244931926227124a0c941287e248c166891a9283292c49682cb143d24c68a789b0925746cc56a84f88a3b1474a7b492187ae07dc197491f83c6139c0ee491393aa0cfc4e9490983162f5a481d30b246123de0cf94ae91db09c419744179dfe105a472d0cf0caa4332471ceaf0caa3ac23fec7fd181631441c68ac291b728f419f8a4a91a7538c9fe48c989461482463c2250432087c4ea48c1865a0af2458d0d52172104c74348a39d5a43c4209912c9133007c18148978baa100a1f3c1f7249d017e00d8013049e45cc02f43698eba14941b483e71059224e0fb88e48b570864a5144a98eae1d742d5868d0952008a3fec7fd15520e1c5fe47fd87320e0c55e42bd8eca1d5c3b182bc8f73446c20791068f671a0491040938126024410747698eca1d8c15782b129a91b0e3b28763112e2e648dd405780ae101a2fbc603050d153604e820e857b492c12e4211a5b20972094c21100720af4094854d2616535a2a6c54d225d12960fa8b0c857b0af401c8129294e4c2c10842bd857a00e410881290a9a4c2c4a642bf89ee04840a942bd8bee00e425282bf057a52c42a6c211090a1532360cf530dbe3d522a6c211064208fc90d807b02111296108930b025212940948357294112969bd8bd086c307dc47142ef8dee0e4c6ee4211825200e4190821106c2129416082c3125e22c4496925f05de24749468915074618a42a68921031649b4463892685df1294108803905820b0c49683211162497c497812906c224c417786c112290bbe4988769078618bc8b58ee712420e0448e88ed0dee09dc48f86c305dd1b061088039094a0b044978769058624b419088b124be04a41b086c111a62482360c561242622643fe829d0f724b4a252c1290422288419088c90072246c16d8a1f24be0d84252928d1422273c1d186290a9a28540c5926d118e286a2a6c757075a1cfc1ea868103ea491a252ca23094a4a644e744a5844618fc50c80cf1192497c3ab862f075202ac6b394a3109e214441491f508ce3274451841b143a06142a684a51422050450d436192560b0416b8a16842304a436085f700721ecc160821125322502108c36102521b042fb80390f660b044e4876d0642224ca7f88c124be08444dd925d109e1fdc90989a511a7236c4c148998752484c44c8724842300e41d483210582087c460925f1ace213c3fb9213134a08441e889c10de20a746ef47b382520d8436085f7130204a45f380390f664a6454e47b3843602ac37883d08d8300e43d986c100721ecc1a8895486c304a401c83610f66234c47b82d7294123de469803902520d843d9835712f5234e01c812906c21b043d948b98036101a360c039057e0b0436047b38f66260416b8bd08f670b0415f89b086c3224c09480390c5e1d7494685f729fe18fc10f83d106c22a744c08bd501560e8c09c937907ae0f4c0fb83ad178a0efc0c581b50f6620a43c6846902ce05941f88be1177a46dc8d9852486c317dc01c82c10252224ca7f863f136a034494689410c5e1d741d183d707a607dc1d689a5031609dc4c1832f065a090417683608bef4c2c46988b9007217dc1608351130618fc9468039058218bc3ae88f107ae0f4c0fb8381065a0cbc4c48939130a0bb412080d104ee062c1b0c2ab25560d82479ca63050d23c61d683d291a7224c09488d291db236c88f48b9917217dc9858039223e0b048b583511271234e98588d3007122e62fb930b117108460d1821091d715540c691a491d3159c9f048b9834a00e4160889302520c84469835113060f4c45c83b924be236e3ae82f711b30f5c0fb832c91a70d44a4845f791a64a3409485f706a22a422fbc893025217dc1a88345175517de985877300720c843ab862f0eba236431d863f0c7a0d441eb83d312ea2ebc0fa81f7070202ac421832d0bee106c5b3854d176523661a88bb491a74c2c449812906a20d141e983d7045207dc01c832129222eac3ae832d11ee23cc1dc48bf8ac2511c4514893807204a495181291125225e301828491274c2c9f3835129f920ae00d80df26511b061a889868a3b04e409f8ab085a304ec58342118ace47a2094c6410072084428e812914ce0b6452641298a3a0844190864100721b0452582d705a224b44f98129067e28f2360c51d04220c8401c82d505b20b6c4f68923025248c2321c2190316537c8e283608a3b4c2c45f42118642190401c82110a3a190ca4e8c7724ca04a4a7146438422))) (q (q (ReplayFast.packedGroup 6 0x2154a63917900e6382c4f78a1b1be74c846f98a3a91534c2c493929913b2281405586db042a22a452880cf1ca203d4094866c9ca34a644ec930b124e08548bc885507e922a698589272532276450280ab042a1dcc1fa885522f2382c50d88a9233a295430586290aaa1eec52d4e0b8582033407a4e098e021d0a6fdd21f23ad37ce19c8a2c9bcf39bc846841320a537663b693d29b8b166c2d286bc8f4f088c3d3454d850602642a64db58d9e1baa6d7c2cf0c6e1dd495f8dfe9b0b1dd46128dfe9aef08548cf45418a8212b26b2c12b1abd356e08c92aa985330a40564ab588aa255422e4257956a095a6a1c5b90b6a16ec8a54d019a5e42d48784ced8d9e0cb266cd25f0cd109166b282448cd703b4057430d9a8636d46ad830d053a0a446768cd8861b356c1868d430eca34046c2866b1aed36166ad942f061935de6ad830d07920b34a2f4d018eca0f2c1e292db0cd24bc2186c255078e0f241e583c516822d94680831d050a0a0c6bb85a90619350e6ad83c707960f146c28d191a8634041468b41167e0e0c59d4d8d803e00540a94d859b1a34b61e381fb04060f148c383b50766502457b4d0184aa0a8c6a14ab5879a2ad265ec11d1a6929b631c8a6c8023379c0088daf00424a046808cbc99d708c4044877a8eff13fc29544f5866e256a008c021088638242178dd90be61114675808b07ba102c2d88007261a00b40088cbd23da371427a8e0b26221dfc69682710fb51dfe1178e5089eb4fd46fd4011888a33ac003802d261a110c70485b1081610bc6ec85f301160f742bf857d0b0213d42088dc5092a08bc20184050efe00442d2801d0f961f1c25a8d7d1be60c6c33c83011b0934062068d0089eb15fc2c08047009213d2940c4130041346e25f8dbf2502346a986c117022a4c32988c6750ce64c366c28a351be5126e339849aa303460413d530993e629d409c8b0a907f15649844749819a4d42359c1f707ad14ee3a487470916142c29d8849107d1aae35986ab0b594c1e1e586490ecd10ae92f866c834315b4215419d8342067297dc1a325b212c497d52ff83464bee385837aa5cb1c2c6b1419d833a008a96fc42323214b660d193108e071c0c38385aca59b036423e52c7807a031241bc83711154b0618b8870937f07544df52b7812a008a0c7c091012e4642046d18d011a09f40c7877aa55719e417852a38be6108293ec5610742365a8a8d2df0b364bea801c6a90d5e20b27ffc3c90d9e1d9a78ec05d24f93c5636686e69c9b454412e4e259ffe400c2088e4c9a4b3cdc78e8411081a38946928f14a537252403889e8a4fb1774203526d80ea01cc48e45238daa148a934c3732739279e34a89e68d071a1c34187668da31b443b386870a4919ee33e867b0ecd499610a83a9015606ea92bc5c30d79372e3819436959719d408c8acb1b96126238fc70106fd155e37a85570e3d493e1cf9166a493088416b838522cd488e06892b6a4271b2c36485aca41f49f436486a90dcd1b9636685270dc9207e6e3881f1b7537fe3ba93d291230b4c6ff46e18ee24f4c4298855112221fc37087510cc1481e113920715ef1cec0ef4a159cce41fc209904a928f251c57e895705962c7a4e4ca15139125562fe842c929f17643b3494d92aa25324a3c94f05c60b344a3494f95ee0b3c4a751f1a5720ae43258896a27b12e4262913ca16f008c93d80510571323e2f48b0a98ff323c1f98c7e97c31dc45f04fa7a16e43442098e849f333e647d3515fa2be2d7a8f4c5a50d7547268f491c905c60b5c5cb51e9a3d226a24e2c9c505ae2e928b0d16123e22d641c18b78a3e30e5c1c28bfaa2c32e0c8b08c04a3d326e416c8968a3932e0ca5f8c64a38b347c8854c77971652ec63b4d4b9a96412a8ddc5a500ad3ad675a904d2112132c7b251b5898e41228d2c59b0b4618b2667cb7f16a6333c5b15177a09a104c7345155a09a41d42608f648f7708541d480ab0f75453e2fd862c97c71d5c334452d8ae61d120a6c77117c5051e2968020800705340018146a25b0f5c0fc861c9f333e2c2068f98a2431dd43b68c78a23f421482d840d20993ab63018eaca2371b3c8e450f78c724c4a255c6d1095515c637f8570a1e31b64a6650b58bba52626b6c7071ad93ff61d793ac8f0b05943c24ff980a652525facbf529bd29c62eb8a709f5b149429748e1843e23827aac0531a213c4e560855518c53bfe2618f129a3f44f42608fc09767347c5d992569dbb16fc11d4eb59d6a3dac2628f5a9d6b132426390529d63035c0834eaf8eea4b0432f4ead8bae4a6a574cae913ca0d5c5784ea18baa11c43264885910a48fa713c4c507d5388e711840d1c4d2ed6209840f224122164428bb49cbf131425c8eb690b33d9c81588592109394602592949a97420c2658f629a3f495c26184cb2091346e33986a49a2b4164733841120fd2f5e10c8bd699df357c2974ce79cc641bc209904699cb224c252810d19de015a666cccd1cd6397c2068e5c999b4f3c2088413208524ce4998e5098973a0c866841321691a2e15785f682571a2c0954c39890623d25fed04720aa1034837425784ae28025fac775257d242610c8908956b095ca298a0c90d314c4434852e9227244c55a4be7824a12ba489c35712252f8ea6f85e9257d2f862f4866097b73eb425f8f90908b416483f840d2095) (ReplayFast.packedGroup 6 0x6447b47ed80321fb202fc01900bd20b600c882c832700640c953b980324f729aec0192771479600c91e4a69700649a54b6180322d82457c019115d482600c9208a3fb00648fe41e78032079a37dc0190df545ce00c9172a2eb00648ba46bf80321afa011c019004516b600c85ac99ef53b4a5e47ab862e21ec3d58cf690eb165c44e486d8ce621b443a83fa9aef1d5c336488d8406223245fc219117d1b1610c86c495ef03649ae49c7a8122bda3b4c2551aed15a637f85688d871da436148c98a4e2322343c779138d15063438540a30719048c147f98dfe1fe26cec5bb1b3945461389150a2431de48904dcb8ace372a93dc01924f549ae10c926a9383088c4e0528784264a1aa4ec2192a251e16119878492270f3448946c38c061b0a378c2130de1526631a93248c2b16e430a549581b246429d3c55b273509e61b2827906cd17469d3858884f309e42e8548f8bd61982a43c1f907ad520e38f83b286531acc194535387e64d4aa3dc50f257151d65198613146d50ae3718766a35f50ac08091af009e01348b64f078cca19ea4a3cf07219606bc7bd42c5858a251aa37c1770db251f4697546982fe399aa33d4671cfe104485d5467881e1034745491f844e247aa2dc47f090d1b162af86c491db1b3c47654538c6e514a3f8c30b0fe151563ab8740a017104c805545384820aa2a23c6cf065d510e3aa8740a1a7130c8694ea585b6197a74cce991d4a1034760543f82722f12877c40f21dd15de2bb84fea86f10347ad542f8ae6114a6c2c2231b0950b61a6835907a150a611192a4a84b035c8c14af98c722be295ac2e125694476206911ca4e30e549384981930221426adc6cf0dd1326e37a876f0e45223610287668fe316ec33a8d5b0fe2223464d54238d9e0caaa0dc19706ed5066860840d21a921ae3c9881910d550062ba84f682d347ac0b448bf8eda22fa9fec697210525de2e98976a7e31b9c9f3c7550e7d4f7e225810ca7b714ac6de8524987b086c0378c3c9e731dd40c6813926513b0e31a8b428b433ce476180ed211100662d08018a79f0e5439253cd83fe07dc0f05135a26a43fc25f9140a1cf104487353c581c6464a68dc5bb1a354f06a0481e49efb3de47c085351ef94eb636788d8a73b166c2d28cd8a71f0fcca0585090b161d44244884f0a8e20a49c7538189023c729bdc57309fd34469b98d1105714de63978766a6bb120c21d9190a6af16f491e535189063c729a2c21f044a292a99ac32f265f176436c9410a6571dd42f48416a65308642aa926aa2573eac260912aa637158410c92aca6271b9c37586b10a5538de2ec86cd28212c461a48337162103962fc85fb0ecd024e04980e48227044c71b523da47a16b42ff82b6a623540c4ef814114654ade36793dea28f17e42ff92e295371674a12493f927e0b2c54d4bf38ada057251eca3d17e60cf419b8c0a91931b3446451438eba1baa63bc6a90d5e16b261bd41b22852fce51983331495271663b89c529764fc251ecbf3147a0d2461b4cff9f6e132c8a3400985220022670cedf0dd90f8e02983e300664ada004c2a30bea33fc004827a89eb13d44a0497f8ae6140230ec2b90c3a223e19091ca858f17fc98842c5911e25fc16382c5135d25fe4bf82dd179d291e2f18a4686bf1d74336427d86be338413e531199520a1404c82b8a61b035c15c52f1a71237fa96dc5ff19454afe99594dea557537c429881b27890fd611183f4a4bf18a49424ff3807219a26d8d4431b6139468478efd052e3fca3eac46b1a451f2e3ea87e705d1090e1318655053a173c2d88e5105461f543e587810fce090c2f8833f05cd48962358f1ca307092415c483f89161d3c41f461b852a186c8c19224a33f062c1ca81ba943b28748db519d85c6262a728c2a31a81376e2778d3295ef0f1c0fd8203078a0ecc57b83b49b3b13146df4d77828e19ea665c57f268923a624f88e894b719cc08b8cca83d704740ac40f991a6299a079c0f303d603e2528c3c102ca1f02467c0cf27c522a62c493570a791e9e31f84810cd9178e98589270bc627bc45480730f4d22a62f192328f4f28142f189ef25324c2c49382d313b202ac90f8e1c8bc71e9c52b85e30cd219b42258d768bc728149858927119e178c52c87a714ae22a450d82c125322764055863f29de29449d58a5b0d5e1aa492f4d77940a4c2c49388cf0bc629643d38a571152286c160929913b202ac334866d0c52111c52d85611ded22a61eb81fd078a1904942912d0c4e188412692130b5a19ec37347a7940a4c2c493929913b202ac3d38a1b1b3a332452d8d771bb51e9e9858927253227643d38d9d14b51e9e2f18a59253227641e288cf0f4e153c2aa8a550afa1bfc454873d0d5e1aa491e87670d9a484c6f9c429248922a694c89d90f4e155452a86ff0afa4c2c49382db0156178c52c83c5119e182c311862b26ba484c528864b0ecd1e9e98589272532276496883a31459178e98589272532276450280ab1152295c16d8e511be627bc3d380730bc51e9e4548a571ca237cc4f785eb2616249c502929913b2367452d82db0156153c2aa8a550f4e1bfc305873d0d1e1b82728d30b124e22a452b8a05253227646ce8a5b0156286c6bb8cc91bb7290c2a78555075a376c52a48a9a616249c94c89d9140a02ac10a88a9090229443b983f5019e)) (q (ReplayFast.packedGroup 6 0x48046fc4ad5888a37ba532c75f0dce297e003890b004128c65188031000d28c600283e90a9e15fc3af84f11462051c52f4a3189e200141f4854f0afe1d7c1208a3114bf1b9c297850094ab001425b8a0894631d7c104832f000e00842da8005096e0fac40b87af132606bc5178a092422334a517c75f04120cbc4dbc6811a260c024c9c1450222045408b8c9122ba360227cc0050a9e13e451a8d8292ab0c744bb428b800e00143af812f12aa264c4db828b0dcd282608a8309029126de0978955132628d40148021000a12dc2bf852f1b060454184814908261eb46d6888b28ba380c33a88709327001427d92811b5613a46f8495583fa018409780210a9e15fc102875f0afa122427d814704d2255429a8993136e4c4ca2b89e2936f00842bf852f146210446e14993800a4a046d284e91bad25560a382410afa09cc4f844fb800a153c2bf875f0dce14bc27d490d903220c41f0480fa356203408781150cea404c2dd91ab041a204c1a294268f6f03049cc4153806a054a3b1c81505f11a962ff87370c591a4e6d28a2f1a89196e3528597231514e62098db889bf121c22e42f98b6a00c41f5420da35600c464c41e1882632ea002c00505f215f40f081fd07ae3c4c1a4820c85bb32ec0bf8d0e841b00140f08a5e800b001425e8006800b00149e381e1041a36ac26381571a19083600293c70b8208349f98d0c841b00149e38bef1325001626f854f0eb215fc2be85810e7a00144aa8437003e12bc10682dd1bf212e46dc42dd89760b72106c7590a9e137c39e80050866160421f841b0c1618a410681fd0afa14e45ca8c7d190a123408589b68a7307843ac854f09be1cf43148005083610fc21985550c1608340fe858115922b3c542848d021624f226fc1e10a72137c53245398aa215f42af855d15b5001600286930a724e7c32d84c91411196e68b8def098e196a349c4bb097237bc32dc4431b7114e66fc8de3098a110c6d540058c1607842a7875903fa15f42c084df14ca1d043148381000a14e45648acf150a18d4a6083d71e2514e63ac854f03c2137c5328741070218a4305857f0afa16042aa8219172a320463e8c850eea18d4a578f13075a31541df818b0a72118c7068a548a731dd4964857d0b0231f431a87750ec6196c32f8ea5092a0b0c4db8241261a2f62002c1e109be001453244df83c215f42b08dfc800b37842a787590e82137c6e9844b19c606bc00244df870218a430581e10afa16045428acf1592374c225844319c636946ce802f102e1e6c24680ad0a720eb4a618f12891b18d43ba92d5231e3a9217cc1e10afa306c2aa8aa483c3153c3ac81fd040a15f427881df03c20be426f848d0d26306c2a98c2128a2374a349c1e105f212343db8de0891b153c10281fd09e2077c061848d0b5f167411f41e18a9e08140fe84f103be48442a7820503fa13c40ef80c30afe15f456a8ba30a9e08140fe84f103be030405281e10ec61d642be858124fe1cf42d7853518fa26dc64482230eda2e3c3348c848b5f153c10281fd09e2077c90d80210816487c12f85af0eb249fc39e8d4917460f7400380c103c237e46fb8dab0e2e17cc8d5890d184226f440788150f8a35a43c0869305b617c25d1c54f040a07f427881df2422137e00384df17c90be62a782f8971f033c31a861325152b56256859f047d28265048d0e89bf13c450484c9097a131c6fc84df1b71282668b84bb098a343426f8d0485bb13146d541e185ba07842be855d0aa22d745048ba307622e1a504c2dd0aa215f41a48a0885bb15f45ca8553173607841c0854f041a07f4102858107622d645c78b830ef20ccc5b48ad503be02940608969019e4f8c6ea8e01172e2d1416e918315d92b560f0838107622e0c5ac8779075e2de4112833316d2153c3b1875904121d7c19682ed15aa478c39e87f70c52200c5cb9167059a0d1c5a292fd15d907862be94c703c2309c5cd85531729309e2ae855117450786102854f03fa078c0f080c3298e35d46c7855d0aa207f42be8c27072e0f5463a4d8f840a153c0fe81e303c2030ca638d751b1e154c610839707aa31a26c7c57d19120e9460d4d75a73e36546c98445086a112c6c78d911b3612e429a94631a764d946ba54c78a9e07f410281e10eb24d343a054c5859a22126ebcdd70a6a37c2a61c2d91639530611294aea97f19cc33a8dab146a35e2a5ec6c72a0952ee31086270b5952e6311862b24254fe61e2868284fb19d42db87190bea1a94443918d021e09f252dc31702fe296a944c30b25124fe2a59c117098212623c3c5bb098a1c5c3c38880a75302ac9d4549b8dfe526a9d3c793280549960c693a681eb088c07a4d0b8eea198266eccdd230a503a3ddd1f524c9016e02d8d0a8ab7156c3dd52c38eea4b0a385c1a30e164f84258837aa95f0b6444254a996c2077aa51c227018215d4a50d31703bd527e0508609050d4f760708022a57b42d423d8f1c9153063410c88a8a54f088c95347cb851e1f2c6a0523d975a300c5f58a6d180d2f86a778668929f086c03892bd17c117562ea894e8033006491e535780324d5a63bc01918ed4e7600c939ca6eb00649ba46ab80321aaa381c0190e05336600c8cd8833b00640ce442b803210aa85bc019216d4c5e00c9316a41f006490752138032484a98cc0192631400e00c900291ef) (q (ReplayFast.packedGroup 6 0x8040fc918703b936a62df858e9b4b166c12d4da18cd20c8409487110d5253ba669c2db29ba334a6cdcd450c59364e51e8d9305b20b6c4cb8337130d364e6c982d929d136560bf8fb69b27248c16d8a4a8aff090412a857f064e03942d6475f8482095410291730ebd3646190921a9b1f0f3c66f4d8b803a42da6c1c527257136063aa86e69af33c7467c4d759aea0e7c1ce8ad291a7035c1e580bd032e3ff429c934b00aa45d44694d7598d20ea45604059812a01649b34d118eba0c8409485f9239631dc37344fb80a63c7468844f1879619ec9ab4059812a13c40e5805909f535a60bc82049aa3430c2098e809a9b47447814d058c4a278c3948d049a8b484c1fc4d398cf616b268bc4132179343e20690c49a1b18f49074d05881616b267dc6eb0dda16f49094cf5823e008a679c7170e3a4102674cce919e624740a0891499e704ec09f893899d3249c4c581391279338e113819703bd136601c930d09b20d24a6c44d989b22d7a44fc89f16bd281e8d880c4940727f44fc8a0314da281a66dd1750a49152604f8204833b06742a44cd385ae0b6c6054cc783f6082c0854cbd857201344ce48dba72648c2469c12302f103e646988db01f132ee03f801d26e932ce83e8717210532be1f990589957507c6758792993315fc1804c978c0a10b230dc5f50c351c0e381854a992346cc9749200876f083c39e83c7076d19ae013866a99033a1c20790c098fb2ff47aa8ce693cf1b6c4f3855d228131d61c28b1c86f335341bc4c55844e14e2613c6e729de1b2c36494bb0cd12fbe92a85ff08ad067e13f819f263a0ada5f3c36b2365015602c805504092f9633994b297b700b40d791a897b313a46994ba3838208125cac03504b12e3e5c78b951f6213147c64b95897212ec7cb4b8f97b63ef25b0c701075a1d0256ad1b728292ace31f8481232211ec5cc4a65813a081252fc6cf0dcd297606786352569295611481970756077251ac205262e0962002c00527f1016e002805a8bab00142ea4a31800a52a2517c005235d278e0028f0693b70014a154093800a024a072c00501c9264e002937883d700140f5454d800a15324aac005260d23f60028cbc912b00145f346d1800a1b423b3c00519e51a0e00286828cf7001433d475f800a39323acc0051ffd1a4e0028d388d0b001467d4581800a37322bfc0050d0915f600293b28a7300149df44fb800a4792092c005024913e60028b6089e7001494b44f1800a45b224ac0051129102e002924a87f30014904428b800a478212cc00523310476002811c841f00143b34205800a083a0c9c2270325078690986e8804300140e091988023001402d8406801f00143948623249616b2003c5ff050a527c9744005840a15fc295800f004216042bf81e11c2210340038205000a004425b84e509a20be46e78dc1102619cc43d92c0840b003c1f485810afe078470884f31b85003e007820505163792102c40b001f07846d691ed1b4212541028db9297e003c00280110afe1604297852b0db612dc27384d11a0a36ac08b80210b661a8c6d4888709e220c466d849909f600b41f983f911fa1dea102c2050afe096427c44fb8116022434944f1800a112400842f38cf20bca16ec18d2651082633a831d2026465496041e183c2003c3af82090dd20f446fa8020841307843af86e7000a004416e84e303c2003c1e880210dbe082216ec4f10afe14ac0f0800f1c06343c16e8a2d0996243c6d641e18042078412c81e10afe34cc27cc52b1b5907862bf81e1082613e20f0c005002213940f044f98a5632ea277d3590f3112561ec83db1b41102e002801107db138c69942f1921e33e2145c00508820042133c5bd0d490966002801109ca13bc6d642098a72331a102c0051bb600420fec0132661051e0098258801f00840038317001e051c24a890f081a36e2007c1fd0ebe1b9c1048241065e003a0fec0070612170c0108241145e08fc48780371af2104c655408189ce34d2007c1fd14b90016278828b0042001425b854f000e081427d8a3504ce140470182dd1b060fb418b81150cea4b04443810f05e20c7400782710101099e3af82050dce3542102c28b04ce0cdc19e82050afe14bc00281fd0afa1ac41eb8c090aa6303a133c005040a13a40a3802104ce0a2c003817f096e170c20582f91b9232ba205c1470042102c2bf8581101a1f244bb8247008a33042028cb2840b00840a38267000e0a2c00284b70afe160416e82051b5a13e417c831d101a1f244bb8e111b8508163af8209028e0904197945d1bca1d7c37580070516153c0fe82050afa111421781df19d2375c0d78ad9068a2aca145c28b000a15fc3af8a310eb232bc65d84e928b11d663ac8147004228c4278800713c606bc2a7820503fa02940ef89db04ce001425b875f04120904197802d13261ea43e491ed145e36844aa8d7893b715fc2c091ed27ea276c4eb83f31b85278e3ac89e327ea325c67449e38eb228c49088cda8eb3001c51880210ebe1b9c3ac890b1b711d663ac875f0dce297c56a8cf48eb32954002875f0dce001c2788021096e153c0fe82050afa02940d781df0eb237bc2d986df062e2b642a986a68eb3153c10284f103fa02940ef87590afa110c39e89e294ab299444587ad000e001425b857f0afa2b5467a81af005a051452a81171b16) (ReplayFast.packedGroup 6 0x1c241eb81f503f20adc19094ef116e169c91483b88e134c2c9c64657825a01f41dd92ed04e609342d392e31b25169e094864509e331dca77415d8e1216b2096c12d2532057413984f101ae037c8df415d825a243c990807d049a4c2c468815d0b8608fc00a9269055e0ab41e5938d041e19ec90986cd24aa4ae48c9848717dd0576096932104e2092c98588d1055a243c2d3938d1e2a1b9c95c875500fa344467c873d090e0ee4975815d00fa0e04790877f1a4a1c5c0b582db0cae250c96789c291273c7474b477f9e463c6c2078e2a8a7f365475e44a79daa38642098ece86e314fc433415d853a3782096c15d006e09cc0968b8e82bb04b411f8321171e4dd400e807f1b1d04b603e80d709e2379409683af21c6334c90d412d9bca035c27883cb00fa0ecc140812d046a09cc1268249055e3514918412d80fa0ecc13f8de501ae13c448785a7047e170c190930d0492092c011877f112601f41d9837107ce0dac084815d025a2c342538df4961b01f41d9837107ce0dac084815d025a2c346fbcf150a5505760ab812102ba15cc27b415d82ae01f41d98371253e05746fac48310ce370a3bfc07d076609fc01183731bea1dfc449c6ed24611dfe190859f00fa0ecc1b9837104fe0dac3bf8d9f06e60f2c39e856d041e1444256477f825a224c8ba84490efd37d66cf81569bcb035c6f284f1806e09c4278823e9bcb035c03e8fdb0775375e26084cb1e61370e2b9845a9a2333e424384312325169e03e85a71b8634446e7d487056d370e2df8a631b520eb465446c18d8237067a9828f1da936b6767828f1e991b0636086df051e3b5a6cdc4cb099243fa2d3d35f00fa461c2df83cb2436243c11f80170b4e30b4688827325da0adc78e820103f233e4687844703bd169e2df935f04e6093412485a7246136662ea84069a9b35347c98e3d081e3e726a6cd4d0826103471a4d4d9c6610447c44d179f363e442078e3a9a1f0ecc1dd8c990e3d1b5e36b86d30b5933fe2d483048c0b181410748e191c251fa66accff2205334e2ce8ca2997719d49444c81a61a32ea625c2c7056922f62ff85ac82f3007c0bc47698e760eea2d3c3cb0bfe0abc6cd443d8ed2486216bc371013a32a214dc37104090a6667482db2a064c442f1428d8e62083a11dcc81217101f6146923300fa0a6414687db05ae345c62587990b3a47fa03ec28d087a01f411d8299053510f6146871504760a64146829b8fb6487c625423b851a10f414d807d806e08ec19093750572007403e429b887a4dcc14d8299051a1f6c6698de123fe166c1908057057113c619082b8887b0a3438a82d785320a343ed921f19a50a6697c828d9a9a00dc16b843d051a22f411f859d050e13c42e1832105323664687801b1732169c082848319a90a6614d8299079e3cfc3348315291636ae1618bac9a9b0a3421e890f1896334e14d82991c5113c690591b0851b0b5c2df823f002a4ebc01b843d121e0a346e18dad08263702146c2d70b7e08fc00a93af006e10f4487828d0532379216bc2d7087a243c2788df519a600dc138823f26e6166c8e38df7081a353414e90da99a713c421e82d7121e312e6eb8cd289e316fc11f803700260b5c4878273049a13c46a88c4b0902101a278c5bf047e00dc139824d0026461c16b83cb121e34441e988b11aa2312ca3d840725723e9c61680e30a2a36a44c984f10906373a16bc299053610f416b8f3b121e36ac1399373006e08fc2cd91c7295536ae21e82d705360a644878f1904e2462216bc5bf047e00dc14c828d087a09cc16b8dab185a3c747714dab8b7e08fc01b864107a609cc124824d002a0f2c2ff8ca90b5a1c14107921324610b5e2df823f006e09cc126843d1a220f4c6fe8dab05ae0f3c49d83a3130d37f6124824d0b7e0f2c8a38d9b246110f690d9409064210f46fe866907a64e626fed21b0b3a10f43cc9409121e37f468b81011c2d37f6146829b202e40142098e170202395a21ed21b06425024334843c997b3c746a8443da4360c8421e8dfd04e232f26fec43d24360c84695803d018a3b9c6c7c273171f09246c9443da4360c8469583cb0b3a166c01e890f261a4b8c06b82710496328c011819b087a312c6a888b102064e44102443d807a486c1908d2b261a092c011824904e20a6c90d859d06424b8c651819b2416035c69583cb2422502401e890f1bc247c48ba82050206089c6e6843d0e8a48c437688c928f6055c6ba8d8f171d37e61618bb89bef431414e8f049beb42f414e8f0295970c74565410d83f6082c0864d99998a22f48df801b0bee19a2687cf09053a435a66ac90f117a335414e8d9921b642f428b8d0e99ab335428b8d4c9be343c429745a7921e22f4a4f84568a2f10148e385170b4e08126f7c6bf2772028a5decbbd067a28826f2ce1b1dc2104c7724dc39e060a3c7fb4dc19e160a3c7fd4db98eca19a268bcdc11b72345c2098dc29bc740248084de19d8a43ac74e840d1d4d376e7128ddb2016393a6edc40d081e39526a6cd4d1e15375e68b829d22e23c2a68bcd1721b537565868fac9ba7484c3734d51a8ce35448594dcf89fe47248698b8e9b9b46446bc4dc385223fea6e0ce8d0522392a6dccff7052242f2669ce8d053a387a16bc2d719a534463248d109b5b392c1478e1e9b5736ac68882b71b5215e48c381e49b57)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x140bb87370c56188c6e98129075a0a14398873b01260f14487918710560a442ea82990cae16b20bbc00504b64e8c049810300fa0ee4253847704e6243c0bb83d71b6a4eb452f81f506d60bdc2e186bd09ca0c9c41684de82ef096c08180052746129c487847700fa0ee42d3812904e61dfc1e292b90db205dc16a820e8b4f096c00293a3094e243c03e83b904e60dac8db92b90879129e002825b2746024c139890f282a0a748d2821088ef024c44785bf230e36a4316914f0eb2001467b8a9b0d8211dca48835129250b064cd82c1177511de16d82c32959084613985bf0421114e33d922085b302ac554429185b2129c1478e2c8127040c94c8103012601f4002825b2746484452f8129007a51c4139824f04a20f1404292c70522007c22584492436167c19383b9060649643599238864f0f141eb81f705aa083c193837e8523096c00293a3258e024404b921b064235246e6827281273524002807d243616743cc859b281200f412d947102060f1423b82290176076c3bf829100b600448ba91fd012611cc2294477800a486c2cd825b27464b1c00d83b784ba09ca049c05b040a11dc049429180b6102212dd30b0207243c0028cc502060424a44825b053a4d44139425b800a040c662825b0792042403e85bf052208fc3988013002a4ebc2418d991055096e4878005198a040c913810900fa0edc2d3829d04b6489c08484830f461c7c1d990e30af2015c3a9810c8f471e8c11f8013002e384c20347a38b36167c432840684b701f4662810904b60ecc1e387010e2a120c6cc47158026006c9b0823e8b4f16fc8c389c7047e481c00a801707664ebc38f8d0f18720c021dbc0050206331403e8291053a5054002827329110b666d684131b810a766f0829d02590a469138109088e461c1dd810d844e077a081cd4900fa484401e85a7000a331411f94090642040c25281c7076611243809259076d040e03e85a724220014662803d28120a4411f859d0f321dfc2cd810302190a461e3875b2919040e08184830021043603e8005198a169c01e9409047e16743cc877f0b3604344998ce50522089c1d987010e3e4f946cf82d91f7d169e00285a700f9192619382728c3b28f419b83491bf10b66a6b8cdf05b2540a2d3c7b70775096e1f390e3044e0ebc105854c811f522c16c8daa800b0014047825b0b4e4b2c04145a7800a096c2d3930b0105169e002825b011e3f8438a934884b7023c002825b0c9244bc15a425b800a023c3d185a70c3a096a2d3c84d0f46023c0028fe10b4e4b8a3d1c7a3109b023c61691cf1e3a001432487db251e20ae6ed828f02591e8e04787a310561924a4382b28c93023c61680051e3a1922415c00525f11e8e04780051fc24b8c9a4888f14e219263ed877e8c3b023c03e873714be04a46e743798c3e189439882d78dae083a16ac75506de0cb2169d4bb076a0bdc1bc425b847208dc2cd83210026096c15a41f38036270a047c0052466187416b807d0f4607cc094866900fa18743d181f30c92475c16b8005011e044a0f9d3ad14be0f5c415836b04521cb41dc408f9462213404780b1168e0b4c16a81f312592d1e058808f1b1e07ce88c81f304721a5c09c85c31d451e8e30e864905ae00141e5807d0fb62d1c3d18d9326e6383c11482391a4b166c0084b479a4a04b60968e2308262d1a6c9ca3107961e8c9b983b906e608dc0098d989b2301c44ab484d87562132518c3ad109b08dc11c801528c120ae1eb884d0eb1187616b92850c3a00147f080d705ae01f451883af018215e478690e308b64f0c028882a946301f451883b29a4b0a743ed8de0946300147f080d700fa0dac1b98a310c923494241912f05721d6478e91b70a5e243c9198e969a4b00147f08b8fa4660422518c0050c3a3f8406b85a70572225e11b823900263692324c005243d169e32485a68c3b00147f080d70c3a030491990e28c3b0eec03e45118a1e225a21ec52f1d2d0b5e16b800525ad0b5e16b929900fa36a431382d7000a28c404186410cda120422184470bfe0f2c1dc83731a4a083c36b83d703f218741208b8f1e3a10f40fe85109b1f245c16d89f29463035c30e82af289636a216bc07d076a09fc1dd82d7000a28c46c5c6270471349632083cb2426083a518c3cb234a3f8406b822701821874085810700aa081412d844702de28c25c7c40b04b504b67878f1708223882002c12d171e0014a4392ba9a2301242e69294971f04b49428b8f025a01f431483b4971f2e3c942812c99a7243c74b4b8f800a04b48e78249049a4aec1008641079616fc11f85fb002e32641bf45fb8bf62c3638285ac9387004c6c546d599961b542d64005800a04b4320803704e24dd493a89b3803a46fa491c9b31bbe26b23cfc5a9051114a66fb8530800b04b449186410cda19a48c385bf0796110c223848107ae44b40fb81f9049a3c7400c800513c61b4427f8c270a523a5a288c79f0a0213fc288852e924704b492f892292870dcc1da4923825a4a140968641079601f42df9187121e0ed41b98273049a0ab400c91e7088e12044f18683041e3c7427f879f9b7a3a5a384c21f1245195e34184fe825b04b43848657253204b438486570f3e4bb46c9479f8e12035c9718d9121c51dfe6ed82911bc11c2601b82710f3e0ad232bc12d00fa195c9908273049a) (ReplayFast.packedGroup 6 0x170c37646018c0218126c9cd93006200bc7654b218422264a4e1d47913c9264e01c89929237270c48d93a129622c826fec3a9073a303a1fcc6af07f1248636789209bf30d1c1a68a4686870d0c5124df587921b3c0724523a5ce148a6f6cabf264e2a5216bc3c905ad37968658f29035a3e92407c4cb101d37866168f0d27892fbe2d1859d17dd32ae0178caa9bb744047da84cb2289373e7af84c920e5373692a845a9b8341047ac84cb206136e681c829f1de90dc622b837108b936c625c91389b5b4fbc3518673204936ae841904b098a41f26d2c59f0c59365645b82b89b273bb40168f5a9b1f1b5c98c4aab807219b2499c1f703b90166a198058801f18ac0074209862e0822407c311101d22a62618932861f1554454427d861e09f2524c00515550b9e00282e6925300148fc470d949224a21fbc70d07ed29261cb8a4898eb001463a4d1d800a3fca609c02f182532fe0028cbe85d7001468e40ef800a03ba172c00505c90ba600282ea833f001417440db81b6067a464c171119122661b5859f0b3a2264144440b8482102a122c22f04890236118808c9b1750b4a5a4d7f896e4c426b4c2971b6100e600280389a932ea45c54ae985f60dea1aac35515d1349687f910509923e3a689cded24012fbe2d48bee9a1f115c216856708b934360c5939a9a0b45cc1964d03807e454a67bc6d7065d33961a88c6699c70d2c1a48a5899c3049c1024cc59b8e307c8e147cb85461f2a64cc07b0d7e45d4092852493031db44c0858898df1b3437546259186494224acc6f092a18945dd44959b721252637c66d1a1a19ba24ad38b273a2f8424a8c768c4b090412a86250c3e34146e94c55820a03f41024bbba6be09ca382c24104aa1c1236ac6d5041d2c365b18bbb16a90fde58683f7171902f605b80bd004530e6297853109ae357a2d2c1990b492f761dd8c5507692ea654683a117512eee1d08a7a968f1bfc1074b39a1e22e12446c7570e851696101888d032e1692586c39b07322a3a570d44523812b5e56b8a0095bb520c1dd435586aa2e2c1a98a0c86ab0d549c2440b84aa102a56dcce307692b5e09d8a80955b3fa42098e489537078c0f28035262d29c63868aa3073e2ab204fc01f013e271a52dc391154529261c2839d15411a1662f8c3b18de29b45e9429b8d0a0a6a215c35f085616f437349f78da242124e3c4f31ad11b46734841120b5148e36885230b59270ea1689c3068e0d3c52649c387a20d641aa8a28937f0f1c102499b8aa22b6a27ec11d024a13f24acd46f0a5d051e11c82370b36051a499c02914b524b60968ddb052e378248dc9e913da0d2c4fa48b9961e27dc1a88b38911f104c7364865a07a396c2099030909b40f472d82691f891c16128870490570a1414185a311711ede0028ef905263fc23bfcef91dda10347774753800a3be414f908a8e3f4d7ca0481088e1b0e5c1d183a5158d1c1630f86250df60b5a374cf67286e3d7216dc2db26be4c7a360cfe91dda0a5c82846b38b6a16c482846a5800a480a2e3c5c70b9e17342038fc88caf0014728453981fe14e2324c5fd2321187636b832c8bf7027456e45af80e22562269c4d31a65169e140836b0dae0cc2106c4cb0419153633d86568a7303ec08e86be89bf2b844e78141142105761bf870502b90b065628aa306722aba0f0c5ff0d4a078214dc0d326b905ae0b585610aa62b5a14cd30d0eba1ba2148c3c7041e0a2e1458b0c851f1c141bf409385361532002c0932466137c0498005006e3b7c5f0812880fb28e45248a1714da2912002c5a7000a01f49cc83d703ee024c14c8271288e0b0419b829080fb169c049807b19c2024c2fd84df0b4e4c2c00294d70b5e09c46e4890f0b3616742e18d8100fa1cf4047c5730a5101f6002808f012603f4082806100fa44841da83bb0a72057c9c888e1066e0d240978317027e338c147869b0aea508c61945fb8b5e0d8400285a72616535c0498271288e187404745db8bb61b9c367825c8b5f00142d385af2616024c07d810101fe01f49088dc9121e023c2cd8f152822340c18583171f3226fc0ea8d7f1729169e00285a719ee0a641a88290894f181c25345af812600cc002807d249a4e622d3d30b000a529a147c5a70b5e103479e828f203116be803828f1e35169e791828f20191696072870c89bf4d7c04944858b7a278c35e432185aa1d6214ec5bd153618b2108c62b0c461b5a0cdc19b040a048c1bf4093812608449ce8669064218fc487921b047e004c203829c825304a43344177839a05da0bcc01b02f108461088d8b01250b4e8db92b88423024c16980050c4e08442258443090a09ca253c37305090846313842b0cda16940948c2704221a049d642d3812618a4a04800500fa16fc11f8015275e243c41583b5012609cc2ee94150bf60b4a242c0930cca090412a800500fa18842408f1d10564ebc142801b06e6102c10786d704b911de2139190864f192464c41fb83f6082c08342db890a2f7497b42c385060a1400a85ae858353ac1604103aa064c4452b409382064a64049425ba686167c2834177a686070c6924093800a096c081807d02ee0eb4049829105320d4467b93ad14be344c36e4299a9260b6c161891a852353eca484093800a096c081807d02ee4e8c1d68093121e09cca0a94130efd024e03e810304b6)) (q (ReplayFast.packedGroup 6 0x65609182fc814706540514479a32211e432384089a0f102c68349a585c62692752c2691e8113267b19083099241f26e7cdcf20d9251e83084111cdd06ce0d98946897741cc83684bb20d13a8ea0c90b899df135c67748f5a0c2103484644778046037423b466791ea199a47ec8fd03b928fe51f8eec880b1014a0a4e75946624741678a10915f103473a4405985a22ba06fd1f101be038c2024401880214c2750d177210922be4578f1d0b3645fa02dc1cb00b506ce0d881b31da13a763a78eae97d33a747b24a2797d20d145134e9fa36613fa74ece3b01da3b4a493ca57124e0b8c5234e958a0213dc090922e9d03412482984bb209912f68aa84bd2369399e12682af1a89397e60e919d18090386070825c9caf4ae48d39414989f3014627838d158122be6168f1d115e46ec1594e55807e4d92200c52f09ae1004292464d8c9a083a06ec0dd27b938360728ea1041d073e0e781c504091936205864c8d134e0c8b2868927790dd610283751c19394e0d68f369ca344f47284db19b6244d2728d0fb0976442a726d149220e12fc89d4dd79cbe3a5425d8e9e9b6336c42628dd69b6336c48824e398bd619722a3c1990a8d384e219945a91eb1d543ae86d48e930f0c3a445af895a23d42d74e038eaa1d743b086d4937f26fc1804dd7897643e2462cbad118a2f4251cca39066e0d445b84d8b868a27ea633d1c524de3ebc25f8f92976b3aa45da90ed0822442a622c57903bd0cfe633833f06960ccc6224c67867e30cc19c8c669a47375c77f8f1a9a032d0487b8b80991f088c9d44c3781da207a19fc3d1180a0cfc5f64bd797ae0c5c1858f6c97af3e1c184909696273f1c4bb904296230c1c18e8bea95ff51cc30c4a658132299257ac017279122a636f85b31151296652c8a47069628b253bc403199928c613992f904e628c49c592b30dcd299e58e8a00944b0014512454d8a4e15349bb4a3184e628c251fcef90826387251cc9fd141a0ce44fd4a3180e614bc8788342944b3da47a382971d95244e48c8971068a2582160c0ab12260b024fac701076527c69a781e480b7053c0e0805b00450d3e111821912290d0e1a78a3f06851a0e13980728b5f1a0c256434f8b5e0d0a19dc33b069e4fb24f6c0ab1dd5100e78e840293d70c2c1e849e9a8d23d8a201d0f10806348c2ec832e85231b5c14849cb8dae0caa497d3a500451a9e002905120620a7c77646a182460c122c8c6a70b221a8248bc6130ed6156a45cc005249d17be2a993d7254e213c0f78847255d16be2d789f5067227aa2d7c35116250fd63658e50869f2c444f6433b94720d3c514833b14490d3e1a9834117d501ce03983f5166501ce00283f5069e01cc4f485ef1c2501ce1fa834f25660014039854f123630dc49782db0b5e27d448b877327a621548bc8e0311724a344e583a301562f5c0f780f4925f0fd41a792b3125e27d44f985e9228a0c5c88c8fb4925f0fd4959834f186e246c1a885af16261f6c11b82391bf63a5c009859b1a0210221a7c3f5000a0d3c4978e12869f4acc1fa834e925f0b6c49745ef85b627c44a443f5a5661bb20c0c0050c261972039d2b30dda246c599800500e606041a783d10bde0fd4497d26d1ccd0fd61fa8ebb04ca29da1a7cb3314ce0d3a0c0cb33000a0604497894913d227c60388e66925f06045998c370b5e27d44978e030c5222e2497c9f513e617a449741818c162ccc002891b05b60fd40c089e9191e2c2c57a8637264906065998005186e24bc16d860b12360fd40c089f50bd227ca497d145062e461c7da418186a206046c58aff0a7f18dc5a143f5a3e6110c50a40738dda2ccc002853f07ea50b41a7891d00e6399a1a7d42d069e30dc039892e87eb1bb4599853f000a393448d83f507a225244f4877300e2381c75c8ebf1d7a0a5c38b8e53146222e21fac6ed166614fc726891b070230dc2d7891713ea0fd442891f51c0622e439e928d0dfe272c4f880ab1939380e00293fc8b5f0d442d74c379d7e0c5c88c8e389667380ca168a0d069e27ea29fc6ed05b6001429f8e1314cf50b400282db069e299c2f6907e94ef051c7ef453f800a1bb416d8e4d0702384c48d83c50a7e22e46509259251a083c37f8a7713ea27cc4e589f10bd2155489f4a7786a2362c53b8f39166514fe29f89f513e6184c61b453f9b16184c88c853e9ca31b24a5d43359ca20d3419a89fc9ca3279419b8ae49c9f035c5cc4e4d8dda0f4c48d4e1988d63a5a03ac9fb00ea2b8a706c1230605270e70c8e0d138528fea16834f147d266e2af855d133536962d48da49c6b15cc22e4e3387264ab26bac76d0b9530fe0b28c3e874335d45cd8b8307422a12499c72905ad074e0ff89328393074c0e482049c5b0b6c85680392619071e0e881c704092c0e2c7828d248d0d0e1e8834307a22c0c1a289e899c33d64820831120391fa627286ba8247048c67042e58fd20b924f6c9eb066627b21a1c35906852c461a68b109c5716f407287290c5938a632a91029c4b1cac37f8c9708b5388e7ad84b91ec1386e1a98a2c9c332d544fd835315c5385e7b3908d062240aa709cc8f20fd26fe0938123137e0bfa647c3d10bde323a42cc859211928fe19a8a3e962750b419b8b129c1f34841964e0d869a0d1c5004a39869a0d1c19a8a389c072bc4a3b89e49c031aac63b857a8c0b) (ReplayFast.packedGroup 6 0x357a2b2d01d206640c481b8565207529ae93482b1041d1b1e06e86c72631297610a80ab2561273631a863717a924d612b800510891c9e3f692328d8f1d74997847e8b030634931453d807219a49cc43f9848209541fc44c9a0fa2ebc26487bc892b153c39340b181622732247c7590e5a297a058c0b114f50d0636792fc816302c41a48f9c816302c410f8935092a2a2c1a08a8f0eda51fc42a917900e2160424782e314f22a02247c0b1043e24d424a8341151e1db4a3f885522f201c42c085cb15063b6452e40b1926a01c41a08a8f0eda1254545947f10aa21fc8bc8853103629ac05885ed0a7a30f432e8e0708323584064848e8aaf0b541dc44959f5e2a3424a8a870d9a0d04547876d043e2cd4a3f885111121b9c375868f0a4e2a1479086690c1626042ab86f71512477453f4495892a1b1c53e8faf151a2cd43ac834114f60d2454083d3275a15461b783b8892b059c1a08a8f0eda087c2c5885310821254240940b1505125659a866c86833eb41a0849515190d061a086b114be297224acb351f4a2a04a268a8b0db64c2c2a8893486833e9c1a08a6b1f5224d410f8071092a2a2c6ff885522f2160453cd32114bb29f419b8a7a8b0329e46f292a08aa32a34715894f264229e224ac34114d629ec24a835115190d067d48b3504be0d645468551068229f22a8c6cf0eb22ddc2c08d810a561abc878884b143914f649a806f04be087c54580b10eea37fc95591eb14ba17b4427885507e229e45418bf5108e45e49e2874f187a106c21181ef1512154429e4fad9f5a29aa7d7c35114f53eb61a68a7a9f2748cc039494f819a18dc167894e9aeb033c91b93530f392cd64e680391f5224d47c98071151618fc59a8a831aea2a3a7d4d30b1f4f2a047d2c34914f53e769858a809f271dd401c862f1bfe213c42a882922f221fc3308f9314f2192c54185cb1f3710446564f93843e03349964b35807218fc31d863d15062cd42788a8c966b0b6c49a877300e2172a3cfc77516690bfe26b93f685fb0bf417f801f0f3d3e3e19586810b593e3619e8baa9f133e241669420895312a42954f8985b6517a66dc52b0d9a336a7b0c9671f0e04ec4b542e58ba6012c1724a6d97022d045b28a6d17092e662e98f608ff31fe497483b896ef020c03944f589ea253202cc2ad00b1199e7c68d191f122ddc1468f8f0bfe4ebc5cc801b0cce11fa7c7c0df27893e363258a630bed3e262ff8ab30b1d0c4618891969d4f4dcc2434e2b939a29f41a28a8c956f15e43a244a981ae4c342548d948ffb1ff47618ab685370f9c91382270536438a447c88f20a1324627384eb08b5313630382868f9b0b6c4b581391f0d0b96a0e82a305ca1f32480c09512012b7e56f8c7b07522b125bbc7311d4d2ae65a78b8d059a2e9a55bcb77156e2ae41c28abe956f0e441ce8c4c8e071fe48d2870294b7140427f850f192125ae002896b15011c363868ab71c56296a784cf091eb53e1e00282db29b53db60d68f189ec30a8c02591809eab16dc2d8908c9ea73974208904295af001456b82cd13f204ec53c4f4d8d3a525a4b3c00512cd325ea4d8c970e793d0601c8ccc9e6f1d5c39f4f3186d6065244fc005113d239647290349e53175420447f1863a1fc2752cf671d4a38ba6b2cd65236d25ae4b58a8a9e470e645ac4f218abe1574547496792ce2e5a41cc839234527d639e89f50e892dde5c08a83070e2dda78dc59b23d13c4e37f92449a87380c29245b39a8616cc88585b7221116ce2d885b3221938a671491009e1f4ae46a84f099ece104c7174a7187ee29c2783c6b10a592c368be8ccc9493155452448e791ce163a538ca7116193c165aa8ae305be2d7a715cb75071a2a0267fc7551c552ade55b8a5a97532d5c5ad8b5114da2cea56fcba9073e0e7456f469b86d633fc34d4707a7c23c3414487070a893c0e1dd83b30ae61c0439e4709844a1c2213ed03b2112421c814827d1fdd3bfe3b6858a9ddf3cb47d481ad219d33c66d28cf09dcb02ec0a84ed984924dca6fece4d12e129c66fe8a709d4f188c36a4e5180724e641e5820e9c9b00149b48ba48e13088c3844e33800a50e225cc4c5097241ea702c6f71c6509a670e82691db137be1ec83db21c1255663b921312a9369e01d8158991f086c0784c539d4e0f425bfd075097e4222101ce511c990086101802084c70014647400984c6002213ec29504f92d1e6298b7e91a702ec96248b9878a2d1a3b7c76f1171180e1d68da68563180c158451780a6145a13cc74d04f105a63ba816889b3001426c40b7816e234a649c07b1bdd10ae215866e804307d4010499b933638122c8c87b0b212b666498adf0aa62b625decbbd17a122ae1a788aa9dc700145a78973059e2e9a770d455239509ee0449403246a09ea76bd1a51b4a006255bc3a30e1a0e2c55b4ed3a12a081c9db4ecf96c6158453d4c53872e0e2c1d28c5282a305440a78022992715842aa8c929bcb001453c82cf151506ce0d98de49d8b00149e88b5e9d7f53745c448e78bfe239c43e434f843e0d3a093c30105fe049c9204a5b8e1a2fe452d8b549d7b00148af42b185622e6275dc24921e13ae6167899e9d533aa41e8448f805e123a6ebc223130d1f5e6eb87d6928325047b583132081250618a83171eb124c6498835112813aa6462835714213a9e551835713a1))) (q (q (ReplayFast.packedGroup 6 0x25408381f717ba18ac0f09230812b08ac0834073a41636a431585210bfe393c04a8d1901be01cc1398e67246102566d4862b04ce17fc08381f5012a04242238ee1094a02fe06f82b9049201ca04ac2110c56346413393b125b6025405f88bb16060bd44974107a7be041a13fcc790ac22b0a06fc71f1b524d7c06f852101ae099c2ff803905720bec8eb83e70c56120c13f80051ba60d5217dc44b0e3d037e9af80de84ff0f2c2ff824d1cce3c7400c85310a5e12846a140df84fe037c22184831e3a333206fc521261a36a417d91d704fe0c0413380df088e0ecca2a40df8a424c343ab875d1b5209fc13384430c56111c46d945506d63334346850f01bd0bee225827fa8121484180860b2522231c17d827f26e21ff41d9903485f714846d482670c562e3c08486bf195201e403d83611aaa035c1e585ff087a15fc27d8dd51cce236c17d84ab095115fe38083cb0c9615fc1468ae9003114862ff84a5850e00549ad443d9c06484c29743019b520c04921887c860336a41338301044e10f49af8eb0887b089c96d80b7075e515498643018af236a2133c267246601ec76f42678b7a163c1338301087a112c9d892db094a2bac45b43018b7a163c68c867b001e17fc4998267261a239c143801f060110f608484430906099c2de858f241614843948d190bfe239433d820f0daa22f42ec843c91cb3ab4139891a91b7035c6ca45218b7a17fc394895511e5147e4aa8dd2880f148428f85d9080d1f5e0588f210ac22e6a1d0c38103ca0e823ccc223264603d233ed1bf04e515fe9b985dd2769141e2dc8ae0867f141c7208fc1121e0cfa2b2c44f151d141e91982710afe3dac00285070aca282c3cc867d17111e664908b908cfb09c42bf8f6b00724d7c26c853d03e646fa283c2710afe3dac7e085071ed600145058ba5068a3ee46f88b6e8aff3f0416d91bf00a6013c7cf840d1f563ee47cb844327162f8443445659ed63f04283c65526be3f0a1bbc27124650dd621893c4867f104c7cb42b58eca19b2101c66d0c7e31f2100c9b30101075e10081f903bd07068db857f21e105d60f280b080bf16f402e85dd08121454203941701ca16b433e86811996192c56a405984064d0c2ce879900b223440e581d50382075c65180950b3e487c487934d19ca00ec15a833f09f249ec6d38023040a500402d805f02ea12d48b292fe867f1bb408f8121029e4e4c6d88ee7067d0ad69a1859d040623440ea81c119464d3415a811f029e0dec6c08530856b080c4688095268616743cc80590396070490f827d99ca13e413942039d020754773934d121e50249a1859f1d02075c0ea82b5243e09cc1ba850719ca07040e5805511b61d140d2859d0b3600ec17f88e517c23604693837702a2008c08d8ced04ba30b4216827d000a3af48e48ccf1a721f5c209820284fb12e413e9161207e33cc2b2437781763a021bacce50382072c02a81d50076506c1bb93bd19ea0c94048837491cb33940e081cb00aa075c312800509723b941ab42b59d0202eca04921f11b63394517866f00760bfc74081c1039613cc13881d503ae243c9a684f902a233d49c9941b246228f4a7788e5056a45849cc84b891b73a040e581d50382487c9a68ce500763aa413884f31dce1bb405d84f919ea236a754d34d1d02075c0ea890f00763aa437693f71b623b9c1ab4ea99d0202ec4878ce50076016c74b4e8195ea48ba73ed01d0616410230dc5b90c3538b60eb87449c570c1c18a82429bcb104c8534d899586269449d4d39a1220c2c85f4ce5a69a50d2661c4eb1a65124e0178492980306c45fcc4c7168f00c46614a6b9ec6131c83e4393968e0e4c6078b63070a30021c9c70f199e0e4c1cf8bf8813302645354ce3a4ce26a2344d1c30116501a147d25302560a3a1bbc1970d120dda614d0fd221a130c7ca42bf857e25fa5eacf6d1f292cd6109821714010ef61e083bd16c92bee27286bc8a93048c192854900450b461688afb14dd0b4609c82d0956718d4a6046998e721b9a0bcc17914c9172633985c88d231a4434c4a8d848243c2545cb01238e228a544c57f065916468d583170b22204a2fdd11308b50ce60bf89d0841b0c5c106432b8e6e0a72194d32f0655090e487909f04863c0401e90af065239f420690a5235a428a194c90f213e104c8574243921e427c8578243082639f2121c329215e243c84f8b351b123724919935f04e2166c2ce902f21623f441218ff50bf6103485290a32156471c9c8937308d631545598a8c865342bc5458a891cfa48cc9af8271205e42c41948005007219543348b6f16be0ce45d24a8b95162f5460fd29901612f56a7790af121e427c0d28bd51ee6104c73e902f07ae07e49af8669216248cc138930b05721954a328ec497ab3c546c0890f1b1207f4917930b13663ca45da4b7f92be246419b8960966b0f4c84b902f000a00e41e78b5506263dcc8c390af216219543348b88951f11143374a8da73240ba545c005205d2a26209890f213d00860fe804d002600840e584f2904b38b44124a878daa3ca21cac6f7072a4c6a542c20f13b64cea510c08b1b6e307c9a048c59d5223141a5834914410d5e52c835719c633921abc3d106ae3012541cf370cd12a0678d85c31a7129fe65185fb03bd12e674084b916fd29f66148dbe94f7360439e4a798806) (ReplayFast.packedGroup 6 0x95c160898282bb0b5c32685d71d5a22dc17b815c86cb062c1b24993a3c60d940c58acc92ab02c410b821512c9233e19f86df1ecd0d564c58c1d180a233c608401f803e0d52350c01f0d4124ce00f94e082f3007c0bc4549803e152204fc01f013d24be00f8a6491fb007c54048f3803e2a12473c01f150d239600f8f288537007c14d48db803e3cc22d7c01f0b5d065600f819486f3007c1bc48bd803e23f201dc01f0075193600f864c839f007c0e748bb803e3832157c01f055d13f600f84fc8247007c09141c9803e0722454c01f19fd225600f8992838f007c0e34601803e1802146c01f051921f600f8c98909b007c62a4485803e121236ac01f0da9024e00f80929073007c4e34453803e114a02dc01f00b505de00f81769057007c6cc47fd803e351202ac01f00a9145e00f85168fd7007c51a47d3803e2e52008c01f0021175600f85d48f97007c4f14771803e276a072c01f01c907ae00f81ea8ecf007c44a4765803e1d9a33dc01f0cf51a4e00f86928afb007c2be4125803e049227cc01f09f113ce00f84f28ec3007c91c4259803e096208ec01f0239083e00f820e840b007c102475b85c62c72390c18d14911c7e4cd85550abe158464446c38ac208646b391f7233d0f2626383c88b4f13a499e44afa43e08dc00a84ae8b2f48cc6664523871a003a20ec20713690fbe10d932c824f049c1f7440b88464f12145c75505150be617c923287970bb49d643c780e2527218cc01705ea3412137d2a90e4109b6205827284d704541848bf884d3007c36182b901250996218847e84c31344095404184be48cc020826b008209941308e4684cb09b4020c04104de09947e6404184be01049598e6e8083097c73587db1cba0f1c75284cb0796005c01e8269063239b46b080411022165c33886750ce621cc72c8e6506060d743e98e4917ce213414f918a8633097c97c40419cd60f1c75283cb007a09a412f8e430fb6397426585b507b2173c1178d61101a204c408810f0082217443d88731c9217cc7308f0d04720d741888e591132213418c85228797097c11b43c784be4462163c68119b1003e7c18f591ef60b1c7ba800f088a3b32007c3c71c62003c7c285b1000a0b1c7ba8027085e169c7bc43c7801e3e1432a85b1000a0b1c7ba85c5085e11142208f791d9a17cc8e1808b10de20642108f7d1a623dfa004d18d0f920022163c2c71c623e0c2068f77006e014c1e3807e8793131419f43c79eb200e4002800f1f0a243c7ba85b91ef6039c1e38e31020248cc1388f831d9a097c9868f450caa00bc3e58cc51e96527c7bc43c7921e3dd4163c4131f05003e00784471ef5003e00784431ef5003e7bd800f0c523d6401c8f751f020014240844b08663e0c76681e51ef216d420693cb1e4236fc7bb853325d2203478e8819058e503c7a5400f9ef6003c7ba8f811eb200142258433090e3b340f28f7908be022c05883c70aaa10721e3cf7901163d64002882710321e6c406866b1b3a38c46f5833e801f007c7ba8f811eb2001407380071e963dec22584331d9a07947bc802f283e1e4c3cd918d1032205c3f5940f1b3a0a8c2998f7d067e3d1433f800f27950f1653a80ab15dd0c367158e7c860b41bc839890b1ebd0b16736908b211e41e44548f68856b022c2f9936a850b05fc0d7800284ab0f74045946a83f710bc23f401f921e1dc400f830d03f63394660801f19fa007c3b882c51ae107ee2098ca6803f007c3ad87650ec20f140fd8e510cd2112c15a41fb803e34dc12a401f8ee20c341e383c907961c7c0fd8cc7081a0a1414184830b52007c41583050ffa35ea38fc1fb04ab0b6c3b8825507920f1451e92310caa4fa4652871f1a5a20e415182cd1a7e2c4469e483987920f2c1e28839175a3e34508483987920f2c1e2883917720cdc50b483987920f2c19988388e3f09541e483cb078a354c38f82a317722eac41cc349142507ee0fd83c907960f1427a41fb8eca19a49af81fa858b4fa448541fb84aa09041e583c504e628c40fd82c4904b0e344cf47fd878a0f2c7c3800504aa0f2418e8f8916c91dc66b7800504aa09041e483cb078a20941398cc127d2095a3b4c4cb04111c7e12a831d1b0d1bee08a81428de3143ca1e43df8aea34ca0a5c3df022e052a346c2db13e5196e0028e5a8bff001481e4523853e148a2d3c65501da33122c0c581036206bc78545819ca643622bfc117107115660168029006238822a6c167187d14e66928d9b098e4502291c7190b6e196a290c2db1ec112be64b845a823748bc9f2811b19d912ae3b8948e895312dca028bb2894b16dc66243558b5a1bec072874285f3339429c40b7844e02da105c4c705f1026610580988043339401043278b72470a180c5590b01066e1e3819a80e7157403942fb875a382215fc3dd1bdd001e16d80068397072c6728ba2855f15342804169844605a202dc75d064d00ee01d805a84cf1ca471241e187922c82083cc770e79037e42791fb10b60f0c3e082a902be4d1a05fc7ed244d0256a4e80ed0de101ce10f9276800f4d7c06f85ff1c9e01cc04a8d1904ce041c0fb822717ba1da43158731017e4ec414380070212005400d801f0906110c15f8d990a4612bc6d88967142902fe03985ff1c9e025408381f717ba18ac11383b303c202fc15785a683c3037c2ff8e4f00e6)) (q (ReplayFast.packedGroup 6 0x149c8ee92bb0a72001458e851300fa1a1491e892309e60cdc6ef8c48867752ec14542c7866627f215ec28b269a0fd4373428b8cd24a145f081730516170c6e4823f057a09ca145d39d17c219a431d938b083a4a6404c833b1f1e0b1c6769343047e074c00a868b05150cee2e18be082e74a6404c857125f24e2c9ce8be1250a19a419d863b02e61aac1db4571a532246a28fc16729c9144e6018a45066e30c227ccbbd193e4ffa279c167043601c46ba44f1896243c48ec44bd8c56188c27844b594de2b8c4a48b0b161e245c58444af800e4b8a253d2331cd5056e01f92570132056a1b3c84f10aa1fdc8bc836703de03da1bac375090d10f6060829a857b004c15e43198a2614aa061c0c301760c6220ed211104a2f821dbc68124ad0c6618c8022875f29ac8254379809a11fa0f1c2db03c619f21b6c5a1062e2fa21a5c05b0d6d0a2e1da828b1a9d0cc694c9230865b24343c9940c860708b410242b38a4a11cc20e40d7806646c4a38882f01ad09f62dd8e2682df1abc35488b70eb105764d289ba80b71a0439b8edf002e1ce4908890f08b626dc39685c31b924acc0b78cd90dba1a041b6872d00b618040ae827283ab27844ea834b13a105be416842505ad05668bd8dfe81a703343cc409981a64acc04c40d38132034c39a8737269a4f02069c099242207540b7857902b209f4069848701321ac435a928d121e27c46e1872d046e109423582d7087a24d213ec90f1c6908de396820e846b001431241d582b219a20b7c1590cd215e40ac809901a648442e1890f13e21cb410781e708b61174212848682b3026490885790132170c9a687570eba4a34a648d2119823b7c13682730026005c36e832d0ec2191428f923081af13cc4ce40998af24a340b7809914f648c204cc0d702de02640ac873126b64d7c009826d076d05de3ba92c90cb905660ac93c082df056406b809901a64a340b785bf121e07540bb939900721c1430f8379279a33da0ead337075e4ec40f2417782b23ad40b785bf01ae4a34a04935b1a42004c00b81770aee075418185a919ee176c1ab41d59d6a33b41ab4177a36646dc196861d0da617f411a416f82b2035c069928d0e8a49646508a7b121e0ebc33493991d6a05dc90d859f007a07548db832d1a0a0d5c0b7809709fe08d62b884b483ab46cc2bb835682ef3ad469083571d3e0cb20acc0d701a64a340ac91870e8a07544879399090e05dc5fe41d5a30e1d140e681c3075e075406b8099121e4d0c11a82c308ba116c2cd88d308de15f43af827c83c7014c13941599296513206bc5790132035c650864528aa078c0ac92ed2602461c53f415981ae4a34a5240d782b2035a0f1c70114d105662bc809925fa092492c9443075e312a06bd28d2462035c2bc8a7b29720a32085c5bf0031035e2bc9443251a49ca04cd1190af208dc00b80d7075e08e42cf8303002a1674144859b00264be4487921f0132348492c83310ec230b42574099a5f21ff408580d725f2056439986ff0dfa225c04c921f2466243c11b801508b6498449640998eaa129c04c82b882b34be42bc873c821b4be468e410ba51a270a06bd2f9156d034e06080d281ab12f4711915481a7243c2bc822701a6455c0f1872721c5034ea3680d3251a0354002810d13ba1cb453d862481ab00e400280070e62188c31592e305ae1b5429c40d3821a042c87180d901ae03540699157075e0564398882b199905661f3803f22323b7c9a18d0304e649642cd8760821748cc03c8227153601ec086810b01fa15f40ac81c3251a13e424182b31dbe05dc92c86e7246233bc422410d8af2043439392268217089c0608d55188a15e411380c10216034c5c7810900f63554279890f01b205449fb8d5d156907560ea8e2c8a73280c5d4834914d90f26692853907923eca4bec52f16ed244e36d8912917b3cac32a8f2c904b112c227866d0072080a335c0050cd51bc626a86f0880b0b4c20245418a8223920aac12102a91e860028c368d0f36ec8c283268adf01c41f787a103050e162ba856f1aca14aa1a9c0051e090d1e49d8825130d0b7e16f8a1b068e2f241a48bb0868f2d1450d8bb1068e4a3454b813902ae02dc4be83a3001e0eb45e0818b00e229721a3cbdf25322a5c50d80b712fa01c4a4e8bb085bf00145a240b7816e267c1a98347117a2cb416f839d070a29cc9218b1485bf0b6c59589ef043a0b7c343923e917b27bc10e86870edd0d1e4cf83471c350d4e4cf80b715da0d4c50242df800a2e5c16f8aec816f267c4e380b7198248447589301053102de4cf80b7138d0a664ed8a3b066628b205bc0b7079a22f475d824906ae14ac14c48bd963a00145b4833d14091ff62bc8ca08567001c21980a281b7089c3f68101117902de1c080b70566278a05bc3cd22c21ff41c080db016e278e4f18397073e30824f1cb9b07362d6205bc22701ae02dc7fe90e302461afa3fec7fd073a3c8a3fec0b1072e2a92159c0d7261a0acc0038f3689e313c43fe49db86920cf45f649c7938e267c1e682db12cd271e5a2899f163a31d41cf839d17822f7c9218a968d0f201c42b8686936b051c020499fa6162f241ab8b83180a291c4cf834d1635267e0028a47066e30cc88d8ed9080631842958caf18b1266e1c68d0c8c9b00143098eae8bbf308c2ef801e8baf00e415b93988583) (q (ReplayFast.packedGroup 6 0x90459c42bd97120b6c4b240bf86a202fc002810d063a0a6c19b8b71264239349858970853702fc18e8193800a2e944e28b8b04224ce205fc10d057a4a64002821f0eda0ca41bc82db04220d245c48b4129be214c41d833716ca1b3c68480bf12ce3b2409f855d099a1224a368b8114f22be45c240bf800a0b6c5c4821f29be214c3d880bf00c210f205fc10d0326030414d80bf0aea03041138db3065a226c4264379800a0d244b24329821a0af494c8039000a1c3c073833706922d9436792fd273214f433686e71bea2eec24282510d550af600280b1012a0ca400280390e1e2dfc1a482bd12c90ca600280b102720e9c387930b0776003c19b834902362d9218ec2db000a25c418e809501610c76002834925322e2a160c00503f707ec4b042b5800a4dfc50542b18caa38fa11ec6b10ae629ea108c23d000a4c2c5009115042108f69858211000a0cf49dd421180720434a12800526162d94a6989fc83f72d941718b6e83671f4474b41b183164e1a0bac12f0a9e06bc0ba416b82d617a456c415b83ca06cc0588149800a0082090c05306f1037606e81fa817b1a0402d86bc804300848354081804e16c415a4029824219fc0ad40218042134c0404021804202f4014907309d2339a014c02119ce41a433980bd096e008473184eb09c63d7c8368029022e0c5c0bf857f029214d43d69063111610dc4529070817b0c741f4808199ce008604080211ebe0844837408180423d7c823906f0102408c05e90730ed20ddc7e540bd80423d7c04085c3006e08f443b82c0810300840d88f5e804341bc9a690730042135c2759069208e1b7c1bb8fcb0fe20202010d34d20e641bc69986df208e0ddc7e5803500424fdc81187f120d10206811802183623d7c08f8021096e34d2010d04703623d7c08f8037245e41ac17f808120d241b433982b122b2222c40a8d9d1de2016401080bc836306c491942c185823f2a18ecd33208d0c1628192b8858341bc120827320460b04839890b0ed21bb41089046858341ac1208273060a0b04811831d06124fd42729047081a41541948bec860b12dc83593f5208e1304834940517f90b5e3e187df054d0b0683782711f96408c660812f20e6373c10441b183620b5c83541b1806e41b40d88edf058106c609783050f66026402d83d3206a0c4c0d88c5285af04bc16b83050b861a043f442d7a0de084416085c30d022bec3958771200631f2160d06f20d6084482385b504e23f2c36d803720e60c5c3b484cb20460b0483682d720d217243b1888a85af134427842c189961644158c71726b641c2108c03709a60fb42d384bb20d241b48398673062e21c4443888b10621eb464a8bdb20c610e477842079c2611f20f0c729041d044e31586230582111c21d85730ada023c39a81131ba625f46b292bd21e1044e31586230e5e1cec16081e1088e113422885730ada1cd438781131aca46dc2ea8b670a25044e38787350e7618a42b685730876114422684470582078431586230e5e0b5c15882111a1214e43238479040e044c28945398b5e144a158cebb25da4c0415887670a2740d47789073208e41a418a8d1a85831cec1e98579088e11442b9862b0c46023c39a8dd30a620b04793408f8e6a023c39a86ed0c4618ac04c873b241614e43ae86d7095e144a29cc447112a41aa289c8c705b6153c30580f904ae13e400286371d5d13ce66f800e837307b40bd81b881b71fb407e8101123e036a24bc1691bfd123e18a8313067d102e2058a57059a291a205c0b7124d073620584868387070c0e6820488a7540c215c157001d07a60f481ed03de01c407881a703050fd68bd83ee86df2cec4af8daf16bd0d7e50589191b5e27e219dcadb03c90cd6a678b4c866349b494d432d844e528218dcadf1a910c36800800e8593001424b4291805a06bc19642038ca61f8c453411396ce1872086c2910226080c086864f007200141868ae526160f5c9d683d30eb20b240fc822905da0e041b782b701622b9c13a8642861b0014148811304060c6c19a8ae282270014599410d800a04345718005066a00140868aef022601f40584113800a0434148811315e600e41e9848f1665044e002810d15c61c3c0d282910072044c15ec3d707a61d640fb85568227001408689e506a22bc2086c10d000a282c15e829104060d6408942bd936a48cc6fd8291800a270a145c5730a61077e12f81de8407097c020889700721b3c52f93ad07a61d6411b92990aa1077e44b804083834c2c2434173a1e209440e0407d81324a6403e81df02e6080a12dc4cb209d080e31283b507260014820903d12161b7c00783d104b60c320b9c20302e60a449c58d0905160b6c33e428b80fa4a6410182910c4a00140b9938b26660a2c4879151090229da148c28b040605cc3328bbb04a2188431382908517080c0b9866f1aee2eec128835f2666065c31394bb05ee0dfc53193ae840701f419841df83be01f404c845283bf4d3494c807d013248c40ef875d24221ecc70741df80fa02649aa407d851601f42d4859f1ba61f2c33d8039121e080a03ec33b08560af4145882502e6111c690807d04a2511a03ec28b104a0af4215866501320cec36585a5088e077c0fc81e5253212042d1859b1ba633ec305807c84df3bfc3b6826e80fb0e0416d87090d96083c6e283b51286) (ReplayFast.packedGroup 6 0x24644fc866d059e06c20aec15d127d08ae4bc8bc30596268a07fcbfd000a33e416d822b01f603fc060821101621f4c1eb84e1113e04e47cc422b85460a9422e822b17de0a6c96680d928da2c643238e0129dd0a8e67c822b26160d841bb944705450a9667c822b26160d841bb9447000e0a8e9a48bfd000a13842bb8b411aae378c1518fd5081a3f6214dccf92466115c03d8b0117de02841b88d0f19b608ae67c935f160211744ac8902808301040d391450c3a420a020c3d306ee010401b83cd034e08ac00280390376320432a91311fc60a6c80c949f2616048603f8121090d0a6e32a800500c217d415189f9043e4afc172855101ce022406b8f3c84570ddc01b81a71f9e08bc1eb822b045201fc8d889b301ae10f4294922f008a3bf422f9373067e00b41348657016200840d7908908621344833907b022e0952134d49f0bee04820d3d08f006e0ddc01c8c810c7a14f41bb8037211e00e4640863d2466018403c913301fa0414080908f000a069c26c8b40834f423c00282db0362452c2f482c9043e12b46c08659034e0e0439f83ed0536227a0d3d08f1fca0a8c80d82a5059251fc4288889109e087c79f82db000a385486f826902be23843c6812f034e02c404c94a1092a0fb2256c00517160cd41e784ac8c7b4c2c84780390cd244cc01b914b00fe26cc02980dd221a1034891462791ee066c41c41fd85b6292c56181391815070e0e181fc8c3b195429dc005036112b631b94c48797510c04793e683634a0c0d84321813202c20d8c321173a282c0b38ba5190e1874058863d174e06c45bd83ad0796153c2b9856d172e2e840c6853b24ba214c4278841108e0c021e5c7010162282c1908b9d0e82476c3548b97016a055c38584ad19ae2e820d8cb5f0c3a02c464381b10f62189a0d8cba50c3a02c41c686410e8e321c3fd81b106ca0f2c5b746418c3a02c46438a0b16be189c3d8885328fd18fe6e5882c8c4f282c09c8321173a087c0b386270305161e10f858723ee266a31ecb5f00d2282a30ecb5f0c3a282a313c0710c4d0c86505832116be1876034861c86430c845d3806916bd0c861908b5e8c7707c4952432181620c845cb834917124c2c4b78b3d07a50c8619b835116de2e9429392b68377282c5af81bb06922e220ddcc1f037632dc4b741bb941606ec2aa8ba10ac22e9c37f863b007218f418e823c837706ec1e78b8903db0e041e941bb81ce18ec08680390376057c0b2816716de2e740f68ced2236232429393991ab60f4c19086dc83db06ec0f680e7034a2e94455885123ea4e6c5af41bb837618f65d2835116bd06ee10c810d007201c42c2885310a2215442d87b123ea45e40f48183037603ac9ea8a5107862dbc1a08b4a8c772e5c64383d326164a641c0896f14162b4405846299c7a03b476a4627a61625ba30fc6cd16d5187604c8ba688ab502422a430f98362a9461086f50eda0c3a247c48f17ad17be90986ea8bb7137c16f45d583de4f62153c677181a0a9a28fd28703e24a9a180c3010e9a147a2d7c72b0af50c6618c884c8acb3b2c77e84cb1dd9096e846825b1ecd0aee06381ef237a0aea228c46b08b50e2659f8b4f07122d02125c02304964dd2008ccd10022487221cd04f1eb6414c7e38209203d00462b292110eae0044320911108724ef404c8ee700720b6c02c841d0726003c81e890b208110e616d944f0072114421c4011a81216bc0e880390c7e18f416d803d28e2004406b8ccc8b5f00e416d866f289e111406b84388b4b0e641cb80b08b431ac439f42b589c20ad20d8c38d036105d60528174859313841644593804e1e8204fc02f013d1646358856882ab136c0aa44e184223e1a014c4e1005115fe00280ab042a47ba264c6ed099115f62c68f028af3001452e457784223e2226cc2db09b1141e1858aca813f0a5c283409b8136027a2b8c4cb0b21155e10887cc8aa300145cc4539a0ae3f2483087f1204114d6919939500a22eea289c3b927c24f2a131c2631ace07bc3dd885089c702ac70344bb9b2227ca1d4c3a904321584309864d0e9e4c6a242c059001d11e61da80990765114601982db140d0fe61fc86e6889b27841a48ac4887b121c010443b882640aa169c2d3284510e65868ce6886f22bc73d44258132055a1f6c00515710de61d38ec5000a0de49f543a7800a37f21bcc00512260b3c1a889f88657261c6058c090bde303a194c42508fd0c76a5c820e857b055c11381ea81bb037424341358d9e4c62040c5bf11520cac39b91cb0ee101b61ee808080d3074c034930b16fe01c4a4e8c1e80d3074c60f876d28fe21448fa884f23f6074c1a8834d057a0c7419b821f017e0e9c09c92650b561584a4e87b524d604d4036806903de06241948971116622d44ae896d12c61b3c3c491dd0f9e1f6431782a9054e091c2c9923a86534c2c0e9431da6424c2c4a242bd869a074c3b680bf00e24f4c703949d109e215405280b10fee45e41f781ef03e20334470812f06120c4c52a93d915ce4c8459f41d38eda02fc38782bd00e20cdc9e98e070b96527442a80a50c4a270c1a48b81016245e45b283ef0d9e07c406688e1168204bc325909504923b4c0e98a6128450af63b6821f017e18944e1833706922d944b282bd29be213c8fd832916820c745c0848300410ca6a129431198253ba18ed22315f2))))) (q (q (q (ReplayFast.packedGroup 6 0x4de1e68a47026e0b7c1e993210a9a37fc42988510f6247d40c181e90702001407685ab036a062c18e83ad173507a62958f62826f0f3452382cf019a04dc2a6856e826f14ac6da40df87a609dc1e68a4725320d3c06f83ad026e2d640348b9a826f00ec94c827707020f34523834f01be0eb409b877505dd04de56980b123be184c2a782630e3d037e01d80df154a02c43ba83cd148e4f4c19b8c25156237e416f932114e5037e1c0803b0d9a0f345238137143a46dc20182ed1bfe214c42788550f621fdc8bc81e903160d94377874f041e192c16f82cf019a037a0f4c38117f604e403881e90af22de209bc03b079a291c1c08137070200ec3ba86cd079a291c19f813905ba0e946238c4111722da401c84e2874b0f3419b8a46867f1dd45ac82ef800a138a09bc7750db615846b3884f10a2216c3fb91f511120bbc18e818b0dee1ed49388a9d0d8635cc8b7922b11fe2fb409b813127de294444380cb19d50c765fd8337185d0bbe6b3884f0fee46dc1768d73078e2fea13bc03b253224f413b89bd075225a213bc277075a4a6449e815719d2262c00783a312d109de13b82df13160bbc9908df912a509de94c82a11342055c6748969000a09dc1618f4685df262c1e68a47066e2662131d2e925d6106c2468ac88077295c60e8263069a00ea131c2ef081e098c6468a5707c60f141d28acf067e26e40d880ab000a085416f83ef019a382c3ce917923f621542b7831d02ca19dc5468c42881f295c9908c43066e30721f7ca571906059c1d28acf067e26e40d880ab000a085416f8749031623c462b43e394ae0e94a814263874a2b3c19f89b904c606c21e2cc8b183a0d4452b43a594ae30741d2834918c90e9629d8a57183a0264646876d067e26e4a3f8071109e21541b883090fee45e4189916b07de175462b438f8446174205ec5c301790c7619f89b904461d2c31785891066153c64286ff041e0c7436586c90d9a041c2148f1286e3088ca3f863b11c10cfe98582ef98ca295c1a48c1c85771d1c3a78660852709349b9424390ca28fc3db8293155908a62069056840b014c47241f58e1a1c045384143921e2852072c0051fde3bdc149903a80333e4c9af890f07ae07e498585bf03ea168c2d485f90c4203940a180191c261a0c02e84090a32395a0fac3d703ee07d494c930b07a616fc45184470866081431684870e061a0c39b873126861404136823f0cce16b40098c2d0992097401c86d31511081624088931461050e2d185fd0bf246445454003a46600c43d781430222002c00680030982132c37d879b0f1e04bc1f4825f040a0aec12182291a3e09c45d98fdd0b9e507480a80050982132c1f482ef222e0f8c9a08d2285df132c097840d1a3d08a625b822885773304102422984e213c2102c0310f5e050c08880030982132c25b86fb07d20814a4b85c30576104c73c82291d650aee2e190a9226e08a6340943d18de1aea102c7af000600c437d8143040a044426084b704520aec37882e5886e103c20990a08577379473b4229876e02644e842058982132c25b812f0486081468f84131d6d08161f484b10a1e2ed20ccd1d9236643c468940c788fa10d423f403b80762bba039c69d0dee0e3c6ee403b93e6031c585803b165601cc1a48b1f10a247d419f8957074a0bbc0cc8b1722d629d20ccc56301562492063c9f3018e0b9458f40c7966e031c04c8a7500762cac2af833f12ae0e041d68b17078a2422063cb37013229d401d89f31616114c1d18aee807752dc01d81ef018d00ee01d80c7821a0dc459b833f12ae088c06380f722f21542063c33f097500ee1b881b1067e255c59b826314ea13642ba80c703e203340678afd164a192c01d855316624b7c97584231ac6073458b85470dde0fc4244849f165e4ae428487ff057500ee19f8957019e2c940668afd0c96031c1b881b1166e098c53a84d90aea1254086876d04461624933884f163e1fdc114803b1662066496f92eb0846358c10281cd162e151c377851b25720aea01dc371166e1db419f8957044616244288889109e211c0678b25019a2bf41318a750aea1bd497992af0e46106c244868f08f64f1401d87db08b500ee2ba80bb088a00ec27f42638ac2098a24ac1b106e22cdc19f89570446182c24a8b311bbe136659b83a516151256305849506e24694086833f12ae088c6b686ab09b22c942ad9179097648da2adc371166e0cfc4ab82230aa3215477f44d99b02358a24ac1b1021a0dc459b876d067e255c1118a75078a15842ad93ab11422cc4592936d162d0dc619f895706e2125458f810d0362026453a83c5073a1c849708b31100e1bfc2c887a51b3e0c7460a863f1649125604c83710d6215cc5b08b1714ea062c58581b107160cfc4ab9309097615e21b8c9f30f3e0cfc4ab810d1c0e02641e242ef8d3a0bba19fc33f26162c7a19fc68d05cb0d24585425391c603b445e401b8026006c1299318854b2ff4555829a82bb05746c4429b854a03fe5fe829b01fe253467c91b1126213d4367803706ee4c62152ccf917fa0ddc01b803919010a8e31a877510850a6e07f8cf9054600dc03f8bfd25320a6a019c01101fe33e48d88033018a2ff401c89b301ae42dc773939885472ff467c803701fe01fc01c81f326b619bc762429b99f203fc9b78f99000a00e405881f30272) (ReplayFast.packedGroup 6 0x46608d812466041447b837f137e167c6e4409d9982297c025c2db009600140dd821109064c2c050929d0139028600281be813b0b6c0258211261600140dd877509c2087c2c588531036018420c83e9257e0fc44278829020252641f9860b066a0014166932717162e1420d834508b651bc5b24093800248cc08080fd020a23dc0cd8c9280974c2c16d84831982012c07c840301262ebc82c8d2f18fd024e04e852e809704040008483198248cc03c807b020a012c04985e926be24a2049c093043e0894526409d86ee43c2049c105020248cc03d807919820004241804b24621dd497689cd1686453458e837717a231748788af918d9012e12b92ed08061dd419a8637009628345c9947f043e034457c884f173e47eca2990f080972ebc0a68959187252844634001921e120c0038275198248cc03c807b04be040407e81050b660284218804b0002024c8299051209e41141bb85c7209602dc056904909a20272056d0430dbe3f1c117808b0be60f746ac86730f8e218442f878f10421e045898de9084236ec2f8831f0c6e4c5429b82028127000400382db000a06ec71482db000a06ec000810501fa48cc03d8cc10906001c03080b7012612dc2958dbd013a4c2c29284e102be1dd4470812f18ce18746144093820a03f4080923300f601e405080ad09a2024a056c21105b60492049c10501fa0404919807b00f233040508431090602dc15f8211000a00042a780070b660b6c6e185750ace139c05880ad0a5e256428180af07aa024c0b8869b06ee01040bc861d21fa427436f8cba82f343ec84d85071fad02be0028256815b0b6c00281bb042233042d9810100c21b6c98584e1166a0fb43ba858303a6214c40d84150832173430e81a717aa3e5487e8ddf255a172433988ef0de61662000c04b020a03f4919807b00f2330400385b301ce00bc0568005042205e40c483eb102e1e6c0578001010e06940118283189a048c47b837b109a45d4295852f261615f20c4c10501fa48cc03d848302f202dc16d80ad000a06ec660800700c212dc2958dbd013a4c2c29284e102be1dd4470812f0996319c30e81a682f30b6c056804b020a03f4919807b00f2330400385b302f212dc0c4823719a90626919807b01fa0af20bcc211000a00bc16d80e707d6205c3cd80af010e008c27e8125a616259a056c0ad20fe02b4241840d20b247346e440ad9982041407e923300f6120c05b80ad11e902de27d8516815b041407e8101246601ec03c8cc1014202b426884e70aea012c01780070b6604941f5881310f602dc4ac86db261605e433986a30afa25020bcc22920ed02de08280fd020248cc03d80791982028405684d109ce001c025802f0b6604941f5880d106202dc36d852f0a0605e45f288ce82f31b7c83b40b7820a03f4080923300f601e466080a1015a13442738575000e10c46e1804b005e16cc09283eb102621ec05b817907aa0f4446d83771c2e103429c4179863605e48b186a30ce219cc350836b206d05e66d683bb19c102de003930b0a4e05e401181231b5a0fdc2be8ce0815b012c0178cc1000e16cc09283eb102621ec40b879b020a03f4080923300f601e4050854f09060b6c07380b7007614c42958dbd013a0a8431b86db2616145c43e8d5f010e02bc05681a5118e23d4326869f0ce219cc33a89bf2049049607e923300f6330425b8189013a0af45d9409da46603f408281250632027435f4189896e03f4919807b19820af46a5404b820a03f4080923300f601e4050804b033a0624776419d800e040416d819d1e6a1874799419d85b600140dd8211009612dc08280fd020248cc03d8cc1090601842958dbd0a2e4c2c43e84e1013a24bc3ba831902be348c4704189896e3304919807b020203f408285651dfa1a4c0e284bf1dea0c64779404b890648cc03d810101fa041402580050311012e919848300f6040407e8105009606263bf84fb0a2e3bd2025c101000e0b6c0d8827707b20ddc919810501fa01ec03c8cc1014210c42d984830422067479e8edb1e4a3cec11785f31e66145c78f804b0ba64c2c4b38dc30aea139c26883ed01623b547978719117e00c40c49448833b1874a5585171e690286241800708b6067405088670a861c1a0cec48308b602844338023024a0672148c655223909de7768f170caa3c62115c22b177e3ae41158c5084c70b6c108889e846f18746ed41e981324c2c57a91d283ab075455189d1067a2a7a0eac1cd13aa0ccc4e941cd86920cdc55741b598a607541a8844c83431bfc0d04137949e28041d489d4812f025c96341079d2605fc7c540e9822e0a4206fd003046d01be13b83cd148e4a6401d806f154a0d345398dff109e47ec55283cd148e04dc19b8ab080df0f34523827700e24a641e68a47069e09dc06f803b02ae01bc09c8c191bfe214c420884f23f603a409b851d260a0fc41e083d703f2059c9ea80cd019e0b7c60893b50c9630b414993c5040e14ac1ba81cd083618249168107061d04de990892105be090431b82cf0ced03a694c83cd148e0d3c13b80df0076055c0378dff10aa45e41688891200101be01d81370eea0f345238dff10a6214442a87b123ea45e40378c3d164e059c0c180e901da07a2074c10d01e901be0f781f1030601bc0748b07036a22b41c0838d0a9e155458a870b1651)) (q (ReplayFast.packedGroup 6 0x1d64560868f200605bc66f84cf157e054454a8ded0c364c520cbc13701364c2c04081970b22055c66f856d03323eca0cbc11b026e1b3c04d930b032e066494f86e70d621c4c279419981364c2c040890f000227d435891a119be3eec7c884131c75065e04d80b7261641f46ad86b10e26055c2794185843e4c2c16d818518e2062475f8ac3287e15548fa88510b09062604c809a830b026c04c82db010204dc04d8591007604fc08d86ff0eb24c2c48780011d7e2b0c0ab84530abe0ecc0d184830ada2fcc59185111a2d04de98582db2606120c10f94df10a247d408d80c101364c2c487800101320d4420181b5074650fc0d98c7282374c2c8b180c101364c2c08d818501320cdc0e6813702ae30cc2b68b22830b046c060809b2616243c00082db01320cdc0e68a3d026e055c66f8c3307461dd42af926b030a2fcc2b6852b0a1e345a09bd30b05b6026419b81cd147a30d41d18f388237026c358930b010202642b989f481834c2c28682db0362087c05b809b2616046c36794df10a6213c428883b105247d409b8b410c6e2fd404c86e701621a3c35886af0d5204e45c1855f099e1b145ba8701018220b42068d00826f4c2c00094311385046e98586248183189419b875916c902de16d930b056a098c1a4800505b606ec98582110eea0ad404d8263066e120c050821f16822d9457c8b850db200e408680050c4a43c412883f881374c2c05b82630422026a05bc11b026e02dc241930b05b644840c482272616000416d80c1032e28f4525934518b651fc758884f179e47ec068863915f20aa45468c6a832f4c2c040890f0c26065c5228635197e4b744414197843e4c2c0008eb102a10626113930b0102243c00082db181e293c24180c1066e448462f8eb1187651fc5e98403109e47ec98a8275125902de09b811b121e000416d8189067a0d2410e80b718562fdc24180c10806305c7618b1d053e04b205bc137031208743b7880710ae4c2c05b947e831304dc16d8483031228dca3a8a3314560e7c5594189826e0e5c58e4137a61604dc0cb89fb141e0e6c0c44197826e046c113930b121e0004a6984830182100c58e8381072645a41c28e96826f4c2c0cb411ba616046c09b819796aa28040e98b8c8237046c09bd30b14e22c7208dd30b14e20eec463890f00020b6c8908197023628f45258c7904fe114c0fe848328fe066c93582dd18b6100c4298c51030a31c411d884111d2067208dc197261629c41dd83a9026e303c19b8351027230ec63d811b001d065e98582db1586066456340e594e2065c1c9408fa10a242c8444081a616000497c8273011e243c16d80810c4a049410882b501ca227a092ca151b063332072c349066e2d940348251097a2e32040c00125f216fc9a18273011e001c48782db000a502450a8ccd048610cc20284470102296a047c1bf0a5636f4047930b000e000416d81c5089633c48d28433088e0f9c9138d810a9603945ee83b5024a0a3c15940e58002489c41e80e502ae29c418641c5921e000416d86e70d5216f439481e1116e22ec7a041bf811e00047c99143095e48b4139935b0eb2341a072c83d0e3e0392047c531011e006448d408f8a62001c00c923125da06fc298860b121e000416d930306ae231404781c5043e08945278a4d088e279a0e2c6370a7e439416683d11e9a31ea047c1bf0a62243c04c808f02ae0f220dfc531000e243c00082db0d7216f439b872926c6482c48181e712364bb445d8e96834f0cd431b853f21ca12b20cec2db18d614ac0b38567271d0666309819883370e546b3885123ea158496982971539066646384830332066c1d48ec318bd066e7618b8083333b0c55f41958aee2d920c4c2db056a299a0bcc5c9106e126a0b8c5f310d6371a0a8c53f1d862f1a092c33b0775048e0388370823f04641794107921e02b206dc08917fe3502004c2e700121f92056c0210072043406d80ad21ea09c408f8021021a036c1388e93015a43d42df81230042043406d8271015a43d400281071231048e076921b1e21047e084843f292a35e2083d187020d041601f80510072177495c91c708ee047c56a8211272904061318ebc81fb27e4664891881b7008408680ad177643d2056c60b004243cc337861c81474b549c49292813b0b6c10883ec812700e4640807d2731021e06682cf254d012e18b830b1ead0006000923300f201ec08080fd020a024c0f587d302a2028c219804b19821bb4919807b01fa041404981eb0a4e01e43f581010fa600040a880a30faa021c04c81a5096e0bfc273811d0df20274a7782b726161b6c07385b3013602b4826905120a63fa4776886d209102b63bf802f14f9026e16d800509c201a41f64093813a012c660923300f201ec08081050136110c22094a114f610bc049409ba46601e403d80db2946012c66086ed01b6149c04e80fd00023604919930b020a026c52f86e70796189c23c409b99821bb429392332616000403c807b01fa041405681230d7e024c04d8549086213fc1dd81988127041407e9233261633046c080ad024600040808093192606540ff88ec81b7012c66085290dd902b666083bb091d02760258cc10dda48cc985807b01fa041404e80ad032a098c23c80db04b21c340079041121e40744079030816f0b6c89040af97ee0cf460740ad81fa) (q (ReplayFast.packedGroup 6 0x9ac849800702fe3a2c01b8377136603648ae403581023c2c006800b001e243c85d8031219a00d421890c7011617cc0498881101a205c40888190f5e21cc9518533016e03a40a2820d034a06ac86e857b0b8616bc38788f30c2a36dc317800517e903a600680811e16433421890c7121e42ec005800f0062024c440880d103236ec22f800702fe3a2c0948486816f045c08a90d104c2424a049c5ff0016003c48790bb01023c2c8668431218e003401880930f3650340a0800b001e243c85d84cb21ba170c26090d10cfe020478590cd0862431c045800d0c16001c81e8cd907a619ac7458377090e4dcc4a640938b72209c43c80b6810343344878163217500d627284d121ba0594868400da1aa436c060800b001e243c85d90cd000e111c219844b21b23c2c2c081e5098e121c1e990c721b60304003800d000a05740749373278a51ec868400d918e2c740bb8ac28017002c01a800d21b63a2c00380591e16009c866903d04e60014076809321b205bc863842f010105be00380591e1617cc6e381710f36434443c8029113a4372049c00700b23c2c8668093088242ea049ce8b219a0fa421890c70b26117c65e400d80163a2c866800d000e0164785903d219a110c85d8433218e022c335879b102e36749a690dc806b043481e400b8016001c9b7400d888e4362005c035000e0ddc77380932079000e007890f217646ac40687c9102e132c2dd8031062e05e486c90cd02de00340d790db00062d1c3c38717001616542b8837706b20d141238fd282f3433448790bb02de0614007800d02f10616003820121a905e686d85ff121e42ec8d5880d1032132c0b7802f000e10c48638dbb1962117c488400d862e132c0bc903d219a06240068005014a06142494189814a2d1c0c2c4470b0105960bc81651d16243c85d91ab102621ec40687c9006200dc26181170ce6001c18b820d0f5617241a283771fa625dc99f90c282f316ec48790ba82cb243c85d811702fe0832003c0072079058e22590db0b72000481e921121ba05948dc816282df00047858059001e16ec8d5881110e640f40b2c005089210d422590d9218e50ec86d4163a35612120b0c0c12509056e002902d1dd20a5c7f3414d800a1b0209bc1c908b504a609b801101820b6c041938b236200dc1bb81e300fe04a4334890f009e2114297947d1ff2116ca6883e4826f03046608be0825744ac25f84cb1f4104269b188fc820f001c010410587860b5a075d3730879039e33780c1a6be030407585bf0022110c09680e7000a111c03e80b1020a06bc9a18d4c820b3a6407fc7b90826439a075c0c105e1039e0608ccc81b346c46c740c1a5f21e9c78e8bba81730b541da40a193220b640d8409d8b1221448fa88530f6201c40dc80c1030603ac9ea40078422001a03dc3771af101e648782a4800f4c2c05c82c9000a0b6c0d88001021201843ba821f121e03fc1f884170c3a069c05080b9000204245c7803905b6243c07f809d01ce056c03c807b065a02b406c82c9000a38dc0038521051a149c8d2941081cf0b6c08991a515ee471a003c00707b20b6c0d887750002042403080e71da2238409b8f4e81430b6c00281b10eea000405c810900c20b2448780ff06c204bc4708165020a4cd40ca409d800a0b6c0d88775000202e408480610592087c06c890f01fe0fc420b85e50ca21874995858b109e20a46aa836108ba115c256841b1c6e11940508933253e001405882c9043e0b6c0d88001095a22f4a428eef0a42155c56b8131035a163434c84d1226602748948ddf02f1036616d800101b2243c07f40d9800a000405c810901b2471c20185d90dd6095a06cc0d90592001416d8001017235541b0893301623e8c09c889e81b30b2400282db036200e400080b9171e042403c806106c2039c097810707b20fa407f812b01b24644a4f877511c2403c793813782c2058c655412b800a3844201840704ae00a437640fb82c2058c3c440b9817200e4086800101f609cc78e80d9232210fc05c800101f604341398f1d01b200e40c78901282a093c98582c9000a0b6c0d888e3080a05fc01e8cf5290903ee05c800105e102e698580fb000a0b6c0d8800104c602e497782f90aae4d7ca4240c1938207bc5f840b78002185a04dce9d130102069128d508003026c04c8483018202dc9858081000204dc2a785730ada1124933815707ce489c1c0870d0b4a491c095814d13d2420477a829f13f5053629593db14f21e8a09bc09b0132030405b930b01022c741c081f50e85030604d930b121e000416d80c1140228a452587750906291431a8137029a291c04c88c713aa337c1d1855f02de49aa0a6d30b05b603045258483148a18d405b809b010202640a64137a6160b6c0608a4b0906291431a80b70136020409b8189029b231c0a6811b149904de212809a818302dc98582db043e03046058b550eea06245518137180a055c66f947f10a247d42af82db2616302c3ba890f0002120c60186351d8606dc0b7cd4d03de3bea09bc18905b64c2c0608c0b043e02dc04d80810906300c31a814d07a2046e2be8f068183026c04c81370136020498580c10a9e27d4358815719be02dc48780011e1103060c281370236030410f80b701361c3c9858081241a214c427883b23f620a40cb838103ea0e2c1d1873f0b42) (ReplayFast.packedGroup 6 0x245201bc007135500d6003898e803b001c4d640099982013401b800700fe014c004803520ba0ddc7e685d3211a00740948045087a14bc298845f0a060ffc3be880d0082413c8d5804f1ece139c8424041809a00740208007025200dc03f80531366171405780dc809f46ac6ce8f6700b23be2026c037000e01fc0298009006a42340208129009a26cc8d894ef016a07cc05f911f209e10f40638e130efe422c26e82691fe100d60208009000e04a401b807f00a626cc01a9061009e53bc05a80bf223e001c004803700fe014c82181f3008204a402691b1087a031c7098082809f002401b800700fe014c01a9061008204a402689b32362013c0f980bf20b610f406e80c71c26410c041c77f20be13741348fea809f00dc003807f00a6002401a9061003a013c1bb875d065e020c91840af8012001c094803700fe014c027843d06d214ba041c75d006e001c03f805300120104094804f038210044858f5c806b00740208009000e04a401b807f00a6013c01a843d015e14bc041875d06d211b443483d30b7e008c4a84083806a02bc003840d00820024094803700fe0134029804f1366037404140af800e04a4004843d003a010401b807f00a626cca7780b5253202fc0908529245e108c1574035808200240038129006e01fc02989b323620ddc01a813529de02fc05780b5a9de0372057cd81081a0134029804f20a6447c05a90310e820c5438d80af146d02d601181c3016a3ad48ec84ff006102fe0208007025200dc03f804d00a609942434035881a0024003803700fe0134029804f006a020e82986df07a2242c18a86e9038640c200ec0410012001c094803700fe014c4d988450dda1714699801d006b0104003842f001204a401b89b323620ddc21e80eb0d8e00d200ec44108861bb421e80dd105a328494c8dcb00390106003803700fe014c03c4009806e001c03f805300f2001c09483771d4e001c094803700fe020c12f89b306ee02fc01b8007273233049ad8ec500121bb405b8040817f001c0948ec5000e035c4d9929902a60ddc01b800700fe26cc041825f0252035c004800500a606c401c8ee30162243c660935b024202fc2b0804108620d7c18b82911f2100261e68037000e02641e983ad19824d6c762871502a600e43b280090081035e0038129006e01fc027837701ae036687894470a5d035e00384f4817705744e4822b0282148a05aceb508721dfc42c840d016902de1d386971dc5002618b830b1ee23d0c7a48f6f0caa002205acfc91eba41841049020803b41fc0b5907c8003196c05a800f016e000474784cb062e2d62000ce87016e02d4007865b000202ec1848e71076e026480040018002387c0ba8e8907d213047428d510de2143c00e8540817702dc32d8b58816f000470f865b016a003c0ba8e891d0602dc2238e8c816f12dc0008e1f0cb602d400781751d12000c2da83e91ac2204c43d80b709ca22c205bc0031d1e1b7c18b890b0dda17242688e84816b196c0008e1f000600fc9a68e8f0dbe461c74680b526ca12dc6b08813102221ec43980b71d1221d41fd40b7816a00fc9b284e71d0d02d60008e1f005e4d347478e710616461c74686750f0e3a2405b8e8509b60fa405a9405116102de00186df0b6a0fa425f8cbb0fe2140c7878e44816b0fa46a840019d0602ec05a8e4b0bea000c741800100b2003c22484451d1239fc105881110e602da05ace830002016400780b5000611144688449089639fc0d280991d123a342da826b1ce21ecc74780c58dbe1c5c2b840b59d0610742258e8d016a000a05dc44b1d1902e60008486816f0bac72d40b58c3a396a056c5c109d21aea049c09307a6016c1eb81f7018233043348edf250a4e2c51880131181025e49486a508260532049c0c11a3a03045f08be30e7a2a0c0738129088215cc248853113d2352c52c409185ca426c84c84111ce5023e0608d1c8103414438c905280db03049c540558182081a011c00701ae008a01ac25701f2260c6c284f88047486c2cd921f121e001c01e947100b200449088273006a01b4011809700aa1124673405587763ad43fc805500de1c7c047808080ab140427f947b1999008e05d9211121e001c01e801100b2487c90d859b006a01b40ed8eb504e651c40e8805500464a640039211007a0044487921f2436166c01a806d04e651c423c8091049245cc17a84ef01720dfa048d231024a00c2036c273000a01b494c93991d7a0ad4124833703f501b601c800503760294062944f016234ac771825d1d8a158452f83a706a203f201ad21b0b3e166c90f9409000e00f4a3880112422026406288d100da008401a853a80db0264048944f04e6112465092591a5609740368add064a0c0a040c8cf0f7a3d92036c1e911b100d60038099007a03140d0809111a2025c57a921b0b3e243ca04805900224844056942f004212cc00285d7290a04ac05a85e280630a645238c33066e3012006c22f00d9002e3768a7b0ae637da003c001020d000e86a890f21760034005800f00620204785803521b2131c44088170f5e001c1428e8b000600dc76f90dc800f00d486c800d121e42ec005800f098e02042c081e51e160c5c86e80070a0a434426a89d8800f002c007831721ba170c006860b0102243c01a845b21763c2c86c84c70b02304c7fd86090b72)))) (q (q (ReplayFast.packedGroup 6 0x36bc066804e80a700cc35486af00761c4445b882d0e720e3402988cb119a286452080b714a5014e01983a30d521abc01d8711036200cc1d186a90d5e00ec45b89f90a9e00ec31782cf00a500ce35486af00761c4445b882d0c5e153c04c803313a204ac0c48a33142228ac029c215019a1dd4a208087009f104469440338d521abc01d8711116e02640198aa9152202640278d85016100ce35486af00761c4445b882d0c5e1d742a780310d1e04ec109803300a601fc06b83c301a216143ba8853109e34a4420883b108e0fc426684890ada00d4475830102be149409a4033842600c409d86a90d5e00ec388854f00661614428885523ea45e42bf81b080671abc354803b006222dc2a78039042604ec2c287750a3e216c019817d015606a40f18b3a80771ce41e9872b041e1ce405786af24261d6435481270502024c01d872b0ee2153c3588099032e034c7b140af81321c32049c0990d62055a01dc0990b4a1abc395820f24261b343ac87350e7200c435486b101321c3409382750c120a0497d81c900760e8c0ea403b81622d041de80f9034e2d945c28b87019a05b40c687bf020a212441f4031817600ec35880930eb200c201dc6af0d52006405d80b50a9e1d0c3588093116e1c444b3803b07022c7201dc6b10d521abc388803b0eea024c45b8967013202bc66f8123148d02d635880930d521abc45b871112ce00ec16f882d0c5e02d4933819b25e2021ca208f9b18b102d635886a90d5e1c4401d88b705be061404980990702068405a88d511ae2b0411081730eee0e5c0b4858883430e0435880930d521abc45b871100760b7c0c2809907320e8c4828c4f120e068405741858d62024c04c8aa5180a06141ce8b58834305a496141858d62024c6028099154a085c0b180bb0d521abc3878019027200ec0c28d9724f2153c2aa8807100620143a18c1b100247ec43f81ad041e037c31788b7182206844428d0b05be4b5405585b119ba48520d6c6cd1be6484a09cc6a90d5e042a05dc6b1012602ec6028099154a1c045fd83870dfe306c0b185551b2e038c01d40bb8e021ac40498099017605cc62740bb8d620264396842b0d62024c04c81ad0fee200c380872d017605d409c877924920d2450241ad8d6206b4049c09300dd06b604c86b10e021cb40d680bb82ae02ea0d6c0990d621bfc380872d0dde05cc0ab800f02720c244c94139948604e455d417387060e6455d4137838e04da0acc1cd0aea1142089c03f1b45042e0608cd881eb03046d040e381822f8a070c18f037d03662a78512816f361424b40798a9e0eba02fc2e11c71015e7518205116101560ac80f4806f122c01b4051a85237fa019c8ad03de0e3a00cc0510066015402b810d03324ae478a8f1d018216f402f858f003230b40b840578012014402a80c100ae16f48e588a90ee2050a02bd18700120144010844b0866030422391a5006601543768d81121e015ca3d850f033210240098edc80af3ad427f854500de0e8458e8c6318d2154c7504055806601540608051234a015c23980e300f200840608005037607142f49131016e065202ac03300a201540cc8f1d01b206640608b7d0b7e3b5c0b940d98b7e030431691cb0c9101e6060829c80ab01440608da5234a042c7c98051018200cc85a91a5272203641a1403380f2110c070859700a201e422580c1088e02e40198da5234a015408981db03ca16f4a774113a30e075a02ac07901c2110c42280c100f202e40cc80550066111c028844b1b4a469461c81d70b7e0792070c0c103d500ce019800501c100ce089844b089e00ca089c0b1018207ac01084470886447c666877f035e074437440e18042110c0d6405580a203048d280550b7e472a02ac0c100aa03840ed40518c4618ac96b8199022600e402881f303ce01740f441f3818202e478e82f080a3030408992d70332188c315805103d7079c05c890f05350146028803903d3212c47341e78072030402a81db290e05c2089c0090226243c66641138182073496b81990226188c31592b91096380c107847108ea243c22a4173833205cca0a41ad801233320b9c19902e64ae20ccc00904e5015632580e300a9034e0cc817519be176c2c287790596215458e80d322f20c4c0d68339101507962d6882d0651078e1e180cd0f81078644685de8177337c627800e800f227c00380ba816f001c05b4055800e0152050c0070141076e003820683a7001c100406f800e01ba0e8c0070a690736003843c8393001c29e41c5800e0e9a0e1c007058107060038378837f001c19541b9800e0cc20dbc00706dd06ce00383748357001c25a41a7800e25520d1c007068d06860038354833b001c753419b800e338a02cc00700b106660038708832f001c7194195800e3b120c7c0071bad06260038e74830b001c72f4179800e0d3a0bbc00711a105d60038ce882e3001c9cc416f800e256a0b5c00713610216003808482cb001c1164163800e262a0aec0071309054e0038994828b001c4c34135800e2632095c007123904860038972820f001c4af40fd800e246207cc00712c903ae003897081d3001c49b40dd800e257206bc00712e9031e003897a817f001c4d340b5800e24f2057c0071351020e00389ae80ff001c4c44053800e2642027c007127101360038996808b001c49d4041800e) (ReplayFast.packedGroup 6 0x35e00881b281a700440d540d180220672066c0110329032e0089474818f00440b840c18022064a05fc011143d02ee0088a3281731f6c05740b7921e3a52028c90f003215cc02884f726f601646489259016e026405c83d70c0236340fb92610a4a516205cc05126f602642b984f70032016422e8c91016e4d0c2ce8d8d245e0594216846f0239014605d8023002202fc4bf85730032117405d80c1094612842878527017202bc0088019046a180c8e980511bc20702060c0bf12fe006411e852e817f15cc26b80991d2902ee00c852c816f00642b440b5921e02ba059c423011902be0518009062e3c2204fc0112722027c00880b908e604da051c90f0012379a04fc46b0399024e616808c811f004405c408d80220732041c0091c5d01f612685ac80ef0a7c70e406d80da0024736406d80da01dc8288cc3210101de209908a80db4204004806d09a62f64162406d8012223c845401182c204a40088147146101ae1c0806a8093032c07b4043a08a104c7304011801209cc04780e700224e0468a4011801209cc073938100da002404780e301ce004466680430092169c22084d300fa0df4368854515b21b7c4a3406d801209cc04780e7244a10bc666404980da309c5ec86ea80231e9c024812904e63c744878011025901260cc8f1d0252039c66982410106193c03b854f08621104666800500923aac74d808b0b720c9c0178cb10d1221bc25b81a510324a8c29980f50af50126002864f0106097c01380ed0092023404585931b8e33143c987950f3616dc2dc88190fce21e487492a305d2067c30c846108c60f3c64d87dd05550236877910e80ef020c32780771d8203fc4fb802701da10bc5ec8005224a12948a4407780fa243c66680f5000a020c327808d01da02c42b081208093009c041864f04be03041188089013e507c87487950f361e5c1ed80490f2221e43c18077196a04440bf85b302263532046ce9b005e1f5c74d84b715fe1c7438b80031d8e135406c40838182023c845406b802629c2031c2330cf21f1202bc36b05fa0b0c44c8239264211e2028d1b7275a14ba026c637019a0f0c11194df00a2361429f8daf00aa213c42d806300d647ec90a86770bea02240268045811a01149d3404d94a21e346be80fb0f9d0116066818b030e0a9a01dca29009a00ec02b404183065124285403b8082302c02285e10bda2c140a28a2900e20104605800b181e1dac36d88f902024f4c0918e0700a2214c097803b014a00b406580cd019221040d28bad010630140a580e10c3e15ac6038d21297a2fac124944681070514020810100e2302c02880cd0ed64f4c42987f30192032c0918e07005a05ec10d88f911f6157409982450f121fbc3fa835b16aa184c3268e0501361d441888322808b051451480710082302c0058c0f0ed623e447d8083103a21fc0c081010246381c028865d0832011401780cb0192183c0d280b30266124a041c1450082302c0058c0f0ed621549e9407f8b5a0bdc4e540579806013e0208c0b07a217a40a28a29129e0d140388bad17d63b641a984a680830104514804d828a01c4026807f0089013602781450b9603d40268057154501360d28145019e013202bc05700ff013c0c7858b028a21548bc80cf01e2029422f8019181602e4151841b08b20f7c22b405781ce05142408c03009e172c0028b54809f1dcc3b683d10016303a026ca29181e05146ec8071009901165148045009e303ca40805380160f42027cdd902890116022804d828a2a8c42a917901de2d52022c03b028a033c020c7a7180500ee5518a29181600ec00c87752902359c41983d1181e00c4604403b90aa45e4080814501e602ac5aa40378ac24a4c428888923ea213c3fb885b0eda0efc9e78d730316467c37b8a9d014e1c8c33a878503c61e3406580da8067001c53d4031800e526a005c019000e002a00fc08f020100760a68a250996195a009c00700324fc2003c6af047e00240098043000e1b2c36686e308123a5a003c00701be1cdc01e80430272007405c845c800f006400e8043007e00c400b86b10d521d0c37f84b3002a00f401980990e021abc371801f0272117422d826708d607841e980d5021a093400340338012007400c874308ba116c70c8266803b1aa4357810b006600743958739088202e4801820f0ee21b3402b4033803a1cac39c80330ee24322019c01d0e7200c435486af0d62026445b8157001e35fc018809909be1ac40ba8d8520010076027801d008202640bc8033006204fc35486af00761c4445b882d0c5e1ce42a786b10d1e1c3c01b8399071a1614429884f108220ec4148847066e13342448045179e2efc5dc8bc7014632b420d83f125b2357c5e68301179501162448585109e20a40ab80cd008a0b3c003816f18b611a499383f10836357c96c925a808b03341fa8584806f05e44b5813f0b0a214c4278855107620a48bc84cf06922afc5618a9502a237b460a8d851441007602080330d521abc01d8711116e20b4317854f00620264347804f003a0d24022401d82f204fc1cc80830346031c05f87750b0a0cdc0688853109e0134694883b10520fc426684670912106c96c8d5f006e0072027c73907a501060198099009e01041d180fc809f1aa4357803b0e2222dc416862f0a9e026402989df139e275c1118775010e)) (q (ReplayFast.packedGroup 6 0x5400080b101322d8a002c01500020c84002855d00022d8a002c005001f000c01d8225241a213c8fd82a1032e00040838017138500161508005001e0f42002c0150002041c00186370eea088c94982cf1992021c8f5884f28823abc2d880030c6e0b3c8fd8677008e48542fa82310fee009c000801f0eea02c446f8b631ad200147738863070209e200fc013076202c200ac025005e00ec00a83d10432000c2af920d10b620240d2801f00d6365a00fc03b02a6007c6b5402f87a60e04000810715a227ea012c01500a500760328048802f18dc0438bb70ced005600a82190006157c906885510fe000408388df11ba2d4400b810d15c617ac02f84ab0dc218cc31886950d21005e00086db001e4c8431240158002362a008c5e90005003e00180010bd2036a002c677008e022401380448007039c000c0090002006402c800f121e0014036804f000617ea007c001121e016400c800500da005414f886480030064000802300220024002800e80230004002806d001200f448780111c5e39ac72e8021089239a40628edf1cdd0046000800500da0a544878009007a005c7f880110109005e000800500da0a544878009002205dc2098fe88023001404c8f09062600d2000c00100220056002890f005d0046002806d00120a7c007c90f10c9000600480010022013c0028015121e003c12d8bb3003a2f9c00b823904e6104c208947b2085005e0128e5c8003002400885c30b8a0004002800f04b6242c6f3400f802e001400786a500ae0092007c00f000a243c2ac801700da00040288d61102e1ebc50484131252015c81540519df2242c77e40259cb2203c7374017800a243c000904f029a414c02b86df13d6407a00ac001009e00142e18edf242e243c1a58017004a014400a8e5d209e05347768f5b209a407c0bf8309022a28243d4810f103220c420890430de241241f0811f208a0d747864051896e3d4406a401580220014000806d1dbe009444088170f5e170c1a58015001f05fc0074015941210ec72c400f80020014027800f121e00248cd8e5d1c3a1a9402b8e59061204544078e6f0d72475425b80a51cd100460028083121e01840028f088007013c88980028003013c000890f1982025c2e18cc1256608fc13980150d161dc433d860700fa3132000c00f121e0024002806d004201440278ccd0002297c03781df024a023c008846b1922116c057856704e6034a028c009009e0014036890f004200bc6668297053e21941dd809f0b36168c2ee80d114c60a1c5568928809f00240028142805f002451f4003800a000c77a907d20960a5c017934d1fda420c6598dab20fe374413e9027102619d443d915880070014059860b08ba00149a180090b3a166c666809f1b1a4982000c60b00b6015402d804f096e0014262807f00f2000c0e980510001000e02d804f098a01fc0028077000501fe0028dab1dee014414f903a8007016c25b860b08b601e420980050ea601440014079800a3bd414f84912071016e02780050012016c2658f0880b7182c0278005176600742b2829f1b822f9c0048eb504b63d547ad8e5d203e08cc33a811500b601de218802080b715946c9904501ea0f742f9808b1a22410a006ce5d00423f1c218800d20890006002807700010156002904b0d4e014601f84b722264fdc25c404f800a028a01ac17f0195003e007804f025602644e882150176001400c803500fe0154a6f8d85019e213c42a885b142228ac3fb917910fe202432580f3197206e401d800b26420bec1e88a270bd20e4415d8662809f00d404c8005009e055c0288f6302ea037c3ba8e0680a302d4027c099009e002c02886ad234202b426a9211001e12dc01a807f000a00640368ef71d96364c77c8eed1de622042d88117101a30045a388311dd6016c77485551a750146487803500fe001402880191c6a116c046846b0efd014603f801900a1013e01a807f0132001477a9211016d00d603f8019001e01e425b8035009e1ad4002806d01320284308829f207241f402d890f2686409c8258f63022a02960d78b46809f003c01a800707a201e43568099000a006403680a1053e029403f80ad08b62c7401d82fb1e1a17a449440358132003c0bc80a1000a0064036829f052e01fc92c8ca100160234a6f8b1d109e013c3fb8603117203c405580350322057203cc00b0132003c03f81570a6200147b1907d121e01e49fd407f8ae603dc0a484490e7201fa07bc1490a9e001400c806d001e026407b80f9053e02842b9844102ae352c55292d102c503e607b81490892001477a40f780160a2a078caa703222a8205ac00b0a6101fe002801900da004c2988db880a3008c3a2400f921e01440078005025e02ba028c00f1982243c95992110b8608fc00a80510e72016c396873708b609b403f830902b501fe92a867b0cfe1c1c1f24051a422001c0078099000a0f4c189816b13da06d2007c09900a2006405a85c3047e0054908890f256633040788a25001e49a439c826d00fe1ab46e6407f8b8608fc00a800726c60424144868b075a01fc91840b5800a02d207ac4a91a9503c6002806d053e48447654051a69a01440ab40ef84820662008c01102b1028600880a080df004403740e7802206c2071c0110569038600881c281bf004408140db802206da06cc0110815) (q (ReplayFast.packedGroup 6 0x5c0754005801600040018011000a01a40904003800a00ac001801d0002001c002801b0011001e001801d00024a640588007000a006400d8dff005221448fa800d141e08f4009806f0d8a27fa006c01d07a60e040008019066e50fc5b9803116d9001e000801d000a001c0178009805228e2003c01d00060004003870f25320f4c1eb80b1077207e46b38857001e002401c8021004a18142f74009800e243c0048a14800f0074002802f0052001c0008a38800f00740008003000a001c01782231dfe21448fa80090e1e006494c83d307ae02c41dc8381004607e42b0800d00720254010802706e600cc129877101b20db46c1802c801b00741e9870f077200741e98007011a005400f805706e61dc4006402f8036000a00ec01d000a00ae08692b3223202e200ec01d007200ac071800506a20cdc060802f01c100760028199006a00dc376934d003900d60008625000e0664002801d921e0024000801d006a04940578ccd017a0b4a01bc0010c49007600e94d3058d00d643283131e1100ce0a0855f037a18a407682b0802b024c00a402f86820052016c0d7002900ae15080c680534c8400a402785720052012c2810029008615b8014803f192c00a401b9bfe215c0074015803600940108015075a009c00f8021002a0eac1c089f9139e02fc9878010803f007c002402180360f4c012401f800201a200dc0210052007c00d800507360d246cb80108037007c1e680010056026400d8553018e2d24972808c803f00ac04c801f144500ae014800101ba02c4005927d169d00a605f801f8692001200dc01500060e2406e875b0049005600d80030042006400a80290eea00040138033003e153c2c38004802b000494c802900061dac37b8179002a03a401083d307ae00141c081f700e60b7c6ff884f10aa1fdc8bc802b0a4e2a64038816711c20c2418b813d06c64f6413785f503de09ec647402b8052001403982df004205e437b8337152633b46ad890f0d1e24ac2a7937c802b0054014c001167d009e0008b4e804300840008b4c804b00045a04021800a0d4400dc00113f1005e1a88004801b012c0514007802e139c2758059001a00fc88c918719221174003814f0072023c213824b2532031a003d187002e139c02c84eb000a11746488021244a001c00493e50035005e00b8021801209cc88c40179caa001400380091986006c202805d257217749c885150ec20ab40128156800f00249028273002e0064003401789da14c2003ccc309da016400392570cf6005c152845708ea01ea00bce55000a01640048b7d011e0244236830708b6055c0ec8d50801b0164004800d1986005c666400d8042139c72a8059001200640368001088228fc666808d0862117c013800d1cd6413c815907720ca00ac1198119103e019c12a400d8012139c2208ccd011a009c22f843100b228fc72a801900da00043598043001a0f742f98dbb0d0e104c3c585e11cca018c72c402789ce5012006c08d08be006435984e71caa0164004806d0002411472e8eed203e3d4c6dd8d47004e209c411870f0f3620d4a0681a50af614cc006904902aa00a40409030801b002433c8119001a0c1424e40258396073c00bc019002e117200ec50d1401004e1d6801280372ed41858090802f114404740158f6a0012008c00101f9003e16786370fc203bc33b40058002041c4fd80710002000c08389fb000a0f441ac8ae30022003c01d8087224e4c8459d4005801e00ec0f6800b00022d8c00b801501621b6c4fd810700060044949885123ea213c3fb822311ba237c002801b16ba00745a98d7324e204548cf802d006d0076002800116b2159c083800325d64ba45ab841b0545006e306860f2526214444491f5109e211c4148bc5193a1bd455e92f5005a04c4053922b0b9219cc4438819106221743bd841f09320ff465640178002041c00180112526215443f8775272e2cec00a80b1001e00ec4fd82230032005c1e99321070201b45a883c10139005e0008015016227ec083800300224a4c42a887f22f2214c42087b1044600145ac88dd11be1dd40868ae300ea197c32e809b003a30f407987510c6618c42f3868f03e2032405486e500822d6a008c011002b003c01e4011801e00ec000801901623b3c2aa8b5d00620044086803501990046000801900620f440028b590ad21a3c083800300221b82007c00500022d6400c83cd1d22003c00a811b1d9d0056007854f079a000c000810705c63a444fd801511ba237c00c80330eb60134a69838107262cec367801b212a030c8ad400f8006000408382e313f61dd4017800113f60f3400181071d2200540078b3b29a61b3c84a81f70036365c0358099072603941c080c303b9005600083cd1385001600080251386001400a80011dce02c2002c001002e000c083929310a2222400a80b10eea0e0404c83ab16c62d4c37b87250c1a00040128ae3021a005c0018107252621548bc88530f62088c002801513f601d461e80f306ce07c413d802d030500960008107002a02c400b8003004a0e046cb803c804b000400a80b1004a00f694c803a806b4c848934025802e000c0008107000a2cec00a80b10eea0f346cb82e311860f4400980e5072627eca6986cf212a07dc01281dd005f04bc09140258002001459d801b002a030c05840178aba) (ReplayFast.packedGroup 0 0x40018011000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33423 : (runProg 6 (evenMask 217) (s33423,get4 s33423 0) p33423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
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
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1091 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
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
  have Z2373 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2532 := (m.upC 48 1 [50, 32] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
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
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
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
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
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
  have Z3455 := (m.bitC 13 3 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3985 := (m.poolC true [7, 21] [16] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4057 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 38] [16] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4161 := (m.poolC true [13, 41] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4257 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4377 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4389 := (m.poolC true [25, 38] [16] 0 0 (by decide))
  have Z4395 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4527 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4661 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 61] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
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
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [21, 22, 42] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [25, 38, 44] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [30] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6306 := (m.poolC false [20, 29] [30] 1 0 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [20, 43] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6361 := (m.poolC false [23, 33] [30] 0 0 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 53] [30] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6709 := (m.poolC false [53, 57] [30] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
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
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [23, 43, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h28 h36 h40 h44 h48 h76 h82 h86 h88 h90 h100 h102 h112 h116 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u92 := (R u28 Z1394 28)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u47 := (R u63 (R u48 (R u15 Z2411 15) 48) 63)
  have good : Claims4 f s33423 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3613,(R Z7446 u40 40),(R u1 Z4 1)⟩,⟨(R u79 Z748 79),(R (R Z4941 u76 76) u86 86),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1809,(R Z5531 u90 90),Z1809,Z1809⟩,⟨(R u113 Z2738 113),(R Z6684 u44 44),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u100 100),Z3830,(R (R Z7559 u44 44) u88 88),(R (R Z191 u76 76) u100 100)⟩,⟨Z1064,(R Z5077 u86 86),Z1064,Z1064⟩,⟨(R u102 Z2059 102),Z5838,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u113 Z2947 113),Z6830,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z392,(R Z4416 u90 90),(R (R Z7760 u44 44) u116 116),Z392⟩,⟨(R (R Z1285 u81 81) u90 90),Z5221,(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨Z2188,Z6120,Z2188,Z2188⟩,⟨(R u127 Z3154 127),Z6970,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u28 Z582 28),Z4811,(R u28 Z582 28),(R u28 Z582 28)⟩,⟨Z1500,(R Z5365 u86 86),Z1500,Z1500⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6428,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3320,Z7124,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3665,(R Z7492 u88 88),(R u65 Z32 65)⟩,⟨(R u15 Z766 15),(R Z4964 u76 76),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R Z1896 u38 38),(R Z5571 u90 90),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2782 102),Z6721,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u65 Z239 65),Z3879,(R Z7602 u116 116),(R u65 Z239 65)⟩,⟨Z1129,(R Z5103 u90 90),Z1129,Z1129⟩,⟨Z2112,Z5960,Z2112,Z2112⟩,⟨Z2988,(R Z6849 u40 40),Z2988,Z2988⟩⟩,⟨⟨(R u65 Z441 65),(R Z4739 u76 76),(R Z7795 u116 116),(R u65 Z441 65)⟩,⟨Z1356,Z5266,Z1356,Z1356⟩,⟨Z2238,Z6256,Z2238,Z2238⟩,⟨Z3199,Z7007,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z659 79),Z4842,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨Z1516,(R Z5409 u86 86),Z1516,Z1516⟩,⟨(R u113 Z2528 113),Z6536,(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3394,(R Z7152 u40 40),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3719,(R Z7521 u88 88),(R u65 Z70 65)⟩,⟨Z917,(R Z4994 u76 76),Z917,Z917⟩,⟨(R u102 Z1961 102),Z5633,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨(R u127 Z2841 127),Z6747,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4044,(R Z7700 u44 44),(R u102 Z288 102)⟩,⟨Z1185,Z5141,Z1185,Z1185⟩,⟨Z2145,(R Z6020 u116 116),Z2145,Z2145⟩,⟨(R u63 Z3024 63),(R Z6878 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z478,Z4766,(R Z7845 u44 44),Z478⟩,⟨(R u28 Z1402 28),(R Z5316 u86 86),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2327,Z6308,Z2327,Z2327⟩,⟨(R Z3226 u128 128),(R Z7054 u88 88),(R Z3226 u128 128),(R Z3226 u128 128)⟩⟩,⟨⟨Z702,Z4896,Z702,Z702⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5447,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2575 113),Z6580,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3463,(R Z7171 u116 116),Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z141,Z3769,(R Z7538 u88 88),Z141⟩,⟨(R u28 Z975 28),(R Z5046 u76 76),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1989,Z5732,Z1989,Z1989⟩,⟨(R Z2884 u40 40),(R Z6798 u88 88),(R Z2884 u40 40),(R Z2884 u40 40)⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z4260 u86 86) u90 90),Z7733,(R u79 Z344 79)⟩,⟨Z1201,(R Z5193 u86 86),Z1201,Z1201⟩,⟨Z2172,Z6070,Z2172,Z2172⟩,⟨(R Z3092 u44 44),Z6936,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u15 Z513 15),(R Z4786 u86 86),(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1468,(R (R Z5338 u86 86) u90 90),Z1468,Z1468⟩,⟨(R u48 Z2364 48),(R Z6370 u88 88),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨(R u127 Z3259 127),(R Z7089 u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z720,(R Z4919 u76 76),Z720,Z720⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5497,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u36 Z2653 36),Z6628,(R u36 Z2653 36),(R u36 Z2653 36)⟩,⟨Z3542,(R Z7395 u116 116),Z3542,Z3542⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3619,(R Z7454 u40 40),(R u1 Z8 1)⟩,⟨(R u79 Z753 79),(R (R Z4947 u76 76) u86 86),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R Z1815 u100 100),(R Z5537 u90 90),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u113 Z2745 113),Z6696,(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3847,(R Z7563 u88 88),(R u1 Z200 1)⟩,⟨(R (R Z1074 u81 81) u86 86),(R Z5083 u86 86),(R (R Z1074 u81 81) u86 86),(R (R Z1074 u81 81) u86 86)⟩,⟨Z2083,Z5846,Z2083,Z2083⟩,⟨(R u113 Z2956 113),Z6835,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R Z402 u88 88),Z4544,(R Z7766 u116 116),(R Z402 u88 88)⟩,⟨(R u28 Z1291 28),(R Z5230 u90 90),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R (R Z2211 u44 44) u47 47),Z6140,(R (R Z2211 u44 44) u47 47),(R (R Z2211 u44 44) u47 47)⟩,⟨(R u127 Z3165 127),(R Z6987 u44 44),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u15 Z620 15),(R Z4818 u90 90),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨Z1504,(R Z5370 u86 86),Z1504,Z1504⟩,⟨(R u48 (R (R Z2478 u40 40) u47 47) 48),Z6446,(R u48 (R (R Z2478 u40 40) u47 47) 48),(R u48 (R (R Z2478 u40 40) u47 47) 48)⟩,⟨Z3325,Z7128,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3680,(R Z7497 u88 88),(R u1 Z37 1)⟩,⟨(R u79 Z787 79),(R (R Z4968 u76 76) u90 90),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u102 Z1905 102),(R Z5584 u90 90),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u102 Z2793 102),Z6729,(R u102 Z2793 102),(R u102 Z2793 102)⟩⟩,⟨⟨Z258,Z3883,(R (R Z7624 u44 44) u116 116),Z258⟩,⟨Z1154,(R Z5112 u90 90),Z1154,Z1154⟩,⟨Z2119,Z5978,Z2119,Z2119⟩,⟨Z2992,Z6855,Z2992,Z2992⟩⟩,⟨⟨(R u65 Z450 65),(R Z4745 u76 76),(R Z7821 u40 40),(R u65 Z450 65)⟩,⟨(R Z1388 u92 92),Z5293,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R (R Z2289 u100 100) u112 112),Z6272,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨Z3208,(R Z7018 u40 40),Z3208,Z3208⟩⟩,⟨⟨Z679,Z4852,Z679,Z679⟩,⟨Z1520,(R Z5417 u86 86),Z1520,Z1520⟩,⟨(R u113 Z2534 113),(R Z6544 u40 40),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3412,(R Z7156 u40 40),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3735,(R Z7525 u88 88),(R u1 Z92 1)⟩,⟨Z948,(R Z5006 u76 76),Z948,Z948⟩,⟨(R u102 Z1965 102),Z5638,(R u102 Z1965 102),(R u102 Z1965 102)⟩,⟨(R u127 Z2850 127),(R Z6779 u88 88),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4064 u76 76),(R (R Z7713 u40 40) u44 44),(R u15 Z302 15)⟩,⟨Z1189,Z5165,Z1189,Z1189⟩,⟨Z2155,Z6032,Z2155,Z2155⟩,⟨(R u127 Z3045 127),Z6883,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z483,(R Z4770 u90 90),(R Z7850 u116 116),Z483⟩,⟨(R u28 Z1406 28),(R Z5322 u86 86),(R u28 Z1406 28),(R u28 Z1406 28)⟩,⟨Z2344,Z6316,Z2344,Z2344⟩,⟨(R u63 Z3233 63),Z7069,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z707,Z4903,Z707,Z707⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5457,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2595 49),(R Z6592 u116 116),(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3498,(R Z7311 u88 88),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u36 Z150 36),Z3794,(R (R Z7546 u40 40) u88 88),(R u36 Z150 36)⟩,⟨Z980,(R Z5056 u76 76),Z980,Z980⟩,⟨(R (R Z2002 u40 40) u47 47),Z5737,(R (R Z2002 u40 40) u47 47),(R (R Z2002 u40 40) u47 47)⟩,⟨(R (R (R Z2907 u88 88) u116 116) u128 128),(R Z6802 u88 88),(R (R (R Z2907 u88 88) u116 116) u128 128),(R (R (R Z2907 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z354,(R Z4284 u86 86),(R Z7738 u116 116),Z354⟩,⟨Z1205,(R Z5197 u86 86),Z1205,Z1205⟩,⟨Z2176,(R Z6084 u44 44),Z2176,Z2176⟩,⟨(R (R Z3120 u92 92) u128 128),(R Z6946 u88 88),(R (R Z3120 u92 92) u128 128),(R (R Z3120 u92 92) u128 128)⟩⟩,⟨⟨(R u15 Z524 15),(R Z4792 u86 86),(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1473,(R Z5345 u86 86),Z1473,Z1473⟩,⟨Z2380,(R Z6380 u88 88),Z2380,Z2380⟩,⟨(R u63 Z3265 63),(R Z7093 u88 88),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4923 u76 76) u90 90),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1712,(R Z5509 u90 90),Z1712,Z1712⟩,⟨(R u36 Z2664 36),(R (R Z6642 u40 40) u116 116),(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3547,(R Z7401 u88 88),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3635,(R (R Z7471 u40 40) u116 116),(R u1 Z18 1)⟩,⟨Z758,(R (R Z4952 u76 76) u90 90),Z758,Z758⟩,⟨(R u36 Z1828 36),(R Z5559 u90 90),(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2766,(R Z6706 u116 116),Z2766,Z2766⟩⟩,⟨⟨(R u65 Z221 65),Z3860,Z7578,(R u65 Z221 65)⟩,⟨Z1080,(R Z5088 u90 90),Z1080,Z1080⟩,⟨Z2095,Z5867,Z2095,Z2095⟩,⟨Z2968,Z6839,Z2968,Z2968⟩⟩,⟨⟨Z406,Z4701,(R (R Z7777 u40 40) u44 44),Z406⟩,⟨Z1298,Z5236,Z1298,Z1298⟩,⟨Z2218,Z6156,Z2218,Z2218⟩,⟨Z3183,(R Z6994 u40 40),Z3183,Z3183⟩⟩,⟨⟨(R u15 Z634 15),(R Z4823 u90 90),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1508,(R Z5394 u86 86),Z1508,Z1508⟩,⟨(R u49 Z2511 49),Z6504,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3352,Z7133,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3697,(R Z7512 u88 88),(R u1 Z44 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R (R Z4974 u76 76) u90 90),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1952 102),Z5600,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R u63 Z2808 63),Z6737,(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R Z271 u38 38),(R Z3976 u76 76),Z7632,(R Z271 u38 38)⟩,⟨Z1171,Z5120,Z1171,Z1171⟩,⟨Z2133,Z5994,Z2133,Z2133⟩,⟨Z3003,(R Z6867 u40 40),Z3003,Z3003⟩⟩,⟨⟨Z460,(R Z4750 u76 76),(R (R Z7831 u40 40) u116 116),Z460⟩,⟨Z1393,Z5304,Z1393,Z1393⟩,⟨(R (R (R Z2294 u76 76) u100 100) u112 112),(R Z6284 u116 116),(R (R (R Z2294 u76 76) u100 100) u112 112),(R (R (R Z2294 u76 76) u100 100) u112 112)⟩,⟨Z3212,Z7026,Z3212,Z3212⟩⟩,⟨⟨Z690,Z4857,Z690,Z690⟩,⟨Z1542,(R Z5424 u90 90),Z1542,Z1542⟩,⟨(R u49 Z2542 49),(R Z6558 u116 116),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3434,Z7162,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3759,(R Z7529 u88 88),(R u65 Z117 65)⟩,⟨Z952,(R Z5029 u76 76),Z952,Z952⟩,⟨(R u102 Z1970 102),Z5660,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨Z2866,(R Z6786 u40 40),Z2866,Z2866⟩⟩,⟨⟨(R u15 Z320 15),(R Z4112 u76 76),(R Z7720 u116 116),(R u15 Z320 15)⟩,⟨Z1193,Z5176,Z1193,Z1193⟩,⟨Z2163,(R Z6048 u88 88),Z2163,Z2163⟩,⟨(R u127 Z3056 127),(R Z6894 u40 40),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z503,Z4776,Z503,Z503⟩,⟨(R u28 Z1410 28),(R (R Z5327 u86 86) u90 90),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u48 Z2349 48),(R Z6340 u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨(R u63 Z3241 63),(R Z7077 u44 44),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z711,(R (R Z4907 u76 76) u90 90),Z711,Z711⟩,⟨Z1630,Z5462,Z1630,Z1630⟩,⟨(R u49 Z2609 49),(R Z6602 u40 40),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3506,Z7331,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u36 Z159 36),Z3811,(R (R Z7550 u40 40) u88 88),(R u36 Z159 36)⟩,⟨(R u82 Z999 82),Z5062,(R u82 Z999 82),(R u82 Z999 82)⟩,⟨Z2009,Z5744,Z2009,Z2009⟩,⟨Z2912,Z6807,Z2912,Z2912⟩⟩,⟨⟨(R Z375 u40 40),(R Z4304 u86 86),(R (R Z7749 u40 40) u44 44),(R Z375 u40 40)⟩,⟨Z1259,(R Z5206 u86 86),Z1259,Z1259⟩,⟨Z2180,Z6094,Z2180,Z2180⟩,⟨(R u63 Z3125 63),(R (R Z6952 u40 40) u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4797 u86 86),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1481,(R Z5350 u86 86),Z1481,Z1481⟩,⟨Z2384,(R Z6398 u88 88),Z2384,Z2384⟩,⟨(R u63 Z3269 63),Z7105,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z735 15),(R Z4932 u76 76),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1765,(R Z5516 u90 90),Z1765,Z1765⟩,⟨Z2669,(R Z6656 u44 44),Z2669,Z2669⟩,⟨Z3561,(R (R Z7408 u88 88) u116 116),Z3561,Z3561⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3642,(R Z7487 u116 116),(R u65 Z23 65)⟩,⟨(R u48 (R u15 Z762 15) 48),(R Z4958 u76 76),(R u48 (R u15 Z762 15) 48),(R u48 (R u15 Z762 15) 48)⟩,⟨(R (R (R u36 Z1844 36) u40 40) u44 44),(R Z5566 u90 90),(R (R (R u36 Z1844 36) u40 40) u44 44),(R (R (R u36 Z1844 36) u40 40) u44 44)⟩,⟨(R Z2777 u38 38),Z6713,(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u65 Z232 65),Z3873,Z7588,(R u65 Z232 65)⟩,⟨Z1090,Z5096,Z1090,Z1090⟩,⟨Z2107,(R Z5942 u116 116),Z2107,Z2107⟩,⟨Z2979,Z6844,Z2979,Z2979⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z4735 u76 76) u86 86),(R (R Z7788 u44 44) u116 116),(R u1 Z426 1)⟩,⟨Z1307,Z5260,Z1307,Z1307⟩,⟨Z2229,Z6234,Z2229,Z2229⟩,⟨Z3195,Z6999,Z3195,Z3195⟩⟩,⟨⟨(R u79 Z648 79),Z4831,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1512,(R Z5401 u86 86),Z1512,Z1512⟩,⟨(R u49 Z2524 49),Z6526,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3378,(R Z7138 u40 40),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3706,(R (R Z7517 u44 44) u88 88),(R u65 Z65 65)⟩,⟨(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R Z4980 u76 76),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z912 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1957 102),Z5606,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u63 Z2826 63),(R Z6743 u44 44),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z277 102),(R Z3996 u90 90),(R Z7692 u44 44),(R u102 Z277 102)⟩,⟨(R Z1180 u88 88),Z5130,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2141,(R Z6010 u44 44),Z2141,Z2141⟩,⟨(R Z3014 u90 90),(R Z6874 u44 44),(R Z3014 u90 90),(R Z3014 u90 90)⟩⟩,⟨⟨Z471,(R Z4754 u90 90),(R Z7836 u44 44),Z471⟩,⟨(R u28 Z1398 28),Z5312,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2313,Z6292,Z2313,Z2313⟩,⟨Z3222,Z7033,Z3222,Z3222⟩⟩,⟨⟨Z694,Z4886,Z694,Z694⟩,⟨(R (R Z1551 u86 86) u90 90),Z5432,(R (R Z1551 u86 86) u90 90),(R (R Z1551 u86 86) u90 90)⟩,⟨(R u49 Z2547 49),Z6568,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3456,(R Z7166 u44 44),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3763,(R (R Z7534 u44 44) u88 88),(R u65 Z128 65)⟩,⟨(R Z966 u81 81),(R Z5040 u76 76),(R Z966 u81 81),(R Z966 u81 81)⟩,⟨(R u102 Z1974 102),Z5725,(R u102 Z1974 102),(R u102 Z1974 102)⟩,⟨Z2877,(R Z6793 u88 88),Z2877,Z2877⟩⟩,⟨⟨(R u79 Z335 79),Z4212,(R Z7727 u116 116),(R u79 Z335 79)⟩,⟨Z1197,Z5185,Z1197,Z1197⟩,⟨Z2168,Z6062,Z2168,Z2168⟩,⟨(R u127 Z3063 127),(R Z6918 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z509 u76 76) u90 90),Z4782,(R (R Z509 u76 76) u90 90),(R (R Z509 u76 76) u90 90)⟩,⟨(R u28 Z1414 28),(R (R Z5333 u86 86) u90 90),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2355,(R Z6361 u88 88),Z2355,Z2355⟩,⟨(R u127 Z3255 127),(R Z7084 u88 88),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z716,(R Z4914 u76 76),Z716,Z716⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5489,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2634 113),Z6616,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3524,(R Z7363 u40 40),Z3524,Z3524⟩⟩⟩,⟨⟨⟨Z173,Z3817,(R Z7555 u88 88),Z173⟩,⟨Z1038,(R Z5073 u86 86),Z1038,Z1038⟩,⟨Z2025,Z5751,Z2025,Z2025⟩,⟨(R u49 Z2932 49),(R Z6813 u44 44),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z379 u40 40),(R Z4377 u90 90),(R Z7754 u44 44),(R Z379 u40 40)⟩,⟨Z1277,Z5214,Z1277,Z1277⟩,⟨Z2184,Z6108,Z2184,Z2184⟩,⟨(R u63 Z3140 63),(R (R Z6956 u88 88) u116 116),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z562 u76 76),Z4801,(R Z562 u76 76),(R Z562 u76 76)⟩,⟨Z1495,(R Z5356 u86 86),Z1495,Z1495⟩,⟨(R u102 Z2394 102),Z6412,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 (R u48 Z3274 48) 63),Z7120,(R u63 (R u48 Z3274 48) 63),(R u63 (R u48 Z3274 48) 63)⟩⟩,⟨⟨(R u79 Z744 79),(R (R Z4937 u76 76) u86 86),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u36 Z1774 36),(R Z5521 u90 90),(R u36 Z1774 36),(R u36 Z1774 36)⟩,⟨(R u113 Z2727 113),Z6672,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3591,(R Z7437 u40 40),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3614,(R Z7450 u116 116),(R u1 Z5 1)⟩,⟨(R u79 Z749 79),(R (R Z4944 u76 76) u86 86),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R Z1812 u100 100),(R Z5534 u90 90),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R u113 Z2739 113),(R Z6688 u44 44),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u100 100),Z3831,(R (R Z7560 u44 44) u88 88),(R (R Z192 u76 76) u100 100)⟩,⟨(R (R Z1070 u81 81) u86 86),(R Z5080 u86 86),(R (R Z1070 u81 81) u86 86),(R (R Z1070 u81 81) u86 86)⟩,⟨(R u102 Z2060 102),Z5840,(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u113 Z2952 113),(R Z6832 u40 40),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z394,Z4460,(R Z7761 u44 44),Z394⟩,⟨(R (R Z1286 u81 81) u90 90),(R Z5222 u90 90),(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨Z2189,Z6128,Z2189,Z2189⟩,⟨(R u127 Z3162 127),Z6982,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4813 u90 90),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨Z1501,(R Z5366 u86 86),Z1501,Z1501⟩,⟨(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R Z6432 u44 44),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2475 u40 40) u44 44) u47 47) 48)⟩,⟨Z3321,(R Z7125 u116 116),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3666,(R (R Z7494 u40 40) u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨(R u48 (R u15 Z767 15) 48),(R Z4965 u76 76),(R u48 (R u15 Z767 15) 48),(R u48 (R u15 Z767 15) 48)⟩,⟨(R u102 Z1899 102),(R Z5575 u90 90),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2787 102),Z6722,(R u102 Z2787 102),(R u102 Z2787 102)⟩⟩,⟨⟨Z244,Z3880,Z7604,Z244⟩,⟨Z1130,(R Z5104 u90 90),Z1130,Z1130⟩,⟨Z2113,Z5968,Z2113,Z2113⟩,⟨Z2989,(R Z6851 u44 44),Z2989,Z2989⟩⟩,⟨⟨(R u65 Z446 65),(R Z4740 u76 76),Z7796,(R u65 Z446 65)⟩,⟨Z1367,Z5267,Z1367,Z1367⟩,⟨Z2240,Z6260,Z2240,Z2240⟩,⟨Z3200,Z7008,Z3200,Z3200⟩⟩,⟨⟨(R u79 Z660 79),Z4846,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨Z1517,(R Z5411 u86 86),Z1517,Z1517⟩,⟨(R u113 Z2530 113),Z6538,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3395,(R (R Z7153 u40 40) u44 44),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3721,(R Z7522 u88 88),(R u82 (R u65 Z71 65) 82)⟩,⟨Z939,(R Z4995 u76 76),Z939,Z939⟩,⟨(R u102 Z1962 102),Z5635,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R u127 Z2846 127),(R Z6765 u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 Z291 102),(R (R Z4057 u76 76) u86 86),(R Z7702 u116 116),(R u102 Z291 102)⟩,⟨Z1186,Z5145,Z1186,Z1186⟩,⟨Z2146,Z6022,Z2146,Z2146⟩,⟨(R u63 Z3025 63),Z6880,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z480,Z4767,(R (R Z7846 u44 44) u116 116),Z480⟩,⟨(R u28 Z1403 28),(R Z5319 u86 86),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2338,Z6310,Z2338,Z2338⟩,⟨(R Z3227 u128 128),Z7055,(R Z3227 u128 128),(R Z3227 u128 128)⟩⟩,⟨⟨Z703,Z4897,Z703,Z703⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5451,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 (R u82 Z2576 82) 113),(R Z6584 u44 44),(R u113 (R u82 Z2576 82) 113),(R u113 (R u82 Z2576 82) 113)⟩,⟨Z3464,Z7172,Z3464,Z3464⟩⟩⟩,⟨⟨⟨Z146,Z3771,(R (R Z7539 u40 40) u88 88),Z146⟩,⟨Z977,(R Z5049 u76 76),Z977,Z977⟩,⟨Z1990,Z5733,Z1990,Z1990⟩,⟨(R Z2885 u40 40),(R (R Z6799 u40 40) u88 88),(R Z2885 u40 40),(R Z2885 u40 40)⟩⟩,⟨⟨(R u79 Z346 79),(R Z4269 u86 86),(R Z7734 u40 40),(R u79 Z346 79)⟩,⟨Z1202,(R (R Z5194 u86 86) u90 90),Z1202,Z1202⟩,⟨Z2173,Z6072,Z2173,Z2173⟩,⟨Z3100,Z6937,Z3100,Z3100⟩⟩,⟨⟨(R u15 Z517 15),(R Z4787 u86 86),(R u15 Z517 15),(R u15 Z517 15)⟩,⟨Z1469,(R (R Z5339 u86 86) u90 90),Z1469,Z1469⟩,⟨Z2367,(R Z6372 u88 88),Z2367,Z2367⟩,⟨(R u127 Z3260 127),(R (R Z7090 u44 44) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z721,(R Z4920 u76 76),Z721,Z721⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5506,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u36 Z2655 36),(R Z6632 u40 40),(R u36 Z2655 36),(R u36 Z2655 36)⟩,⟨Z3543,(R Z7396 u116 116),Z3543,Z3543⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R Z7458 u116 116),(R u1 Z9 1)⟩,⟨(R u79 Z754 79),(R (R Z4949 u76 76) u86 86),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1817,(R Z5539 u90 90),Z1817,Z1817⟩,⟨Z2753,Z6700,Z2753,Z2753⟩⟩,⟨⟨(R u1 Z201 1),Z3848,(R (R Z7564 u88 88) u116 116),(R u1 Z201 1)⟩,⟨(R Z1075 u81 81),(R Z5085 u86 86),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2084,Z5850,Z2084,Z2084⟩,⟨(R u113 Z2958 113),(R Z6836 u116 116),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z403 u88 88),Z4661,(R Z7767 u116 116),(R Z403 u88 88)⟩,⟨(R u28 Z1292 28),(R Z5232 u90 90),(R u28 Z1292 28),(R u28 Z1292 28)⟩,⟨(R (R Z2212 u44 44) u47 47),(R Z6144 u40 40),(R (R Z2212 u44 44) u47 47),(R (R Z2212 u44 44) u47 47)⟩,⟨(R u127 Z3166 127),(R Z6989 u116 116),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4819 u90 90),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1505,(R Z5371 u86 86),Z1505,Z1505⟩,⟨(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),Z6448,(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2479 u40 40) u44 44) u47 47) 48)⟩,⟨Z3326,(R Z7130 u40 40),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3683,(R (R Z7498 u88 88) u116 116),(R u1 Z39 1)⟩,⟨(R u79 Z792 79),(R (R Z4971 u76 76) u90 90),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u102 Z1906 102),(R Z5585 u90 90),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u102 Z2796 102),Z6730,(R u102 Z2796 102),(R u102 Z2796 102)⟩⟩,⟨⟨Z261,Z3884,(R Z7626 u44 44),Z261⟩,⟨Z1155,(R Z5113 u90 90),Z1155,Z1155⟩,⟨Z2125,Z5980,Z2125,Z2125⟩,⟨Z2994,(R Z6860 u116 116),Z2994,Z2994⟩⟩,⟨⟨(R u65 Z452 65),(R Z4746 u76 76),(R Z7822 u40 40),(R u65 Z452 65)⟩,⟨(R Z1389 u92 92),Z5295,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R (R (R Z2290 u76 76) u100 100) u112 112),(R Z6276 u44 44),(R (R (R Z2290 u76 76) u100 100) u112 112),(R (R (R Z2290 u76 76) u100 100) u112 112)⟩,⟨Z3209,(R (R Z7019 u40 40) u116 116),Z3209,Z3209⟩⟩,⟨⟨Z682,Z4853,Z682,Z682⟩,⟨Z1529,(R Z5418 u90 90),Z1529,Z1529⟩,⟨(R u113 Z2537 113),Z6548,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3417,(R Z7157 u40 40),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3745,(R (R Z7526 u44 44) u88 88),(R u1 Z104 1)⟩,⟨Z949,(R Z5009 u76 76),Z949,Z949⟩,⟨(R u102 Z1966 102),Z5650,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R u127 Z2852 127),Z6782,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z4089 u76 76),(R Z7714 u40 40),(R u15 Z305 15)⟩,⟨Z1190,Z5167,Z1190,Z1190⟩,⟨Z2156,Z6038,Z2156,Z2156⟩,⟨(R u127 Z3049 127),(R Z6887 u88 88),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z484,Z4771,(R Z7852 u116 116),Z484⟩,⟨(R u28 Z1407 28),(R Z5324 u86 86),(R u28 Z1407 28),(R u28 Z1407 28)⟩,⟨Z2345,Z6320,Z2345,Z2345⟩,⟨(R u63 Z3234 63),Z7071,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z708,(R Z4904 u76 76),Z708,Z708⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5458,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2596 49),Z6594,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3500,(R (R Z7313 u40 40) u88 88),Z3500,Z3500⟩⟩⟩,⟨⟨⟨Z152,Z3795,(R (R (R Z7547 u40 40) u44 44) u88 88),Z152⟩,⟨(R u28 Z987 28),(R Z5057 u86 86),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨Z2004,Z5740,Z2004,Z2004⟩,⟨(R (R Z2909 u88 88) u128 128),(R (R Z6803 u88 88) u116 116),(R (R Z2909 u88 88) u128 128),(R (R Z2909 u88 88) u128 128)⟩⟩,⟨⟨Z356,(R Z4288 u86 86),Z7739,Z356⟩,⟨Z1208,(R Z5200 u86 86),Z1208,Z1208⟩,⟨Z2177,Z6088,Z2177,Z2177⟩,⟨(R (R (R Z3122 u92 92) u116 116) u128 128),(R Z6948 u88 88),(R (R (R Z3122 u92 92) u116 116) u128 128),(R (R (R Z3122 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z525 15),(R Z4793 u86 86),(R u15 Z525 15),(R u15 Z525 15)⟩,⟨Z1478,(R Z5346 u86 86),Z1478,Z1478⟩,⟨Z2381,(R (R Z6384 u44 44) u88 88),Z2381,Z2381⟩,⟨(R u63 Z3266 63),(R Z7094 u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4924 u76 76),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨(R Z1737 u38 38),(R Z5510 u90 90),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2665,(R (R Z6644 u40 40) u116 116),Z2665,Z2665⟩,⟨Z3553,(R Z7402 u88 88),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3637,(R Z7472 u40 40),(R u65 Z19 65)⟩,⟨(R u15 Z759 15),(R Z4953 u76 76),(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R u36 Z1834 36),(R Z5561 u90 90),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2768,(R Z6708 u116 116),Z2768,Z2768⟩⟩,⟨⟨(R u65 Z225 65),Z3861,(R Z7585 u116 116),(R u65 Z225 65)⟩,⟨Z1084,Z5089,Z1084,Z1084⟩,⟨Z2096,Z5868,Z2096,Z2096⟩,⟨Z2969,(R Z6841 u40 40),Z2969,Z2969⟩⟩,⟨⟨(R u1 Z411 1),Z4724,(R (R Z7779 u40 40) u116 116),(R u1 Z411 1)⟩,⟨(R u28 Z1300 28),Z5245,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2219,(R Z6160 u116 116),Z2219,Z2219⟩,⟨Z3188,Z6995,Z3188,Z3188⟩⟩,⟨⟨(R u79 Z645 79),(R Z4824 u90 90),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1509,(R Z5395 u86 86),Z1509,Z1509⟩,⟨(R u49 Z2514 49),(R Z6508 u40 40),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3372,(R Z7134 u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3701,(R Z7514 u88 88),(R u65 Z62 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R (R Z4976 u76 76) u90 90),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R u102 Z1953 102),Z5601,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨(R u63 Z2811 63),Z6738,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R Z272 u38 38),(R Z3985 u86 86),Z7688,(R Z272 u38 38)⟩,⟨(R Z1176 u88 88),Z5122,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2134,Z5996,Z2134,Z2134⟩,⟨Z3005,(R Z6869 u44 44),Z3005,Z3005⟩⟩,⟨⟨Z463,Z4751,(R Z7832 u40 40),Z463⟩,⟨(R u28 Z1395 28),Z5305,(R u28 Z1395 28),(R u28 Z1395 28)⟩,⟨Z2295,Z6286,Z2295,Z2295⟩,⟨Z3213,(R (R Z7028 u44 44) u116 116),Z3213,Z3213⟩⟩,⟨⟨Z691,Z4858,Z691,Z691⟩,⟨(R (R Z1547 u86 86) u90 90),(R Z5426 u90 90),(R (R Z1547 u86 86) u90 90),(R (R Z1547 u86 86) u90 90)⟩,⟨(R u49 Z2543 49),(R Z6560 u116 116),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3451,(R Z7163 u44 44),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3760,(R Z7530 u88 88),(R u65 Z118 65)⟩,⟨Z960,(R Z5033 u76 76),Z960,Z960⟩,⟨(R u102 Z1971 102),Z5662,(R u102 Z1971 102),(R u102 Z1971 102)⟩,⟨Z2870,(R Z6788 u44 44),Z2870,Z2870⟩⟩,⟨⟨(R u79 Z328 79),(R Z4128 u86 86),Z7722,(R u79 Z328 79)⟩,⟨Z1194,Z5177,Z1194,Z1194⟩,⟨Z2164,Z6052,Z2164,Z2164⟩,⟨(R u127 Z3057 127),Z6897,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R (R Z506 u76 76) u90 90),Z4777,(R (R Z506 u76 76) u90 90),(R (R Z506 u76 76) u90 90)⟩,⟨(R u28 Z1411 28),(R (R Z5328 u86 86) u90 90),(R u28 Z1411 28),(R u28 Z1411 28)⟩,⟨(R u48 Z2351 48),Z6342,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨(R u63 (R Z3247 u47 47) 63),(R Z7079 u116 116),(R u63 (R Z3247 u47 47) 63),(R u63 (R Z3247 u47 47) 63)⟩⟩,⟨⟨Z713,(R Z4908 u76 76),Z713,Z713⟩,⟨(R (R (R Z1654 u88 88) u92 92) u128 128),Z5463,(R (R (R Z1654 u88 88) u92 92) u128 128),(R (R (R Z1654 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2610 49),(R Z6604 u40 40),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7350 u116 116),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u36 Z160 36),Z3813,(R (R Z7551 u40 40) u88 88),(R u36 Z160 36)⟩,⟨(R (R (R Z1021 u88 88) u92 92) u116 116),Z5066,(R (R (R Z1021 u88 88) u92 92) u116 116),(R (R (R Z1021 u88 88) u92 92) u116 116)⟩,⟨Z2010,Z5745,Z2010,Z2010⟩,⟨(R u49 Z2920 49),Z6808,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R Z376 u40 40),(R Z4308 u86 86),(R (R Z7751 u40 40) u116 116),(R Z376 u40 40)⟩,⟨Z1260,(R Z5207 u86 86),Z1260,Z1260⟩,⟨Z2181,Z6096,Z2181,Z2181⟩,⟨(R u63 Z3126 63),(R Z6953 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4798 u86 86),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1482,(R Z5351 u86 86),Z1482,Z1482⟩,⟨(R u102 Z2391 102),(R Z6400 u88 88),(R u102 Z2391 102),(R u102 Z2391 102)⟩,⟨(R u63 (R u48 Z3270 48) 63),Z7106,(R u63 (R u48 Z3270 48) 63),(R u63 (R u48 Z3270 48) 63)⟩⟩,⟨⟨(R (R u15 Z741 15) u47 47),(R Z4934 u76 76),(R (R u15 Z741 15) u47 47),(R (R u15 Z741 15) u47 47)⟩,⟨(R u36 Z1770 36),(R Z5518 u90 90),(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u49 Z2706 49),Z6660,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3575,(R Z7410 u88 88),Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3654,Z7488,(R u65 Z24 65)⟩,⟨(R u15 Z763 15),(R Z4959 u76 76),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1871,(R Z5567 u90 90),Z1871,Z1871⟩,⟨(R Z2778 u38 38),Z6716,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u65 Z233 65),Z3874,(R Z7594 u116 116),(R u65 Z233 65)⟩,⟨Z1091,Z5099,Z1091,Z1091⟩,⟨Z2108,Z5954,Z2108,Z2108⟩,⟨Z2981,(R Z6845 u116 116),Z2981,Z2981⟩⟩,⟨⟨(R u65 Z434 65),(R Z4736 u76 76),(R Z7791 u116 116),(R u65 Z434 65)⟩,⟨Z1341,Z5261,Z1341,Z1341⟩,⟨Z2230,(R Z6238 u88 88),Z2230,Z2230⟩,⟨Z3196,Z7000,Z3196,Z3196⟩⟩,⟨⟨(R u79 Z656 79),Z4835,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1513,(R Z5402 u86 86),Z1513,Z1513⟩,⟨(R u113 Z2525 113),Z6528,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3380,Z7141,Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3710,(R Z7518 u88 88),(R u65 Z66 65)⟩,⟨(R (R u82 (R Z913 u81 81) 82) u86 86),(R Z4984 u76 76),(R (R u82 (R Z913 u81 81) 82) u86 86),(R (R u82 (R Z913 u81 81) 82) u86 86)⟩,⟨(R u102 Z1958 102),Z5607,(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2834 127),Z6744,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 Z282 102),Z4000,(R Z7694 u116 116),(R u102 Z282 102)⟩,⟨Z1181,Z5131,Z1181,Z1181⟩,⟨Z2142,(R Z6012 u44 44),Z2142,Z2142⟩,⟨(R Z3015 u90 90),(R (R Z6875 u44 44) u116 116),(R Z3015 u90 90),(R Z3015 u90 90)⟩⟩,⟨⟨Z472,Z4757,(R Z7837 u116 116),Z472⟩,⟨(R u28 Z1399 28),(R (R Z5313 u86 86) u90 90),(R u28 Z1399 28),(R u28 Z1399 28)⟩,⟨(R Z2318 u47 47),(R Z6294 u88 88),(R Z2318 u47 47),(R Z2318 u47 47)⟩,⟨Z3223,(R Z7034 u116 116),Z3223,Z3223⟩⟩,⟨⟨Z695,Z4887,Z695,Z695⟩,⟨(R (R Z1552 u86 86) u90 90),Z5440,(R (R Z1552 u86 86) u90 90),(R (R Z1552 u86 86) u90 90)⟩,⟨(R u49 Z2549 49),Z6570,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3458,(R Z7167 u116 116),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3764,(R Z7535 u88 88),(R u65 Z129 65)⟩,⟨(R Z967 u81 81),(R Z5041 u76 76),(R Z967 u81 81),(R Z967 u81 81)⟩,⟨(R u102 Z1975 102),Z5729,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R Z2880 u40 40),(R Z6795 u88 88),(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4256 u86 86),(R Z7730 u116 116),(R u79 Z340 79)⟩,⟨Z1198,Z5186,Z1198,Z1198⟩,⟨Z2169,Z6064,Z2169,Z2169⟩,⟨Z3071,(R Z6929 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R Z510 u90 90),Z4783,(R Z510 u90 90),(R Z510 u90 90)⟩,⟨(R u28 Z1416 28),(R (R Z5334 u86 86) u90 90),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨Z2358,(R Z6362 u88 88),Z2358,Z2358⟩,⟨(R u127 Z3256 127),(R Z7085 u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z717,(R Z4915 u76 76),Z717,Z717⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5491,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2635 113),(R Z6618 u116 116),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3536,(R (R Z7380 u40 40) u116 116),Z3536,Z3536⟩⟩⟩,⟨⟨⟨Z179,Z3823,(R Z7556 u88 88),Z179⟩,⟨Z1046,(R (R Z5074 u86 86) u90 90),Z1046,Z1046⟩,⟨Z2027,Z5752,Z2027,Z2027⟩,⟨(R u113 Z2940 113),(R Z6815 u116 116),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z380,(R Z4379 u90 90),(R Z7756 u116 116),Z380⟩,⟨Z1280,Z5217,Z1280,Z1280⟩,⟨Z2185,Z6112,Z2185,Z2185⟩,⟨(R u127 Z3151 127),(R Z6957 u88 88),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u28 Z568 28),Z4802,(R u28 Z568 28),(R u28 Z568 28)⟩,⟨Z1496,(R Z5360 u86 86),Z1496,Z1496⟩,⟨(R Z2397 u112 112),Z6414,(R Z2397 u112 112),(R Z2397 u112 112)⟩,⟨Z3317,(R Z7121 u40 40),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z745 79),(R (R (R Z4938 u76 76) u86 86) u90 90),(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z1783,(R Z5525 u90 90),Z1783,Z1783⟩,⟨(R u113 Z2731 113),(R Z6676 u44 44),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3593,(R Z7441 u116 116),Z3593,Z3593⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3617,Z7451,(R u1 Z6 1)⟩,⟨(R u79 Z750 79),(R (R Z4945 u76 76) u86 86),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R Z1813 u100 100),(R Z5535 u90 90),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u113 Z2743 113),(R Z6690 u116 116),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u100 100),Z3832,(R (R Z7561 u88 88) u116 116),(R (R Z193 u76 76) u100 100)⟩,⟨(R (R Z1071 u81 81) u86 86),(R Z5081 u86 86),(R (R Z1071 u81 81) u86 86),(R (R Z1071 u81 81) u86 86)⟩,⟨(R u102 Z2072 102),Z5844,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u113 Z2953 113),Z6833,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z397,Z4525,(R Z7762 u44 44),Z397⟩,⟨(R Z1287 u81 81),(R Z5224 u90 90),(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2203,Z6132,Z2203,Z2203⟩,⟨(R u127 Z3163 127),Z6983,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z618,(R Z4814 u90 90),Z618,Z618⟩,⟨Z1502,(R Z5367 u86 86),Z1502,Z1502⟩,⟨(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),Z6436,(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48),(R u48 (R (R (R Z2476 u40 40) u44 44) u47 47) 48)⟩,⟨Z3323,Z7126,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3668,(R Z7495 u88 88),Z35⟩,⟨(R u48 (R u15 Z768 15) 48),(R (R Z4966 u76 76) u90 90),(R u48 (R u15 Z768 15) 48),(R u48 (R u15 Z768 15) 48)⟩,⟨(R u102 Z1900 102),(R Z5579 u90 90),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨Z2790,Z6727,Z2790,Z2790⟩⟩,⟨⟨Z247,Z3881,(R Z7617 u40 40),Z247⟩,⟨Z1135,(R Z5108 u90 90),Z1135,Z1135⟩,⟨Z2115,Z5970,Z2115,Z2115⟩,⟨Z2990,Z6852,Z2990,Z2990⟩⟩,⟨⟨(R u65 Z447 65),(R Z4743 u76 76),(R Z7812 u116 116),(R u65 Z447 65)⟩,⟨Z1381,Z5289,Z1381,Z1381⟩,⟨Z2241,Z6264,Z2241,Z2241⟩,⟨Z3201,(R Z7013 u116 116),Z3201,Z3201⟩⟩,⟨⟨Z671,Z4847,Z671,Z671⟩,⟨Z1518,(R Z5415 u86 86),Z1518,Z1518⟩,⟨(R u113 Z2531 113),Z6540,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3397,(R Z7154 u40 40),Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z88,Z3724,(R Z7523 u88 88),Z88⟩,⟨Z940,(R Z5004 u76 76),Z940,Z940⟩,⟨(R u102 Z1963 102),Z5636,(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R u127 Z2847 127),Z6768,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z294 u86 86),(R (R Z4059 u76 76) u86 86),Z7703,(R Z294 u86 86)⟩,⟨Z1187,Z5146,Z1187,Z1187⟩,⟨Z2153,Z6026,Z2153,Z2153⟩,⟨(R u63 Z3031 63),(R Z6881 u116 116),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z481,(R Z4768 u86 86),(R (R Z7847 u44 44) u116 116),Z481⟩,⟨(R u28 Z1404 28),(R Z5320 u86 86),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨Z2342,Z6312,Z2342,Z2342⟩,⟨(R Z3229 u128 128),Z7057,(R Z3229 u128 128),(R Z3229 u128 128)⟩⟩,⟨⟨Z704,Z4901,Z704,Z704⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5452,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 (R u82 Z2577 82) 113),Z6588,(R u113 (R u82 Z2577 82) 113),(R u113 (R u82 Z2577 82) 113)⟩,⟨Z3465,(R Z7309 u88 88),Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z147,Z3773,(R (R Z7543 u88 88) u116 116),Z147⟩,⟨(R u28 Z978 28),(R Z5050 u76 76),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R (R Z1998 u40 40) u47 47),Z5735,(R (R Z1998 u40 40) u47 47),(R (R Z1998 u40 40) u47 47)⟩,⟨Z2888,(R Z6800 u88 88),Z2888,Z2888⟩⟩,⟨⟨Z349,(R Z4271 u86 86),(R Z7736 u44 44),Z349⟩,⟨Z1203,(R Z5195 u86 86),Z1203,Z1203⟩,⟨Z2174,(R Z6074 u40 40),Z2174,Z2174⟩,⟨(R (R Z3118 u116 116) u128 128),(R Z6943 u116 116),(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z518 15),(R Z4788 u86 86),(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1470,(R Z5341 u86 86),Z1470,Z1470⟩,⟨(R Z2373 u38 38),(R (R Z6374 u40 40) u88 88),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨(R u127 Z3261 127),(R Z7091 u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z722,(R (R Z4921 u76 76) u86 86),Z722,Z722⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5507,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u36 Z2659 36),(R (R Z6636 u40 40) u44 44),(R u36 Z2659 36),(R u36 Z2659 36)⟩,⟨Z3545,Z7397,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3632,Z7460,(R u1 Z12 1)⟩,⟨(R u79 Z755 79),(R (R Z4950 u76 76) u86 86),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u36 Z1821 36),(R Z5540 u90 90),(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2755,(R Z6702 u116 116),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z211 1),Z3849,(R (R Z7565 u88 88) u116 116),(R u1 Z211 1)⟩,⟨Z1078,(R Z5086 u86 86),Z1078,Z1078⟩,⟨Z2089,Z5851,Z2089,Z2089⟩,⟨Z2961,Z6837,Z2961,Z2961⟩⟩,⟨⟨(R Z404 u88 88),Z4669,Z7768,(R Z404 u88 88)⟩,⟨Z1294,(R Z5233 u90 90),Z1294,Z1294⟩,⟨(R (R Z2214 u44 44) u47 47),Z6148,(R (R Z2214 u44 44) u47 47),(R (R Z2214 u44 44) u47 47)⟩,⟨Z3175,Z6990,Z3175,Z3175⟩⟩,⟨⟨(R u15 Z622 15),(R Z4820 u90 90),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1506,(R Z5372 u86 86),Z1506,Z1506⟩,⟨(R u49 Z2509 49),Z6494,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3327,Z7131,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,(R Z7499 u88 88),(R u1 Z40 1)⟩,⟨(R (R Z810 u76 76) u112 112),(R (R Z4972 u76 76) u90 90),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨Z1923,(R Z5586 u90 90),Z1923,Z1923⟩,⟨(R Z2801 u86 86),Z6733,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R Z269 u38 38),Z3885,(R Z7630 u116 116),(R Z269 u38 38)⟩,⟨Z1167,(R Z5114 u90 90),Z1167,Z1167⟩,⟨Z2130,Z5990,Z2130,Z2130⟩,⟨Z2997,(R (R Z6864 u40 40) u44 44),Z2997,Z2997⟩⟩,⟨⟨Z455,(R Z4748 u76 76),(R (R (R Z7824 u40 40) u44 44) u116 116),Z455⟩,⟨(R Z1390 u92 92),Z5297,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2291 u76 76) u112 112),Z6280,(R (R Z2291 u76 76) u112 112),(R (R Z2291 u76 76) u112 112)⟩,⟨Z3210,(R Z7020 u40 40),Z3210,Z3210⟩⟩,⟨⟨Z688,Z4854,Z688,Z688⟩,⟨Z1530,(R Z5420 u90 90),Z1530,Z1530⟩,⟨(R u113 (R Z2540 u81 81) 113),(R Z6552 u44 44),(R u113 (R Z2540 u81 81) 113),(R u113 (R Z2540 u81 81) 113)⟩,⟨Z3418,Z7159,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3756,(R Z7527 u88 88),(R u65 Z115 65)⟩,⟨Z950,(R Z5010 u76 76),Z950,Z950⟩,⟨(R u102 Z1967 102),Z5655,(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2855,Z6783,Z2855,Z2855⟩⟩,⟨⟨(R u15 Z308 15),(R Z4091 u76 76),(R (R Z7715 u40 40) u116 116),(R u15 Z308 15)⟩,⟨Z1191,Z5173,Z1191,Z1191⟩,⟨(R Z2159 u44 44),Z6040,(R Z2159 u44 44),(R Z2159 u44 44)⟩,⟨(R u127 Z3050 127),Z6890,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z485,Z4772,Z485,Z485⟩,⟨(R u28 Z1408 28),(R Z5325 u86 86),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2347,Z6328,Z2347,Z2347⟩,⟨(R u63 Z3237 63),Z7072,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z709,(R (R Z4905 u76 76) u86 86),Z709,Z709⟩,⟨Z1606,Z5459,Z1606,Z1606⟩,⟨(R u49 Z2597 49),Z6596,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3501,(R (R Z7317 u88 88) u116 116),Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u36 Z156 36),Z3799,(R (R Z7548 u40 40) u88 88),(R u36 Z156 36)⟩,⟨(R u28 Z988 28),Z5058,(R u28 Z988 28),(R u28 Z988 28)⟩,⟨Z2006,Z5741,Z2006,Z2006⟩,⟨(R (R (R Z2910 u88 88) u116 116) u128 128),(R Z6804 u88 88),(R (R (R Z2910 u88 88) u116 116) u128 128),(R (R (R Z2910 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z365,(R Z4292 u86 86),Z7740,Z365⟩,⟨Z1235,(R Z5201 u86 86),Z1235,Z1235⟩,⟨Z2178,(R Z6090 u116 116),Z2178,Z2178⟩,⟨(R (R (R Z3123 u92 92) u116 116) u128 128),(R Z6949 u88 88),(R (R (R Z3123 u92 92) u116 116) u128 128),(R (R (R Z3123 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4794 u86 86),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1479,(R Z5347 u86 86),Z1479,Z1479⟩,⟨(R u102 Z2382 102),(R Z6388 u88 88),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 (R u48 Z3267 48) 63),Z7096,(R u63 (R u48 Z3267 48) 63),(R u63 (R u48 Z3267 48) 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4926 u76 76),(R u15 Z731 15),(R u15 Z731 15)⟩,⟨(R u102 Z1756 102),(R Z5514 u90 90),(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u36 Z2666 36),(R Z6646 u40 40),(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3559,(R (R Z7406 u44 44) u88 88),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3639,Z7478,(R u65 Z20 65)⟩,⟨(R u15 Z760 15),(R Z4954 u76 76),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R (R (R u36 Z1840 36) u40 40) u44 44),(R Z5564 u90 90),(R (R (R u36 Z1840 36) u40 40) u44 44),(R (R (R u36 Z1840 36) u40 40) u44 44)⟩,⟨(R Z2774 u38 38),Z6709,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R u65 Z226 65),Z3866,Z7586,(R u65 Z226 65)⟩,⟨Z1085,Z5091,Z1085,Z1085⟩,⟨Z2104,Z5872,Z2104,Z2104⟩,⟨Z2977,Z6842,Z2977,Z2977⟩⟩,⟨⟨(R u1 Z414 1),(R Z4733 u76 76),(R Z7781 u40 40),(R u1 Z414 1)⟩,⟨(R u28 Z1301 28),Z5251,(R u28 Z1301 28),(R u28 Z1301 28)⟩,⟨Z2223,Z6164,Z2223,Z2223⟩,⟨Z3189,Z6997,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z646 79),(R Z4825 u90 90),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1510,(R Z5398 u86 86),Z1510,Z1510⟩,⟨(R u49 Z2515 49),Z6512,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3373,Z7135,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3703,(R (R Z7515 u40 40) u88 88),(R u65 Z63 65)⟩,⟨(R u82 Z906 82),(R (R Z4977 u76 76) u90 90),(R u82 Z906 82),(R u82 Z906 82)⟩,⟨(R u102 Z1954 102),Z5603,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨(R u63 Z2814 63),Z6739,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R Z273 u38 38),(R Z3987 u86 86),(R Z7690 u40 40),(R Z273 u38 38)⟩,⟨(R Z1177 u88 88),Z5125,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2135,Z5998,Z2135,Z2135⟩,⟨Z3008,Z6870,Z3008,Z3008⟩⟩,⟨⟨Z465,(R Z4752 u86 86),(R Z7833 u44 44),Z465⟩,⟨(R u28 Z1396 28),Z5310,(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2300,Z6288,Z2300,Z2300⟩,⟨Z3220,(R Z7029 u44 44),Z3220,Z3220⟩⟩,⟨⟨Z692,Z4881,Z692,Z692⟩,⟨(R (R Z1548 u86 86) u90 90),(R Z5428 u90 90),(R (R Z1548 u86 86) u90 90),(R (R Z1548 u86 86) u90 90)⟩,⟨(R u49 Z2544 49),Z6562,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3452,(R (R Z7164 u44 44) u116 116),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3761,(R (R Z7532 u40 40) u88 88),(R u65 Z126 65)⟩,⟨(R Z964 u81 81),(R Z5037 u76 76),(R Z964 u81 81),(R Z964 u81 81)⟩,⟨(R u102 Z1972 102),Z5688,(R u102 Z1972 102),(R u102 Z1972 102)⟩,⟨Z2872,(R Z6790 u116 116),Z2872,Z2872⟩⟩,⟨⟨(R u79 Z331 79),Z4161,(R (R Z7724 u44 44) u116 116),(R u79 Z331 79)⟩,⟨Z1195,Z5178,Z1195,Z1195⟩,⟨Z2165,Z6058,Z2165,Z2165⟩,⟨(R u127 Z3061 127),(R Z6898 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z507 u76 76),Z4778,(R Z507 u76 76),(R Z507 u76 76)⟩,⟨(R u28 Z1412 28),(R (R Z5329 u86 86) u90 90),(R u28 Z1412 28),(R u28 Z1412 28)⟩,⟨(R u48 Z2352 48),Z6348,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨(R u127 Z3253 127),Z7081,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z714,(R Z4910 u76 76),Z714,Z714⟩,⟨(R (R Z1656 u88 88) u128 128),Z5486,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨(R u113 Z2632 113),Z6608,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3519,(R Z7355 u40 40),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3814,(R Z7553 u88 88),(R u36 Z161 36)⟩,⟨Z1023,Z5070,Z1023,Z1023⟩,⟨Z2015,Z5746,Z2015,Z2015⟩,⟨(R u49 Z2921 49),Z6809,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R Z377 u40 40),(R Z4312 u86 86),(R Z7752 u40 40),(R Z377 u40 40)⟩,⟨Z1273,(R Z5208 u90 90),Z1273,Z1273⟩,⟨Z2182,Z6100,Z2182,Z2182⟩,⟨(R u63 Z3127 63),(R (R Z6954 u44 44) u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z556 79),(R Z4799 u90 90),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1492,(R Z5352 u86 86),Z1492,Z1492⟩,⟨(R u102 Z2392 102),Z6408,(R u102 Z2392 102),(R u102 Z2392 102)⟩,⟨(R u63 (R u48 Z3272 48) 63),Z7118,(R u63 (R u48 Z3272 48) 63),(R u63 (R u48 Z3272 48) 63)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4935 u76 76),(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R u36 Z1771 36),(R Z5519 u90 90),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨(R u49 Z2707 49),(R Z6664 u116 116),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3586,Z7422,Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3656,(R Z7490 u88 88),(R u65 Z25 65)⟩,⟨(R u15 Z764 15),(R Z4961 u76 76),(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z1893 u38 38),(R Z5569 u90 90),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2779 u38 38),(R Z6717 u88 88),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u65 Z237 65),Z3875,Z7595,(R u65 Z237 65)⟩,⟨Z1092,Z5100,Z1092,Z1092⟩,⟨Z2109,Z5956,Z2109,Z2109⟩,⟨Z2984,Z6846,Z2984,Z2984⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4737 u76 76) u90 90),Z7792,(R u65 Z437 65)⟩,⟨(R u28 Z1343 28),Z5262,(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2236,Z6242,Z2236,Z2236⟩,⟨Z3197,Z7005,Z3197,Z3197⟩⟩,⟨⟨(R u79 Z657 79),Z4836,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1514,(R Z5405 u86 86),Z1514,Z1514⟩,⟨(R u113 Z2526 113),Z6532,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3392,(R Z7142 u116 116),Z3392,Z3392⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3716,(R (R Z7519 u88 88) u116 116),(R u82 (R u65 Z67 65) 82)⟩,⟨(R (R u82 (R Z914 u81 81) 82) u90 90),(R Z4988 u76 76),(R (R u82 (R Z914 u81 81) 82) u90 90),(R (R u82 (R Z914 u81 81) 82) u90 90)⟩,⟨(R u102 Z1959 102),Z5627,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2837 127),(R Z6745 u116 116),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z284,Z4008,Z7695,Z284⟩,⟨Z1183,Z5135,Z1183,Z1183⟩,⟨Z2143,Z6016,Z2143,Z2143⟩,⟨(R Z3016 u90 90),(R Z6876 u44 44),(R Z3016 u90 90),(R Z3016 u90 90)⟩⟩,⟨⟨Z473,Z4761,(R Z7841 u116 116),Z473⟩,⟨(R u28 Z1400 28),(R Z5314 u86 86),(R u28 Z1400 28),(R u28 Z1400 28)⟩,⟨(R Z2319 u47 47),Z6298,(R Z2319 u47 47),(R Z2319 u47 47)⟩,⟨(R Z3224 u128 128),(R Z7035 u116 116),(R Z3224 u128 128),(R Z3224 u128 128)⟩⟩,⟨⟨Z696,Z4888,Z696,Z696⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5441,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2572 113),(R Z6574 u40 40),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3460,Z7169,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3765,(R (R Z7536 u88 88) u116 116),(R u65 Z130 65)⟩,⟨(R Z969 u81 81),(R Z5042 u76 76),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨(R u102 Z1976 102),Z5730,(R u102 Z1976 102),(R u102 Z1976 102)⟩,⟨(R Z2882 u40 40),(R Z6796 u88 88),(R Z2882 u40 40),(R Z2882 u40 40)⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z4257 u86 86) u90 90),(R Z7731 u116 116),(R u79 Z341 79)⟩,⟨Z1199,Z5191,Z1199,Z1199⟩,⟨Z2170,Z6066,Z2170,Z2170⟩,⟨(R u28 Z3075 28),(R Z6932 u88 88),(R u28 Z3075 28),(R u28 Z3075 28)⟩⟩,⟨⟨(R (R Z511 u76 76) u90 90),(R Z4784 u86 86),(R (R Z511 u76 76) u90 90),(R (R Z511 u76 76) u90 90)⟩,⟨Z1447,(R (R Z5335 u86 86) u90 90),Z1447,Z1447⟩,⟨(R u48 Z2360 48),(R Z6364 u88 88),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨(R u127 Z3257 127),(R Z7086 u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z718,(R Z4916 u76 76),Z718,Z718⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5492,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2636 113),(R Z6620 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3538,Z7387,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3826,(R (R Z7557 u44 44) u88 88),(R Z188 u76 76)⟩,⟨Z1048,(R Z5075 u86 86),Z1048,Z1048⟩,⟨Z2028,Z5818,Z2028,Z2028⟩,⟨(R u113 Z2943 113),Z6817,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z386,(R Z4389 u90 90),Z7757,Z386⟩,⟨(R (R Z1282 u81 81) u90 90),Z5219,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨Z2186,(R Z6114 u88 88),Z2186,Z2186⟩,⟨(R u127 Z3152 127),(R Z6958 u88 88),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u28 Z573 28),Z4806,(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1497,(R Z5361 u86 86),Z1497,Z1497⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6416,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3318,Z7122,Z3318,Z3318⟩⟩,⟨⟨(R u79 Z746 79),(R (R Z4939 u76 76) u86 86),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1785,(R Z5529 u90 90),Z1785,Z1785⟩,⟨(R u113 Z2732 113),(R (R Z6678 u44 44) u116 116),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3595,Z7442,Z3595,Z3595⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3618,Z7452,(R u1 Z7 1)⟩,⟨(R u79 Z751 79),(R (R Z4946 u76 76) u86 86),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R Z1814 u100 100),(R Z5536 u90 90),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u113 Z2744 113),(R Z6692 u116 116),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z194,Z3842,(R Z7562 u88 88),Z194⟩,⟨(R (R Z1072 u81 81) u86 86),(R Z5082 u86 86),(R (R Z1072 u81 81) u86 86),(R (R Z1072 u81 81) u86 86)⟩,⟨(R (R Z2081 u100 100) u112 112),Z5845,(R (R Z2081 u100 100) u112 112),(R (R Z2081 u100 100) u112 112)⟩,⟨(R u113 Z2955 113),(R Z6834 u44 44),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R Z400 u88 88),Z4527,(R Z7763 u116 116),(R Z400 u88 88)⟩,⟨(R u28 Z1289 28),(R Z5228 u90 90),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2204,Z6136,Z2204,Z2204⟩,⟨(R u127 Z3164 127),(R Z6985 u40 40),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4815 u90 90),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨Z1503,(R Z5368 u86 86),Z1503,Z1503⟩,⟨(R u48 (R (R Z2477 u44 44) u47 47) 48),Z6442,(R u48 (R (R Z2477 u44 44) u47 47) 48),(R u48 (R (R Z2477 u44 44) u47 47) 48)⟩,⟨Z3324,Z7127,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3670,(R (R Z7496 u44 44) u88 88),(R u1 Z36 1)⟩,⟨(R u79 Z786 79),(R (R Z4967 u76 76) u90 90),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u102 Z1901 102),(R Z5580 u90 90),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u102 Z2791 102),(R Z6728 u116 116),(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨Z249,Z3882,(R Z7620 u116 116),Z249⟩,⟨Z1153,(R Z5110 u90 90),Z1153,Z1153⟩,⟨Z2116,(R Z5974 u88 88),Z2116,Z2116⟩,⟨Z2991,Z6854,Z2991,Z2991⟩⟩,⟨⟨(R u65 Z449 65),(R Z4744 u76 76),(R Z7815 u116 116),(R u65 Z449 65)⟩,⟨Z1382,Z5292,Z1382,Z1382⟩,⟨Z2271,(R Z6268 u40 40),Z2271,Z2271⟩,⟨Z3203,(R (R Z7017 u40 40) u44 44),Z3203,Z3203⟩⟩,⟨⟨Z676,Z4851,Z676,Z676⟩,⟨Z1519,(R Z5416 u86 86),Z1519,Z1519⟩,⟨(R u113 Z2532 113),(R Z6542 u40 40),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3399,(R (R Z7155 u40 40) u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3733,(R (R Z7524 u40 40) u88 88),(R u1 Z91 1)⟩,⟨Z941,(R Z5005 u76 76),Z941,Z941⟩,⟨(R u102 Z1964 102),Z5637,(R u102 Z1964 102),(R u102 Z1964 102)⟩,⟨(R u127 Z2849 127),(R Z6776 u116 116),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z300,(R (R Z4060 u76 76) u86 86),(R Z7709 u116 116),Z300⟩,⟨Z1188,Z5147,Z1188,Z1188⟩,⟨Z2154,Z6028,Z2154,Z2154⟩,⟨(R u63 Z3037 63),(R Z6882 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z482,Z4769,(R Z7848 u44 44),Z482⟩,⟨(R u28 Z1405 28),(R Z5321 u86 86),(R u28 Z1405 28),(R u28 Z1405 28)⟩,⟨Z2343,Z6314,Z2343,Z2343⟩,⟨(R u63 Z3232 63),(R Z7068 u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z705,Z4902,Z705,Z705⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5456,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨Z2594,(R Z6590 u116 116),Z2594,Z2594⟩,⟨Z3467,(R Z7310 u88 88),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u36 Z148 36),Z3774,(R Z7545 u88 88),(R u36 Z148 36)⟩,⟨(R u28 Z979 28),(R Z5054 u76 76),(R u28 Z979 28),(R u28 Z979 28)⟩,⟨(R (R Z2001 u40 40) u47 47),Z5736,(R (R Z2001 u40 40) u47 47),(R (R Z2001 u40 40) u47 47)⟩,⟨(R (R Z2906 u116 116) u128 128),(R (R Z6801 u44 44) u88 88),(R (R Z2906 u116 116) u128 128),(R (R Z2906 u116 116) u128 128)⟩⟩,⟨⟨Z353,(R Z4272 u86 86),Z7737,Z353⟩,⟨Z1204,(R Z5196 u86 86),Z1204,Z1204⟩,⟨Z2175,Z6080,Z2175,Z2175⟩,⟨(R (R (R Z3119 u92 92) u116 116) u128 128),Z6944,(R (R (R Z3119 u92 92) u116 116) u128 128),(R (R (R Z3119 u92 92) u116 116) u128 128)⟩⟩,⟨⟨(R u15 Z519 15),(R Z4791 u86 86),(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1471,(R Z5344 u86 86),Z1471,Z1471⟩,⟨(R u102 Z2379 102),(R (R Z6376 u40 40) u88 88),(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R (R u127 Z3263 127) u128 128),(R (R Z7092 u88 88) u116 116),(R (R u127 Z3263 127) u128 128),(R (R u127 Z3263 127) u128 128)⟩⟩,⟨⟨Z723,(R Z4922 u76 76),Z723,Z723⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5508,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2660,(R Z6640 u40 40),Z2660,Z2660⟩,⟨Z3546,(R Z7398 u88 88),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3633,(R (R Z7469 u40 40) u44 44),(R u1 Z15 1)⟩,⟨(R u79 Z757 79),(R (R Z4951 u76 76) u86 86),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u36 Z1822 36),(R Z5541 u90 90),(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2764,(R Z6704 u116 116),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z213 1),Z3854,(R Z7566 u88 88),(R u1 Z213 1)⟩,⟨Z1079,(R Z5087 u86 86),Z1079,Z1079⟩,⟨Z2090,Z5860,Z2090,Z2090⟩,⟨Z2965,Z6838,Z2965,Z2965⟩⟩,⟨⟨(R Z405 u88 88),Z4681,(R Z7773 u116 116),(R Z405 u88 88)⟩,⟨Z1295,(R Z5234 u90 90),Z1295,Z1295⟩,⟨Z2217,(R Z6152 u44 44),Z2217,Z2217⟩,⟨Z3177,Z6992,Z3177,Z3177⟩⟩,⟨⟨(R u15 Z630 15),(R Z4821 u90 90),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1507,(R Z5390 u86 86),Z1507,Z1507⟩,⟨(R u49 Z2510 49),Z6496,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3328,(R Z7132 u44 44),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3686,(R Z7500 u88 88),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z827 1) 49),(R (R Z4973 u76 76) u90 90),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1951 102),Z5591,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨Z2806,(R Z6734 u88 88),Z2806,Z2806⟩⟩,⟨⟨(R Z270 u38 38),Z3886,(R Z7631 u116 116),(R Z270 u38 38)⟩,⟨Z1168,Z5116,Z1168,Z1168⟩,⟨Z2131,Z5992,Z2131,Z2131⟩,⟨Z3002,(R (R Z6866 u40 40) u116 116),Z3002,Z3002⟩⟩,⟨⟨Z459,(R Z4749 u76 76),(R (R Z7830 u40 40) u116 116),Z459⟩,⟨(R Z1392 u92 92),Z5300,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R (R (R Z2293 u76 76) u100 100) u112 112),(R Z6282 u116 116),(R (R (R Z2293 u76 76) u100 100) u112 112),(R (R (R Z2293 u76 76) u100 100) u112 112)⟩,⟨Z3211,(R Z7024 u116 116),Z3211,Z3211⟩⟩,⟨⟨Z689,Z4856,Z689,Z689⟩,⟨Z1536,(R Z5423 u90 90),Z1536,Z1536⟩,⟨Z2541,Z6556,Z2541,Z2541⟩,⟨Z3420,(R Z7160 u116 116),Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3758,(R (R Z7528 u88 88) u116 116),(R u65 Z116 65)⟩,⟨Z951,(R Z5011 u76 76),Z951,Z951⟩,⟨(R u102 Z1969 102),Z5656,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨Z2859,Z6784,Z2859,Z2859⟩⟩,⟨⟨(R u15 Z309 15),(R Z4096 u76 76),(R Z7716 u40 40),(R u15 Z309 15)⟩,⟨Z1192,Z5175,Z1192,Z1192⟩,⟨(R Z2162 u44 44),Z6042,(R Z2162 u44 44),(R Z2162 u44 44)⟩,⟨(R u127 Z3051 127),Z6891,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z492,Z4773,Z492,Z492⟩,⟨(R u28 Z1409 28),(R Z5326 u86 86),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2348,(R Z6332 u44 44),Z2348,Z2348⟩,⟨(R u63 Z3238 63),(R Z7075 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z710,(R Z4906 u76 76),Z710,Z710⟩,⟨(R u28 Z1617 28),Z5461,(R u28 Z1617 28),(R u28 Z1617 28)⟩,⟨(R u49 Z2598 49),Z6600,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3505,(R Z7319 u88 88),Z3505,Z3505⟩⟩⟩,⟨⟨⟨Z158,Z3810,(R (R (R Z7549 u40 40) u88 88) u116 116),Z158⟩,⟨(R u28 Z990 28),(R Z5059 u90 90),(R u28 Z990 28),(R u28 Z990 28)⟩,⟨Z2007,Z5742,Z2007,Z2007⟩,⟨(R (R (R Z2911 u88 88) u116 116) u128 128),(R Z6805 u88 88),(R (R (R Z2911 u88 88) u116 116) u128 128),(R (R (R Z2911 u88 88) u116 116) u128 128)⟩⟩,⟨⟨Z374,(R Z4293 u86 86),(R Z7745 u116 116),Z374⟩,⟨Z1236,(R Z5205 u86 86),Z1236,Z1236⟩,⟨Z2179,(R Z6092 u116 116),Z2179,Z2179⟩,⟨Z3124,(R Z6950 u88 88),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z550 79),(R Z4796 u86 86),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1480,(R Z5349 u86 86),Z1480,Z1480⟩,⟨(R u102 Z2383 102),(R (R Z6390 u88 88) u116 116),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3268 63),(R Z7104 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z732 15),(R Z4930 u76 76),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨(R Z1762 u100 100),(R Z5515 u90 90),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u36 Z2667 36),(R Z6652 u40 40),(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3560,(R Z7407 u88 88),Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3641,(R Z7486 u116 116),(R u65 Z21 65)⟩,⟨(R u15 Z761 15),(R Z4955 u76 76),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R (R (R u36 Z1843 36) u40 40) u44 44),(R Z5565 u90 90),(R (R (R u36 Z1843 36) u40 40) u44 44),(R (R (R u36 Z1843 36) u40 40) u44 44)⟩,⟨(R Z2776 u38 38),Z6712,(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u65 Z227 65),Z3868,Z7587,(R u65 Z227 65)⟩,⟨Z1086,Z5095,Z1086,Z1086⟩,⟨Z2105,(R Z5934 u44 44),Z2105,Z2105⟩,⟨Z2978,(R Z6843 u44 44),Z2978,Z2978⟩⟩,⟨⟨(R u1 Z415 1),(R Z4734 u76 76),Z7786,(R u1 Z415 1)⟩,⟨(R u28 Z1304 28),Z5255,(R u28 Z1304 28),(R u28 Z1304 28)⟩,⟨Z2224,Z6168,Z2224,Z2224⟩,⟨Z3194,(R Z6998 u116 116),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z647 79),Z4827,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1511,(R Z5400 u86 86),Z1511,Z1511⟩,⟨(R u49 Z2518 49),Z6520,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3375,Z7136,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3704,(R Z7516 u88 88),(R u82 (R u65 Z64 65) 82)⟩,⟨(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R Z4978 u76 76) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z911 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1956 102),Z5605,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u63 Z2815 63),(R Z6741 u40 40),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨Z275,(R Z3988 u86 86),Z7691,Z275⟩,⟨(R Z1179 u88 88),Z5127,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2136,(R Z6002 u40 40),Z2136,Z2136⟩,⟨(R Z3013 u90 90),Z6873,(R Z3013 u90 90),(R Z3013 u90 90)⟩⟩,⟨⟨Z470,Z4753,(R (R Z7834 u44 44) u116 116),Z470⟩,⟨(R u28 Z1397 28),Z5311,(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2312,Z6290,Z2312,Z2312⟩,⟨Z3221,(R Z7031 u116 116),Z3221,Z3221⟩⟩,⟨⟨Z693,Z4884,Z693,Z693⟩,⟨(R Z1549 u90 90),(R Z5429 u90 90),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u49 Z2546 49),Z6564,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3455,(R Z7165 u44 44),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3762,(R Z7533 u88 88),(R u65 Z127 65)⟩,⟨(R Z965 u81 81),(R Z5039 u76 76),(R Z965 u81 81),(R Z965 u81 81)⟩,⟨(R u102 Z1973 102),Z5690,(R u102 Z1973 102),(R u102 Z1973 102)⟩,⟨Z2874,Z6791,Z2874,Z2874⟩⟩,⟨⟨(R u79 Z334 79),Z4163,(R Z7725 u44 44),(R u79 Z334 79)⟩,⟨Z1196,Z5184,Z1196,Z1196⟩,⟨Z2166,Z6060,Z2166,Z2166⟩,⟨(R u127 Z3062 127),Z6900,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R (R Z508 u76 76) u90 90),Z4781,(R (R Z508 u76 76) u90 90),(R (R Z508 u76 76) u90 90)⟩,⟨(R u28 Z1413 28),(R (R Z5332 u86 86) u90 90),(R u28 Z1413 28),(R u28 Z1413 28)⟩,⟨Z2354,(R Z6360 u88 88),Z2354,Z2354⟩,⟨(R u127 Z3254 127),(R Z7082 u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z715,(R Z4913 u76 76),Z715,Z715⟩,⟨(R (R (R Z1657 u88 88) u92 92) u128 128),Z5487,(R (R (R Z1657 u88 88) u92 92) u128 128),(R (R (R Z1657 u88 88) u92 92) u128 128)⟩,⟨(R u113 Z2633 113),(R Z6612 u44 44),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3521,(R Z7359 u116 116),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z162,Z3816,(R (R Z7554 u88 88) u116 116),Z162⟩,⟨Z1025,Z5071,Z1025,Z1025⟩,⟨Z2016,Z5750,Z2016,Z2016⟩,⟨(R u49 Z2927 49),Z6812,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R Z378 u40 40),(R Z4316 u90 90),(R Z7753 u40 40),(R Z378 u40 40)⟩,⟨Z1274,Z5211,Z1274,Z1274⟩,⟨Z2183,Z6106,Z2183,Z2183⟩,⟨(R u63 Z3128 63),(R Z6955 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4800,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1494,(R Z5355 u86 86),Z1494,Z1494⟩,⟨Z2393,Z6410,Z2393,Z2393⟩,⟨(R u63 Z3273 63),Z7119,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4936 u76 76),(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u36 Z1772 36),(R Z5520 u90 90),(R u36 Z1772 36),(R u36 Z1772 36)⟩,⟨(R u49 Z2719 49),Z6668,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3589,Z7434,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3661,(R Z7491 u88 88),(R u65 Z28 65)⟩,⟨(R u48 (R u15 Z765 15) 48),(R Z4963 u76 76),(R u48 (R u15 Z765 15) 48),(R u48 (R u15 Z765 15) 48)⟩,⟨(R Z1894 u38 38),(R Z5570 u90 90),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨Z2781,Z6720,Z2781,Z2781⟩⟩,⟨⟨(R u65 Z238 65),Z3878,Z7596,(R u65 Z238 65)⟩,⟨Z1096,(R Z5102 u90 90),Z1096,Z1096⟩,⟨Z2110,Z5958,Z2110,Z2110⟩,⟨Z2986,Z6847,Z2986,Z2986⟩⟩,⟨⟨(R u65 Z440 65),(R Z4738 u76 76),(R Z7794 u116 116),(R u65 Z440 65)⟩,⟨(R u28 Z1350 28),Z5265,(R u28 Z1350 28),(R u28 Z1350 28)⟩,⟨Z2237,Z6250,Z2237,Z2237⟩,⟨Z3198,(R Z7006 u116 116),Z3198,Z3198⟩⟩,⟨⟨(R u79 Z658 79),Z4838,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1515,(R Z5406 u86 86),Z1515,Z1515⟩,⟨(R u113 Z2527 113),Z6534,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3393,Z7144,Z3393,Z3393⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3718,(R Z7520 u88 88),(R u82 (R u65 Z69 65) 82)⟩,⟨(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R Z4989 u76 76),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90),(R (R (R u82 (R Z915 u81 81) 82) u86 86) u90 90)⟩,⟨(R u102 Z1960 102),Z5632,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2840 127),Z6746,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u102 Z286 102),Z4040,Z7696,(R u102 Z286 102)⟩,⟨Z1184,Z5140,Z1184,Z1184⟩,⟨Z2144,(R Z6018 u116 116),Z2144,Z2144⟩,⟨(R Z3017 u90 90),(R Z6877 u44 44),(R Z3017 u90 90),(R Z3017 u90 90)⟩⟩,⟨⟨Z475,Z4765,(R (R Z7843 u44 44) u116 116),Z475⟩,⟨(R u28 Z1401 28),(R Z5315 u86 86),(R u28 Z1401 28),(R u28 Z1401 28)⟩,⟨Z2326,Z6306,Z2326,Z2326⟩,⟨(R Z3225 u128 128),Z7036,(R Z3225 u128 128),(R Z3225 u128 128)⟩⟩,⟨⟨Z697,Z4892,Z697,Z697⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5443,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 (R u82 Z2574 82) 113),(R Z6576 u40 40),(R u113 (R u82 Z2574 82) 113),(R u113 (R u82 Z2574 82) 113)⟩,⟨Z3462,(R Z7170 u116 116),Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z139,Z3767,(R Z7537 u88 88),Z139⟩,⟨Z970,(R Z5045 u76 76),Z970,Z970⟩,⟨Z1977,Z5731,Z1977,Z1977⟩,⟨(R Z2883 u40 40),(R Z6797 u88 88),(R Z2883 u40 40),(R Z2883 u40 40)⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z4259 u86 86) u90 90),Z7732,(R u79 Z343 79)⟩,⟨Z1200,Z5192,Z1200,Z1200⟩,⟨Z2171,Z6068,Z2171,Z2171⟩,⟨(R u28 Z3086 28),Z6935,(R u28 Z3086 28),(R u28 Z3086 28)⟩⟩,⟨⟨Z512,(R (R Z4785 u86 86) u90 90),Z512,Z512⟩,⟨Z1452,(R (R Z5337 u86 86) u90 90),Z1452,Z1452⟩,⟨(R u48 Z2361 48),(R Z6366 u88 88),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨(R u127 Z3258 127),(R (R Z7088 u40 40) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z719,(R Z4918 u76 76),Z719,Z719⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5493,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R Z2645 u116 116),Z6624,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3540,(R (R Z7389 u44 44) u116 116),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),Z3829,(R (R (R Z7558 u44 44) u88 88) u116 116),(R (R Z189 u76 76) u100 100)⟩,⟨Z1063,(R Z5076 u86 86),Z1063,Z1063⟩,⟨Z2029,Z5835,Z2029,Z2029⟩,⟨(R u113 Z2946 113),Z6829,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨Z390,(R Z4395 u90 90),(R Z7759 u44 44),Z390⟩,⟨(R (R Z1283 u81 81) u90 90),Z5220,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨Z2187,(R Z6116 u88 88),Z2187,Z2187⟩,⟨(R u127 Z3153 127),(R Z6968 u116 116),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u28 Z579 28),Z4810,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1499,(R Z5362 u86 86),Z1499,Z1499⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6422 u40 40),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3319,(R Z7123 u44 44),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4940 u76 76) u86 86),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1791,(R Z5530 u90 90),Z1791,Z1791⟩,⟨(R u113 Z2733 113),(R (R Z6680 u44 44) u116 116),(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3596,Z7444,Z3596,Z3596⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33423 ok33423)
