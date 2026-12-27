import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s33113 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293443) (lf 765703201487142950) (lf 90117)) (node (lf 8117288054694580748428) (lf 15033172035) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 127556839325832) (lf 927853678659469352) (lf 127556839325832) (lf 127556839325832)) (node (lf 16577798375) (lf 122606955561002) (lf 16577798375) (lf 16577798375))) (node (node (lf 79174032212100) (lf 3227955) (lf 97863783284786) (lf 79174032212100)) (node (lf 2751782921) (lf 702640708586242064) (lf 2751782921) (lf 2751782921)) (node (lf 43435743043599) (lf 136353133035596) (lf 43435743043599) (lf 43435743043599)) (node (lf 16040943823) (lf 122608834936902) (lf 16040943823) (lf 16040943823))) (node (node (lf 11745222791) (lf 3359067) (lf 115454627168324) (lf 11745222791)) (node (lf 134702591025331) (lf 12079923224) (lf 134702591025331) (lf 134702591025331)) (node (lf 135804116066455) (lf 1008918480139583564) (lf 135804116066455) (lf 135804116066455)) (node (lf 8121147479) (lf 8117315064743311228936) (lf 8121147479) (lf 8121147479))) (node (node (lf 12282159251) (lf 3441023) (lf 12282159251) (lf 12282159251)) (node (lf 1548349) (lf 963856087935942684) (lf 1548349) (lf 1548349)) (node (lf 139103053652125) (lf 1004406080123928584) (lf 139103053652125) (lf 139103053652125)) (node (lf 68727329235005) (lf 828739304498331660) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597575) (lf 3490065) (lf 846767996659007526) (lf 1597575)) (node (lf 1826977) (lf 117660831875158) (lf 1826977) (lf 1826977)) (node (lf 113813212455051) (lf 1117015860944044072) (lf 113813212455051) (lf 113813212455051)) (node (lf 13282196222757368004648) (lf 101161445654584) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 11476770955) (lf 3309885) (lf 101160975990840) (lf 11476770955)) (node (lf 129205167055019) (lf 1080943082922639376) (lf 129205167055019) (lf 129205167055019)) (node (lf 62127843434513) (lf 131956428636256) (lf 62127843434513) (lf 62127843434513)) (node (lf 13577380161132188991568) (lf 127550328922192) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 88520417976457) (lf 3514795) (lf 1044946171204337738) (lf 88520417976457)) (node (lf 93696104730989123407855638) (lf 16643981336) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 67626206978131) (lf 1117015866312949856) (lf 67626206978131) (lf 67626206978131)) (node (lf 2039929) (lf 846751501300236296) (lf 2039929) (lf 2039929))) (node (node (lf 84628054144109948558278664) (lf 1597464) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 1135011022429913244) (lf 138548935098396) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 106390194929471084095537184) (lf 1004400582834143244) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1139548161054572732) (lf 891789699281633292) (lf 1139548161054572732) (lf 1139548161054572732)))) (node (node (node (lf 4630683653) (lf 3359007) (lf 1044926379995103270) (lf 4630683653)) (node (lf 1319069) (lf 123158725419104) (lf 1319069) (lf 1319069)) (node (lf 59928820162635) (lf 13825900622) (lf 59928820162635) (lf 59928820162635)) (node (lf 8255283307) (lf 1004418178241675324) (lf 8255283307) (lf 8255283307))) (node (node (lf 9887797105876965343236) (lf 3195211) (lf 1098981670956597308) (lf 9887797105876965343236)) (node (lf 16040452267) (lf 927840488949137424) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 113263120908366) (lf 14698602707) (lf 14698602707)) (node (lf 16577880275) (lf 14966161496) (lf 16577880275) (lf 16577880275))) (node (node (lf 12013707411) (lf 3309933) (lf 1099005860212736104) (lf 12013707411)) (node (lf 66524279136297) (lf 927841584031383576) (lf 66524279136297) (lf 66524279136297)) (node (lf 9224371956933029675162) (lf 9150593979034708475980) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 136905775456441) (lf 990866690986868744) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 14698111123) (lf 10940022812) (lf 14698111123) (lf 14698111123)) (node (lf 1630403) (lf 8265123215508996046876) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 81370236354580) (lf 1990885) (lf 1990885)) (node (lf 2105583) (lf 990868891083964428) (lf 2105583) (lf 2105583)))) (node (node (node (lf 11208351879) (lf 3326247) (lf 1098971775351947306) (lf 11208351879)) (node (lf 30239321546759) (lf 1117005970372755534) (lf 30239321546759) (lf 30239321546759)) (node (lf 59928551661581) (lf 123157785346106) (lf 59928551661581) (lf 59928551661581)) (node (lf 13429788193594314408036) (lf 14965997636) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 918820095555379332) (lf 3342673) (lf 108857557303364) (lf 918820095555379332)) (node (lf 1378164161762451474) (lf 8265105194513416765456) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 16376365204) (lf 1008926175378800730) (lf 16376365204) (lf 16376365204)) (node (lf 136905641320629) (lf 630578719186059272) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 1243008891927830532) (lf 3424633) (lf 1243008891927830532) (lf 1243008891927830532)) (node (lf 94905178124558541550665754) (lf 1117004865827602456) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441746460) (lf 9150593986731289870426) (lf 12839492374438441746460) (lf 12839492374438441746460)) (node (lf 16980599027) (lf 6936723446222775697420) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127663781805736280076) (lf 1474723) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 118211393167559) (lf 16912449576) (lf 118211393167559) (lf 118211393167559)) (node (lf 7047258181) (lf 122606687125542) (lf 7047258181) (lf 7047258181)) (node (lf 17249050865) (lf 891794094777991188) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 155655) (lf 3178761) (lf 801731998506172454) (lf 155655)) (node (lf 8117414157133615890572) (lf 16107724912) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 58829979623499) (lf 1080976068271767592) (lf 58829979623499) (lf 58829979623499)) (node (lf 16040911015) (lf 1044957720505810986) (lf 16040911015) (lf 16040911015))) (node (node (lf 109960827576454) (lf 3424567) (lf 101160439021624) (lf 109960827576454)) (node (lf 57727112241161) (lf 918813493921251344) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813078204559) (lf 131955220676686) (lf 113813078204559) (lf 113813078204559)) (node (lf 16040714415) (lf 1004418179181199434) (lf 16040714415) (lf 16040714415))) (node (node (lf 1187857) (lf 3539291) (lf 120952453791812) (lf 1187857)) (node (lf 103916265447573) (lf 123151745089560) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553853078) (lf 981897981886939214) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 7986798647) (lf 765686708007419912) (lf 7986798647) (lf 7986798647))) (node (node (lf 14429905047) (lf 1335363) (lf 14429905047) (lf 14429905047)) (node (lf 1423205656064114716) (lf 1134992876326158364) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 778331) (lf 909801897895477256) (lf 778331) (lf 778331)) (node (lf 114852675792889672658288700) (lf 7748479264659274694668) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3227925) (lf 91264834371622) (lf 1335443)) (node (lf 1237135) (lf 1008913531129298998) (lf 1237135) (lf 1237135)) (node (lf 129207314800843) (lf 12081020974) (lf 129207314800843) (lf 129207314800843)) (node (lf 136905372803301) (lf 101161445752888) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 11476885643) (lf 3195205) (lf 1098979471933440056) (lf 11476885643)) (node (lf 1053944578863022218) (lf 102264245534736) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 62128917192721) (lf 138554572243056) (lf 62128917192721) (lf 62128917192721)) (node (lf 1990771) (lf 122609640079442) (lf 1990771) (lf 1990771))) (node (node (lf 720655664502898824) (lf 3260771) (lf 990902975944425546) (lf 720655664502898824)) (node (lf 135802102669491) (lf 1116988373152940056) (lf 135802102669491) (lf 135802102669491)) (node (lf 104576584825608357357961242) (lf 8043708269816829296716) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 66528306077753) (lf 8560136001704948105224) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 84628054252200188107194376) (lf 13423370264) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 1548473) (lf 963880281889751068) (lf 1548473) (lf 1548473)) (node (lf 123709958095008) (lf 1004411577950584844) (lf 123709958095008) (lf 123709958095008)) (node (lf 1056879) (lf 8117477196528920117260) (lf 1056879) (lf 1056879)))) (node (node (node (lf 10000375941) (lf 3490079) (lf 9003056034351061729318) (lf 10000375941)) (node (lf 1843361) (lf 138551888470140) (lf 1843361) (lf 1843361)) (node (lf 42336231399437) (lf 16107602032) (lf 42336231399437) (lf 42336231399437)) (node (lf 8255266891) (lf 1099000917242314812) (lf 8255266891) (lf 8255266891))) (node (node (lf 86321394720907) (lf 3391821) (lf 7748542341442337062972) (lf 86321394720907)) (node (lf 96218744414351) (lf 927851484065415184) (lf 96218744414351) (lf 96218744414351)) (node (lf 14698569875) (lf 131954818580592) (lf 14698569875) (lf 14698569875)) (node (lf 16309182643) (lf 120953527591004) (lf 16309182643) (lf 16309182643))) (node (node (lf 12013756563) (lf 3408241) (lf 12013756563) (lf 12013756563)) (node (lf 1405189058262908952) (lf 112163608428568) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 53332555817037) (lf 9150548944137946316878) (lf 53332555817037) (lf 53332555817037)) (node (lf 141303956185273) (lf 9002956938666584981512) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 8043618171440365453450) (lf 109964250284060) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1459208065340948484) (lf 11677319208) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 1990887) (lf 122605479264276) (lf 1990887) (lf 1990887)) (node (lf 2056415) (lf 747678907909849108) (lf 2056415) (lf 2056415)))) (node (node (node (lf 13356032135) (lf 3522857) (lf 828760192534904882) (lf 13356032135)) (node (lf 10847144907794660253702) (lf 1117010366271782998) (lf 10847144907794660253702) (lf 10847144907794660253702)) (node (lf 121509793849485) (lf 13826064462) (lf 121509793849485) (lf 121509793849485)) (node (lf 13429788193594314358860) (lf 127558314950724) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 3154255887) (lf 3277139) (lf 945866977925742660) (lf 3154255887)) (node (lf 133602945179827) (lf 9150593946049359642640) (lf 133602945179827) (lf 133602945179827)) (node (lf 48934106587159) (lf 1135039059573309552) (lf 48934106587159) (lf 48934106587159)) (node (lf 16980582645) (lf 630578721870413832) (lf 16980582645) (lf 16980582645))) (node (node (lf 99516339626117) (lf 3539321) (lf 99516339626117) (lf 99516339626117)) (node (lf 138001394393267) (lf 1117005965339246616) (lf 138001394393267) (lf 138001394393267)) (node (lf 16980353243) (lf 9298276029010826690656) (lf 16980353243) (lf 16980353243)) (node (lf 16846315739) (lf 747674509863337996) (lf 16846315739) (lf 16846315739))) (node (node (lf 103914386186381) (lf 12483584058) (lf 103914386186381) (lf 103914386186381)) (node (lf 118210990497927) (lf 112162266251304) (lf 118210990497927) (lf 118210990497927)) (node (lf 893029) (lf 1004418176765280294) (lf 893029) (lf 893029)) (node (lf 17249018081) (lf 1044916484390289428) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1106053) (lf 3326217) (lf 828753596807315494) (lf 1106053)) (node (lf 778273) (lf 16913031292) (lf 778273) (lf 778273)) (node (lf 58829979607051) (lf 1080977167783411752) (lf 58829979607051) (lf 58829979607051)) (node (lf 9076870068535266164902) (lf 97862910771250) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812045835) (lf 3211577) (lf 1044936275599589432) (lf 1812045835)) (node (lf 57728185999369) (lf 1080943082922508304) (lf 57728185999369) (lf 57728185999369)) (node (lf 1071978770998050958) (lf 123159664394326) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 62129856946257) (lf 1044957722653294666) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10035172900632860393480) (lf 3293533) (lf 1044956066809086020) (lf 10035172900632860393480)) (node (lf 1098981675520925874) (lf 12214255640) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 66526426882073) (lf 981902379933450326) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130775) (lf 801715505831755784) (lf 16712130775) (lf 16712130775))) (node (node (lf 31337759301641) (lf 109964250185744) (lf 31337759301641) (lf 31337759301641)) (node (lf 16980091067) (lf 13423050780) (lf 16980091067) (lf 16980091067)) (node (lf 1827035) (lf 1004423672310235144) (lf 1827035) (lf 1827035)) (node (lf 139105067049149) (lf 76971183210508) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 872488965) (lf 3375385) (lf 1044926379994939430) (lf 872488965)) (node (lf 1318945) (lf 963877535123947578) (lf 1318945) (lf 1318945)) (node (lf 8634058124478226456770) (lf 113261375242286) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 9150666052579048063176) (lf 1044957721445335096) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 1155085) (lf 3342661) (lf 1044936275868319800) (lf 1155085)) (node (lf 61026049810447) (lf 117657408552976) (lf 61026049810447) (lf 61026049810447)) (node (lf 12396716473473078755344) (lf 8265105211006091182126) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 7986896979) (lf 115455969452114) (lf 7986896979) (lf 7986896979))) (node (node (lf 3422724115) (lf 3211625) (lf 120952453791824) (lf 3422724115)) (node (lf 100617327796375) (lf 112162266251288) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733439131) (lf 8043744298613848326220) (lf 121510733439131) (lf 121510733439131)) (node (lf 113643749955258445950943320) (lf 945830694041976840) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6107144219) (lf 117658683621400) (lf 6107144219) (lf 6107144219)) (node (lf 2105529) (lf 1135017067730141212) (lf 2105529) (lf 2105529)) (node (lf 876645) (lf 1004423672578670604) (lf 876645) (lf 876645)) (node (lf 1007727) (lf 990868890010124300) (lf 1007727) (lf 1007727)))) (node (node (node (lf 2617319431) (lf 3227941) (lf 828755795830571050) (lf 2617319431)) (node (lf 19596115972) (lf 1008918479804039244) (lf 19596115972) (lf 19596115972)) (node (lf 51132727140421) (lf 112162400469046) (lf 51132727140421) (lf 51132727140421)) (node (lf 16846250187) (lf 122609103093828) (lf 16846250187) (lf 16846250187))) (node (node (lf 112709673787525) (lf 3457359) (lf 990895278289190972) (lf 112709673787525)) (node (lf 1974447) (lf 7600977371862391160848) (lf 1974447) (lf 1974447)) (node (lf 14832787605) (lf 981896881033134156) (lf 14832787605) (lf 14832787605)) (node (lf 68727597867109) (lf 127550597431391) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 1220629) (lf 3539313) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 123158724870168) (lf 136901614297269) (lf 136901614297269)) (node (lf 51133398229021) (lf 9298167932724164952142) (lf 51133398229021) (lf 51133398229021)) (node (lf 1121531563521933496) (lf 8560280116893024223240) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 18143888187405) (lf 1116999920441557020) (lf 18143888187405) (lf 18143888187405)) (node (lf 1630279) (lf 1638440) (lf 1630279) (lf 1630279)) (node (lf 1925315) (lf 81371108990996) (lf 1925315) (lf 1925315)) (node (lf 1153058960071049438) (lf 828743699860488212) (lf 1153058960071049438) (lf 1153058960071049438)))) (node (node (node (lf 13745036271621) (lf 3309867) (lf 97861904138290) (lf 13745036271621)) (node (lf 127005338427527) (lf 1008926176385433690) (lf 127005338427527) (lf 127005338427527)) (node (lf 120960038027404) (lf 16107765872) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584211023) (lf 134155384815684) (lf 7584211023) (lf 7584211023))) (node (node (lf 5301723143) (lf 3408215) (lf 111057922768964) (lf 5301723143)) (node (lf 133602945163411) (lf 783712100156669976) (lf 133602945163411) (lf 133602945163411)) (node (lf 47834326425623) (lf 9150503894947532996662) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712114357) (lf 666607518889443336) (lf 16712114357) (lf 16712114357))) (node (node (lf 810733704834072708) (lf 3391869) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 138001260109995) (lf 1008926169741606936) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305037) (lf 122609640030271) (lf 15101305037) (lf 15101305037)) (node (lf 16846119099) (lf 6789203536828359393292) (lf 16846119099) (lf 16846119099))) (node (node (lf 121506840682645) (lf 13690830915) (lf 121506840682645) (lf 121506840682645)) (node (lf 8486430125394151096454) (lf 918834384642424872) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16443580645) (lf 1044957720237375526) (lf 16443580645) (lf 16443580645)) (node (lf 2105569) (lf 990873288056635412) (lf 2105569) (lf 2105569))))) (node (node (node (node (lf 1597573) (lf 3326221) (lf 7453331373773036159014) (lf 1597573)) (node (lf 86441664369572614215221262) (lf 963877534318641198) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 99740291233316286277107722) (lf 1135024762163740712) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 66527500738601) (lf 122607492595762) (lf 66527500738601) (lf 66527500738601))) (node (node (lf 2885902347) (lf 3522875) (lf 909828285167910968) (lf 2885902347)) (node (lf 1342130966965370923) (lf 9664004112) (lf 1342130966965370923) (lf 1342130966965370923)) (node (lf 62127843434573) (lf 123159932829786) (lf 62127843434573) (lf 62127843434573)) (node (lf 13577380161132323242088) (lf 1099000918181838922) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 10035389081661512728584) (lf 3408225) (lf 134148204101700) (lf 10035389081661512728584)) (node (lf 1499191) (lf 13825064984) (lf 1499191) (lf 1499191)) (node (lf 1549304248486510616) (lf 1008926176720978010) (lf 1549304248486510616) (lf 1549304248486510616)) (node (lf 16577781975) (lf 828737103596027912) (lf 16577781975) (lf 16577781975))) (node (node (lf 48932092846101) (lf 1008913528579162128) (lf 48932092846101) (lf 48932092846101)) (node (lf 12685058205) (lf 119857237147676) (lf 12685058205) (lf 12685058205)) (node (lf 53332555800657) (lf 1098953083654496264) (lf 53332555800657) (lf 53332555800657)) (node (lf 1153060609606975708) (lf 1044912086343778316) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 1409392645) (lf 3375389) (lf 909818391442309158) (lf 1409392645)) (node (lf 2214797329) (lf 113263121031246) (lf 2214797329) (lf 2214797329)) (node (lf 8634058124478159274122) (lf 12215287862) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 1117024664621465800) (lf 122608163520572) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 15944059559941) (lf 3260743) (lf 945859281344299068) (lf 15944059559941)) (node (lf 11142328850567594852366) (lf 136349106503696) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 12470512453668972421186) (lf 918836590645182522) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577896691) (lf 1099000918718709842) (lf 16577896691) (lf 16577896691))) (node (node (lf 5570453523) (lf 3178861) (lf 120953527566416) (lf 5570453523)) (node (lf 1107986675685179542) (lf 123157382692888) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 120410684874907) (lf 8265123241897275113548) (lf 120410684874907) (lf 120410684874907)) (node (lf 113643749955258445145505848) (lf 1098953083654275080) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 10537361547) (lf 123158389325848) (lf 10537361547) (lf 10537361547)) (node (lf 565315) (lf 8265069172313467502620) (lf 565315) (lf 565315)) (node (lf 942187) (lf 1098955282677751820) (lf 942187) (lf 942187)) (node (lf 909375) (lf 945832894810177548) (lf 909375) (lf 909375)))) (node (node (node (lf 9597689991) (lf 3162407) (lf 909820588183814186) (lf 9597689991)) (node (lf 19596607492) (lf 963883583041880142) (lf 19596607492) (lf 19596607492)) (node (lf 51132727140365) (lf 131953610063926) (lf 51132727140365) (lf 51132727140365)) (node (lf 68727060930667) (lf 115454224400447) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 7526974222789667537028) (lf 3211601) (lf 1044938474891575356) (lf 7526974222789667537028)) (node (lf 1466419) (lf 7896134284241535614992) (lf 1466419) (lf 1466419)) (node (lf 14765670548) (lf 963883582035247182) (lf 14765670548) (lf 14765670548)) (node (lf 1675405039932162148) (lf 134148204101727) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 10182728842672787832836) (lf 3309941) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 1531963) (lf 963882476215304216) (lf 1531963) (lf 1531963)) (node (lf 68725987057693) (lf 8855446079352376918102) (lf 68725987057693) (lf 68725987057693)) (node (lf 8389615707) (lf 666609716033650700) (lf 8389615707) (lf 8389615707))) (node (node (lf 51131384569869) (lf 12080930856) (lf 51131384569869) (lf 51131384569869)) (node (lf 12027736550504854511682) (lf 14630469672) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 8929278100447367282850) (lf 1004403883113906214) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034801) (lf 7305757411287486660628) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740061023700435124228) (lf 3457327) (lf 97863783186482) (lf 9740061023700435124228)) (node (lf 1035923583015338118) (lf 1117015865977405536) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 44535523139655) (lf 117661435084876) (lf 44535523139655) (lf 44535523139655)) (node (lf 16175194347) (lf 122608834773062) (lf 16175194347) (lf 16175194347))) (node (node (lf 11745239183) (lf 3211609) (lf 120952453726276) (lf 11745239183)) (node (lf 8929061900174174208146) (lf 1008892084880637976) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 103367511432038939215052822) (lf 8265069188806141919290) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16443547829) (lf 6936723444023752441864) (lf 16443547829) (lf 16443547829))) (node (node (lf 3691192343) (lf 3539325) (lf 3691192343) (lf 3691192343)) (node (lf 1126003273486450858) (lf 1117015860944044056) (lf 1126003273486450858) (lf 1126003273486450858)) (node (lf 139103322218653) (lf 1004384089891045384) (lf 139103322218653) (lf 139103322218653)) (node (lf 68727732084797) (lf 828739301813977100) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 121506572181645) (lf 14362632278) (lf 121506572181645) (lf 121506572181645)) (node (lf 15570903238) (lf 113263120072744) (lf 15570903238) (lf 15570903238)) (node (lf 7047274535) (lf 828755794152849450) (lf 7047274535) (lf 7047274535)) (node (lf 3219847) (lf 1098959680724369428) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 6936777503711955402790) (lf 155653)) (node (lf 8117414157133615939732) (lf 15033983072) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 15570903176) (lf 963882476215304232) (lf 15570903176) (lf 15570903176)) (node (lf 15638257863) (lf 1004411579963850794) (lf 15638257863) (lf 15638257863))) (node (node (lf 900799099506311300) (lf 3277107) (lf 846777890384609336) (lf 900799099506311300)) (node (lf 7046766631) (lf 79167521751056) (lf 7046766631) (lf 7046766631)) (node (lf 100949364644900102929465358) (lf 138552156323916) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943791) (lf 1098987168514957382) (lf 16040943791) (lf 16040943791))) (node (node (lf 13892706439) (lf 3391835) (lf 1044950569250865220) (lf 13892706439)) (node (lf 103915996995733) (lf 13422100504) (lf 103915996995733) (lf 103915996995733)) (node (lf 1108007568553951430) (lf 1080976074177642572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8121147447) (lf 8560036922513145774088) (lf 8121147447) (lf 8121147447))) (node (node (lf 14429642899) (lf 3473791) (lf 14429642899) (lf 14429642899)) (node (lf 68723570860061) (lf 981870486713860124) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 74773166587912) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 68726792364093) (lf 846753700323491852) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204363) (lf 3522833) (lf 9002857875967457067046) (lf 1204363)) (node (lf 1269911) (lf 123158390014048) (lf 1269911) (lf 1269911)) (node (lf 129207314784459) (lf 1135030259721961512) (lf 129207314784459) (lf 129207314784459)) (node (lf 136905372803303) (lf 122607895085112) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 13624254603) (lf 3350935) (lf 990893079265935416) (lf 13624254603)) (node (lf 837765199679471754) (lf 95667175669776) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 62128917192781) (lf 136354475212896) (lf 62128917192781) (lf 62128917192781)) (node (lf 16175194345) (lf 127558314950736) (lf 16175194345) (lf 16175194345))) (node (node (lf 9731940489) (lf 3539297) (lf 111057922818122) (lf 9731940489)) (node (lf 93696104730989123407757334) (lf 16912449560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 50033349713947) (lf 1135030264822464608) (lf 50033349713947) (lf 50033349713947)) (node (lf 66528440393785) (lf 846751502105542664) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 84628054252200188107210772) (lf 107214061027352) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 516155) (lf 918833290499686428) (lf 516155) (lf 516155)) (node (lf 106390194929471084095471648) (lf 1004403881369075724) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1153060609204125884) (lf 909804095912099852) (lf 1153060609204125884) (lf 1153060609204125884)))) (node (node (node (lf 565253) (lf 3408159) (lf 91266713583654) (lf 565253)) (node (lf 15100813469) (lf 123158725681248) (lf 15100813469) (lf 15100813469)) (node (lf 44535388921869) (lf 14362771542) (lf 44535388921869) (lf 44535388921869)) (node (lf 7315742795) (lf 122608163684412) (lf 7315742795) (lf 7315742795))) (node (node (lf 9887797112474236461066) (lf 3244363) (lf 7453376421863937851452) (lf 9887797112474236461066)) (node (lf 11745419407) (lf 1008905282241953808) (lf 11745419407) (lf 11745419407)) (node (lf 16309215443) (lf 117661167419478) (lf 16309215443) (lf 16309215443)) (node (lf 16577880243) (lf 134148203995224) (lf 16577880243) (lf 16577880243))) (node (node (lf 14161191059) (lf 3342701) (lf 14161191059) (lf 14161191059)) (node (lf 66524279136281) (lf 963870381587218456) (lf 66524279136281) (lf 66524279136281)) (node (lf 9224371956933029609626) (lf 9298167931624653324364) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 141303956283625) (lf 1044909887320621064) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 12550627467) (lf 10469531676) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 9298140883638609985564) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 122605479165972) (lf 1876163) (lf 1876163)) (node (lf 2105567) (lf 1044912086612508684) (lf 2105567) (lf 2105567)))) (node (node (node (lf 13355835527) (lf 3375401) (lf 93464394596394) (lf 13355835527)) (node (lf 56628540153895) (lf 981902379597906006) (lf 56628540153895) (lf 56628540153895)) (node (lf 59929625468941) (lf 131953878499386) (lf 59929625468941) (lf 59929625468941)) (node (lf 13429734148749317144652) (lf 120952655151172) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 1171471) (lf 3162451) (lf 108858899480644) (lf 1171471)) (node (lf 1378164162030886930) (lf 9150548910053085855760) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 1761367) (lf 1135026964945403994) (lf 1761367) (lf 1761367)) (node (lf 16980549875) (lf 7453115184498247565320) (lf 16980549875) (lf 16980549875))) (node (node (lf 99516339626131) (lf 3449251) (lf 99516339626131) (lf 99516339626131)) (node (lf 94905178124558541550600218) (lf 963883575726948376) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101305051) (lf 9298167939321234718810) (lf 15101305051) (lf 15101305051)) (node (lf 16980599019) (lf 747674508521160716) (lf 16980599019) (lf 16980599019))) (node (node (lf 86322065875085) (lf 1474627) (lf 86322065875085) (lf 86322065875085)) (node (lf 127007486189767) (lf 109962840096808) (lf 127007486189767) (lf 127007486189767)) (node (lf 860261) (lf 1004411579695415334) (lf 860261) (lf 860261)) (node (lf 17249050849) (lf 81369229721620) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 155659) (lf 3211529) (lf 801732000385220646) (lf 155659)) (node (lf 270363) (lf 16644333688) (lf 270363) (lf 270363)) (node (lf 58829040082955) (lf 1117004865827602472) (lf 58829040082955) (lf 58829040082955)) (node (lf 16577781959) (lf 122606955888682) (lf 16577781959) (lf 16577781959))) (node (node (lf 109960827576452) (lf 3473719) (lf 945857082321043512) (lf 109960827576452)) (node (lf 3825541129) (lf 927820693310210064) (lf 3825541129) (lf 3825541129)) (node (lf 131405532717199) (lf 136353267253326) (lf 131405532717199) (lf 131405532717199)) (node (lf 8855513644349823500462) (lf 122609103208522) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 44531361898509) (lf 3195229) (lf 127550328864836) (lf 44531361898509)) (node (lf 134702859493557) (lf 136347495235608) (lf 134702859493557) (lf 134702859493557)) (node (lf 9076798001593970114710) (lf 1008919579651211342) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 7986667575) (lf 765686708812726280) (lf 7986667575) (lf 7986667575))) (node (node (lf 963870385950048390) (lf 10939924496) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 173731159187484) (lf 95667980976156) (lf 173731159187484) (lf 173731159187484)) (node (lf 778327) (lf 122604673957896) (lf 778327) (lf 778327)) (node (lf 114852675792889672121417788) (lf 846753701665669132) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3277077) (lf 945847186716393510) (lf 1597587)) (node (lf 1826967) (lf 1080971125167358006) (lf 1826967) (lf 1826967)) (node (lf 120410416439435) (lf 100067235512366) (lf 120410416439435) (lf 120410416439435)) (node (lf 132506789388489) (lf 122607895183416) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 13624369291) (lf 3227973) (lf 1044936275599753272) (lf 13624369291)) (node (lf 8633913991695749628042) (lf 13422952464) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12396716473473078771788) (lf 138555109113976) (lf 12396716473473078771788) (lf 12396716473473078771788)) (node (lf 7986913395) (lf 1004423677276291154) (lf 7986913395) (lf 7986913395))) (node (node (lf 1204243) (lf 3309923) (lf 1098989367538319434) (lf 1204243)) (node (lf 101717107859607) (lf 1135002771930857496) (lf 101717107859607) (lf 101717107859607)) (node (lf 104576584825608357357895706) (lf 8265069198701746569292) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 66528305946681) (lf 846751503984590856) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 1269787) (lf 112161125400600) (lf 1269787) (lf 1269787)) (node (lf 1548449) (lf 981894680399265820) (lf 1548449) (lf 1548449)) (node (lf 1153045214564941984) (lf 122604942393356) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056863) (lf 909804097791148044) (lf 1056863) (lf 1056863)))) (node (node (node (lf 81373256810629) (lf 3522847) (lf 6936777505910978658346) (lf 81373256810629)) (node (lf 1368227) (lf 927853686511222860) (lf 1368227) (lf 1368227)) (node (lf 59929625469003) (lf 16644472952) (lf 59929625469003) (lf 59929625469003)) (node (lf 7181262891) (lf 108858027065412) (lf 7181262891) (lf 7181262891))) (node (node (lf 112709673787531) (lf 3359055) (lf 909830484728037436) (lf 112709673787531)) (node (lf 131403384971407) (lf 981894679593959440) (lf 131403384971407) (lf 131403384971407)) (node (lf 133605361377491) (lf 138551888347260) (lf 133605361377491) (lf 133605361377491)) (node (lf 9224480056519836713138) (lf 122610311331932) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 14161240211) (lf 3457393) (lf 14161240211) (lf 14161240211)) (node (lf 11511308765289750265880) (lf 113263120072728) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 68725987057755) (lf 8265123242996786741326) (lf 68725987057755) (lf 68725987057755)) (node (lf 1153058410315284712) (lf 1044909887320686600) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 1286173) (lf 918841536836894748) (lf 1286173) (lf 1286173)) (node (lf 11953940561512599404548) (lf 1474600) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1892547) (lf 122605479329812) (lf 1892547) (lf 1892547)) (node (lf 2023663) (lf 801722102096216084) (lf 2023663) (lf 2023663)))) (node (node (node (lf 7305658333200028598407) (lf 3162411) (lf 7453313365971596410930) (lf 7305658333200028598407)) (node (lf 10847144912192706764806) (lf 1117010368419266646) (lf 10847144912192706764806) (lf 10847144912192706764806)) (node (lf 14765629642) (lf 14362935382) (lf 14765629642) (lf 14765629642)) (node (lf 1957999) (lf 7248535620) (lf 1957999) (lf 1957999))) (node (node (lf 5301739535) (lf 3293523) (lf 111056580591684) (lf 5301739535)) (node (lf 102816485367955) (lf 9150666003643397701648) (lf 102816485367955) (lf 102816485367955)) (node (lf 65426915254343) (lf 7600977392753112088630) (lf 65426915254343) (lf 65426915254343)) (node (lf 139104933028021) (lf 666607516205088776) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10537312389) (lf 3187075) (lf 10537312389) (lf 10537312389)) (node (lf 103916399583387) (lf 1135020364117164056) (lf 103916399583387) (lf 103916399583387)) (node (lf 14832853149) (lf 9298276037806919712880) (lf 14832853149) (lf 14832853149)) (node (lf 16846315707) (lf 8560036924712169029644) (lf 16846315707) (lf 16846315707))) (node (node (lf 121506572230797) (lf 1638563) (lf 121506572230797) (lf 121506572230797)) (node (lf 127008023109831) (lf 123157382692904) (lf 127008023109831) (lf 127008023109831)) (node (lf 7852564549) (lf 122606687289382) (lf 7852564549) (lf 7852564549)) (node (lf 2105593) (lf 81371108769812) (lf 2105593) (lf 2105593))))) (node (node (node (node (lf 1138821) (lf 3195149) (lf 8560118003799113007142) (lf 1138821)) (node (lf 221207) (lf 878301994572759086) (lf 221207) (lf 221207)) (node (lf 99740291233317385855918146) (lf 1117005965339246632) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 1908841) (lf 122607492431922) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3277113) (lf 101162318069816) (lf 2885787659)) (node (lf 10920940896786378440712) (lf 1116971880478343184) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 1071978770998018190) (lf 131955757547606) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 70926084186217) (lf 111057922941002) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 82209907356971112272592904) (lf 3342685) (lf 120953527566404) (lf 82209907356971112272592904)) (node (lf 1098979476296319124) (lf 12482723864) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526963769369) (lf 1008923977697722454) (lf 66526963769369) (lf 66526963769369)) (node (lf 16712130743) (lf 7748434226463977652232) (lf 16712130743) (lf 16712130743))) (node (node (lf 48929945346057) (lf 918841536031588368) (lf 48929945346057) (lf 48929945346057)) (node (lf 103916399665309) (lf 112160655638556) (lf 103916399665309) (lf 103916399665309)) (node (lf 1827031) (lf 1044957718224109576) (lf 1827031) (lf 1827031)) (node (lf 141304224719069) (lf 945832893065232396) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 1409359877) (lf 3424537) (lf 91266713419814) (lf 1409359877)) (node (lf 2214830105) (lf 1008913531397734458) (lf 2214830105) (lf 2214830105)) (node (lf 8043708269824413548682) (lf 123156980039726) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 1117024664621465828) (lf 122607895412792) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 15944059559947) (lf 3162439) (lf 1098979471933669432) (lf 15944059559947)) (node (lf 61026049777679) (lf 119856431841296) (lf 61026049777679) (lf 61026049777679)) (node (lf 1728595) (lf 9150548926545760272430) (lf 1728595) (lf 1728595)) (node (lf 8255332435) (lf 122609640243282) (lf 8255332435) (lf 8255332435))) (node (node (lf 5570207763) (lf 3228009) (lf 127550328864848) (lf 5570207763)) (node (lf 828762948696850582) (lf 113261777895448) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 138003542139083) (lf 8265105227498765598796) (lf 138003542139083) (lf 138003542139083)) (node (lf 113643749955258445950943288) (lf 74772696825864) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 3959644179) (lf 117660831105048) (lf 3959644179) (lf 3959644179)) (node (lf 2105505) (lf 8043699236229295472668) (lf 2105505) (lf 2105505)) (node (lf 942181) (lf 1044957718492545036) (lf 942181) (lf 942181)) (node (lf 974959) (lf 1044912086343876620) (lf 974959) (lf 974959)))) (node (node (node (lf 4764803079) (lf 3260709) (lf 8560118005998136262698) (lf 4764803079)) (node (lf 19596607528) (lf 1080976073842098252) (lf 19596607528) (lf 19596607528)) (node (lf 59928820162629) (lf 113261912113206) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846250155) (lf 5369266239) (lf 16846250155) (lf 16846250155))) (node (node (lf 112710479126669) (lf 3490127) (lf 1044938474622943292) (lf 112710479126669)) (node (lf 16174669969) (lf 7896125277042280857616) (lf 16174669969) (lf 16174669969)) (node (lf 16443400341) (lf 1008918478797406284) (lf 16443400341) (lf 16443400341)) (node (lf 13724936103172250681444) (lf 127558314983528) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496403) (lf 3178869) (lf 15944596496403) (lf 15944596496403)) (node (lf 16711622839) (lf 136352864600088) (lf 16711622839) (lf 16711622839)) (node (lf 68725718605853) (lf 9150666037728258162766) (lf 68725718605853) (lf 68725718605853)) (node (lf 1153058410315186360) (lf 1044909887589253128) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 33537050976269) (lf 1335336) (lf 33537050976269) (lf 33537050976269)) (node (lf 56630687948871) (lf 13690830888) (lf 56630687948871) (lf 56630687948871)) (node (lf 1925283) (lf 122605479493652) (lf 1925283) (lf 1925283)) (node (lf 8658067577) (lf 828743700665794580) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 22541666230281) (lf 3326251) (lf 945853783786160178) (lf 22541666230281)) (node (lf 127005875298439) (lf 1117012567442522202) (lf 127005875298439) (lf 127005875298439)) (node (lf 120960038027404) (lf 16644636792) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584210991) (lf 1004413780866187334) (lf 7584210991) (lf 7584210991))) (node (node (lf 5301985295) (lf 3424599) (lf 1098989367538040900) (lf 5301985295)) (node (lf 6863008549520194945170) (lf 927827290380009496) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 103367511432038939215151174) (lf 8265105215404137693238) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16980549861) (lf 6272640657369000624136) (lf 16980549861) (lf 16980549861))) (node (node (lf 1237015) (lf 3416479) (lf 1237015) (lf 1237015)) (node (lf 138001260109979) (lf 1117012562409111576) (lf 138001260109979) (lf 138001260109979)) (node (lf 16980386013) (lf 14965997631) (lf 16980386013) (lf 16980386013)) (node (lf 9298289549712696230074) (lf 801717704049704972) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 103914654638221) (lf 13691805772) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486466154191170060422) (lf 1116992771199516712) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16376463589) (lf 122606687453222) (lf 16376463589) (lf 16376463589)) (node (lf 3162371) (lf 81371108868116) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1138823) (lf 3375377) (lf 846767995316830246) (lf 1138823)) (node (lf 1319067) (lf 1008913530592428078) (lf 1319067) (lf 1319067)) (node (lf 99740291233317385788735498) (lf 1008926169741606952) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642281) (lf 1004423675128807474) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 5033517067) (lf 3178813) (lf 909828285704781880) (lf 5033517067)) (node (lf 1342130966160039946) (lf 918813493921382416) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 44535523155985) (lf 131956025983066) (lf 44535523155985) (lf 44535523155985)) (node (lf 13577312605488510992464) (lf 122609640030288) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10035389081661512712200) (lf 3440993) (lf 909835983628353606) (lf 10035389081661512712200)) (node (lf 31339772796967) (lf 14362001432) (lf 31339772796967) (lf 31339772796967)) (node (lf 1549304248956297240) (lf 1117012567778066522) (lf 1549304248956297240) (lf 1549304248956297240)) (node (lf 16577781943) (lf 828737104132898824) (lf 16577781943) (lf 16577781943))) (node (node (lf 31338296188937) (lf 107212852920344) (lf 31338296188937) (lf 31338296188937)) (node (lf 16980091061) (lf 123155772080156) (lf 16980091061) (lf 16980091061)) (node (lf 70925010280529) (lf 1099000913752653832) (lf 70925010280529) (lf 70925010280529)) (node (lf 1153060609606975676) (lf 76973062258700) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 106501) (lf 3391773) (lf 91265371340838) (lf 106501)) (node (lf 6509830169) (lf 117661167280214) (lf 6509830169) (lf 6509830169)) (node (lf 1679437) (lf 12483723322) (lf 1679437) (lf 1679437)) (node (lf 1117024664621449416) (lf 891816085010505788) (lf 1117024664621449416) (lf 1117024664621449416))) (node (node (lf 42332338626565) (lf 3293511) (lf 103359999148092) (lf 42332338626565)) (node (lf 11142328850567594819598) (lf 138548129792016) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 12470404365078690807826) (lf 1008908583192756282) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16846332147) (lf 122610311200856) (lf 16846332147) (lf 16846332147))) (node (node (lf 82814444134824463330082835) (lf 3195245) (lf 127550597431376) (lf 82814444134824463330082835)) (node (lf 1107986125593821334) (lf 136351522422808) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 138003407790235) (lf 9150566957436944203852) (lf 138003407790235) (lf 138003407790235)) (node (lf 113643749955257345633878072) (lf 909801897425715208) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 12550643867) (lf 136350381572120) (lf 12550643867) (lf 12550643867)) (node (lf 581699) (lf 8265105201110486532124) (lf 581699) (lf 581699)) (node (lf 13060808272824844976194) (lf 1004393986301149204) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 115457138689183988937637950) (lf 990868890010189836) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 10134560903) (lf 3211559) (lf 93463857627178) (lf 10134560903)) (node (lf 1368103) (lf 1008919577168183374) (lf 1368103) (lf 1368103)) (node (lf 59928820162573) (lf 136351656640566) (lf 59928820162573) (lf 59928820162573)) (node (lf 68727060930661) (lf 115455096930372) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 918813498284261508) (lf 3244369) (lf 909835981346619460) (lf 918813498284261508)) (node (lf 63225878470707) (lf 8265069165716397735952) (lf 63225878470707) (lf 63225878470707)) (node (lf 134155184259220) (lf 1008919578309034062) (lf 134155184259220) (lf 134155184259220)) (node (lf 1675407238955417700) (lf 134155384815724) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1243008891927830546) (lf 3342709) (lf 1243008891927830546) (lf 1243008891927830546)) (node (lf 33539064487979) (lf 981896874993221656) (lf 33539064487979) (lf 33539064487979)) (node (lf 68725718491165) (lf 9298167937122211463254) (lf 68725718491165) (lf 68725718491165)) (node (lf 8389615675) (lf 666609716570521612) (lf 8389615675) (lf 8389615675))) (node (node (lf 85835946946058649289785356) (lf 112161125400616) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 12027664488512300269574) (lf 15033172008) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1876069) (lf 1004406082137194534) (lf 1876069) (lf 1876069)) (node (lf 8658034785) (lf 846758099175309332) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9740061028098481635332) (lf 3506479) (lf 1098976173398458418) (lf 9740061028098481635332)) (node (lf 1035927981061849222) (lf 1135030264486920288) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 61028331806795) (lf 119860458373196) (lf 61028331806795) (lf 61028331806795)) (node (lf 16175194343) (lf 1004423676470984774) (lf 16175194343) (lf 16175194343))) (node (node (lf 13892722831) (lf 3277145) (lf 127550328799300) (lf 13892722831)) (node (lf 8929061901273685835922) (lf 1116978477548142616) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135804116164807) (lf 8265105217603160948794) (lf 135804116164807) (lf 135804116164807)) (node (lf 9298276040563618513076) (lf 747672309497905160) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 5838675991) (lf 3359103) (lf 5838675991) (lf 5838675991)) (node (lf 1126003273486450842) (lf 1135030259721961496) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 16980353229) (lf 1004393985495842824) (lf 16980353229) (lf 16980353229)) (node (lf 70926889558125) (lf 7453313345080875483148) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 121508719730837) (lf 14362894422) (lf 121508719730837) (lf 121508719730837)) (node (lf 13490503816) (lf 119860189937704) (lf 13490503816) (lf 13490503816)) (node (lf 7449927751) (lf 1004403883382341674) (lf 7449927751) (lf 7449927751)) (node (lf 3252619) (lf 6789167522324991524902) (lf 3252619) (lf 3252619)))))) (node (node (node (node (node (lf 548869) (lf 3326211) (lf 801731997700866086) (lf 548869)) (node (lf 8117414157133615939724) (lf 16107462768) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 1663051) (lf 981896874993221672) (lf 1663051) (lf 1663051)) (node (lf 15638257831) (lf 122606955659306) (lf 15638257831) (lf 15638257831))) (node (node (lf 900799099506311300) (lf 3309875) (lf 891813885987291192) (lf 900799099506311300)) (node (lf 31338833174537) (lf 9663873040) (lf 31338833174537) (lf 31338833174537)) (node (lf 100949364644900102929432590) (lf 117661569302606) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 1099000917913403462) (lf 16040911055) (lf 16040911055))) (node (node (lf 13892968591) (lf 3473755) (lf 115455969345604) (lf 13892968591)) (node (lf 134702859460787) (lf 112155286634520) (lf 134702859460787) (lf 134702859460787)) (node (lf 999917328870719638) (lf 1117004871196672076) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 7986896983) (lf 747672312182259720) (lf 7986896983) (lf 7986896983))) (node (node (lf 12282159239) (lf 3506559) (lf 12282159239) (lf 12282159239)) (node (lf 173726931304476) (lf 1008892084880736284) (lf 173726931304476) (lf 173726931304476)) (node (lf 1826911) (lf 122604673859592) (lf 1826911) (lf 1826911)) (node (lf 114852675792889672658419804) (lf 7305757406889440149516) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335435) (lf 3391763) (lf 891803990382641190) (lf 1335435)) (node (lf 1269903) (lf 918841538581725238) (lf 1269903) (lf 1269903)) (node (lf 120410282221707) (lf 1117024657037197352) (lf 120410282221707) (lf 120410282221707)) (node (lf 132506789404873) (lf 1004411580903374904) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 11476787339) (lf 3547567) (lf 1044936275599687736) (lf 11476787339)) (node (lf 1053944579064422562) (lf 12080775184) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 53331750395921) (lf 138553498501216) (lf 53331750395921) (lf 53331750395921)) (node (lf 17248952553) (lf 14966161488) (lf 17248952553) (lf 17248952553))) (node (node (lf 10805715085) (lf 3162467) (lf 945866979670638666) (lf 10805715085)) (node (lf 101717107957927) (lf 963865983540641816) (lf 101717107957927) (lf 101717107957927)) (node (lf 104576584825608357357961290) (lf 1117024662405972080) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 70926621122617) (lf 846751502642413576) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 84628054252196339615170568) (lf 13087703064) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 516151) (lf 1008905283047260188) (lf 516151) (lf 516151)) (node (lf 106390194929471083827036192) (lf 76972189843468) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 1056891) (lf 7748542315054057996300) (lf 1056891) (lf 1056891)))) (node (node (node (lf 9463472261) (lf 3440927) (lf 8560280133385698639910) (lf 9463472261)) (node (lf 1319057) (lf 131954818703472) (lf 1319057) (lf 1319057)) (node (lf 51132458688581) (lf 14631207002) (lf 51132458688581) (lf 51132458688581)) (node (lf 7315742763) (lf 1044957721713770556) (lf 7315742763) (lf 7315742763))) (node (node (lf 9887797112474035109892) (lf 3260747) (lf 7748524327043827548220) (lf 9887797112474035109892)) (node (lf 16040452263) (lf 1080962876280012816) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 119860190675034) (lf 14430134419) (lf 14430134419)) (node (lf 16846315731) (lf 134155384815704) (lf 16846315731) (lf 16846315731))) (node (node (lf 12013723795) (lf 3285391) (lf 12013723795) (lf 12013723795)) (node (lf 66524279021593) (lf 1008906378532012056) (lf 66524279021593) (lf 66524279021593)) (node (lf 9224371956382669815962) (lf 9150666036628746534988) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 141303956283577) (lf 74774039101448) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 14698111115) (lf 13087506460) (lf 14698111115) (lf 14698111115)) (node (lf 1728707) (lf 9298167905236374257692) (lf 1728707) (lf 1728707)) (node (lf 1876131) (lf 1004411578487455764) (lf 1876131) (lf 1876131)) (node (lf 2056439) (lf 1098955282677858316) (lf 2056439) (lf 2056439)))) (node (node (node (lf 11208417415) (lf 3424553) (lf 93465736773674) (lf 11208417415)) (node (lf 56628540137479) (lf 1008923975214694486) (lf 56628540137479) (lf 56628540137479)) (node (lf 100344237589254090412032012) (lf 136351925076026) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788193594314408012) (lf 122610311200836) (lf 13429788193594314408012) (lf 13429788193594314408012))) (node (node (lf 1140973579) (lf 3195219) (lf 1098987168514752580) (lf 1140973579)) (node (lf 102816619602099) (lf 8265123208911926280208) (lf 102816619602099) (lf 102816619602099)) (node (lf 48934106587207) (lf 1080987067951743072) (lf 48934106587207) (lf 48934106587207)) (node (lf 139104664576181) (lf 630578719991365640) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10537312403) (lf 3473785) (lf 10537312403) (lf 10537312403)) (node (lf 103916399648939) (lf 1008919572671741976) (lf 103916399648939) (lf 103916399648939)) (node (lf 123709890977997) (lf 9150666047623862812768) (lf 123709890977997) (lf 123709890977997)) (node (lf 16980599003) (lf 7453232280287582666764) (lf 16980599003) (lf 16980599003))) (node (node (lf 103914386186389) (lf 1597620) (lf 103914386186389) (lf 103914386186389)) (node (lf 113812943986823) (lf 100067638165544) (lf 113812943986823) (lf 113812943986823)) (node (lf 7852630117) (lf 1004413778718703654) (lf 7852630117) (lf 7852630117)) (node (lf 2105597) (lf 945837291111743508) (lf 2105597) (lf 2105597))))) (node (node (node (node (lf 548875) (lf 3260681) (lf 828753595465138214) (lf 548875)) (node (lf 270359) (lf 16644595832) (lf 270359) (lf 270359)) (node (lf 58829979639883) (lf 1135019264605519912) (lf 58829979639883) (lf 58829979639883)) (node (lf 16577781927) (lf 1004403883919212594) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3506487) (lf 101160975892536) (lf 1138699)) (node (lf 7046897705) (lf 963849490866044944) (lf 7046897705) (lf 7046897705)) (node (lf 1071978770998051014) (lf 138552290541646) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 1974385) (lf 1004423676739420234) (lf 1974385) (lf 1974385))) (node (node (lf 44531361882121) (lf 3244381) (lf 7248478276) (lf 44531361882121)) (node (lf 134702591025301) (lf 11677319192) (lf 134702591025301) (lf 134702591025301)) (node (lf 66526963769431) (lf 1080977173689270350) (lf 66526963769431) (lf 66526963769431)) (node (lf 16712130803) (lf 765686709349597192) (lf 16712130803) (lf 16712130803))) (node (node (lf 31337759301653) (lf 13087408144) (lf 31337759301653) (lf 31337759301653)) (node (lf 12685107381) (lf 12080873500) (lf 12685107381) (lf 12685107381)) (node (lf 778319) (lf 1004418174752014344) (lf 778319) (lf 778319)) (node (lf 139105067245789) (lf 891789696731480076) (lf 139105067245789) (lf 139105067245789)))) (node (node (node (lf 7158066364012550996100) (lf 3293461) (lf 91265371242534) (lf 7158066364012550996100)) (node (lf 1826959) (lf 1116999922186387510) (lf 1826959) (lf 1826959)) (node (lf 129206509461643) (lf 13423198254) (lf 129206509461643) (lf 129206509461643)) (node (lf 136904835899593) (lf 1004418177973239864) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 13624500363) (lf 3260741) (lf 101162318233656) (lf 13624500363)) (node (lf 1433647) (lf 112159850332176) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 918833291707645998) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 7852679251) (lf 1044950569250971730) (lf 7852679251) (lf 7852679251))) (node (node (lf 1543675923) (lf 3342691) (lf 115454627168336) (lf 1543675923)) (node (lf 135802102669479) (lf 100067638165528) (lf 135802102669479) (lf 135802102669479)) (node (lf 121510733439179) (lf 8855365009061525962828) (lf 121510733439179) (lf 121510733439179)) (node (lf 70926621024345) (lf 909801896486141960) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1946378251) (lf 112163272884248) (lf 1946378251) (lf 1946378251)) (node (lf 2105533) (lf 1008916278163537948) (lf 2105533) (lf 2105533)) (node (lf 1153045214564941984) (lf 1004418175020449804) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 1056831) (lf 9002920912068589207564) (lf 1056831) (lf 1056831)))) (node (node (node (lf 1105927) (lf 3178789) (lf 828755794488393770) (lf 1105927)) (node (lf 1400995) (lf 963882483530252364) (lf 1400995) (lf 1400995)) (node (lf 51132458688525) (lf 16912908412) (lf 51132458688525) (lf 51132458688525)) (node (lf 16040943819) (lf 122608834625604) (lf 16040943819) (lf 16040943819))) (node (node (lf 112710479093899) (lf 3408207) (lf 945859281344397372) (lf 112710479093899)) (node (lf 1071952929991475342) (lf 1008916277358231568) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8929206034056095482002) (lf 927853685504589900) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 2007157) (lf 1098999263142862940) (lf 2007157) (lf 2007157))) (node (node (lf 14161436819) (lf 3482023) (lf 14161436819) (lf 14161436819)) (node (lf 1405189058262794264) (lf 117661166649368) (lf 1405189058262794264) (lf 1405189058262794264)) (node (lf 53332555816989) (lf 8855446074954330406990) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445854497302812360888) (lf 74774039166984) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 15944730714125) (lf 963877533110681628) (lf 15944730714125) (lf 15944730714125)) (node (lf 1459221259480481796) (lf 12214255656) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1892515) (lf 1004423673115541524) (lf 1892515) (lf 1892515)) (node (lf 2023647) (lf 7305712375291212873748) (lf 2023647) (lf 2023647)))) (node (node (node (lf 1122313) (lf 3195179) (lf 828760193340211250) (lf 1122313)) (node (lf 100617059360903) (lf 1135024766928781398) (lf 100617059360903) (lf 100617059360903)) (node (lf 120960038027404) (lf 14631370842) (lf 120960038027404) (lf 120960038027404)) (node (lf 7584211051) (lf 14966161476) (lf 7584211051) (lf 7584211051))) (node (node (lf 5301723147) (lf 3342675) (lf 990902974870536260) (lf 5301723147)) (node (lf 133603213615283) (lf 85764591550488) (lf 133603213615283) (lf 133603213615283)) (node (lf 48934106488855) (lf 8265060179407863906358) (lf 48934106488855) (lf 48934106488855)) (node (lf 16712114405) (lf 666607517010395144) (lf 16712114405) (lf 16712114405))) (node (node (lf 12147990677) (lf 3219847) (lf 12147990677) (lf 12147990677)) (node (lf 138001394393259) (lf 1008923970718318616) (lf 138001394393259) (lf 138001394393259)) (node (lf 139103053766861) (lf 122604673818632) (lf 139103053766861) (lf 139103053766861)) (node (lf 16846250203) (lf 747674511205515276) (lf 16846250203) (lf 16846250203))) (node (node (lf 88521223348365) (lf 1638595) (lf 88521223348365) (lf 88521223348365)) (node (lf 118211393151111) (lf 138550545711144) (lf 118211393151111) (lf 118211393151111)) (node (lf 958565) (lf 1004423674323501094) (lf 958565) (lf 958565)) (node (lf 17248952545) (lf 1098959680724041748) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1204357) (lf 3244301) (lf 828753598149492774) (lf 1204357)) (node (lf 221199) (lf 109964250431534) (lf 221199) (lf 221199)) (node (lf 99739700883462732043010058) (lf 1008923970718318632) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66528037642341) (lf 1004411580500721714) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033271307) (lf 3359035) (lf 1098979471933341752) (lf 5033271307)) (node (lf 1400875) (lf 1134986279256260624) (lf 1400875) (lf 1400875)) (node (lf 8781650092016033906830) (lf 136353804124246) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 62129722695761) (lf 122609103372362) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10035389073414974177288) (lf 3318163) (lf 127550597431364) (lf 10035389073414974177288)) (node (lf 1098981675319574676) (lf 1638424) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1549304248956297302) (lf 1080981571735781462) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 16577880279) (lf 9002812823478508863496) (lf 16577880279) (lf 16577880279))) (node (node (lf 31337759285257) (lf 927831143100301328) (lf 31337759285257) (lf 31337759285257)) (node (lf 139100906021045) (lf 113260167282716) (lf 139100906021045) (lf 139100906021045)) (node (lf 1827023) (lf 74774039224328) (lf 1827023) (lf 1827023)) (node (lf 141304224522429) (lf 76971720081420) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 73733) (lf 3473689) (lf 1098969576328691750) (lf 73733)) (node (lf 2214830097) (lf 1116999922454822970) (lf 2214830097) (lf 2214830097)) (node (lf 8634004080183119200394) (lf 131953073193006) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1080992019110461640) (lf 1099000916973879352) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 42332338626571) (lf 3211591) (lf 891816085010546748) (lf 42332338626571)) (node (lf 11142112669538808283150) (lf 123154966773776) (lf 11142112669538808283150) (lf 11142112669538808283150)) (node (lf 63228026216531) (lf 9150593962542034059310) (lf 63228026216531) (lf 63228026216531)) (node (lf 8255332403) (lf 1098993765584617535) (lf 8255332403) (lf 8255332403))) (node (node (lf 3422740499) (lf 3260777) (lf 7248478288) (lf 3422740499)) (node (lf 1107986675685277862) (lf 117659824472088) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 121510733373595) (lf 9150548943038434689100) (lf 121510733373595) (lf 121510733373595)) (node (lf 113643749955258445950812216) (lf 1044909887320522760) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 6107389979) (lf 119859854393368) (lf 6107389979) (lf 6107389979)) (node (lf 140750106329248) (lf 8265060165114212745244) (lf 140750106329248) (lf 140750106329248)) (node (lf 876647) (lf 76973062479884) (lf 876647) (lf 876647)) (node (lf 974943) (lf 76973062357004) (lf 974943) (lf 974943)))) (node (node (node (lf 4764917767) (lf 3309861) (lf 828755797172748330) (lf 4764917767)) (node (lf 160535408869380) (lf 1117004870861127756) (lf 160535408869380) (lf 160535408869380)) (node (lf 44535388872717) (lf 117659958689846) (lf 44535388872717) (lf 44535388872717)) (node (lf 15772246187) (lf 6375997508) (lf 15772246187) (lf 15772246187))) (node (node (lf 112710479093893) (lf 3539279) (lf 103361341423676) (lf 112710479093893)) (node (lf 1974417) (lf 8265060158517142978576) (lf 1974417) (lf 1974417)) (node (lf 16443482261) (lf 1080976072835465292) (lf 16443482261) (lf 16443482261)) (node (lf 13724936103172250681444) (lf 1099005860212703327) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 15944596496389) (lf 3195253) (lf 15944596496389) (lf 15944596496389)) (node (lf 16711622837) (lf 138551887888408) (lf 16711622837) (lf 16711622837)) (node (lf 68725987057741) (lf 8265123247394833252438) (lf 68725987057741) (lf 68725987057741)) (node (lf 1153058410180968632) (lf 9003056017858387312648) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 51129237020685) (lf 548904) (lf 51129237020685) (lf 51129237020685)) (node (lf 47834057990151) (lf 13825065000) (lf 47834057990151) (lf 47834057990151)) (node (lf 1990851) (lf 1098959680724262932) (lf 1990851) (lf 1990851)) (node (lf 8658067569) (lf 828743702544842772) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 79790579942186610048679940) (lf 3359023) (lf 97862441009202) (lf 79790579942186610048679940)) (node (lf 819750800901554310) (lf 1080987068958376032) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 14765629580) (lf 16913072252) (lf 14765629580) (lf 14765629580)) (node (lf 7449927727) (lf 122608834707526) (lf 7449927727) (lf 7449927727))) (node (node (lf 9731956875) (lf 3490135) (lf 115454224498756) (lf 9731956875)) (node (lf 8929061901273753084066) (lf 963856087935844376) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 103366625961301253300994070) (lf 8855401025763917086774) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 139104664461493) (lf 6567788562548890320904) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1677910035) (lf 3441021) (lf 1677910035) (lf 1677910035)) (node (lf 138001260044443) (lf 1135026961187029016) (lf 138001260044443) (lf 138001260044443)) (node (lf 15101304989) (lf 122610311200831) (lf 15101304989) (lf 15101304989)) (node (lf 2072701) (lf 801717704855011340) (lf 2072701) (lf 2072701))) (node (node (lf 121506840682637) (lf 13825761358) (lf 121506840682637) (lf 121506840682637)) (node (lf 8486466157489704943750) (lf 109963645501480) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 1098969576328912934) (lf 1892455) (lf 1892455)) (node (lf 3187075) (lf 1098959680724140052) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1204359) (lf 3440913) (lf 8117414160427787976742) (lf 1204359)) (node (lf 1319063) (lf 1116999921649516590) (lf 1319063) (lf 1319063)) (node (lf 120410416455883) (lf 1135026961187029032) (lf 120410416455883) (lf 120410416455883)) (node (lf 13282196226605860044900) (lf 1044957721042681906) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 9597722763) (lf 3244349) (lf 909828287046959160) (lf 9597722763)) (node (lf 1342130966965346314) (lf 927820693310341136) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 62128917192783) (lf 136354072559706) (lf 62128917192783) (lf 62128917192783)) (node (lf 13577380161132323242064) (lf 14965997648) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 9731956877) (lf 3473761) (lf 108857557385286) (lf 9731956877)) (node (lf 65424767508531) (lf 15033171992) (lf 65424767508531) (lf 65424767508531)) (node (lf 1794139) (lf 1135026966287581274) (lf 1794139) (lf 1794139)) (node (lf 16577650871) (lf 8560117987306438590472) (lf 16577650871) (lf 16577650871))) (node (node (lf 48932092846089) (lf 1335320) (lf 48932092846089) (lf 48932092846089)) (node (lf 16980091037) (lf 131951865233436) (lf 16980091037) (lf 16980091037)) (node (lf 106390194929471084095537232) (lf 1004384090159480844) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513900345000124) (lf 1098955282677530636) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 4630618117) (lf 3490077) (lf 1044926379995037734) (lf 4630618117)) (node (lf 6509830161) (lf 117661167542358) (lf 6509830161) (lf 6509830161)) (node (lf 44535388921925) (lf 1638580) (lf 44535388921925) (lf 44535388921925)) (node (lf 1925227) (lf 1004411581171810364) (lf 1925227) (lf 1925227))) (node (node (lf 42333143965709) (lf 3342663) (lf 1044938474622844988) (lf 42333143965709)) (node (lf 11745452199) (lf 109963243552784) (lf 11745452199) (lf 11745452199)) (node (lf 12470512451469747699730) (lf 1080966177230815290) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16443662547) (lf 127558314950744) (lf 16443662547) (lf 16443662547))) (node (node (lf 10134659219) (lf 3244397) (lf 134148204101712) (lf 10134659219)) (node (lf 1515577) (lf 138550545711128) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029675210) (lf 9298140910026889052236) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 136905775554793) (lf 909801898767892488) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 14698127515) (lf 136352529055768) (lf 14698127515) (lf 14698127515)) (node (lf 614467) (lf 9150548916650155622428) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 1004396185324437524) (lf 1892581) (lf 1892581)) (node (lf 2105595) (lf 1044912086343942156) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11208302727) (lf 3260711) (lf 93464394498090) (lf 11208302727)) (node (lf 30239724216359) (lf 1008919579315667022) (lf 30239724216359) (lf 30239724216359)) (node (lf 59929625468997) (lf 13423296570) (lf 59929625468997) (lf 59929625468997)) (node (lf 68727060930637) (lf 122609640030276) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 918820095555379338) (lf 3260753) (lf 108857020432452) (lf 918820095555379338)) (node (lf 1378133375436873746) (lf 8855364976076177129488) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 16376283284) (lf 1080977172347093070) (lf 16376283284) (lf 16376283284)) (node (lf 1675407239156768868) (lf 5460866824533992112136) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 1243006692703223812) (lf 3252619) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 67624059232299) (lf 1008918473160097816) (lf 67624059232299) (lf 67624059232299)) (node (lf 12839492374438441861196) (lf 9150666042126304673878) (lf 12839492374438441861196) (lf 12839492374438441861196)) (node (lf 8255332443) (lf 6567788564747913576460) (lf 8255332443) (lf 8255332443))) (node (node (lf 85837127537679366701088780) (lf 117660831105064) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 12027736546106338197510) (lf 16107044904) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 7315726437) (lf 91264029024294) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 846758099712180244) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 110510650499207) (lf 3522863) (lf 9002920932959310135346) (lf 110510650499207)) (node (lf 8486322024707295297670) (lf 1117024662070427760) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 61028331806791) (lf 123158993305676) (lf 61028331806791) (lf 61028331806791)) (node (lf 16175194319) (lf 1044957722384859206) (lf 16175194319) (lf 16175194319))) (node (node (lf 11745222795) (lf 3293529) (lf 7248412740) (lf 11745222795)) (node (lf 103916265447603) (lf 1134992876326060056) (lf 103916265447603) (lf 103916265447603)) (node (lf 118211661586583) (lf 927853686846767180) (lf 118211661586583) (lf 118211661586583)) (node (lf 2023543) (lf 747672310303211528) (lf 2023543) (lf 2023543))) (node (node (lf 3691175955) (lf 3383707) (lf 3691175955) (lf 3691175955)) (node (lf 1126003273486385306) (lf 1117024657037197336) (lf 1126003273486385306) (lf 1126003273486385306)) (node (lf 14832738461) (lf 1004400582565707784) (lf 14832738461) (lf 14832738461)) (node (lf 68727329366109) (lf 828739302619283468) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 121508719730829) (lf 14631067738) (lf 121508719730829) (lf 121508719730829)) (node (lf 127556839325832) (lf 123158724870184) (lf 127556839325832) (lf 127556839325832)) (node (lf 6912794663) (lf 1004406082405629994) (lf 6912794663) (lf 6912794663)) (node (lf 3260675) (lf 6936741474914936373286) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 90119) (lf 3350935) (lf 7453286337776762372134) (lf 90119)) (node (lf 8117414155484147122316) (lf 16107044931) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 50033081294923) (lf 1008918473160097832) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911047) (lf 1004423674591936554) (lf 16040911047) (lf 16040911047))) (node (node (lf 109960357789828) (lf 3359031) (lf 909828284765208632) (lf 109960357789828)) (node (lf 57728185999399) (lf 819734300642705424) (lf 57728185999399) (lf 57728185999399)) (node (lf 131405532717255) (lf 123159127523406) (lf 131405532717255) (lf 131405532717255)) (node (lf 16040911023) (lf 122609103142986) (lf 16040911023) (lf 16040911023))) (node (node (lf 7600842263877932630150) (lf 3490139) (lf 1098993765584617540) (lf 7600842263877932630150)) (node (lf 134702322573461) (lf 117653515862040) (lf 134702322573461) (lf 134702322573461)) (node (lf 1108007568553951382) (lf 963883583377424462) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 7986896951) (lf 9002758780282980319240) (lf 7986896951) (lf 7986896951))) (node (node (lf 14429642887) (lf 3539327) (lf 14429642887) (lf 14429642887)) (node (lf 173731159187514) (lf 1116978477548240924) (lf 173731159187514) (lf 173731159187514)) (node (lf 794719) (lf 1004411577682149384) (lf 794719) (lf 794719)) (node (lf 114852675792889672658419772) (lf 846753701128798220) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597579) (lf 3178773) (lf 909818389160558630) (lf 1597579)) (node (lf 1826971) (lf 963877534855512118) (lf 1826971) (lf 1826971)) (node (lf 129206375243915) (lf 1135043453861691432) (lf 129206375243915) (lf 129206375243915)) (node (lf 136904835915977) (lf 1004413779926663224) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 13624270987) (lf 3178821) (lf 101162318168120) (lf 13624270987)) (node (lf 1053937981793255562) (lf 100065222246416) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 62127843418129) (lf 136355548954736) (lf 62127843418129) (lf 62127843418129)) (node (lf 140753663541480) (lf 134155384815696) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10805715081) (lf 3195235) (lf 111057922883658) (lf 10805715081)) (node (lf 101717107957911) (lf 1008901980485435416) (lf 101717107957911) (lf 101717107957911)) (node (lf 104575551798932480008470554) (lf 7896134317226884448332) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 66528306077785) (lf 8117414143935113560072) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 84628054252200188107210760) (lf 107214597963800) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 516143) (lf 1080962877085319196) (lf 516143) (lf 516143)) (node (lf 140752589668572) (lf 122604942295052) (lf 140752589668572) (lf 140752589668572)) (node (lf 1056887) (lf 909804096448970764) (lf 1056887) (lf 1056887)))) (node (node (node (lf 10000343173) (lf 3473695) (lf 1044926380263669798) (lf 10000343173)) (node (lf 15100813457) (lf 136352865214584) (lf 15100813457) (lf 15100813457)) (node (lf 59928551710789) (lf 15033860192) (lf 59928551710789) (lf 59928551710789)) (node (lf 7449960523) (lf 122608163848252) (lf 7449960523) (lf 7449960523))) (node (node (lf 9887797112474236461060) (lf 3342667) (lf 9002902924058358759484) (lf 9887797112474236461060)) (node (lf 16040452239) (lf 918844284810657808) (lf 16040452239) (lf 16040452239)) (node (lf 16309248211) (lf 123158725558368) (lf 16309248211) (lf 16309248211)) (node (lf 16846315699) (lf 1044957723861254236) (lf 16846315699) (lf 16846315699))) (node (node (lf 14161207443) (lf 3375473) (lf 14161207443) (lf 14161207443)) (node (lf 1405189058262908968) (lf 1116992771199516696) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1810525) (lf 8265105228598277226574) (lf 1810525) (lf 1810525)) (node (lf 136905641238713) (lf 1098953083654373384) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 14698373275) (lf 878301993364799516) (lf 14698373275) (lf 14698373275)) (node (lf 1459221259950268482) (lf 9298275991627431346204) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 1925351) (lf 1004413777510744084) (lf 1925351) (lf 1925351)) (node (lf 2056431) (lf 747678906567671828) (lf 2056431) (lf 2056431)))) (node (node (node (lf 13355901063) (lf 3457321) (lf 1044928579018358826) (lf 13355901063)) (node (lf 10847144912193109426215) (lf 1008923977362178134) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 100344827939109294114947084) (lf 13691846732) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 13429788191944845590604) (lf 127550328922180) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1140973575) (lf 3227987) (lf 111056043720772) (lf 1140973575)) (node (lf 100617462112403) (lf 8855446040869469945872) (lf 100617462112403) (lf 100617462112403)) (node (lf 65426915254355) (lf 1135030263480287328) (lf 65426915254355) (lf 65426915254355)) (node (lf 16443662517) (lf 8559919828922833928200) (lf 16443662517) (lf 16443662517))) (node (node (lf 12147925139) (lf 3506553) (lf 12147925139) (lf 12147925139)) (node (lf 103916399648923) (lf 1080977167783411736) (lf 103916399648923) (lf 103916399648923)) (node (lf 14832853197) (lf 9298240000213807661152) (lf 14832853197) (lf 14832853197)) (node (lf 16980598971) (lf 747674509326467084) (lf 16980598971) (lf 16980598971))) (node (node (lf 121506572230805) (lf 12215148598) (lf 121506572230805) (lf 121506572230805)) (node (lf 127008023060679) (lf 13423247400) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693637) (lf 122606687223846) (lf 7315693637) (lf 7315693637)) (node (lf 17249018097) (lf 81369766592532) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 9518817189505810874372) (lf 3293449) (lf 828753596270444582) (lf 9518817189505810874372)) (node (lf 270351) (lf 16912769148) (lf 270351) (lf 270351)) (node (lf 50033081278475) (lf 1008919572671741992) (lf 50033081278475) (lf 50033081278475)) (node (lf 15503777959) (lf 1004406082942500914) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3522871) (lf 990893079265837112) (lf 1006739467)) (node (lf 7046766601) (lf 1008885487810838544) (lf 7046766601) (lf 7046766601)) (node (lf 999912930287337614) (lf 119861129461846) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 62129856946281) (lf 1044946171204460618) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 44532435656717) (lf 3277149) (lf 134148203937860) (lf 44532435656717)) (node (lf 134702859460757) (lf 1474584) (lf 134702859460757) (lf 134702859460757)) (node (lf 53332287348761) (lf 1117005970708299854) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130791) (lf 801715505026449416) (lf 16712130791) (lf 16712130791))) (node (node (lf 48929945346069) (lf 878301992559493136) (lf 48929945346069) (lf 48929945346069)) (node (lf 12685107357) (lf 100066027552796) (lf 12685107357) (lf 12685107357)) (node (lf 1843423) (lf 122604674023432) (lf 1843423) (lf 1843423)) (node (lf 139105067245757) (lf 909804095509397516) (lf 139105067245757) (lf 139105067245757)))) (node (node (node (lf 1089541) (lf 3326229) (lf 990883183661187110) (lf 1089541)) (node (lf 999887088542466190) (lf 1135014320695902262) (lf 999887088542466190) (lf 999887088542466190)) (node (lf 129207314768011) (lf 112161863598126) (lf 129207314768011) (lf 129207314768011)) (node (lf 136905372803273) (lf 122607895248952) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7453250302387237781643) (lf 3293509) (lf 990893080339775544) (lf 7453250302387237781643)) (node (lf 61026049810471) (lf 113259361976336) (lf 61026049810471) (lf 61026049810471)) (node (lf 12396716465226540220432) (lf 8265069182209072152622) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 7852679219) (lf 1044957723190165586) (lf 7852679219) (lf 7852679219))) (node (node (lf 1812111379) (lf 3178857) (lf 115455969345616) (lf 1812111379)) (node (lf 135802102669463) (lf 13423247384) (lf 135802102669463) (lf 135802102669463)) (node (lf 138003542139091) (lf 9150512914241415659596) (lf 138003542139091) (lf 138003542139091)) (node (lf 66527500640313) (lf 74772159954952) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 3959660571) (lf 113262784528408) (lf 3959660571) (lf 3959660571)) (node (lf 1515681) (lf 1117002669220626460) (lf 1515681) (lf 1515681)) (node (lf 140752589668512) (lf 122604942458892) (lf 140752589668512) (lf 140752589668512)) (node (lf 1007735) (lf 76971720179724) (lf 1007735) (lf 1007735)))) (node (node (node (lf 1006706695) (lf 3195173) (lf 828755795293700138) (lf 1006706695)) (node (lf 1466531) (lf 981896882039767116) (lf 1466531) (lf 1466531)) (node (lf 59928551710733) (lf 13423263798) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040943787) (lf 111057050353732) (lf 16040943787) (lf 16040943787))) (node (node (lf 86321394720901) (lf 3440975) (lf 103359999246396) (lf 86321394720901)) (node (lf 1433745) (lf 1080973871396290576) (lf 1433745) (lf 1433745)) (node (lf 16443482323) (lf 963882482523619404) (lf 16443482323) (lf 16443482323)) (node (lf 68727597867123) (lf 1099000919389798492) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 7748434236364146507923) (lf 3506545) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12416639157) (lf 119860189937688) (lf 12416639157) (lf 12416639157)) (node (lf 68725718605901) (lf 9150593980134220103758) (lf 68725718605901) (lf 68725718605901)) (node (lf 1153058410315284664) (lf 1098953083654438920) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 33537051025421) (lf 1008913529384468508) (lf 33537051025421) (lf 33537051025421)) (node (lf 11953940561512599404548) (lf 12482723880) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1990891) (lf 1044957719029415956) (lf 1990891) (lf 1990891)) (node (lf 1958111) (lf 7748434233061047418900) (lf 1958111) (lf 1958111)))) (node (node (node (lf 22541129293831) (lf 3244331) (lf 891810587452407858) (lf 22541129293831)) (node (lf 127005875364007) (lf 1008926174237950042) (lf 127005875364007) (lf 127005875364007)) (node (lf 13758972044) (lf 15034024032) (lf 13758972044) (lf 13758972044)) (node (lf 7584211047) (lf 134148203995204) (lf 7584211047) (lf 7584211047))) (node (node (lf 3154239495) (lf 3359063) (lf 1044946171204288580) (lf 3154239495)) (node (lf 133603213631667) (lf 10469212184) (lf 133603213631667) (lf 133603213631667)) (node (lf 65426781003847) (lf 8855355989767643299894) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905641205941) (lf 666607517547266056) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 12147925125) (lf 3375485) (lf 12147925125) (lf 12147925125)) (node (lf 102816351084699) (lf 1080981565829988376) (lf 102816351084699) (lf 102816351084699)) (node (lf 139103053766813) (lf 122606687084582) (lf 139103053766813) (lf 139103053766813)) (node (lf 16846250171) (lf 765688907835981836) (lf 16846250171) (lf 16846250171))) (node (node (lf 103914654638229) (lf 13691543628) (lf 103914654638229) (lf 103914654638229)) (node (lf 8486466157489772093634) (lf 109963377033256) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 827461) (lf 1044926379995160614) (lf 827461) (lf 827461)) (node (lf 2105585) (lf 81369766690836) (lf 2105585) (lf 2105585))))) (node (node (node (node (lf 1335429) (lf 3293453) (lf 846767993974652966) (lf 1335429)) (node (lf 188431) (lf 918841538044854318) (lf 188431) (lf 188431)) (node (lf 99740291179273090748661770) (lf 1117010363385823272) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 62129454227497) (lf 1004418177570586674) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 2885804043) (lf 3506491) (lf 891813887195267128) (lf 2885804043)) (node (lf 58827831894059) (lf 85771570872336) (lf 58827831894059) (lf 58827831894059)) (node (lf 53331750412365) (lf 138552827412566) (lf 53331750412365) (lf 53331750412365)) (node (lf 70926084186193) (lf 1098989367538212938) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 10035389081661512728588) (lf 3375457) (lf 1099005860212703300) (lf 10035389081661512728588)) (node (lf 1098981675520925844) (lf 13690830872) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1549291054346977304) (lf 1117010368754810966) (lf 1549291054346977304) (lf 1549291054346977304)) (node (lf 16577880247) (lf 828737102790721544) (lf 16577880247) (lf 16577880247))) (node (node (lf 48929945329673) (lf 1008895936393117712) (lf 48929945329673) (lf 48929945329673)) (node (lf 139100906021021) (lf 117658213859356) (lf 139100906021021) (lf 139100906021021)) (node (lf 1843297) (lf 122604674187272) (lf 1843297) (lf 1843297)) (node (lf 139104664395965) (lf 990868890010025996) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630585349) (lf 3490073) (lf 891803991053746214) (lf 4630585349)) (node (lf 6509830173) (lf 112163609403468) (lf 6509830173) (lf 6509830173)) (node (lf 8634058123378647646346) (lf 136351119769646) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 1117020816129425608) (lf 103360468910140) (lf 1117020816129425608) (lf 1117020816129425608))) (node (node (lf 42333143932939) (lf 3227975) (lf 103359462277180) (lf 42333143932939)) (node (lf 11142328850567594852390) (lf 131951059927056) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618214931) (lf 918834391621926966) (lf 50033618214931) (lf 50033618214931)) (node (lf 7718199347) (lf 1098993765584724050) (lf 7718199347) (lf 7718199347))) (node (node (lf 5570256915) (lf 3309929) (lf 134148203937872) (lf 5570256915)) (node (lf 1107986675685277846) (lf 119858847760408) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 138003407855819) (lf 9298122895628379537484) (lf 138003407855819) (lf 138003407855819)) (node (lf 113643491687329514818043960) (lf 74774039003144) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 10537361555) (lf 123156241842200) (lf 10537361555) (lf 10537361555)) (node (lf 1597507) (lf 9298077833243826683932) (lf 1597507) (lf 1597507)) (node (lf 942183) (lf 122604942622732) (lf 942183) (lf 942183)) (node (lf 909407) (lf 1098955282677628940) (lf 909407) (lf 909407)))) (node (node (node (lf 4765048839) (lf 3326245) (lf 846770192997908522) (lf 4765048839)) (node (lf 160535408869380) (lf 1135019269370642508) (lf 160535408869380) (lf 160535408869380)) (node (lf 59929625501773) (lf 123157516910646) (lf 59929625501773) (lf 59929625501773)) (node (lf 1126030764498567338) (lf 14965932100) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 702640716170477700) (lf 3178833) (lf 990895278289256508) (lf 702640716170477700)) (node (lf 16107552912) (lf 8855355968876922372112) (lf 16107552912) (lf 16107552912)) (node (lf 16376365266) (lf 1135019268364009548) (lf 16376365266) (lf 16376365266)) (node (lf 1675407239156768882) (lf 1099005867393450088) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 10182728842672787832836) (lf 3277173) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 136351858475188) (lf 927853678659469336) (lf 136351858475188) (lf 136351858475188)) (node (lf 53332555702301) (lf 9150566962934502342742) (lf 53332555702301) (lf 53332555702301)) (node (lf 2056315) (lf 666609715228344332) (lf 2056315) (lf 2056315))) (node (node (lf 51131384569877) (lf 1597480) (lf 51131384569877) (lf 51131384569877)) (node (lf 56630687883271) (lf 14362001448) (lf 56630687883271) (lf 56630687883271)) (node (lf 1990819) (lf 1004400584578973734) (lf 1990819) (lf 1990819)) (node (lf 8658067553) (lf 846758098370002964) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 9739988966106397196292) (lf 3440943) (lf 1044932977064706098) (lf 9739988966106397196292)) (node (lf 1035927981531652258) (lf 1117015863829921888) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1695823) (lf 113263388508236) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 1004418178912763974) (lf 7449731119) (lf 7449731119))) (node (node (lf 9731956871) (lf 3178841) (lf 5906235460) (lf 9731956871)) (node (lf 8929043885775664726162) (lf 981870486713761816) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 103367511432038939215151126) (lf 9150593966940080570422) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16980549813) (lf 6789149491433807593480) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910023) (lf 3506557) (lf 1677910023) (lf 1677910023)) (node (lf 846779546229620890) (lf 1080987063388209176) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 123709890863261) (lf 127558314950719) (lf 123709890863261) (lf 123709890863261)) (node (lf 68727732084845) (lf 9002812825677532119052) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 103914386137229) (lf 13826023502) (lf 103914386137229) (lf 103914386137229)) (node (lf 128106595147913) (lf 112163608428584) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047274567) (lf 1099000915765919782) (lf 7047274567) (lf 7047274567)) (node (lf 3195139) (lf 990873288056700948) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1335431) (lf 3457297) (lf 8560136018197622521894) (lf 1335431)) (node (lf 1319055) (lf 112163273736268) (lf 1319055) (lf 1319055)) (node (lf 129206509478091) (lf 1080987063388209192) (lf 129206509478091) (lf 129206509478091)) (node (lf 13282160193960349040680) (lf 122607492759602) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 10403029131) (lf 3277117) (lf 945857082321141816) (lf 10403029131)) (node (lf 10994736881380318601226) (lf 1008885487810969616) (lf 10994736881380318601226) (lf 10994736881380318601226)) (node (lf 53331750412305) (lf 138553095848026) (lf 53331750412305) (lf 53331750412305)) (node (lf 13577380161132323209296) (lf 122610311200848) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9731956873) (lf 3490145) (lf 111056580640842) (lf 9731956873)) (node (lf 93694038668630720082395158) (lf 16107044888) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 51133398278219) (lf 1080987069293920352) (lf 51133398278219) (lf 51133398278219)) (node (lf 9150697582724241866934) (lf 828737105475076104) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 84626873552489231146975240) (lf 548888) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 139100905971869) (lf 136349911810076) (lf 139100905971869) (lf 139100905971869)) (node (lf 106389051217826615441096736) (lf 1004393985764278284) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1153060609606779068) (lf 7453376395475658784780) (lf 1153060609606779068) (lf 1153060609606779068)))) (node (node (node (lf 172037) (lf 3522845) (lf 91266713518118) (lf 172037)) (node (lf 10805813393) (lf 119860190797914) (lf 10805813393) (lf 10805813393)) (node (lf 51132727140427) (lf 13691682892) (lf 51132727140427) (lf 51132727140427)) (node (lf 7449976939) (lf 1004413780195098684) (lf 7449976939) (lf 7449976939))) (node (node (lf 81000833945388945089052676) (lf 3162443) (lf 103361341325372) (lf 81000833945388945089052676)) (node (lf 11745452175) (lf 918833289694380048) (lf 11745452175) (lf 11745452175)) (node (lf 12470512453668770955282) (lf 112163609280588) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16443662515) (lf 7248535640) (lf 16443662515) (lf 16443662515))) (node (node (lf 10403094675) (lf 3260781) (lf 127550597431384) (lf 10403094675)) (node (lf 31339772715033) (lf 918834384642424856) (lf 31339772715033) (lf 31339772715033)) (node (lf 8191345281055680184474) (lf 8855446073854818779212) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 136905775554745) (lf 74772696924168) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 12550627475) (lf 138551552344088) (lf 12550627475) (lf 12550627475)) (node (lf 680003) (lf 9298122869240100470812) (lf 680003) (lf 680003)) (node (lf 1925349) (lf 1004403881905946644) (lf 1925349) (lf 1925349)) (node (lf 2105591) (lf 76973062422540) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13355786375) (lf 3309863) (lf 1044928579018194986) (lf 13355786375)) (node (lf 25841275035655) (lf 1080977173353726030) (lf 25841275035655) (lf 25841275035655)) (node (lf 51132458639373) (lf 112162668904506) (lf 51132458639373) (lf 51132458639373)) (node (lf 110016824881924623630630988) (lf 6376063044) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 918820095354028164) (lf 3293521) (lf 945864778902454340) (lf 918820095354028164)) (node (lf 1378164162030911539) (lf 9150512881256066826256) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 134155184259220) (lf 1008923976355545174) (lf 134155184259220) (lf 134155184259220)) (node (lf 16712114419) (lf 6936606350433440595976) (lf 16712114419) (lf 16712114419))) (node (node (lf 1243008891726479364) (lf 3375481) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 67623924949035) (lf 1080976068271767576) (lf 67623924949035) (lf 67623924949035)) (node (lf 105181121531399715726917660) (lf 9298239994716249522262) (lf 105181121531399715726917660) (lf 105181121531399715726917660)) (node (lf 8255135803) (lf 6789149493632830849036) (lf 8255135803) (lf 8255135803))) (node (node (lf 85837127663781805736280084) (lf 11678277678) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12027736550504384708614) (lf 16643981352) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 7852597349) (lf 91265841004582) (lf 7852597349) (lf 7852597349)) (node (lf 17249050873) (lf 846758101054357524) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 110510650499205) (lf 3162419) (lf 97862441107506) (lf 110510650499205)) (node (lf 3825541159) (lf 1135043458626453624) (lf 3825541159) (lf 3825541159)) (node (lf 61028197556295) (lf 131955086458956) (lf 61028197556295) (lf 61028197556295)) (node (lf 16175194287) (lf 108858899685446) (lf 16175194287) (lf 16175194287))) (node (node (lf 13892706443) (lf 3342681) (lf 134148203872324) (lf 13892706443)) (node (lf 101716973740181) (lf 327704) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804116164759) (lf 963882483865796684) (lf 135804116164759) (lf 135804116164759)) (node (lf 8121147495) (lf 747672310840082440) (lf 8121147495) (lf 8121147495))) (node (node (lf 5838921751) (lf 3408255) (lf 5838921751) (lf 5838921751)) (node (lf 1126002723126591642) (lf 10469310492) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 16980353181) (lf 1004403881100640264) (lf 16980353181) (lf 16980353181)) (node (lf 68727329366077) (lf 8560117989505461846028) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 6936696433977169445004) (lf 15033720928) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 127556839325832) (lf 136352864600104) (lf 127556839325832) (lf 127556839325832)) (node (lf 16040927463) (lf 93464864260138) (lf 16040927463) (lf 16040927463)) (node (lf 3285391) (lf 765703200681836582) (lf 3285391) (lf 3285391)))))))
set_option maxRecDepth 524288 in
private def p33113 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4a9e48d883392c620ca952d15704f618141ff42798c1e09e2421c84304314a8e099927aa54317c4319929f8b921bea432c96310c923d649088f49113258c444529d8db20f344578958a53704c493d5299857e0294153486390ea218a94bc0690c1e0fd294ac10101fa00b21e6c3b907992b462518ad0a527127464552918eca15bc3ce528f835e077a946c2371246077c41fc8a5107d4a2e3b38378a5130a841bc45a58b0e1692943c6050c6d3da67e4901b03a63da2942c67b0cf21762941c91b12c3258c4b052818c0a18ca93fc05d24fb011c0404fad888e11847d6527b877201040ae923f079949e61e284dca4ef0f0c32a85d8a4eb012404552738c0a0b443194873914621ca938c01900420202937c01d010149b63e0879ea4d7017413d52698c1a18243e852678ece0dea8f2c7e123c949963f283b4901f245440752638496181413b526181d20aea92fc1bb0409497632a80ad0551496e2f08620a4b31a1c34185d8a4af139428c525581260a722d7c7ed0b5d494e288850f1a413ea67d492531f2e111c7e052539f52494c2228f9aa4a7112c7d4cfab1f5211747c752518f8a1ef43a9524f8faa1e22926c44d0892444a925c03d0795492604d829ca48f1af426c486b88c2179c32283b9012600f443548af922a22ba922c133007e4694921d19902b920b648a882ca4831a9435187d091d317b447488e3128a25ac429895304ae0d1436c523f916220be451882ea47b171c2e48772a47716fc2e08772a2af183c8ab42718f8e09c416652398fe209241da52378fca1e7a91ac673074e03a415c494992e225cc4a452338b0e1f7425485a2a4630ee422983cb8bce0f2a917c5e5006a0962916c5e50efe199a915c5e90c8a024c8e1829b245345cc4265227878216542c983f4a44b1fc490f52238e821d243e8522181360a6a43fc96b10fd487e2c782490b5d487607d8128a4370a2c140900ca43317b42f49118a42f485c87e85eb2279485e2f285e721fd48560a684cc86430e94190480b901622a2909c037079548461e08063020a0fd213cc24b00d20b1413c520f864a455a178c02d22ba0bc419b520da1ee11847d7520b814610ca904c1bd037210ca903c59322be00b40db822e95a312a424e8ad090eb25f443a52058b0e168c0ee8919107725cc41d52038fba161c33884850d3e45e68bc88ca8ec31d8c3b085d8a403153463d40e18c9a1a2a06ec0dd002603828ffc24b04f147f60518434a2af092c8ab4fa39f4643f48fa90e69f473e8c22484471f693e8e89184611f4547ee2f887470c6547e63b2856f0f3d47de0d8852aa3eb113c2238f90a3e719cc34f51f18ce6097415d44918b2a041424851ef814610da8f6cf2f1e8a118477251eba3d643f422f8fb4a3d711742318f90a2733ec489c846121f1247e490891ea3d30a0481451e78ede479633c87d08b57163c2ba85aaa3c716443b887d0a3c3189c3a542098d92053417b4207840e086c10451df8262057a8eec5e304ad476e2fe805707bd476614091d784aa475603c91b3909e202e4b6880a90b342b48d9908c8feb1fd442c8268a3a712cc26b51d182120b5a3aac7670fa11d463aa87bf0ea1473e3f08798a39b46d442851cb91de25f441851c9851e095249ec77d08c6199a3fdc8ab0d2a1fec49e8662878f0ee41e351c78b7624e44b58924a38b1df436d51c3807609628e0c6430cc546fe022812301b50f3e1dc83cea37b191433151bb81ae078c0f6822ea3730f2c33391b7915646d64ae893c824307cc09080d6a3631dfc36d4803a15a200c84680432361200e42a8803115e423402183b90bb60f3c8d9c45321411ffe3ff89570db521ae14e886b0fea229c1e751b18bb609628d7c71d03120cda45fc8bf12d6229a8d6c1d5018946ae45f896b109946a601e85ef04a9469e099815ea34b17b412c51a38e3a062428351a1846e08642d0884112fa245a8cfc3bf0d5a04cc25f519d84b2466e0af919990a620ae4a2882aa32f086448189731085465639e87430fa1464e0bd8701034e1ce48c8c8371242259a8c7c3a502f21c0c1918739110e25f44af518d8eca1502045c0a101ad02260458011011119a62c785ae8ccb19a42d88664a31704f40b851898c86112c33351878ede0de28c2c5b50c3d460e05082bd054d04fe0b88023027a049406b413d827e04f411744918d1212423d1c5950d1212523d0c7a10f7a1e8a8c0c06700594546127830722a145fe35782e090c316542484807900e21828bec85f1177245445d517b8f761a7c4bd917992fa251a8bbc96b117d22ce3fa88b2a2eb17e4134517392d621aa8b8c8b5118145be000916d8c8a0a6a8b5c7ff11d124c62fb83dc8ff31fe449848838ffe220a45ac7f91169216e4b6885aa2d31f6439a516792d62162440c88110df25744374005800a000c25e51658476161c25280730b46458e08d9161923a207e4a6881ea2bf060c0c3802ca2bb06140c0802ca2b71d940de8540a2b303a408c515780d209ea8aac591083a12428a9c2ff02820bda8a8c1410d7e0bda6a0c21d0446081269acb611a82143c69a514f837206f421b514da29a42742309086a29b113c2249092a297087c112820485df092c2e482ef04f9452668084a9158d451e68f84a5159d451625184991a15450e0308065045d0f261dc83c89dbb00d401f803b1db9) (ReplayFast.packedGroup 6 0x21129aac90311994d4e0db816504054d462d292a703514d3e3df87c50f3d4a4694884d304054d3638a87d0a697101c9a4c67709051b0e36187d0a68f19dc15c53458482497a9a1c62126831fe4427533f923e169299ec76f06f94cee074867312a14ce611a9337262f0e0c98b53378ab21f5c2d151f3923a252c40f891710ea03a433991f312da0a2408c43638eb60d8a99ac7ed0b5915e63f18578a6671fe44095331a5ae1a72997c5a5254e069a996c0d502d60802995c7f912754ca642b88b0a64f45842d2532590ea206a991c75f080e14aa990d15d06714c7e0798484a63b1dc42a2531b8982151298cc70b02fe13e298bc75b035e0e8c2ac87d7046e161c48b8919112a20ec4ab836306c2077c0f0878b0f12471404986450d5e04c405e8663127245cc43f884b05360b843848675124d4b8e33892e2a62b012406c5313838e150a4bcc83f12f14c463718798a61f06d4295530d8afa11d2985c605260d4c2620e846aa60f01748ff53058c0a47fa981c17b034d487e3f6921ea60315dc97fc2430b514bf61128128a5f706c42a992f98eb214aa97bc5470b514bd612185750b514bce2f492b125e3473433352ef87a20fea976c24725d715c42d652e9883a4b9e0e387710a854b961f0848e8d430f8424987cb0a111a6e35087a90d354b5612386688af315e496a52e381d6120a970c81f02314b7e2f88636a5bb028c06f52db8fe6229a96cc15104014b5e4a785a4a5ab090c2d652d3a54a0212968c6710d3d4b3e2d1894f923e253a966c8cb10354b2e33b82baa593181493552c782324b16411869ea58745ac45652c18eb214a295fc95712314af691992bba2c2046295cc927122d4ade4028916a54b016402d822ea4c3200442351638952458c919524d843224aa4a8c1170d3a208e4118950a49719f42495221808a035c909c01b010148162f5929ca40719f435351f787c214228fac75912b947ae0758118a3cb1f5c8f0c5590b41226644c8922a3b3053436482f8a38b1e242f2878a827f012409f51bb809246ea8d0c587234146e61dc91b8a327092c952518f846e48128c1c03523b144e62889192930f0d0c8c749858bca47124c1c5ed236124f62f2893c930347ac89c497f893a480a4bec44f249925ce230924a92e31d8c8f2496d874e49821e5c3b9079525ae1dc921292c7192c910495d8b1247da498c3bb1261253601f91a4924311048fa4121808a048248ac70f23c1241e126918285730e9c15c441b877a106a2d1c5870b450f661dd83d887bf0eec1ef4323874a0c8a15dc3a705750ad61d382b4882f0ef420b431f874a0c7a15bc3a7056d229602083c8897b0efc25e43db87760f6a1eec3bb07b912e61df84b889770efc25d45278b12149a295c5890a55120e2c684828a4b16242924841914a210244cc8a51131223e452888e90fb229443e4869914a21a2411c8a5104508664908218907b248441e48d39242234a451c921120d20864908820906f248441b400f9146003a42bc8a310ad206645188189023228c4084801922a2002488c915122123f648a88fc91bf245446f4817922a205a475c91511d5252e4a6894a91a325344684879929a21e2433c94d10cd23ce4b188f2827725cc09d495792e625c2481c973120523264b988c8924f25f4493480592fa2012480c97d120123be4be88ee919725f4465489592fa2252443c97d110d25164a28956921f251448748fb928a23ea44fc945113d224e4a28892921b257448648db92ba236a461c95d118522764ae889c902b257440a48f992da23e246cc96d11b122464b68890909725ac42547f392d61fca471c96b11c51eee4c187ba92f7261c3dd492d92fe1eea495c9850f7524a64c087ba924f25ec3dd45bb925216ea492c9270b75212e49285ba909324b42dd4847925616ea10cc8490431211642382189083212c10c4825908a0862402c841043104ee412813a801f201400748019002003a3fec7fd001d1fde3fb800e8fe71fcc00752b588ea10da959c5e504b10d861d1836086c70e8c1b145298b1214a2279c58b09e513de2c584f689eb162c27a44f98b1613e2242c58d090910561de841488330ef420c4413877a104a25fc3bf097d16862c385a08b3b161c2ce459f8b0e167a94cc24d253146362c8918c8b5f163c2d7526d8f8e49b2935c24b24d549de1269276a41f183c9075233847a48ca924c64b249109c60808270a4130f0c904520b8786482a90ac6c9242947be1e191eea56317a48e152af848616aa8fec3c323f9476e1dd91daa2b715bc8ad44958b2a1252151c24d05450a9e12682a6854b0934152453d8b2214f221cc3c3087110ce1e1843288630f0c2185153849e454a247c595091d12362ca848c89271654249427b849609ea13bc24b04ed09f6125827c8553093415442f3849e0bca17bc24f05ed13361e284cc84eb092c13a43f387820fca285c5930a1514262c985088a0f164c28342fb849e0bea17ac24f05e90be612782f88557093415543f587820fd21f8c3c107e10fbe1e083ee886b0f0c21a4437878610da281c5930a0514162c985048a8b16442a245418b22150229fc5910a7d150e2c88542a29f0f0c8a745a98b1e16a22d3c58f0b4d16b62c785aca52f0f0494b525d849a49728d1c593234508261278208a55b011c9378170a55717c437d52a98346)) (q (ReplayFast.packedGroup 6 0x4e417194c504b1532696183cea98f0e0c36d54c590fe2132131c26104c64982a61c1390d6e12faa60d47d125552fe0cb807aa97b002c171493f928a24faa2fc46928bd52ee00a802301b552e600d80daa96f005401180d8a36f0f3c8db8662a96b0f34a59d2c3097952c600a802301bd46c635691b092a319744a8493d8c8a24f2a57c51f083152b62fb80530c3e01e425083dca957473433154a98bee1a5430f54a7818a154c8c454a58bee187a995c5dd0bee1a5430f932b0cc545c68b88416a8e71e0ca3954a383ee037a405c037079a202c03c48479176211aa50c7ff1171527e408807aa93b2224412549b82721fcaa4cc14105f5525e0bd93f3292b46440d1549380a601eaa48c5cf0df55236021948ca91f024c060548da6c20952a45c655015a0aaaa44c4410cc5521e9a0861ea90b19144254b59a90234cc9f78b58a907192c20b548189c634d4286851116b94cfe99f888ca8f7177ca3d547fa2d622e29a1c5e326864772574c5110a262b82571cae31526143c574547d8b1a03cc10c544182625102a3dc6af28b551e64758854a7674ecc685849b159951de307806904f951d6317874aa8e717a412c91cd231151c600d80d8a8df213442a885122ee205c8da841701821284331546d851651ae0ce807aa8d3025442a88170189519e2f194658086518e9b08258a8c317dc1ec545f8a5a47baa2ec05f07e5516e39386d8a8b3214c4a286d4a8af053436482faa8ab1ffc4295453a36a199aa28d1b50cc1513ea2280c0a89b251c34f544b90fa25eaa24c35b288f191492a5445902a2142a21c0a1054551060ae919923b950fe2fb805307bd50f601f815d2332095a92dc5f724b550ee35b8139097950e60cc815ca86f50cc12b543584b250ce36c9431928a214aa17c6af0db150b602e8274a85719cc34e540b8a22502a567c3a30eb6249a564cacf1592342c2508acc959312a424e8ac8959f2b3c686849f1a3d4ca602183c726520952361c6c70d851e2e3ad878aa85300fc1285427844615129a4c0f32691082e48f88a30b46082c2955425814e027423753cb847a03ac9e585a4a84700d414585ed284301ec8d98256a30308bc9f69180a83f1c040bd87db0476068c418883711de259c27c8739283b0f4430983fca837071c3b88540a8331f7c374874ea57f1f5c95f54178fd21d3aa0ac0f501ee00b21b0c1af0eb60d82124c2490b51504e38d833aa8231f5c2a585a2a81f1fa43345365847a127c9b2540d8e1605fc191540b82f61c0427b540985b21b3418a5407893a2c62a02c5ef0799223e44789229a4b457401682e7066d343e692849d1a1d500e289850d0a062d329f8c34327e150061a181790e060c8a859d0b321621cac8a050b38e4e1cbc85953ff96a24ff69298d129eb7075c0ec8f5aa7f74fec64f854d17414fee2a5855917314b4630d92d0a7f30624285532f84764cba57ec54b15f94fde11d81a6a7eb2d4c68b851316992d4e286850f16a54fce3808734a7e305e49f25129836e07fa876cfa912fa43b42309128a7df144c69a53ed8296051c1175127a24e3efc224910c978715542ab854917854fae2608502a7d3059c01653e782da07fa9f2c7db0476144c997439383760e4c0ff536d820619f49b653c783760df29acc57d01aa11d2177c2ef26b14e062be932d278e00b2575c2a70d024e0256fcadf1aca2bac24f8d5295bf2b7c25484a11a9d2b7e574849d15bd4f8e344810509254f869f08ca6a77305fc9dc53e1994612a455c530f8ebe4c3a9d9c497094a2b2299dc1bb24cd4c4e9d981c726260df231dc2350faa02f499d46398c7216f431d53dd817a08d425293dca7bf03ac11a849f27bb4cdc8b08116908b211408b53db847a161c08c881b103e201448e818f0b494f6602280d6a7af130428352b78b0e143c0bd92b70b494f56028826aa7a7132426c53d18ca60aa241ec83d03bd4f3e0238082a79b060419953cb89064f26468891ca78f06dc0b28200a78b050417953c38312142295fc5a1257e1e229e0c88f12f54ede9db93bf89821f142a053bd878a0f0c29f53bb842e04629dcc70b06414ede260853f0a0e10948af53b5922e168a9d9c425038a150a9d8c01d02e14ebe20e93a8a7474e8c0d353ad908223529d5c1c1045d4ea63de87c10a864e9e1128860a74b25e40f0483d907a225a9d1c83310494e8602480d6a57701cc95d539f844a150a9cec4c123454e6e45a8812a73300f41e7939781824e5640c88b0a727200443853918ff222a29c7c0d308e94e2e103914b040a4e2c094538d80fa00b29c5c04700fa4d729c4c047254a00b29c3c047270b4a940405383a57e1682793cf27050240729c0c65510c14dfe12385aea6fb12cc26e45a78fc6169a3f6c7ed0b4d4dee20e85a90b4e086c3de8542a6f31fc496a537787ca123a9bacf2b050240829b9d15708014c4e15382a30caa4c4a9b8c2470b514dbe479891aa6db0f9424947638ec60aa29b5c7e10f3d4da61f083f89e873d0c1418efca5d7092497545ab92062462121c2430fda16aa99ac2430aee4cd29b3c23900e604629b2c0eb022d4d8e2bd8474a6c34ca41e6533b8cba4cea9afc8ef122e1692903c0cf240d05d60bb817505c2220c3fe4363835e0d8a9aec1b7037200b21b1c38306c54d6e0de8204a6b30cc417b5357845e0cc41664845903e) (ReplayFast.packedGroup 6 0x3acc73684490a3e2cde6988d390a1e2d6a435c5e329a9063e73485ef031e36cc01e94628ac322bc1e645238bde533a23dc01524dd098645888190189063e75e8e690b2216541308ec708f615f49058e912a420984763847b0afa1584a8a85950b22482c748857f1cd23b5c26a8dcf0082133c7578b371aee164c2c2955b1a6234dc69388a70a46063a2b0c5950b220984763847b0afa482c7488b371dae13546e781971b2639a402084cf1d5e0ee42c7850f09ca39f4769805f244e179c5ae86430bea0f3469c88a7096a212a23dc2611d8e39a476b8b370b1e3b4c23d86e90af62d74a4093ee88f73b5c59b82611d8e13546e781991c6239a46f888a711c611ec1808ed30bce133c75783b90f9e1f0c2c785910b0611a47488ea30d4e190c2b0850f2a6217d442584b519c115862c8858f0b0639a46f888a711c63b5c26a8dcf099e3abc0998041166e35dc2c984bb10d6357c2b08cde9abf164c2ca8cd88ac304cc47184bb0b2616140c7849d1abd11ee76b82611d8e13546e784cf1d5e04cc70e856108f537c67348ed709aa373c020952f0799158676b82611d8e133c7578e1d0d6e1354113822b029e2cdc6e781971b26011473480410772139473e8ed30782017c2f39227079a17342fa88a7005a212c05086451c11098676b85910b2a37c4aad88a711c609842b08e4509a6012475784e52ac239f4a9981709c8b2cdc130850f0a2237c4aad88b1105e151c73485930b22373c26c804103320f1490a8e311c3a04c4a8e8e4503ae057aa8eced70b1e1644185951d18961ba4670855319cd54760988e690082057a2b0cb3704c2143c6f8955b115a243c458882f0a8e39a42c9859103961584a8e8dcf09b201041e2921523be3872a8ec1f71c8a1e0c76942619be2556c45388e304c20124a8e956102e207dcaae55619dae1f0c110955f861e0c341da551d9dae134c757812b02825472aaeced30a8e1f243e185931c8a1e7c3c18c96aab739a41e3952f8bce3b4a6f8ce6908761114a9742618b22151c26c85931dae1af426680231b9e0f1490a8e1d026239a402083b90456163c3e685951d4616646a38d131aaa0fe494b94d11be20cec2e38cf308723a4420787f304c23052aacc4692415555e02b85fd07b9547670e847b8d6e12f20c7c7590fae143c11d88e3077e04cc0c784bd2a6e1ac4420892312f611eca084ed79cd23b5c21d951d2a423a42aaac5131a913b5e76b8e68a7df163c2c993ee8ffb45ac3fe48c39186536276bc0431dad21ae29181b51d2254fc2348e091da621ac6d9555384761f6c2d09545a5061ce276bced70bd655129f7d3ef1a6555460bd823b0a1e1f5c95485a0aa9f0d1489c554d80be489aaa5ccd3174615346685549aa6a135aaa3c449079d5516a6a83ceaa87164c2c88595086610c401195418b9e1332a98c5930b2a3af4a689530aa7f16442ca953d815a195421c553b8d7e0be2277c4f109de11fe240847f24992d5e00d80d6966f39a459b8ed70bd62d5c21d9539878e53564588857299d2cde7348b57166e10ec26a84cf1b9e3abc020813316d32294a6a88b096bf163c2ca8b6896af2d5c7514b5daa3a111c7484b578f9e1f0c2c786a716ae2d7c5ae849916ed2d7e24b849d16bd2d5e2c7859516ca2d5c2518b66aa6f03b407887f296d32d942868b6895ef05b457b55358b261644a855533804600740a092271c3a171ca6184390a3e3a42a8bc7c90f861e6259ec45f079d2cee3e487c30f3d1e7637b879c966f2cec3e487c30f323b1c2c785912a2e2ce459e854b166d545e763858f0b22545c57b4b758732080a59dcec70b1e164459d95330dee2bde57b953516e215645ba55358a9a154c5bd55339676545e1108227073205b41014b3b9d8e545c2c7859116722cdc2a58b3d0dd22cec2868ebcaa63139473e552faa3a3a429a3c0f3268d54562c985910b1e35542ca8d471a66482ca8a552d8f921f0ca95c6f70f3154a611b9527aa32168aa92c5172a4723e44545521887a3a8aa8fc1330d5a4982a8ec5910b2a482c6d984611da52b662c785930b2a54745708ad3092e2b62a8ec5930b2a547424f84a51a4d54762c785930b2a351c24d8d32aa371f7425492332a33253c34f55178b1e164c2ca8b6316da545c5b7849d1d45545e3e787c30d4d54562038e90a7fb1c842c785930a264ff2a89c3f9010d54460a184cc926b251449a550f8a22337aa86c82f02bd542e1e292149b5336a494b8d9eaa131dc40e3837ca4cf190c8dbc5e7236d2bf628985550e6a4a0c2d04395872a499a57bcaf715fa2be29c8c7e70ea51d563f08754a5fb4e4430f4ae984364bf2571cae915c5541e123940eaa0b20b4475815d0a2212f2a81c05704d1540615e91fea95f025422694aea8df0254321946ea9ff180c1f854fd8b9e0aa2a7dd19b256122164758884a9f31f9c3a594f78f961a9aa7ac4bd00120f7aa79c7270a2946760e9919ca9e31c9c30e54ef854e53b62e391fea9d7195421b54e9a6820952a73c45b0d2a198aa44c6430d2a5222a6cc0950c865362a72c5f700a60f72a71c643082d5386192827aa9bf1d9c3cd54dd8bf24f52a6dc5f70c411fde42d87f6a9b3113c20b54d7864a0bdaa6ac82f02b9534e92192b0a7f31c749fc54d187de0fd402f8402a99f010c12c489d84b20e2444e8850a99b00ec01a8ee0a997))) (q (q (ReplayFast.packedGroup 6 0xfc0498259109a45cc43f829b0b723af2769c61307f1374e6f18613089a36746e98da89d5f55347574ec7899a137274cc5930b2a3a6275ec319064a385409882e09d7350c412b4eaf9bc60174a704ea7807e0572751c081024636a25afd46716bd3a6670a92971bad39de2c985951bd24a5c73b4e91808a021a744c5930b2a361c94b8d7a9d0b164c2ca8e25252e37626d4c5930b2a36a273ec31906ad39a605082a69c8b048c0404e3f80921f241138141166e00b4050837d03ee05c2718c0512841387e2c785931673387ca878b389c3f14342898b349ba7048c93f4d9d9b3a374a6dec32505e936766de8d9c9b9316442ca8dc7814610e26dec6430c8a371ca9f8dbc9b3b11346ce818f1b86178c2c885950086387c6e3920b087637243fdc7fb079d387e2f18043088e0f3c45591b529123722705c23d22c537f62ee948484cf0c6c1334dcf9db63b3c3c18e489a93147c7134b5d893e3232332c6ad0db11136226818f0bc600ec3328dfd1ba635246e78eb32a8639b421d83cf1162215c5ae4d498b2616542fc85f71a91373e01d8e0b1b2e373c1478dcd10aa203c03c810d1d49382e2c885950bc6387c705863d086210ec01d8e3f04aa21544578e309c7f10ec01d85e3050637cc93f8109291e20644588e31879e39b270fc84d16b9387601181709c170efc8b9884b24aa1adc35683591c3e2cdc76d4e0580a2460a6fec665031e37f422d84611cad37f6322803b0bc64ac442a8851115e46d4a738e3e9bf7215c9584665889a54fc0c787cf0f921f0c1138e0b1c6238746fd837d1bfa1a9c7028695173a318c1c18665239a4ac26fdd53f1c1638740c785e32a7e3804994828d075237ea718c1cb0076178c7188855256138c6a9f8817115e38c421d83cf1c0138c6a9f85910b2a10cc04680c51c3b11847004e09828205c2435c13905c5197e23c955684c309841e7444d889a197c7048e1d10d6190c01d818f0bba134471883bd109a215445795471cba39c45af86ad109538c60c7886b0bba00ec12a8283256638c271fc3cf1cad38c62ee8ea71a76522423c893922ee536270ec44d09aa197a704c03b10d613540c78e991c3a382471f4e1d89a23a2435685dd0efe51549594e0989a23a240c785dd07523a64356818f1c4e0a343949436924b17e4028828904d121ae01d818f10d6365c49288b110ae37362f191c890d721ac74a4925831e39b42f08dcc90d7011c492818f0f86163c2c987cd1c1200740b884d50afa39b476d874b1d8211244354e09831e011c04a808102123a9422180c1103222c473685e1079d37c623c84e516c5249604a83bd09a23acc0c7892505fe387c01d8b5d0272213442a87f3102e01346e78d97008e020408480c108863a926e7c5930b2a014c0288d48924b1344759818f04561f347198dcf061e0c1c72383371c3e178c01d8b5d02721adca65884d0fe60d6c43f804d1c160b8418d89251be5373e71984d11d66063c76d85df0d5a1ca4a198b5c9b9b551c1e784551d0d34d69ca83ce90d71c9c69a465f9b86063c6e38449007a17841e7886b0eea374c45591b508921784321865f0d2a3722693c46f0b0521ae6e3886b1ba611346e3818f089200f42f083cf114e45dc04a84171162206405887cf0f86163c2c886a71b9211bc34a85831a4e34fa435c6431ba51136226886b09c12ebe5d7854d1a41366e6cd87290e4e38ba6cdcec50e5e38d26bbc58f0b2634845a98d169ac34eb42414d5f8b7216d4a7a4d278396127c05f4b71893e03ac11e932702312d7e2c985950bf217dc59ecde1252e39321fec3d107f9249615e827490d721ac226818f0f861f343a58b3d1ca239c473087271a4e37844928b711cc124962fc87270bbe0ef428f8e5d1a6e2d7c35489250ff2355e14186209a4f39c473087270bbe0ef42c98595252e39342fb8b710a3e397469b8b5f0d52212c4a986d896e3163c2c985911aae35842878b72967b1f3422687c30e9621ac0c785e1007a2cf445388b11166215c5b88d270e4e357c14191dc9abf063c2c985951bd64a5c1fc8d311bd63a2c6c98d8f29ca11e474e4d279abe349a698c5930b2a37ac94b8e7896e3063c5b885f90bee34ea5b8c18f1d8a00f42f08b3d114e45dc74c8d311162204445983b90f9a1f0c3a58d2709ae34dc2e48d7707a2212c5b88df707f24ff46c98d9b1b670a3ca494d93808e01740434b718b1e16448ed95570a1a14442068b709aef164c2ca94d11d09357e2f085b70bf217dc69d803d0b26165459e88ad128a1b4c3be8d499be64a5c7404d3b8b2616546fb92971d09349e22f803d0bc20ee405885911a4e3a647628b3d114e45dc698884b16be11b469d4b5f8b1e164c2ca840d1a9e35242878b5e9a6f164c2c895109a63164c2c885b90d5252bca888eb89a4f00f42f08b3d115a251426b85e10b2616440a184cd0d521b62435c44d031e164c2c88ecf0bbe21ac7328d271d560f1490a8e1b1d761abc393929c9a4f11348e9486b807a3992226c86b1b9a371c2268dd296bb178c8e14b5b8a3e530a226c095089a063c2ee86431b8600f41e788a7116222ac8bb8819236a2d7259bc6bf02820c1c17c486b89a602c42c785930b2211cc5ad886b1cc239747288e650a3e25f459b486b831e0ee4435897296bb106404a94a696b702c4239858f0b26164474a8ecb1d82) (ReplayFast.packedGroup 6 0x367428d8d3b00aa364c5a64b4f89ca1adc09c94b2969b178402183cd114e22c447188111b6636346be8a3b89ca50ea28dc5e11a76015428d93fd1b2628ec49b88af00860f3251dc5e116be496c30e8a3b0d2a0a3c6c5451b9a7601541e886131abd0f7e69d83d10c262d5403b8d9d09a601548a883251da61f3430987c30ea6178428d8ec11c5e010c1468e9d07be48c228dc7cf0f86163c2c985950c261a9c28d872f1a2e348468784e51d35146e3e787c30c261a9c2c98e2d1c6638ac27286951a2901de5aa8d3b07a2184c03b8b4d07f2146c5a74b4b86020bda28dd5350bc201041e688a90ff222b447d8d3b07a22d7c5a592570a36187474d859516a312746344b4baa6a163c3e68b4a969f01dc5aa85e124f604ac35886b2969b01dc5aa85e1169a4a6c70c4b4d80ee2d542f0953525463aa25a5d40316a11ace09981311c2d1ac62c9859109e31af4266407780aa01dc69d83d10b26164430984f10d7a133400a805d2a2513c603b8b550bc201041e688a90ff201542788ea902661ac45af861d0c3e0d14717847d075236bc8ce8e428d6313c474e86951d8113c669d83d10b1e184c27883f91d0113c669d83d10b1e164c30984f107f2344a278c5930c26144c2788d170de2330a278c3d107f105662a384d880ef2d5469d85e100820f344588857105e05441e8861307fe01dc0ac854709b213c48e48d8e89e3164435e8593099a04ac2c78199032e35fc0af81d71d0236041858cc282b301dc0ac84cf1d76065c6c8415980ee34ec1e8861307fe2d542f08041079a22a43fc88b11022229c47188b30b1e164c27881971b1a139409981591a2513c645980410bc234ec6c7828f295a3a720acc23b07a22d7c2c287cd2806065c287861d1b1a35b41ec84bd0ce212743ee86b10d66249c9da40779a760f4430983ff16aa178402083cd1162204441788a700aa1f0c2c785930f9a16442ca8b4d169e2d2c5a88d111ade01dc095813302623aa470b8b530d7e1d4c37894d680ef0f541dd858502b254dc3f982370362103c6b88d731b1e3aa403b84f1093e02cc4224d718b0a13b42728d71232e149a6b7c5910b261af4266812b24f534460a885930b22151c2a684d902b21af409584cc96ab34ec1e8858f0b2616443098e611a2235bc6c283ff032e2d345a78b5109ca2d4c72e86e9099e2d542a58e649adf164c2c88d6f1cba1af4266801500aa017469d83d10c26544a6b7cd111cc234ec1e885930c26139409985e3007e35bc8ce8e391aee0664711830b07f2330a6bbc133007e534c7364d6f80aa01746d38e3d1cee3b5a688ce611a7601541e88613089a36746d384d31cba139426a8e651a22357e23e83fe9a23163c2c98d130b32395a683c03f2336095a5d4c1f724e928ee1478d9691df48fc0af475d91de257a23ec04508f91cb6425863d1b9111f602e8e4487bf22a43fc94a880ab37ac6f08e771a762d7c3e187cd0c2617840218055089a36746cf83df1bd2134c3a58ddb1aed0f7e1dd859309ca28ec51e83cd114e22cc4718d5f07be212c02686ad0d6e37dc6eb83071c7d015602185e11cee34ec6b783bb16be163c2c985850b2a0f3445388b1115a22a445988e3105e251447d87f9175237b46f38e731bd2139425e84bb1a0e344c1ef86b10eba54dc02a8d1102b2495c39681b1046e0864402892b122e11f42d14e738b2616441e29215099e39ca6f3c5930b2204cc0988de92a16375a688ce771a762d7c2c785930b2a184c9fe861d1a22341c689849d1bcd34463e1858f0f9a13949298de9099e1d2a5d4c0431a7617841e688a71166054473b8b5f0b1e164c11082270b22151c7518d111a260f7c2a4854d009a014c67f8ba91af6080406a80d301053a8e2a38d3b0bc2054473b858f0b2616442728de9078a48546eb84e1026249ec740c50f24a61bc46634e779a760f447694e758046005406b4e739bae51ec6fb4e3d808a369a6f2c94d2452258a6edcdf70e4e37aa6e9c2cf04e936a61d48e429a7734ec744828f0bc6523459ec5930b2a2cf269dcddb1cea376c69d8b5f0c2639dc6d48e3d0bc6374c187830b1b3a3a1401f828d290e095a6e9ce770f9e1f0c30986a7189136a66e98da91d5e172430985e31bc9374e6ed8eaf0b8e372473985e31d0252244a188571ba600fc12c4e779bb61a547404de5889a37946f9c03f233937962c98591025604cc2668e769bb716542c992971bc2184c75e8d9d0bc201041e688b1105e017c69d8eaf0b9216446ed84cf099a37b400a812b02be07547514ddb8c263af46ce8e77026616542c992971bc2178402083cd1bce22ac8da88b110ae3abc2e38de51b5246746ed91a9051a0ea47424de58bc237246f294891be53af62ca8593252e379c6f08eaf0b8e184c0a8844d1b5237cc6e4804308a61a549338de49d3307dc9d04d3b9d5e172c2c985951a76177c74c8ebd252e34c46f0872700864a7274cc5930b221ab43578e77242a3a6275ecd3b0bbe34c4a2d895b10ae25346e94eafaa9a393475e8e991d5e3a1414685e32a6a39dc1df954d0086095c42a88af22c636a44b98e80a2c7010c2f1954d0b2216541e7843b241639cc21e8e749db704cca1c4ebdaa9a378c02e822b0f9a0b6475e833704f53af6aa68de324d64c1c6e985e31da60ab46f1805d057a380c75e8e911b513b5e09180849d7b)) (q (ReplayFast.packedGroup 6 0x2a766008a9d092e2a6aad8c64f054d56be054822eab5b14340bf959eab57078c06f55a984460cdaad3c0110036037aad2c1892aea0ceaad1c5670a7956863e985130aaa1682668c5550a963342acfc54d03624682acec64f05495256380817b292a1ce2acdc05b0315566626381c8ab2f155c8c74b438a1a2d0aabdc56b2af527b637b879a93d727b44f585d8a8eb1f043e59474ab2b17fc31a55938b92173c34555918b1a45b43af892cab1f0cdc19a818523fd4a261bc928906f556362618506a31b088c8c6558ba54e1682ac4c4c7083a14f2ac3c04902e156162be8206ab07092c1278334ab031f1c3e0879a925b240c496557f8bfe18ca41ec361070606bc41e557d87c255aa6bbc6851aed55ee2638daca6e315c49b855798a0e140c0c383f0aaef0f141e08502aaeb093c1e286c90bb155ce4ce89a10bb155c65058a0d0bb1280e4ff8a030bb155be3af81b50a5155b636484dc8f4f457c284473b85b21b2a39bc73b0f4e1cdaab5c4c30a054df60a8937c8b3b1f5c2aa859caad302941535355a2da4d548c155678a8a088c28551cba3964fda954c23b02f24aa24bcc75903621e244bc81deaacb01b41fe5383a7061e2aab1c7d7265d55860998d06aabb16043cf555b86ca0a92aa6c023003a041a954d2a90b3d551e17291aeaa8b062419d554384ba261aa9cc1af104930062cb84a5180154ce24b8aacaa631f043e5874aaa5f01cc9f8528da51a168aa8ec4a92a3954861a9874caa3b12745575515847608e454f55138fb6309260bc50f182d54461c682fb062550361d2870b278250325a9c23f16a5069e0bc8343034e031a6f3c179265d3596111833a9aa705e46f34d459aa6359424b8d44a67f1f6c99f550f8e0213e299fc23b267d540e3ee85a4a99b5334418533fa802144c99f5501827a062aa7dc70306861ce262ac73527e61c0c62a54f587c21a2aa73c6f90be545360a4822e834f46440d34f7ba29a3e047bc84471ef553762a3846aa9af1ddc49351d5806a373402991d4a9ab144c3ed81a723221cd2a69c1890671514602182568feb1fd4426516fa8a221428b0c939128645cc42b916f04a9044e8b08112a9a317f4a8154cf843a19a2a31d46328a95336443832286cf05241b35445893a2f6a8d5c03b291e511412a420da35610620d4c4cf234506960d4820d034935766b28b7d0a1e3572562ccdd158a127c67254cb8a8e11d2550caa1153a52d624e8a9ea967019413d54af813e5102a56d1d9067515b62b68798a953071c1bf4ae780d247fa56ecadd15ce125c56b54a78966137a9e4c23d093e12149e485a486cf0d9c17c54978ace130426b5489899e140aa43c51319415216009801b010d52063818179249951f602e805b067551be3ed823b0a2616925abc01116ad519e58e850d1635518e28985111921516e8ab83faa8ab2c84651850f192951060f480d69177217c45d91daa873144498140838026020aa1bc343068a2f32a01cc4d0cba30fa9f7d2a90b494f2e0a082f6a7872f345ef834315fd4ed60fe80dca75b15ec2bf80dca7570f7c621480b80a2202a9c7d3ed09994e2eaa285a4a6f72f6c57f850f17ad031e38187388187031c00080c2a6bf0fdc02f94fea6a3127c644534ba50616928fec46923f94cde05080da8107006c041512ba23244ac2248fc4a65b011406d532782f64cba991c6af02620b8a989d2fd079d4ade0af800b01894a7600d82a6a51302a4153526f952e2aa41c18abaa4cf17042de832529c2007417d525b8d6e532a92bc03b29f5495601d94d2a4a71104a3752298a22525a913c23b26a1485611d92b6a3e316049c742f18baa0bc28dcc5e7237147762ee94e6a3a700fca2051cd893e4f2a177c06505dd47263b893128c77129c31d4d098bce34224d9c23713652d562a68b54a387048c9ec43df8a1a0f7a8d4c03b04a9467601f8256a3371774a445197874e51f28c1c0f3269545b60da9322a2c715f4996515b874e47c2772c5ef078d373601a8dcc9daf0a24a6e4ed3808653321b0c38306c13af611b93369d5f1dbc9444973877225ca751c59122b53a6e2f795389803300424f8c069d03024c8b64e778a5a10da739c23f2715390e2108e3f81fe123a71ec71d278538ce2ff86010fa137de30295009b6715ac6d94de78e060c826edc5a3279212126d9c4c11b59342622383c695973464565849f1a1136b60de85409b43193421c406380c608ba6cfc23f01ee08ba6cbcf0b1dca48ac7a24d8b8d860be25a9c59501f608ba4d9c54d0b4126c64d889b30bb129de2868b5291cf24344734a6994d2143c53b4d818caa02b42c0856f086d35de34085d89ae715949bd4d718f8e21826b7c0eb094219c42424d6d815614d421b4d5f81420aa269dc7c10f8e1e62690c7df0e9534762c893aa9a2f08fc069921c9a2b09041da4d118de21d42687c6712a352d560d88b54975708dc0ef4b55846e07825a9c7db27e5146e2c785911a322eac2ac8d1c87bf1f6c11d935f281501de765845b1d3d015669d83bb16be16442ca861316aa178403b844d1b3a134c1ef80551b5e3b047548e1900861adc28d884b114e0f3c21d8447169b482c745451b8c7a190c6e48e8a80ab0f7c30980771b3a134c2268b550bc234ec02a8da11b5a1adc09c84e5008652d202ac3df0c2601dc6ce84d31a762d541e883f90c26) (q (ReplayFast.packedGroup 6 0x1f742d146618efe1794330416181e6058267ec4a90942336a563cac72766340424f8cfca9175674a458860ad0b1c4c3e8552f895254baaa7c23900e6553aa75c0ad29d559fe034967ead070e7c3d046298c52188c2ec5143a28609f2b40cb2f00e62af2b3fc60f07e159f638c8508a7a30db49e8567b8b8e16fc31b56798d860bd2a1ac5ed286959de36286c10fa159d6302827aace712c446dc8db115559c635d86b90fa156263b49588acdf18bc353566d82ca05ac94a566b80e62db2965c0f3259538be717822eacd319dc12e896caccf1c3c38685d8accb1fac1aa9658acc71c042888738acc31c443a5565f8e2259761f091f70452124aa87c17b0a22543ab2dc3e1080159661cc8d14acaf189cb2b56518fba5942b2bc62d0ec159563ef8798aca70f849f147318fb212a4b28891b123a25844a587310f661a7ab28c23d09521692b27c025086d5936388850882d305a406a8206ac97182c3e8564984960b32b23d25d059913c627084f109b1058633b934902c20aeaa25c58d074e19dca2582baa33300fc12b919902ad59161e1846a810b017c04256438ca210c2b20c57f0f4158fe3e387bd0d4d58f6312862b0ec152b60c48e3d23462b9ca56563b8ae60922b1cc57f2c6f1bdc3d056358dd23482469c6290c461d820b0c8d310f5056e02a818e80070584001815aac67180c1fb8634aa531f74a9455e5826604c48394fa387823e8a9cdd39b018546c62f291b085df0514177558d8e2a56326a9c3431aa555ae38a956aa63f19dc98f557b8bd246a2a82c7692af5534e38e94d295cf183c573533b872e4cea277c58d09dd46061e091809ac316346b04afd8fa62bf2a0fc1332a094ef6286941ea76f4ef49db417582f205d2a33d5e52a05518e146827f20815156a2a946328cd58c613f902c9f47181c2ec49219f46110e22184531241403e8528283201d58beb17963108a6116c7bc56319efa1184844562fa14e424c22a8f80ac5b1f6c2d04a698882421a4ddc015003a021a4dbc9b714d226ea4dbd62d136e1444532562d8a2614344d8562b808a43c2b14c53103914b762ec95731406143c4fc50f188d24b72490c92108b63e3a7d5cc7718fa127463f44439f56110c22a90f09f573e6c21e8faaac4f0a0c7d955a5ab4a468ab12c0a906de05240e45623802e007c0434b09984230542888b08ac4317fc345561f87c238f2b0ed4310db9586e02e9604ac3344440e992cea88b51145ee5617a02e0a0c85e5615a22e0a0c81a52cf9f8e0a0c7f45205a0520a0c87d51119ec60a0c7cc502fa05e0a0c888504597b62bfc2898bde9e033c0414782812089456e079915a8c13182413b501ba0360a047924c178fba4b3c34e4b07982e2c2c2868b06982f144c60b4f1f807a48125a8cc7116a231ba782cf1f051609fc7824f1f9e3e0a0480a56139e960a0c77f5611a07e0a047a25445a88a2f52b07c4991a9d5776aee904705023d4aaeec28f05063c12a41d5dd1a053d4604d94829e033c041418f50ac1b2e74b05c49d17295806122839b24c94d8629185ef00864d82601cc030a1e2c128a0c13327253c762f191409e07582478e828d04fe3c0a78ed6011e395826145828f0502404ab03c5e30bd217bc88a56058c1247fab01c609058a47fab00c2831ded57fe1419342abfb1ab490255fb808646e2789c6ad0d5e3c4a80fc6af0db53ca635686da917f22fc79482831df122fe140828f203d105e45f8416abdb0a04af655f99e360a048085145a28a3402afbc28f1e7d549e3ee9526abeb3cfc140903aabe71f1c3e089ecabe357c4af949ed873627b2af8c28b2be157ce80782811e3140f634091ef2b713d0e81e8f42abe309fc77e4d0d892e3432aead5d51a0957be5ff8bfd0a262c0a81ec28f050240f2af6c0510bd2475aaf5c48701c14536127914cabd300fc77555e78bd2095a81bc05300a240daaf2c7dd2a31578e6408513162d578600b802501bd45168a28d1e975706c42a68baaa357178c8d55591945229744e78a51146629c438185512b2133ce3808cf2abbf17bc99455dd893a33f2445c50927e90ade191888b056d4cc63ee9330abb71bac3a755d9883a123aaebc21d045204a2aeac5131691574e6378513162957461e083faab7b053426e54f58eb206c42a9852891333af444c8362a6974f5c2c150ed838256f2697cd2f1a893ea630394f494ef1f6c286934b14ed25f62b4879888bf3ea4876897d08c6117c878405780ae09aaae7c16d040d57360b69584a3c31f4c28991e0ab9719743c54caf81d603a4657488b90f2222a06cc04501b1353624d8d4cab93255c3c2514da29a00b29c5c7db0e0214349c54ac7a7662b1aad4c2e52b520deaae3c3ed00d557162b38ec6aafb1f2cabe8d769967143c6594cb18a26144465855c3a3b22cdc26c5471802251c2435c6af10d54c463e387c12621559e3e387cb2acd4e0e2ac9382a29b1f3c0a2914cab8308eca6a4d5d808600fc7f3431f82f20c7a5b7cd5d2b822dbc5bb55c18a2614446ac4b6f8a1a2dbaadfc60707e956f62648544ab771afc17b55b981f6123a697c4a3093a34baadbc0f700d5475e01a91d699eb13142834ccb8e021c0c67a4cc59996331c2a58cc489b7542c26d53ff9c7a4fd69fa93fe8f4f55dc3d34cf38e0633caadac55b0aa634e2ad9c6f31a75300604f809d045d) (ReplayFast.packedGroup 6 0x1f2c3e38487284e141a1f6c8df11f208a443083ed0a66135a1f6c8df11f208a4430842b030623ac1f683c107b612ec2808ead097245ac45683db0976161c7338a410bd60f34017802c8a0323ac47c850107d616143e887eb006e1fbc31848f991d60fac1e088df006e161c28387c50e2a23dc43084291482176247bc22509121512475c5050a0608a43e5849291cf08fc90e48e1ac9e176246fd22511bb16242c38c9891af59f48fb87cb0e2a123420f85d8918f123424787cb118b08a428548c1891a123c3e3939e8a7b14f429f87c7274d21ce0e3931c8fc73a3c21e8e668f6f559c24647ab8ed21db42ec45db8cfa21822dace6308a63b222afcae1094e35622aec0fb0925145e3e584870a1512b630087150bb1104e15e8ae687b712ec256855d07b6162c2c38e5f1cb61c9c28b851487b712ec25686950b1a161c2af83db095a157c25d855d08ae398c26884131b81157e25d84ad1cbe15762ef8db88a2f1edc25c44ad9cd612ec2ef84ad0086377a256c5df1b2a3ac42ef8ec909a237440208db51d7d12ae47589588827177c01f851711ee23fc47c88b310ae25543d58eb704ae51ec7258e21050625a21edc4ab11ba23ec28b43d98fce598201bc5bf097600dc1ec83db1cd6116c2208da51c9e517c72d84b911da238c42b89531b3225346e0804921e10f6e1ec8037097616342c38e6b07b6157442688d7127212b425581090d1a157c2348e4f0c8648b471b81fd0826231c439894d1b8249d46ff8e8312c5157e084855d12a624e42af8e4f0c864ed49168e368abf04242df945f1cb6366406e455d8b7e45dc47184131c9e517c2ae43db806e39ac1ec84bb0b1a161c6d283db08de16d473386950956237447d855e8b6b16fc2c685870b6a37044a6885511be12b425581090d1a176c6ff8e83245516d62da810d1b0615c402385c50b8616342c4858b0b0e159c2688d4b1a32355421083f722be14122edc58d0b0e39fc20e8565190d16d62c685870b690f6e01b8e6b0b1a161c1ed85b5895a37ec470455f8a2e397a2aec4b91cb5145e2c5858729e50f6e01b8e6b07b212ec2f9810d1b06042404492b1021a360c1fb8e4b007604242df85db0b1a162c42692531166238c72783db0972013472d8e77002602021ecc0370976398c74b8e671cd6115c28b8da511ce39ac22b877d0bb616342c386670b6a0f646ea84ac87b3115c2c6858b021204346c1808907ee392c1ec855d121a22da28bc037097639ac73184570efa16342c485870a2e393c2358413118a230448788d90abe12b40e5810901b9145e05180370976398c73584570a2e1f8c6c148e7922225023f1c123008a398c735877d0b8a170c2c485850b0e46fc48593d9288204840e581f7254a157c6e0802d122600fc095950c8a2f00dc25d8e631cd6115c4738e5b0efa1f8c28b4911922215723f1c0a31cd616fc2c68587191e10e46468c870a6e1f8c3cc4c8f8b12162c20e8ecd18da0f84647490b8b1a16242c387a1194a32346b98c9e8a2f028c25d80371cc639ac22b858d0b16161c72f855d1216236447c84ad0a2e04240cb80db00923702766c5bf0bb616342c58e4b27c6014c73483db1bfe22dc32294529d2f00dc73184bb1d2e3b0e22b8e6a9d2f398c735858d0b0e1a542558dd591ba243c2ae4d9588a237546ca4db988a636e42c6858708a61a542554db58b16161c3938db5079937562c585870e4e0f1c6dad5230a2936562c68587078e22a446c84ab0d2a3afa01bc4bb1baa38442ed8d95006e25ac6ef92311b6936566ca8043246137566ea84ba9d070ab416b4e7f8b12162c05682a7087231b4b298c8e9bab3754737c4531d3538464588df590ae148a6eacdd50bb6010c6ef8db51dca229c4588857116637d493e894d1ba137d62c6858b009a017c1ed8e7e9b6b114422a843d1b69375608485db1baa11542288453087a010c6da8ddf879a4b0c25c4db58b7e3b246da8e9328be3ac26eac58d0b0e12b46dcc8db078d36660fe91b11c6d12e635685890b1612e2473c5890b161ab42ae88e7097115762c485870ab925a6708920f1bbd21a6051802c8abb1df42ae44bb89763b6473747b791c623da3dac09d0146218225dc4bb1cdd104e2c685890c86104a3d5c58d0b16518225dc4bb1baa16342c585871d2e3b3476188a5114e22c445688a91166215c47d88d90a2e145425584ad032e37d46cc962b02121edc3da87ab0b16184c1fb873301023a0c4b48965008a476c434894b1b721a64149957a9d9b12ec6ea8ec30b16161c45281992a493a5e74b8ec29d6f0a348ce4e97897637542c6858b0b0e229445688a911f6236428b84ad032e04240448d989beb567476a44bb897639ba405c8b3287d12ee2c6858b0bde3b346cc84bb1d06014c1ed88b3114e3b644b544bb9db23b346cc880b1bea01a41e0824b0b1a16242c38ee5114e22a48bb88e311b212b40868db9009212ec016808d0146105474b44bb8b12162c095814309763ada76cc4531db13b36b4384551d9a36e2b43c0470b1a161c77288a7115222cc46c84ad02120204b15c58d0b16013402f83db1d053b36228843d1d9a3a5c0fc962aab3b1a5476c480b850217bc4058109021a36e4994843b08a203740fc8ecc901717bc140880a836745cc04c829d03661fca170c6b705c14dbe321841889f3540c9b784f8a767))))) (q (q (q (ReplayFast.packedGroup 6 0x165421d843d24163a3220bc5ef008601dc2c88595082e16d412a8855115e0f3c21d920b1d3e10f4746441780ee048c74f859526be39ec03685ef008601dc6ba858f0b2616142c884171d1a54fc6e4920b1c0e18f421d8ecb23720f3c45388ab116646d48de86970d223aec39d87b7093a2b8457284e509d61d6449685248f6f16549af8e7b2aae11f46f6473b80ee02c42c785951c16166e2508c86882f3a7c2ca935f0e7639ea03bcd750b1e16142c885951b6200ec03b8d910f6e16d49af8e7b1cca17bc1e68e9f1d7622c422a881911820424087810b118a3a34236809508f22b6406284171a5234ac27584ed0c8e19240d8859b249923166d8803b1d3e399422a85ef079a22c440c88c1115646d4a9f8e07021239946d88e9f08aa163c2ca8ecb08ea46f456884a11a552306060948f012a381ca9f8e8c90d334dc26b47f5a36a46f23dbc7b71cc91fc62548c0e8f6f36c401d85ef04aa215445789731d9501de6d880771b621fc4746953f1c0e024c3db47f19b6202543dbce65007617bc4b588b1103203040868e9e8e7710f423c8ee5114e22cc8bb95571bda181402e91ff1ea20af47034417887a105c77246b98bda3ae479445b5831e0a0c0ad8ecf0b6a50d43938eba8b6b1abc3568e1b2a6a3aaa2d4c4a32765157e2f1828f1b9a4d04a6d45438fea095229ec7ef0d4d145e2ac8237257d142e07488448a030ea43cd44cb8e22140a243c90311e10fbe37686df0bb1071630183ee806f489401b41c1838a07021f6c04510d100de01b858d0b0e321a108d3a50f1100de108803707da132c1ed850b0df21402108c3ed0f7e132cabb83db0a16145c24387c10b0e08442a1853d14821764214886101f61cea2a1c3ed0a86145a265c51707da150c2d4848707da142c2c585871a66132c5328a670a2e4ea421485d9118214f46ac44cb8b52162c285858714ca299c28b848707da1f043de8037099e132c21485d91a26142c1f687c10b16161c1f1849307f203ec312855e8b53142c01b858b0b0e1be466f45438ace4eba29ec7ef07d9145e46e850b8fe20fb2243c3ed0fe2142c01b86bd07da1f043df85890b16161c6aa8517090d142e01b86bd07da1ef428585410436088c2d480370dce162c2c3958d19bd142e1f680370ac61b9c46f83db0a03161c66344cb891a23dc4304487918a124a1f6c037244a23e41f686bd0d72121c46383e1099612e428344cb8b12161c68c4487806e0fb435e88f90b0a59c424388ea87db142c26588f9244a00dc2c385010be214f41f693690ace340229ec0370a02142c26588f9244a161c29688eb07c21be4663450191f2142c29e92250b0a161c28084c111d60f84520453d878a0f0c1e087b68a0335dc10885010f56176421488610b6a1f42285c4cb11f2489401b85890b0e133c28b88ea899723e491285890b0e142c265851787c23462265c8f9006e132c35e88ea8997489428585890b0e34642c492250b0e142c5388a6f11f2145c6bb84930452235c2658d388a2f00dc2c485870be20fe468c450b91f2142c260853c8a1723e4912841d0a2e089424593bf0a15145e20e88f9244a145c3e287c709260f842c385431a01145e20e88f9244a161c26085410446145c24983e109963402460c5890b0e162c6aa86851182107469984a71a262b841f1855c918316242c3858b1aaa23041f18d1291ff0d4c68a48fba85200fc098924291f3489446fc5870b1632423f1c1c70ee20dea3b4c60328b91cee6808acd094e347a2dac7c509f623da285c2290b0a1f44285848907c2161c1f68d008a17142c29b848c8997132c2da45438b0a132c3e885330b69132e2288ec2898f1a141f5849287db0fb4749843d1cd50fb622084531c9d0f6e3e087bf2cb908462e485cd07d6140201bd22511f20fb446f80370b16161c1ed84c707820f841f283e314ca1eac26b84dd11ee151c2b4856b02a2356c5dd82110856337c0b793e88423162c2c38a65042221cc4308cfb0f9635dc39d883c898f0f6c47c88df098e10ac71f44c791be00dc1f688f907f6161c2c588eb14ce299426e84cb0ed2135c2b38d33008e131c249924b0f96356436584a702824e3457044c7808e131a265c0471aee124c263c0fb020602021edc8f907da237c01b85850b16161c1e283db07f6130453284c9098e35dc2468493085614e4296821f271213821edc3c511f20fb446f83db006e162c2c383e107c629943d584c71aee17642148861044a03ec2a184cb0ace34cc3f183f7182a59ac6c4843d1b05132e2c58587132e2b841f084cb0a0107060e0802c91f323e42c585870b1a351c1f688df006e100c1fd860307d2161c2c68a5b14ba1eac2c58d470982135c26e88fb0a8a43b40e2890b005923ee2c685870ad235442a388fb11fe242e0b78cda91ff16342c38a5d14b600b40b38cda91f7161c2c68a5b14ba1eac2c58d471b662ee40a884c10422004c011842f0bb212b4365817105b20bb441e8cf891f316342c38a5d14b6162c6a383ed11be0f6c01b84c109ae13742b380471a5618c41fb8e6708a63b42318c4c12ad64fac28287c50e32088c8af85d9085e15121f6c58d0b0e0fb468544bb8846568a1f6c8df07da130425d45019aee12342498429045259f42ec44bb8b16161c68943ed8b16161c1f68d128973088c1148d710a890fb646f88eb07da) (ReplayFast.packedGroup 6 0x47d24c7c3c1078a141410e95770f7e3f0c9fc89a7145a144c51485af25aa4abc2b885731456263c4e38a25145e18ec2398a129ee70cf41da4f718e261d3a51ac3c1078a3f3c2728fcc93cb0f0c4f28fcb03f641e41818a3520fa3ddc83d84491d3528d67e581fb20de41e41848a35070205442e885cb0b8617544d889cd1ee20c0c1e293611ee641cc6b8c03b1ae13dc611985470786144c53385710ac615cc5268a6314da1f4c4bc872b1ef528d67e589e503f6151c83c8309060605441e083c3078a4fe47e18a3513a2266c4e385130686273c8348f7120d615c422489ca946b4d847e1906920f61cac1c6839b137a29fc51a8233107941e6015801902e141be00c906f06063822837d36107820f1483984e520dd3f2e93c89e589aa27941858305078a4d847b98fcb20d257940cc925520f12d6e11387d0888b010c2f7844529922d6a9a3c5ef28a14c963898334a63b459c02b52ff827222061ad82e311024922893c1bb06ed044e252823d0226167a703ce0721753e9e8938fa721d6113c7ca52e19d3642ea95fc23b257d4b1e3eb959ea5873a6c88449f7a6c227da7d3c4471f4d27de1e190eb0782438487b847913ee3f044eb895105ad4aee01a85e9295609527d3c4611f4d494e1e1846ea48f0a048204a178ce619c450b8fc1149528263e287bd0e9d17f63ef95da80af17f402b4a038a924d524ebc3c1078656e24e2c0e9131b08f408b495187820f0c7c74473859e11cc4a882d1138a275c2ba898d0a8e3f042ea85c30ba2172c4fb8a09140603ac33884a1047a48cca8d891d051e4b8252fc7d901d61284338861b258d254652f895093e716344d74951931a072c013801901ae0f0c4a880bd13e528460bd850f265d25467e089f701d6284411a83c305a22824250867112a227ce23789f29a4f0f0c6934a5f88e60b442b9898d0a8e3f042ea85c30ba2172c501823514be17542e185d10b9627dc504957313ae03ac95d9232a48717542e185d10b96280a907c21b076948369068a790fba29f2906c7d90fb629d2239c027003211ccb2280daa3ab49c4ae851cb84820e749324a5f893e12a452f511986aa48e2876c50f1335432e3ec861b2a9d11ce1e1847308be27ca7e2c0bd03c13f0e38895768f170e0c3c54fc18d120f041e1810509293ede111821d04053ece10f82cc9f1f19f42464f51a6ca4c949a347a3820a1e8a76cc3530e260cdc19a822b030a580c3e84163836e058c10143d98c5e0f625bac24116e93b56251865d182d3b4621d8e9a9d9f3a6c84448db91b612ba766c2370a9a4a32765c03b00863e3a764c0ab08713b0e29b84de9d7f159c9db4ebb8a2605e41a193f69d730f9c38e95a49d631c4ca0c4ead8922231a755c1f925fd3a7e55b935119413a5eaf18c7c9d2716fca484c119822127c60f4e8f9b323a360a691a29cff111c84c4e7b830636e267ac71119e92e1e3e587c10ea510b607f842c93571fac4d54b09a90e2c7a07ec0fd015608ba576cb85170e144c5764b07960e2c22735cc07160a144c6054e678306141a732c7110e3a0d5a731c7e529bd397e15382a31cb7194c1bd4e4f815a11ba725c455007a0f3a71bc45b1ec524364868fc3121a38dc7d94e1b88a6386a71fc03d272d38de48684531f3138861fa85c70871386e22090ee9c23160c29684dc981f126c6074e07a19e10f48654dff86b652f414e442d885a21826fdc5ef291937b69128ab496cf127c5b34ddf8a1a0d140bd91cb2a1d3756a8380809ba319f4adf4dc18e221d4a6dcc7110a0d36d694b83fa9b6708dc2a685a29b63200c31990aa9293160423a47858f0a252434c4da597a22aac0398b149b331c74aa24d9587c215726c8c19d29250a160288284918f231c94b4285850a51aa6c4c46108b641c26c1c6510a6610da6bac0ad0caa0a9a6b9c5332c8504ee09d88429ae31ab4a1a4d5982f252746a941e1835e0e0c0f04d518fca0e74aae4d4b854603fca454d35851e4752699d2470df51e6637487989a53512468fd173109a4ac2132c87f0d5e04c442587f304ca45fa689c5c90b8218da685c593269933ee36182fa92a31f544a84cf989c239dc26e420f87c20fea08dc2bd29da241a08ac115041e046a66fc3a502f2210264fc549080e14ae2d185ab0a55323e3ed95ac97730a14144873895cb1d9c91b4ae18faa572a56cc3e12b7129be13b82750b8e4a7247fc7eb11fd29962c0968294830a8c05295ae935b0974074867312da4c9408c47cf8f8e1f3c3e08e3323f526ae1a987130ea525ce33987dd2ca212a4a8c490f921e3f147ce84531f6d25a6625834517d125064d689ab005924fe30d8292925b116422b8f9a85c304e417049138272531417049118bc6094a487c90f08aa118489e490fa232116c87f490d921a1154230913a921b445422d90fa92171f2cb0d833891f3540411740bfa72a02fa2dac4530b69030e22a80c291ef17bc2f19090818734d406148f1a41a116c2298f9491bf171c2df863291bb17342e2863291af0934b2448c7a346455a462ce3d15ce534a460c713066d0b9e17383328fef4d740ff47b78fee09a239dc28323a51a5e01c81d30189199e2f494ab2af5187e2fc861e8b6b260422a84511f81161632286668a4b1b6449f8662882f128c64340779cca01dc20b85251d3d105e20b8d910bde38444b545258b22)) (q (ReplayFast.packedGroup 6 0x197420c840714723f0496a8a150c7626421dbc13b083603c21cac3c107860f147cf84e51f4904ee0158021004e00641e185110ae224844a04137878204da078c57101e104de9bf88cc81e304ec52a40ed93f63f0c0768137142600ac0108027003204e40788940827304e41ca857d13350e56289857d139d04e62be89d0826f0f04abb83c3078a141411187c50a8a072c09b81391a4d0b4e495891f1b65082e5218513148d04e60158021004e006409c8571128104e64c7857104660f04abb87cb07860f142828229092a088c3e28545074a08743df8fc314aa293c5258a570b1206c43e987590b5e4b545298993142e03aca4041378ae600ac0108027003204dc2bd8940826f3f0c2bd80f194a2144c52a40ed878227ecabb87cb07860f142828229092a088c3e28545131e0e940b98fc327f204dc2a383b7087603c409c920d041611fc0e582330b060b4c53c8a7314c229f42518db3080e245c765890101d90b4e0e5843b07860f142a282d90a26297453a86712b220e545114139938e27ea078c3c113f655dc1e28505043a1efc334813713f60f541e095770f960f0c1e285050452125411187c50a8a263c1d281731f86151c1db847f046603c453c8a7314c2125c2038ecb01da2414468847281e305cc1e1851314e229742038ecb088606c42c48233074a0edc076890512122344420934901d6286c169899881db06c44ae85270f6204e4a1d8d6111da03b4078800e88ff0edc1e189b9137a26d44d789f30fb608dc0d88497080e36cc76589171202201429380ed01e204e43fe943a87ab0f54105c3c12aee1f2c1e183c50a0a08a424a82230f8a15144c783a50dfa3f0c2a3847f1372266c4de89b5135e27cc3ed857f092e101c4df8759041624ac33b89a288ff0f041e2850508fe144c4e78a23043a088c240c39927cd11fe1e095770f960f0c1e285050452125411187c50a8a3f0c53c89d114e629845148497080e245c4658473a69228721eac3c1078a141410e85ae83bf15d44e441378baa170c2e885cb13ca289409b83d5139a15d4533847303be29aa239c57d149a12042ea802b0042172c1e18473143223fc51382f704fa277412e9005200e11247ae441594a2143c4a043d5826e10541ea92430a1e26f409b841508fe2694240c16d0de249e223fd0ed139d10661e083c3078a106220ac5710aea105220dd50723a9106689284e52235105609d89ca826f489409b413b8786248209bc13702760f562869242827704dc51285d50b8617442e5813b14ce077e28989b082770f0c2b88921149904de51289e5026e04ec5359119144104ee0ef813713ca48e450681cb0baa00ac00c835506a605c417b8a3503a604ea0efc13713ca240c51689d7089215c452a81df0de2287a0efc1cb005600641e284dd24720d540b84137944a151c1e183c509d204dc5338a63046e21cc2b48a3114da1d6c1b087d7070620f444a815112de49e43668788826f13a44f28a2b026e04ee1e2813b09ca4d847c9413b87824d847c6413787820f0c1e2813702764d840e7d0e909ca436a09dc1d3078204ec27281cf09aa4d847f041cf89ca0f040e78d7121c9073e04a803d08920f244539177083216c4a32413b87820f140ef84d502764d8486f413b83a6073c11b858b09d613b409d87d726c202541e28e59220e00ec3bc91a5286a21342dc917708fe106a09dc3c50276441c01d85ed2c3a469209dc0950b160edc1e2803d08920f2445388ad22ee251420c84150b6216e41ea84810da61fcc75a813a83bf074c1e293611fc904de1e083c5120602544eb803d08920f2445388ad22ee238c4a28419082a16c42dc86470c9204dc8628479219904de11b858b0a8e139427384bf1c7604cc09b81df1fb220e426a8927218e1f5c36949d787820f144eb4a2b87820f0c1e28a7110e6159c2b48a3314a229ec1c18903145a11244ebd0b909ca42d2274c4e9145629744eb8a42945713a45128a2a945b0f041e28f8509ca3e22515ca2b0a1e26bc4eb89a89457296451e89d793ae4752466d27107f513a692981b10a3a072c5128547005600641e28583119a29e45338a510dd213742398a1b137205c411983552c0213a424d899892070f041e183c52186139486448cd836208dc51585d5005600842e180270ba2172c00c89b11282125c4d184e9880e0e9c8c1867701e623346b0890309d2149a515c237036216240e5802b00320f142878a6b149a1ba424b84dd02e211cc50c8355230603cc75888d519be289a512c9e507820f0c1e295770a0a3f0c37e87bf0f8a1f2c0b98223043a08a42a284951ee6263c190888d144a26f45398a611456274411981b1232e28762398a1c94573f0c1e083c50a0a08a41e195770f96125453082230f8a151453989bd0dfa05cc4c78321111a247c10e87bf145219a453c4a29847615f42bf8a5514fe125ca084a2593ca0f041e295770f7e141410e8f73044628942898a2913364f9c4d24a298a260f041e2850504520f0cabb87cb092a26bc11187c50a8a26d437e8173131e0c8444682370362465c4d1c473134528964f289c72aee1bf41e083c50f7e141410e8f7302e6263c190888d04520f0c3e5849504461f142a289b914e2297451289cf046606c42399197143528969f38a22942715c42ba89ca938f55dc3df83c1078a533c28249a7880e) (q (ReplayFast.packedGroup 6 0xcf41d3824f0496282c4fe89e70b1206d46cc89f90f52267243dc90313c12086127824d05a64a2c4f4425f847235641ad825e8f5314440bd823900e64e8a15bc51328de0ac61a18779123504d6912813484bf228c125824d04ba01cc7794135826a27fc12f8587138208dc127824d05a64a2c4f481af11460e9c4f0835b06ba240c4ce8a0b0fb6144c15b833d069e279c38187791ab20ac449442b785a6093c4d1425f803227fc4e0823705a6175c2e285d30496173412f82b70f524074410857b2bc227bc4708f612042113c80c48218ad20b4a3d4c2d30a8e15344d789fc856f228c15b824f049636644fc82d5140a1f744cd89d3133a282c13f8281050644e212fc9ff138208dc127824d05a64a2c4f4813511460a5c15c825e856b0ad44f342b991460ad415bc99513cd0ad6127824b1b3227e44cd89d3133a282c13f828105061f6c89c425f802e009406b898b13820b4c3ba824b1ec202f4979902084333a0c451413585a6228c127824b056e0b544ff89d3131603a409a887b05720ad43d4866b04ba279c6cc899b128227e44ce8a0b0c26553a09ac2d313a60b544c58993114603a42c389c1046e093c126928b13d206bc4c487e5074e175c2e285d30496173448f88210432046408884a5093e02e405989f513d619f4b378a0b13623ff482589a504be04d496d49b18fb6270411b81d90b42144c4ce42b7856e274a4d7c765246d0ade16988a3055a0b5c50282450ce649944f0833d1146240c1a7899d14160adc4f349a98d5e50d24d2c24d1dca415a15bc25d02f21c0c15b49a38dee0c424ccd0d5088e42da4cac25d13a50b4e127824d05a60b544cc8995141e1f544d283790eae268a4d2c99905a6283c3ea899505aa27a43ad89a393c2268645189d304ba19cc1d3824b12062374505899d0c361c0ca008def278126564d0899513cd26864f388a3133219cc1d3824f049636644e98a0f133a27a44fc87d50eb6162c4cd8a0b0e0224a44b0861b068a598a4cdc24f0496266a4ccc2d3132f0b545024995849e092c126837906ee1f146b2498f8f7e25e610e83b489db09049ad42d391460ab416b897913fe228c1d3824f003e092c1268017131e26544e98a0f131626443eb80e9047a02044cb899913ce09740bc8ef51de60d6c4f089e9120613b41698a0b13fa2704289959e933300642eb824f0b8a174c12585cd1b3227e496e89992ae2266e1a99324933305ec3eb83450e0253549fb87812b15265e451824f04963be40e7825d050618bc4f38a0b1b32553c4fc49959316274c4c9c0731323175c2e285d30b9a55ca4c7c5d70b8a174c2e689ea92f3228c156921f05ad073e12581cf1e05240e1278355120525de127824b1b32175c2e285d30b9a4c944db49758fba19c496293649147274c4ef82d111452546b138f6692831f84353492b8fce59ba481c6f10621228e4818a05114624ac4a088dd06aa27824a0c01f0496005c0408f429257007c1258017010257c2451d22513be228c4a0892b132d250691289df114612a42508a5a925712744ca4903859e277a46bd015050642c22b2c5650871228e082868911ad191e2be816d09c11866317920284c708e4039819e842305e411987030fa60e943ac8553036216243c48979042225d44bb896f02aa054c4448961114608644938d5328021ccc8fa92c1011e191c35b861904c513b60e384ec848f091c97b48cd8d060b3244bc34f2cb1224611983610ab2225c41e891f033211fa41cc7c50f7e0e34907837a8ffb006457480cf26b91fa63ed80c68ef31c0c0bc8833111225840d18d530e6a1d760a894088da70e7491b42df84d616dc16f467780321ba43e296571a4119a61bd83770ca639a2324d6630eba543a31dc1f901464c52314cd23175a154c68c45d58bf2178c6ab45d18952128c55645cb8e1e18422e1c0190ed61dbc31445ad9e263c5435b8f488aef3e1c86881d51fb513b6127824d0ee20dfa1edc3db2405006600c89f689d7097477b449581c61252274c891109d139e3898338896f201441c81da88ff1f5c2d04473871e3452221d12b1f5a43cc2278f9c804f1634013441b892e280a20cc0bd1f2110561e984b724c10f5611d93ee878b1ec424143c38ce654a21e0c7db13650ede953962c872b177ca50893085a70e3c893420b868a312a0efc23b2b41073e1d488be82730e0c947402b87320c5a013c67729810086ae48918803300ac00c83c1078a008401395770a0a1efc10e84d709b204e4aaf817082730f1401084d902da04e209dc33d239504e60138fc3189604e428989a482730f041e280270a0a087401095770f7e16b492140218042009e4fd80270a1e2682013d225248500860e7857502760f041fd81390042009c8df4139839e072c7e185770271073e1e083c50a0a0874abb87bf0042009c334813b23860fea09dcfc3041626a209bc6b725fd03b630d917a804303b409b802081e31f7424e867105a5008692980f101da00ac010802700321052078c0f101d904de1e083c5026e04ec0e7844f03be3e4a09bc3c1078a04dc20c84491f7213947d041df89ca3e320e7c3c107860f140e7413b88c2111c1ca413787820f1488284e521c503c607881370ae228dc2b1937f12a228fc0ef8a391322101c05e839481e304ec07887e9076e15cc2b88563146e28fc5248a4503be) (ReplayFast.packedGroup 6 0x17a47364cd19da210fa63dcd8f1af636345dbc4e523b52ece14095de9763163c2c99454975b10fc2a38475087e29e418687470a8e1f243e1862988d6372474983a90f3d146e2c785910c52146c2a6854b17612dd601d943495fb3114623854b189929e621f854714f229ea53fc5ed203d29f6728953f1c0129eea6e843e94f311d443485cf1b9129d636d85b9245929ce7178d8f032a372a538c197033235fa531c03f2bfd297670b84e51c29295e3be87811c8d2956145807a81db1c043ec80ec8f3b1f243e1879c887f10fc52e8a5514ae295453185472a59147e745851f1d51296e0b68b7494ab164421f8a5b14a929b6606854b180929ae2a3951694cf05ec1ea4a63887e163c2c88a611a8634e42a98bb494c329645db854b176529762c78c7c94b71f242a386d294b315342ac8d3c91df28dc66b43cb9d8239846ae88ef0795295e21f858f0b22552a52acc7b0a96320a529c1d71c8121a643484e094a3203c4fd4463802252e222cc6ad0d5e3974225d5351c2510fe22c843f08ae112c743443f9d2a10fc75244598b22165490584631b6e1164752446388ae118c6d54a4f8a663b0a2d4c5490b5129363e587c10d0a1a04370874e92f345b424b8901122e167241cc34f107256a419b87bd12f123063f589791181292e0099212949301149c246ef8b2e34ba370c6ef0dc21762523c7ef2ced29165738e3c9487143caaa4a3f83e6022a51ec6af0bca1dfc32286db12a645cc43f8dfe94730bec17b82fd2a111c5638a81830a0928de6688cd30a9e33822b6c7650ad928d6388874e946715c42704a318fba1a7a517c0e9141d28b611a855b1f89276e0e789da9457130428249d3839e274a031c06700c528a631686270bb1289e37487df12f928963f2952a9447271c1004a2193e6080250fc4370ca21e7a50ec25b24d218140ad456f84821f941ce81bd1d4615bc9484a1b820600b250cc57b0f41285e26093d70ad2463250ad4192c6a1ba469d9222942706c411b852a941f12a411e92bc941b1284a5a47158a0638f438a82f6908f211c1ee44bf826612fa505c7650f35281604f95aa94071d642a58927122e11fa4ffc0cb025127f62aa8ed4917722ec02b49fb806652fa4fcc6072c950fbe8be94d0803300641f743ed80320fb23d5c0190f5518c600c8630895b006425641c1803207023fbc0190fed27de00c966c93eb006490349f380324d724f7c0192cad234e00c88d293d70064b3349e980324c824f3c0192c79279600c914c93c30064abe49df803235da4eec0191ce5275e00c941493a3006469249cf80324e024e5c01924b1271e00c9388937f0064942476180321d824cec01922b9264600c915e805b006401645d9803217624c5cb391895175e362852f0999173600c91950ca60fba2e2c03f13510ae62278461204d073e0e78135003e092c00b89910572262c1d4899d01020cfc4e542b99322175c2e285d30b9a0ae419f95728573073c4f089bf13d226444518135075a0e6c1d482d5141e28144e3875b0ce61f5415c89f9139b1c444dec6f10e9d26464f0824b13ce073c09a801f002e26444de8a0b068a271c16a898b01020ea44e5c0731ded271e50581cf026a092c50288dd0c360ea480949bf871a04d20e7c9e1039e04d41cd8a0e839f271c16a89cb039e264230cc7e70c31073e4e389bf026a0e0400f8017068a02040e7862f1415272e4e382d513c2228c12e81350702093c00f824b002e0e644f3898b138236644de823513f226740408a0b00e6073c3e98613227127262c587012572097a4e3c9e11146097409a824f0496279c4db8a051b3226f41cc89f9133a282c46e89c104660d143ec861b2c1244e24dfc9e1114609742e285cd137e092cb1189b71e0526fe31b89e7137b093c1258351264926e62ac951a936f0ea409a49b5824611d24d8c03d079126be31787112721269e7af82831efd208611b8820934b153c4d349a38fd63b624bec76512f90a5e2eb8296934300ec8d249998bc63ada173c18105cd265e2b39588885b1a042164995806e39524c9c0371d41262601b8e289207006415688a325292386ae284e090f708dc94648218fae4e0a178c23b15f90b4e81e855c8573162ca0642b58bd2458214bc71705e1097e11991e0843304d42eb85c506161d1c37d413580320b4c481813505aa262c2bc89ff04be27bc25287e10432175c2e285d30b9a47e4470899905a604d4481857913fe0b544c5823d0432092c15c901884bf0a5c481887b1316097c4e9823d0432092c12682b51ff90a5e48182d310f6262c12f89d31146208411e843b04321dd41258297056a4084afd9016856b228c12e82b49207262450288210432228c127824b049a274c12e8ffd20060d7c4f0890313421f64505498985a604d43f289e7112e278243dc13523e20b4a10cc219131227ba10cc13505a621ec2bc89ff0432128c4cb4989826a0b4c8f8821890f7086409a82d323e227bc127824d05a64a2c4f4821902120094125887b06b6402484085e91b123dd48df8e051e2121ee4f785d3026a086411f82d310f609341259001004a46fc785828113a521ee2bf843b040a453c22f47a981f6218212fc135266a27fa10cc98b13a604d416982190fc247e48e5882110f61ea450589fd0b1206d445180e9074e007c00b808104be26723d4c8a301d2)))) (q (q (ReplayFast.packedGroup 6 0x3854127950b09ae454459b86bf06720d6477295df0c0a229c14585d922e647fc6c38df70c7a0ab40238e030c520a7a291c005087e39342cc8055087608ac3e682d907930cdc1e4451b808200142cc843f00aa10ec11587cd003a05040ae83371c9a0f26aef827f0516378c9648d86808300142cc843f0876151c2c9859109e204ac00e815d1c9a37140208e7882bb164c2ca88a4800b166402a85470456164c3e68591000a54d419b851b09e200740ae83c91b86384c0cc8523063659d46f045238b1e164c5968b45137a2d0c5a34041833201045b443c982ba164c21f85470b22146c278812b045601543e680052a6a0cdc2cc843b0bde577c13f828b079236ec9648d788793066493d415d8b2610fc2a385910a3613c400e812b002a015421d8e611b9601045d683c903aa22c46d7882f02ba39143e4451b94f6001469b85cf1b922eba002c43f087600147308ee51162215c2918e60800b0f2c28d854709b2135c2cc800500aa201c125860504561f3452a83370d7e17640a083d107f6092c21f854700ba011c016842708d529562a384d909ae1664002880722a24b2421f843b14aa39746c6828b2bbd295652a8e131b0a28ec0ce8053051600d4a4f88ec94ab10fc21d80431dca229c45888e3102228ec6be819d00a62952403c43f00aa10ec11587cd067237a46f091511dca2d3c6eb40058a8e10fc26b84d907a2015421d822b0f9a096c19c9151000a476c4038bb714ba397418d827f00ae217c45783c70bce3aca403c547087e136426b80550f9a08ac12d833922a210ec7308e190636201c1e388a722ce2cea403c8071cc100162a384d709b210fc21d88b3114e001473083c7100f179c76040059166229c45c916b00aa1f34115825b067245441e8843f0876201c52e8e131c2e0f1c1e485b30009201e45e880706362cee13f80568b330154116822b0442089c7178b3b0b3238345df8dd9178e2b2c7164bc780aa2efc6ec8b3b0f3a10fc711843b0a8e134c69b8e350b9e17ac1e388a7116638ac32f8e271b9211d25dfc0550b3208ac3e6833716760f4428d92c907f5166659d83d10f3a015428d8227045a08ac1108e2f0796151c2c987cd0b22093ca85814109ae38b48a886bf09ca0ce430285d900aa089c116822b044238bc21f858f0b2616441fd8e2b00ba011c2cc802d1aaa109c6a44bb3aa16454426b4b3b80aa388c7428e250b2a4d7c6bf843f08762eca452c60307e91e7602a843f1c4610ec6df88a5116220bc2a385930b2213c400e812b002a01043ce8e4508e91e7602a8227045a08ac1108e2f14e2057228dc7cd00aa1f0c2c9858f044e08b411582210f3a146c7174acb89ca2edca3f943a8f3b1e7402a87cd0f86163c2c9851b8a364fd2539d31d10991e763ce8deb04fe21a250ed3291cc126f602a87c30f9a26f2434c43f0876577c73047c9845a08ac110822714e51e761e592870f9a01543e1851b8e9e1bc4a0c879c879717c428d40558b26165402a929704b61f243e18869079628740ad85f10e8e4a041fd82d1260d29fe0238170879701542c98595252e21a41fd8547087e135c02a84e102860f2c023927f02e229ae069930c94af07dc23a486980aa136c53583cb0f3b163c2c88cc48a37151c2e0886889b7096c0ad85f10e8e4a1a1e5c3cb0eea136c59d80550f3a151c270816d0a351e7612d87c90f8628740ad86f90c6d136e1e585470de213841848a5687970f2c1848547061613821e5c43f0876151c2c785930442089c2c8879d14fe2b2c0a881d70406136c5df8bc50de22f1c28684f102560f2a565c43f08762b2c74d8dc29597151c3ce8055061a05b443485c90b82146c2c98595252e0d541a7926b04ee49cc1ff4a7f887e10ec565830d05fe392470785ed14fe256445783c71c712b2e2c9859500aa4a5c12d843f0a8e088411385910406136c0ad86f90de24a1c27883fb08ea048c01193d889b7151c2c9859109b60c5252bc54714ae373a49bcb5f29e11cee2dc91b888e3164c2c88595003600740e2d5410871015602a81c51cc1015659d8055031e29e43a3851e838b29e402a818f0e8e2cec2c7859327ea29e402a818f0e8e2cec2c88595038a59ec2388e8b290a10e20e2c1c5087e10ec2f783c7114e459c4598a7900aa063c3a385471bd61cec63d84d905020c3473e8056838b2cec02a818f038a29e43a38e790a3f163c2c993f4838b164c2ca81c488e3101453c8b3b087e10ec6f58e610bde0f1c02188b110ae1cec28f847104a91cee21f843b0bde0f1c458882f0086134c3588dcb0256057c0eb8da888e310fc2a3858f0b2216541408d8f08e23a740918aca8c53023401640558c52054453c80551676151c66884d92a6a24dc73093fd0e7524de1418dfa8c5329e43098d9d061a2cec21f85470f921f0c49b87210c522ebea65843e926f184c6ce844d00aa10fc21d858f0b2217544998937115e3b946d381f70a361ba45d78d1a99a32d7c5314933831e10fc21d85e30baa24dc49988af236a3b9471c8e6d087e10ec3c191890b0a29f25c1c54b17051cee39d8e12967710fc2a3846b167610fc2a385930b22165423a840307f2028c02f8e20975b01040af923f07912cee5d68cd1075229e43a38547175a17c459d8d3299a3164c2a3859109e204ac53c830b19a2370c71c803f03ae057c415885304b2) (ReplayFast.packedGroup 6 0x148dd44e5800a25c225ac00524d111660029222889b00148ca444b800a479a09ec005027904fe002813e883700143e8422f800a08ba1e9c0052cee4e3a1cfc39f2c710f2e4f5874e87930114722428797f22fdc5f18bfd17ea106c5fd4285800a078c8c54227800a193c2e642218bbe1b6449a8620831f2f0c530415d896a1c1427b415b84ba0582002d361000901de377960e800b00147304041a56200eca27400580ee00143e1858f0b261f342ca804119b6351c5b285111a9e05661aa874e8083395c0028e7108b201040ac8e4d00be05740c785df0e4e1b644aa87f9126e1a54736415980ee11e4728953f1c0239b42c9858f000a39c422c85e50c8a0564390945482b30eec36c895312b2212c47e83d30a2901de0028e7108b201043e187cd0b2a2ec4390874b26be393472b8077093a125c23c8e512a7e380473685e5021b191429240778b2a01043e180050f9a1d2c9af8e4d0e9e1c84738845900ee0d449648de12aae22e44a283c90db101de2c985951666143c66c400582b2369c0868e51000a01dc2678e5d0082163c2c985951cc20a140ad935f044e393472b84e508f2290c6a3415b8b26163c1108e61000a01dc26a8dc3007e133c72e8133031e056c5af85e30506298c12b943d16722134288830111c650ec7094285800a01dc11084d51b861d1c14242219cc2388c00280770b1e164c11084d51b860664113818f02b60a1c583422782b2369c0868e51000a01dc2678e5d0082164c2ca935f1c9a37c472b42218de205646d3810d1ca2001403b84cf1cba01043e185930f9a165470f8c4b0ea64d7c72684e519b211e472b4159800a01dc2678e5d0082164c2ca84d51cc2370c0ac82850de24d7c3a38e4d1c4613940cc8b3482b33984002807709aa133c72e80410b2a112c9af8e4d09ca0564110830b079508866e180b10b1e164c110822703fe38e40e98af5177a144c5dd41599cc2001403b84cf1cba1654020844b26be393427285930b1e395c26a8dc30072056471181991db62db45b18829092e127c40a80c088973984002807709aa370c0c7815b16be112c711872f14c5112e0c78b5f02b6001403b84cf1cba13546e181331cc2163c2c985e314c637cc59c830b1c710a160c78b5f02b61c845314159812a024c53e407b8cbe11e446188b68083112c03d8041051605640ce8dfb1ce201ec1458dfb0bda508c21f80531679056603d828b1bf63982020c07b051637ec730800500ee133c03d828b006a01046fd8e5d02b2370c406882b1db505661428d911679043600280770b221654aac407b82b201ec2268e611d3a363c2f783fb07a234c41408e052bbe043428d8dae89b7213c3fc94a4889b363c22688551cc24d1c1408deb09b63b049178ec48a3716442ca843b087a2d32226cd8f006a22bca028e6080f701ec225d3611b0911160d88ecc8797387c625422b87f6180c319407b82b208ac03d8bb086731704319422d85a2498a03dc72100f61d1c01a822d0bda4d8422c86d912b6215c12b828125de2cf2116d3611ce101ee3e187cd0e960ce40cb807a8457056428f822b06aa163c2c98cc30a1e331a115c355165d0566110822b02b208b411383cb14e238ba1e5ce23000a01dc2f792a31c5a133ca9a8e35079638320acc1591b7d10fe01a82811c6101ee0c7815b00f637320acc00500ee35fc2c9859509aa05647118dfb050236d46ec43cb8bd64a6a0acc22d04561f0c2c785930442089c3e6874f02b10f262f28e6c80f746cc01a8051050201ea1e3c02305510ce6002807709aa367214fca8f151a1434549405580224ec2020c00509aa01da002ca79000a056c0c78055087e10ec0208e230bc60a0c9944041800a29e40ad80410792063c14388690e5e312c18789328083151c2708041000a36743ce819902b6063c143843f0876178c50e4159a7ea38ba020c055008200140c783cb02b60a0c14f91d31c1a05442c885932a16056214fc04100aa1f3411580050796056c12d8339031e178c5af843f0876367422684d322a2368c7118e2d1c1a0ee41e384450d6e229c3968e26808300141e5815b031e0a0c0208d9d079221a43978c4b0796163c2c886f715ed010602a87cd045600141e5815b04b60ce40c782830bc64674a1e8855025620b435886b300821afc14f43cb800a063c2f1843f0876151c1e5828d0a3605448e984df2652112a28dc0051b3a00140c783cb051a1f3402a87c30e9a178c21f843b0b1e16449948e710e52312c0b68afb16e615345bc43cb800a063c2f18055087e10ec7118e35078e22b44a283cb1c1a1abc6cd86d88797151caa443c9800a01543e187cd0ea50a7e753812b0d660c1417b40419d4e000c0998a52800b015421f843b0456164c3e685950b320014020829f252e4d7c0ae8339009a0f241e584d30a36148c0218ee5114e21fc3148d8d1afa11c47444629851651ac43445239cc22cf46c2827f033a00d403d451b9012204443f88b11dca2cf47098e5d08e30c6c17043cb853e05742a384d708e229ea1e4c5470b2616445d9429f808200142cc843f00aa10ec2a3822b0b261f342c88e791c9a0a7c02683c92a16135c8a8833900863b9402e88b11b0e2044a3643c9800a10fc726859900aa10ec11587cd07910a7e002843f1c9a146c02085990796015421d85470456164c3e685910a46)) (q (ReplayFast.packedGroup 6 0x15942374d3b93a634ea717c3131c5b515c26e4e2b89ba13842b584cc9acf359c2374e2988de10e4711c56708e934ceaef90f6910b530c44282e0866f0cdc125833288af34cc31b44519c46114422b90929c4f171c00d91fe9c4b160c29884dc93d3560c4f44e23a14e422422e90a29c3f1c142834e19a15e423c22990a285db0bb41bc42eb85d60dda4dfc6f3137d385e4c885069a7726fc69d4d619ac23b8c2238ee89ac311842248f3c89e313642c784f08baf175c270452f8a5e1372010c7d70042168a5a4cd6116912f0e5e1841a9c2b0e0c4104e138092528a707c0ab0cad383605584329c0701948ff4e018c5617626f9c0c9019e00b26f8cc4718964eac5874def84ba30e26f5cc5704ba30ca6f4c1e315d1351e2898d469bc71b34b204de18eca106a6ecd6131baf0a3c9234dd1ac7e1e6a6e7cdd10d4d372e74d8f20818700f40614d1b8f8a346a635cb1518de143c6354dc98d4e19e433d80189b8b13ec1fd4dc38fce2e1c3534dbf924211bc5e94dbb8e0231e26dbd21b1e2d34e669c956b005a109c2ec4db5a1560a3c78d4db3aba631ca6d7d16f04b136ae145827f1dfd36a6ad99311137d369e6cc8ae727f1368e2e385cf0e3e112a6b2c7e70d461d042e14a4f88361c145278d64948b29146cc4d9f962e31e42878c7c998b19ec6624d9d826a0814103804713e526c611180af133902fe01e80bf13611ff609a87fd0405366e06480cf1b1d36463da83f49b0b15546c24d8f933a00b41178149067536361e984d6948f07045234d8b81e6512a1c9c31507260bea4e7c0d3047e575c57481290c52273a63dcae9243a31ea5a1c51b1685361e00d83f49b0b156c5c24d7f8e32184269cc1831a7135f68068283212119fe33f961a9af71efca7b4d79805a35de09e858f09b935c672584552ce52cf602185f905062cf26b3c4390a6a11d246dc0ab038210e232fc45311b648c2325c3e9005911e628995528137192c04d847922e2197a6b2c6510ee535862878cfe9abb194c20d4d5789fe13722ebc5d709b93556300871e966b152c59a4d4f8fc21e6a6a4c6ef0b260c5219bc71b066d351e37e95529a7b0d9417a85cf1abd34ee32b85d8855302a41544d39898a141269bc76f0ed628a265ac5eb23f52c9e5938cb1196934ce94394129a631f6439c4bb38fb61f4c6b3437f86fe1dac5d946fb8be21bbc37d4d2f8dde1c1426e4a05809228124e7c0f5139d349e3e587c10e9d349674691ae9a47180cb3e4d2188362f1e2258bc69a37195c2564d1982ce00b2435c86b110a50ea685c76b06fd33863e28ce086d70dac3ce4cfba1121ca487f49f5819227d21b6c65306d9338632b871a8ee31dc4a544cd9808a52bc4084cd18e5a037a662c679003251d25d8c01b176131ee03183f486db0db41524c01884221825fdc7eb0d6123e63f588f88f2b019413a43698f8a0da419d47918f221e52361c21f2ad2171c3614bf98e36106a5fbc7df0d612fd62ac955084f712d413d4be3865a106a38ac2090e292f1e3b585d89787342c38c85d892f315544bc4bb38ede1762571c5c717651e563ca841a87e320341f8471b8e361c5c2ec429f95c60a7a5dbcad1176d2efe15688a30d0e1a0c5dec0192a612eee328841a976f129456e4bb38b9e1c7a3a2c73f0e8a106a5d8c02303152ebe91d841a975b164c8a9436b86d608ba5bcc7ab0d761dca5b9c0a10cd20a8a5b6c09f01ad08862fc872704412da609a87e113ce1e6a5b1c71d03121cb44e84b5f8dd62d3e3ef879a92d7179c22988db12d52d36112821f04052d1e0fa81eb045d2d0e0c5822e967b17849894b3b8bc24bf47254b33864a51da3d7c141005913d6092811d045d13ce48d891711e6240427984f50f5e2cca59ac75908fe246c48b88f3120213d4599c2130a512bee3d58a70951b2a345554af7815608ba2a0c1c10a812bd601c882d102e4ada549c14503152a36634849f18dd29f64c8850494f7032c0164a798e2255e21e5c01907950836321820c85ef164c17b4a718ca210e2531c37505512986896907f20c6433c09b911e85570dd415543bd8c860ef42f286ad238e47022e1c5c3083510960e08425015d29763f785ea94ab3d9c13f8f7c94a73324660849d198d29263f5874e8387070c0df802c948f02ac21b4a43a11206647f14a4193ae04a2511c4ad0f4d20e6172838d1071287693b846e8977130425d4a158982159ca0d49f992060b324e3c2bd1ae901960328061045d26f61129209229e1a042494971893a2a3a4adc05b00fa256602c8514882f126420b495583c608ba49bc0470f9124d628987db29f6464475d4933815208ba47cc7132a41230e3ad83830a2d22de12081bb071e07fa458cc7118ce197463a48a7886a10cc328854090d308bc4f987c8905f1c740c494ad1d1e00b44eb81c3045d20ae2f48252800b00145234063800a018a414c005270920460028a48901b00144fc4807800a288a3e8c0051429173600285cc8f9b0014b3c47c9800a462a07ec00501f91f0e00288f88f3b00145204755800a33ea3a6c0051b151cb60028c008e0b0014b3b46ef800a59c2361c00522851ace00292d28d630014b424629800a367a2f5c0051c65166600292408b2b00143aa4593800a1b0a2c8c0052301163e00293ec8a4b00144e34523800a4e1a28fc00526ad146e00292a48a2b) (q (ReplayFast.packedGroup 6 0x3c4657383fa94bf01cc11c8a5e8dbb034402546d7814611aa2d9c6dd0b661b5a785c8e115160c4a762c6f71a3315ec1cd87a092d71c44455c6f114911fd6526855c89d705bc68c4227987a089c762868d05aa3b542758f1b006a3c2cafc90ad214217a478888ab094a1fd2455ced5215a17a485095f91e3600d416a868d12d62abca99843b0feb42341fd83cf082622ac3fa905092d74284346847712d64232788cb1d00e62ad2785c2271daa13ac7628bdb115f0b5454c90a1094a22ba275cee91d8a0b542758a85163a30f4113904528aa083c58c849f2be20b44462926289d7089c8228f0b0a263b5476282d5156a01cc61e945507f60fa41688c33118a4c142758c569e17089c82294551daa3b1416a8c3d1642328c55c807305aa2ae41078f191e07127c6454ef985a22b9a762cec5161d3bde24e83fb07c22c62762cec51dd3100c61e4ec5844e3b545e58ec5044e312c2898c469da315ec2704ec590064a04afc4d098ed60a8a09fc11d027d25de0508963858256c2113c227179522beaef908c84df4bbc4bf4227844e09bc5c392511da236d2228c28b1e7d09be137845104de089c78d95f924c60b3c438cb0f00e62a92137cc3d0c4e089c38988710fd61d3c6238dab04de18bc5878c49154a01cc2548f3e90e31c4cac186270c5e57e4774874304de0b5c15682bd20a200648568bbb2136258c43888af1a124232137c713048a3adc1678976844f30f41138f0326e626ac113c22704de11467628b0e844f3bdc3748c3d04de3bdc6238e3b0c4e3bcc4e9862f1df20b5c316862f0fd6189c36f81830032089c4e588cd089a089410f8229120634dc1da8db90742133c8b195f108a2174277cc62f0fd6312439e862d0c4e1b7c00c8bbb1dea310424e95f084df3bdc61e826f1c753bde3f5874f0e2238ea77ac9df0f51349611488cc92ef4c14ac780650d7e0d9a137c62d12ee534c46291af1a4a468c137953b0d0634dc2264ef3a2ae52ccb264ee98fd63dc2772c28b1e952af616a8abc9dc7468c8ab85030a0a1834a594ed9918a09d45738277030e59f276acbcb04162c3a768c7eb0d623b2a766cd8918d53b2e5878bcb1d8b0cfc61c4d158fde3452761c14505f13b0675b80dd1d731fac68a4eb7848a1fac1da4eb5ac32585a759c9df09193ac657a88a1070914b626e852d09c10de669b8378804f08cc0134eada05a0a0c8854ea991c233e24c0d30d126d24b623a846f0a6629c22dac9810b6a24b26a6c4a71a9924b6496911308b63e5a0f8c04703e2079c4144965808244fa49fc93f0c36219c4b28d309d4b2e6c0d78c6099b7128c24c8cda9d471d2c3828a289d434e6c8ed4ad582da1b0a569c5c724d62332544ca8915aa143c5694e9d850640ca09bd075220243ac09b905c9d0f34fc12c40fd855a228c09e802d01fa11b42688e869d2b53ac24845278362149a747c3e31d1b107c2ec4a5984462962745c48f0aba1a046b64e5589c2395426e4b6792e212a45b34e89808a036e52580da81bf037c5d88cd083d307cc0f4822e9d0f3ab45734ce1828a4f325f2c7cb19c12cb62de929e9603312c5968c4b17ca0d0c5804e85a86e0cfc62d4e83892e322273fc145005919ee33d86109cfb108c0e44e739ce60062596c345165939e65e88c730c3631c2661cbbb08612cbe6638b2f0a1e330a67cc4dd09c233e42969540829356ec0a2c149028a08ba664cc4b17ce186c6644e558a621332725cbbb086d38fe326865108b2237a6f0c7511a4e3952696c7e51bc134aeac986ee977719345dd4bbd8c9a1a145de4cfd8ace4f4a56bcac51a552b46b0d855c958b2b4456b849f1a592b0e6668cd5093a334a560cac519fa2b0424e8ac29b33069411d958a8bab17542f194e899cb38fc7254cdd99ca125c66e4b498d6209ea548cb491a012a2e0a095bc905f20bc1278d9892e32a444b88a8a9807300c6034e738ca6193c3a24b2d86822cb26c4c7eb146926a669f89a91b1134fe0218d3e9b133d746c4900a9ce327ac2fe4e6da1a23ec40e98ff09cc33eec0e98ff69cbb2b9c1fc4e598b8e16fc2e78a1c8c6b171c2df86349caf55b44704e5587ee157269fc03b007e3d5a695cad51a56128469f4e518f8a1ef43a545d198fe174463e4e4d9fde3ebc0e990ce9c931c0c0bc95c095eb074c57a4e4799022c5c2888c789823520c6804ae395c6106a2b2c56508e90ce62e483389543175c22c4a0d9d3643da3f8caa118222a8450687f09c8b277c2494e41a47a12d2584cb09194d38ee6238c430a1e2c3a51cc4dd062a053451c84cc94cf2e3462683831875296610e81fe8b871f9c2e1495b8036256a509c50f14cd25d62a68a128fef12744ba46c3826a1fda164c2c90d8527fe2ab8a588ed703d44ff42ed8ed60bb25d9c7d917651db611b91e489771db425d4b4b8d7e2d2a460c353118118ee234863a99eb1284971476987ee1da20c1c18319e91e163ea8784804f0e9c01340f18b1203c26acc3a51ab1327e24b8c9e9c731f649684e359d7238f2061c5e10185323e1d28c8e9c671c74a5649dd826a27724e8d58313a138c654e8c069043335c65c8cd310422e8a2ced3170b3909be8d7826f2ae923c6478910d1f7e115489a443d887a114c73f443da13a10f48534e19a1764174887910d147a41d204dd05d21d640b4870809b21ed11462288e188acb) (ReplayFast.packedGroup 6 0x173612685cc8daf22941fd468b9aaa2eea035c3e900d511163ee84448bfb349c2f89594844f393c016412586da0eb406fc41b0bd61a2a063c227018e34442fe8bdf17a22f6c57f812517ba1f742c380c7044e1b5ca1b8839179e0e8c06f9601059e2f845e488c50eb619cc5eb8701125223cc1fe950e81bf2bfc09280df018e2f6c5ee8a992ca2246c479891711961b8420047918d121e8c08296468daf04945ee80df018e3c6c85586150dae04241678e051a6a404457390968dc30f44a878d6f17ae0f845ea46d797b604945ee80df153212a485045fd81be031c6da4125844e031c68881248bcf4c5c3b6412581be031c0928db517a104963f782d101be0b540638db517b62a645ef8bc90fb603a416a8a990d4e1004901866b07a24f245ea40df818e089c68880c7080636ca063c0df018e179c309812521423cfc6d2828b17b62bfc5ee823b2a0624744a58a310ce60b3c5e44125818e179c31c80df13a617f411386d70fea180c5e881251b551b5e06380df1b4a3d347378f328bcf037c06382d51b4a3d3416a8da51e7e3ccc22985e70d1a0b4436b8df512851b5e8de91c11e1a35d479d45fd8bfa0b545a890a11e7e0a2c5e845fd9b4a2a3479f45ab98ee51bc4a78e3887eb107c23742799d364232092c7eb059e3adc93187132b1e0c143a740fd963a501c58f40c7824a03f43168627018e274c11383fb00d24a5c573915704f2124438985fd0fd620e45a48bbb16f21d3a092c0df1b562bfc0638bd702f62f6c11d80fd0c5e2f743168627044e0fec092810907ea2f4c25184519e7e44d4af6903a87eb2f6c5ee87dd13a6089c21d9665141a2dfca228a4d0f52101420f841d1ce22f645f089b30b564bea092c3d117ba2f5c4e982d71532484425483f50dfa13e207ec0c701be184c07e8605024a11446d8451f99020d1458b445187f60f4457382cf08a22f7c5ed8aff17ae2a64a8a8bdd02f61c0425484f888a311449f08345163a2c7c2548a84824b049407e43b399463c0c55c41259df20fea07ec0c713a6037c1138dab17b62f5c07e80df1b562f7c5ee8aff17ae05ec5ed87db04761c04309822707f60f44301864909f250dca2284a909460b9c1f28a9917a609147d280d10ed600b207ecdab15fe05ec5ef87db0476161c30982d50d4a1a8c54c80fd07a2049424f84a517aa2f4c9f18493091a10745e480e317b259641d3959f16fd04966d590a11e7e44d481d834300e217a4539825881fb0b5454c8aff02f62f7c324950f286e23cc168965910722f245bf8bcf074e03a4a9c40c7824a037c06386051db20b4431985f11db2089cb2983fb07d2455c8d795471dc613f427d8ed9059e0b0c16289d309821b5c0b784d1060658dc91d841b07662d8c07e88f118fa2b1450640c781be184c6d594d317be2f6c57f8bcd0fb650dc0638987126a42b44b395ed123e59444578bdc8a2b034453d43f585ae29243708f3d119904964b5822681bf145411380df0de23b3206fc5150a3e0fec3c885150c5a189c4e689d3044e1bc45048d271b122fec06f87eb079604949bd8d9f2be23dd478241258b9e59943788d270c5a189c2378e231e162874213841f02ce3dec1fa838d07563c5206fc6f113a6599445580dd1d8204941c680df009238ba455c6270c5a1fac1e585cf2cca1bc46938a0907f63c2c02481671156049475b80cb071a342401686571cfa018a455cd911c4d1e464e683fb0f2236dc9bd83e1288a4d8484447918a2a147e11383fb22ae1c4c45545158a3e2734584904528aa18e411383fb0c0618cc2f888c722ae09e477195470e3a4e7428a86d709a211d42da8e968daf0c5c2708791075a2eba28ad455139a18e41fd90451612147c4639157273a1c741139547235e0cc47718ae7058609e4301863306723c4c543816d09a2145436b8f84918f534caf88e851dee2c7228fc8c7139a18e4822945511be089c1fd962f0c060f8474b863308de11d47118e290be23b24a9e94251b6e2b9c8ab82791dc646bc268851f07560c5a463c9cd0c724114a2a833913a6089c1fd860307d20f843198db722ae231c13c91af2a8e1c749ce8a8700920c0c2688b632c6e0ecc5d74a878be2089c18b84e10f2248ec7a449cd844e1a944e68a869f633a1459083411621273631789cd18d52a1e16a8db328aa41141fd83e11f620b445738a869f6336cc1fd90451df236da543c8c5150e57c26dbd3611b6d2a1e7428a87164134261d5838d059e34227d6c5eb0bb136ae6d595f89f4b31ec1fd4fa183ee03727cbc24502513b963448f9697e30d0c5f84db59b6a0a347724f9fa60a10027cbc1050599389eb2c89d3062e0c441da92751516164c17d821b267a1762678c33f19e1340626e84e109f64d2a537c2bd14de20e41528e2705452d16aea8d009683028c5384a87868a0d045a28a87093e2d026c8c16d1d322d5c6c8498f8a06263c2824a6f857a29ba7c9c41b101a1c7a7c6c01b003a58a40314f898e360cd27c3cdf7057a4a727c2c0dd2b4e0b3c9824f7b8fd63adc1da8fb305ad3dde4f58a489eeb116c229827f1ec53dce9f182d69ec317842f390b09ebb0a8416b4f578be218ca7a4c22706262a2c27084dd03fa3d2447083fb09f60eb420d4f499e26037279ec64f0ca611325afcb5f0f8a17f278cc22505993c5e0a282fa9e2b07240314f13859e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x151c26e8613067a11bc50e8bbb083e194437e831505b2515c1be81ab0bce29a46848235006e27c658c849f163900de01b89f1195e328c6ac8c5694d3377c74d8a6921f928e66f58bda93e3127c23c8c8a8bcf27c454243db800a48943f7963f08060fe41ed8e710d4e0ea46a78a4b244219e47148a86800b1fbc59f85e702da191c1cc824109c21374351856b000a0f4c71594bb1a99179e912835528aa0d3c1aa87ef244a0ebc4e98b3f0c4a18ac1d486a314723b340b7816705fe361c47885e71c4611bc77b953d178b4d8470c4a398fde0d3c1aa8d2f1aaa28e259fc40307f2017c6e74ab197b22f6c2a58be088bb584422e8e1e8bcf1a344e982d1069e10bc6d18d210f8a4a222cecf050bce2f145898b23163a267c542859d15dd179e2f389f1094a01cc6c88c611dbd27c655a84791571179e8f68073156a2ae45588b3f271510be6418b93155a27c462f85e718f907060e0842f17853c1657f8b7f17b62f7c54c89d517c22f3c98b825e98c32e6c652838318c1398e01f8a689caf3ed47f981d321a925c64b8936123d1385e0b693149b0b3cdc796844f1dc1131601184c51c2d2d766528b5d15751c5671e871494730c541b88a3899cf136418684d699c7312c5878c43277a311a5e2cb1d094a2a120dbc1b704052f0607480f3155d2ed604e8106946f1b1c26f4a1397a62f245e78bd526aa2f624ffc011003a350a477c8ef19cd1b166db86c5178502be057964c91df23bc51b854919c527ae6c289eb1711063e4ff818f176a2f142a78bc093d7155c61147538fba284a1e5c9eb0ea6189c1e54b6387c63912053c0a71c8928762e78a1c964f51c45b149ff93fe2c9a081c10326ed1c6638c8e569b370e3c9a243eb8d0a0faa6b5c5971ad51ebe1c88e628593089416442cb8c9e0b2a3bcc24f0f5d10561df841486830d0c3bc421186820842501c23f1b3503b62c580ec8b13162450148478776211a68dc7cb1a351ff611f87fc943b171c50e428584360a1250fc0a3143d3bee336866f10953be66528c990aa62e6a77bcd4318013a7e6258c470a262c3a6a1c3e51a85166e74f951d0b362ad276ccb3f2c5902be1118229015d3b365ab81670316302a760c9f304093ac66268b8d0ab2311a70ec0131c393a560b58165005939b673a95868aef15dc73646c7840606dc0de84cc85e705049e586c705e515462a88b9a9d0b02f45e94393a2520e4a1b8c3710835174674a8ee4894f174425384a509462ada59fc23b167d0b2e1659568894f2ad42538ca09cfb00f4afe47178b921c5cac74e7187f2100c02f927c845708ac2014cfb99f643ea71ac14505e52cce71a8e3d16662912733cfa90a052c9eada8b269caf0f9c2814a47844a291c2474e4f9436277e4ef88608a0b140c28287bf299d377e01f803b1eb115de6ef857695172a2c72b4d6383de079428d46c58d8a140a6a1ca1b092532ce3da8d82838307042a24c01805a286c6004cb1a8b2094a5b1c9d3296e0fb22c6c58d01d6337c4844b2983da2d8a593cd430aa2358a592cb2719622c945944cb1964e32c46594de59a6e0dea6efc1d703b23d6260bc7b1182d34360398dde9a07090436142b784760ada566cd03228e129c2518acc964b14342898b248e6b1f6c39a4c11a6c242ea5dbcde521d51b5639386d495b7451460884a31a192b5e56b8bb715b53536112821f03fd2dde10484dc96cb3d54140904895bb0a3c1418f0692e34d8479744a192e22d942508b7695b7353456d849915b91e063c086b89ad72ecc3eb87dd1ad5286e07f8a1a90432e8c4104e41a86216ca718d01705023c826bfcdfb21ed340e8a48d029a834d848844273826a081c6a0914b02d6504c1398868826f4b8474d813687d70fac6bf4db19b62141a717cf0f05024012713cefb05063cd270fd02905023cba057c0af1321380e1408f089beb17b4a2c825887730ee41df90f48d8f1b1c9e34373845e0dcc7614dd19c8247fa6e4c2291c8936de3df8db09b6b186c34d4ce7946e339a29fc1bd0a7d272e09a82ed06ee272c78c47cd8ece1f3266bcf39050240d2285c3a70a1532e605e81149747335c5d18383197132ee0e98eb0974b339c5d28383197536c63e287cb178533a69f191571dc91e8e77291570f4532f630d9102974f2e9c67483831979298e964915707f10f1e0548a6286e3194c1b883c70ea915163d585449b571f846e84d91956a02f45cd4d878ec21e6a499c0a51265302e39693a097e305043a64b0598162fc45824d5d9f624f0a216c42d1b0d34d64e98dc891570dc44554d0997362a5c24f8b948b871f9c4e985c30e99303e0c38c0e9a0319145344b8397062f6a63bc1f92629303e08195c687df0fbcaab4bfb9aba357a5d7c67d0f6926c611489b09707127c5ea4b31815a38a24b4c96916612de663e8c77093e2ab25b1c16503c6018c0164a8f846a2a3a59fc23d046e2a024b5c96b1c61147e28f8bd2958b19540568afb17852a7e2ac8b82953b1b8c37985d8950f137427e8d0094f70beca2b8e6694e7348c2ec84ad1c3d29a62f494ab04b129261889499062d273626184dc92d72a746078a9e925345bc12a443d887a424c5349088918f2f745f0865d17a513a663f8a5f18ed0d361a684e904ad22be1a08b3e9157194c3b948a5896a380a063d225018d1fd63f792028dc319f416a87b52741) (ReplayFast.packedGroup 6 0x26d20d2cd272afd009e36580270732048c23a84d10ace0eb49768303061e0c241c082cf261605442fe843b05aa069474d898f088a09fc8149005205640d47b1902501fa28ec35b803b11d111165ee8bd916fe51142228bda931f58c4a2290f6834b3a6c8469069201a4214565908a804f1b2c2fe8123131e0c34013415b84ba2c32013c2d5008e047c36581230bfa0b3c4c783550c7201f446f834f05fe0ec419e9225026a4c2c093813d02a210ec309806d08ea11bc2a384d1080a35d446d822f16860ddc0b985030dfa1f143cd81a5161257340138c15183232c458c8b1102b62c32658c23b033e4a9c9d94c1985aa2c246b080fc982b328c6438a39194a30cc6308bb32042408c3bb8d8a834b0b54506944501fa069441a8867052628e46b58d98931f489421d82d51d6e11d4268898f13025154506944501fa0d146458ca3093a329a31ad4850c6a10e24f2cf9b20663a8487149d99f3a1dfc7c14261807a09824c0d45504f11b2e093811f024626022fec11f05aa4f8c2498e43261617fc34085fd00fe01f436587cf0be255fc37889e5005a073c4ec49e5805200623e7c11f00fe049c03e82d51bc223746bc46cb823e049c03e807f13ca1f1c3e582d507521f3c09a8d8f005a04f42c783150d9628a41ab45fd85aa18e42fe8bff86aa30f22fec11f09260b542fe8638971317b46584b858bda17bc84a4b818dee25f254fd17926910f6654f8b851846305426083d8953f2a7c2ac854d1832130460e4a9f97022e242608a9e97fb02240634bef806a5082266c70517861332581cc71155612a4637410780b2041a0a7c225029d0cb61968276856f2ff45818bff17de08d63ed82b683bb08d405e81dc9b0b2f345ef8aff056e2f6a224c4492065009e16a8aff17be2f3c5e68be116fe2f245ee8bd50fb21c0c3ad81af02f2009a6b0c5132525356623487a89a8b1f6c6a24d4f8ca60a9a671cce318cd07560ea8f5b1cc107567ee8f8b03aa435a6a2c7dd194d34867288b4e8f9b1f7cac087cd169d342e5b981bb2885339e0508aea99c731c42518c6e9157034c66d43e987d222aa66ed0171c0a3c8266dc23f15d207fa303c6072bd532be16a841707c2515264ec06703150dbe193836f045d2b8e5d8896315c60a9a607c71515252fe62ab855091572644adb40fd85aa03f22c9c5931156106a360c1d31f35182e2fc826a89f713ec30586c10e3d2f9615482cc97c755a472d879c978b17a4978957a87e720341f94b5b826a17cc6c34b3f9ac2361203bc0771a8914ee055853b16b50aae0548b5b0ca60aaa372d5f30dc92cce04a936e95b7303c26382768dcb1b943c687931f252b16a888316958717bc90c4069849601a4016453b8a7610da1e1ca8f18962e346248c29188e2f2c30d83c295430b145f1436f81520dbca7e8ec2951f3104623849d18912a1e7a1828694f704a41d48d4c85db461c1764a198dd22862539c3a9018d29a662d93191929287616a8a1c948b09fc81845358a6a383251bc60318f5287690e8ada93e31d1c55046e1829614e6055853903891a3e5618cdb19b9154664c855118f90bb617685d8882f3eac20b8e83194118c609892568bcf4fec77c459d8d1e535a291c83311e64c0cab2950e88972f842ac8bda829f08a40a78a1a87b3154c2ac8c1a831f08cc5474005831e00144e983d91ce2112c3f7862b0c4a0d5c19486a31a422fc2225c18f1ce200141ec82d10d460ebc3f78357148a112c93e8523255a10bc02c81bd1b191406a2a88f088970b4400283d906ae29140c7922502a20cf4671442f83e24ab20c7c9d3031e1f8421743d98c5e53e21bfd30b1e21063e002837f0fde0b440c783d906ae38cc38e844b1665063e3f78b3f0c5e063a1bfc62b0be5063e00283af075248943f784e1167e1a8c697898b031e15f471594bb2251063e3f789d3000a2cfc3518d2f0c56189430983af0752489416884dd09c21a3428083fb031e0dfc26685831d1e39d4237450188f6488447088f1187d10be28083db93ce58fa0c7c357067a274c0c787ab02de106c5fc86fd065e1e745f2842301ba10bc758859c86ff0f4caa684cc831f15aca828a3682df478c19487e2806f1a945dd400593a61fbc1a78005006e05b41cc824109c213744e6816f0c4a18ac35183150726515c0f58d21102237120b7c7ef13a60fe4353867929ce3e8a01bc0050fde48941a7835505a21a3419e89d307b6184c312862b24c60ea41d78d87006e0bfc0b7818f2442037493a93a10dc2302c5b683fb0876028c27e837f08d6151c09b81c11e0a25c44f880731b9631842898f02831f00dc0b789d307b618ac31287ef000a0ea46c386a305a20d3c9318613244a0d54346833d031e11d4711846f0a8e13440e085e707ee292c53e45e793a605bc0b38ef7158a101421d82ff02a2361c19e83fb07d213ac21380ab14e62f0c2ec8d0b02e61d5c78289711a122f144f8823500e6067c6e5883118c22404289895d193907065538ab90e06179a0c7c16f13a618ac9128355143a18c40c785830b6a070250ec16f0fde18ac3518625244a0d541f484eb0356339c2da84c1031e070674b8d40835713442c187ab038100de4e983db0c5618943f780050752361c3519225069e0d54168868d09c213744e684c10bb2160c01b922107f60c5427d8d2114f500de21d863d09c2)) (q (ReplayFast.packedGroup 6 0x32c2110c077061a0d541848109099612b42688ee309fe00946fd90172172430485e86ad044113fe6fd90c10bda3372256c077061212b2265cb07095b37ec85d4077875201da0f3c6d7080501de09a8017048a019c03b8353095a07e408e87c880ef01dc0fc813e80ef091409a8067244a005c0f387c901f601da0f3c017048a05940f389d716860382033c01709a209148d183570fd639ec3888db9099605c44eb806709aa37cc09480250e9512b61ab9225160e12b470e857d11e22f4a256d225026a005c122899d00ee2f4407d921d00fa21a203bc151067a0b5403b44278f3a0dd4155864f2511038612289b7148101de57f80e117ad005e03b801717a101de03b80170762011c024824507a24b545ed82d517ba04a490e840301c62f54309897e81c32f745ed94450ea502a66a7841a804f24b423780e10835005e05480470092091400b8a37008e0b3c0548ae71bb248942018c6a802f005c0098011084e1c4438e8026884f011c02480a9084e0f84aeb8507095a012400984c109a211d4219845f187d12b600b8013002213aa213c047059e02a457380170026004416a84270c72009c6ec91a31b6613441244427808e012405483b1002209142138db9095a4874a7f44ad89a61d2a213c049008e575a054c049008e575c16a8077015209d65ff8638815301dc00b8013002202a4013815b869e30f2054c077008e0b3c00883532c9a09d46ec922518d501de02383fa804f13ac1ab402585aa00941fb863917fe00941fb876905aa18e4b1985f11b110096012815b13b6049c054940f004e047c21383a909fe32fc31684ad00ee378227fc427075200940ad89db024e02a4a078027023e1114256c2d5082e3b3a213c0a9084e0d5475b4445949a124a213c15b004a30fa0adc027024658bc054835506a6049c2da802512420b5471f8d6d0a36047c1178c0f059e4b243a3890f11e2503c3908e3b0156132c26889a8815730a46f78bca8153009c09182d5015258bc47883a9059e48949858b0928aa38f41ab9361015e28e43ee84a301563614092cc3701bf097462d40afa05238dc81940ab8fb2128c2898d852052056c58840a9804e0094309806d05aa48946408c7f162e31f43ec89350476314489c8e3d18f1026e9128e9680530b546408c7f162e2f4c63e84170b55009e01280290a3e026c012802913b60cf4093811f281e282469380ab015e2a4403f807d0c5a35dc01680a90fd60f2c707802681530cf405487eb004d02be19e8d8881570cf404d8d270aba037a04dc2cf0be2009401489db023e0b5404d83391c8a489474b9225015d026e98585f1004a00a44ed833d024e047c16a873d0e86026c05584932b7239143e385ff0d02565435e842b00fe01f42658a470a822d0c0118e4a815702ac06fc127281e02be014802505aa105c50640ab8be2009401489db067a047c16a8eb70dbe391405580250052049ca0787430e7a276c16a8d2b1b3e319c091807f14522eec057409b824e503c01480250136367c26784ca81571cf479e812481371cf43a180ab013611343c687570a8e1b34014833d024e503c0128eb7162e320c63e8381257d026e985802905aa1f1cb1080df0c9e3a6c04d40ab8be2009401489db023e01de36f8e4480530cf4012811f024616d449088f100ee17c4167930b01561cf4a44842709263a2c2ff8681005210aeac183350d7e1762014c127023e17c416a95950d021d0c19e8b4300520f2a213c7430e7a0b546b980df9776037a055c5f105aa18e419c88df11ba18cc7228431099e1c642b1945480ef0b3c09189210b6a0cf40128127023e0b549858427067201dc91280ab160258040158e1081572314670852d1d8d01de91282d5084e048c49085b50c7223c4487872b067a009408f807709261f3c2158c4b2be605b42c14077884e048c478890f0e56009416a807705aa109c46f80250246248421885b509a24c2c22282d511e2243c39587bf189602ac2568c251702197461344ad867a09fc52a84612051111609184270b6a1344478850328a9109e09189210b6a0cf40128127023e349c2ae85350fd60cf46bb8026815744bc7da8e7d21f9009e6938a09146a1ac45a14025824611bc22280270bfa18d401280ab0d6e109c31384ad09fd14e64f78b4e89ff049c08f84dd151635dc29c88c1168512b600c873d0e862eea213c5fd088a18d405586b700fa009c21d8127023e048c16a833911be3b2421c822f0046062c9b1937111c217c49509281069e2604a2a8e9b131d02ae2fe84450c6a01f40128027024e047c09182d5095a02ac46f8ec9087208bc011818b05aa237c19c936311c217c41d492a1060a4a047c440ab895a17f422280250c6a009c093811f0c4e13fc0118427015600645a18a8b0bae268a27fc1270bfa111431a807d004a01fc08f8da114e200b42268d76895b17f4222863500fa009403f84ff095900962e98025087118d616a86348d6f04d4256964d00b601fc27fc62d0c4e34e2256ce3d2592138c2fe8445136a009c21d8127023e048c16a810911be3b2421c822f011a12b426784ff14661adc16786cb1d363fac85f8f9b03a62792365c1091d3601047c88f631f2a306451c46b785aa237c7688a33059e588421d83ad0752293c1c68b011d3e09e2256c2d511be23740138503095a17c426e44458ace) (q (ReplayFast.packedGroup 6 0x106c5bf86b1171e0cfc3748b8b04ee09748088741075234820cfd225173600c44e085130a1e2e7c5cb8b910fbe19dc388841a82e32a5c9128b9b00622e440b884a91a122e4c5ce80bb07b2067a263cb8f067e2dfa255c649172a0f442ae445f859e2a5a0d9c3531189068e19e8bfc82fb45645c540bf87a238f2018caef244a2e6c2558b9f098e2e7405f8a97095200c205fc0bf172100c65ce8b9f047619ac4e08b9103462a5c0be8b9703662e4c01886870d062efc00c8613292e117ca8d403184762e745cf8b9103462a5c0be8b9703662e4c3e387cb171600c491985470fa24fec25d84c11ccd00c63ee823b0cd6270c48b891d1246132c43a881f12961a7c018942a898f12ac5cf89c1198a2e42255cb9b0a2612ac5ce867d098e2e52255cb9103462a5c25484ab09e5068e11d866b0f96270416a80bf173a2e7c5bf85130c360d1427f8521172a0f84a3381711726390c0d1899123ed14863ee849d25ae38e227fcb9709fe582c9c544ff972e162c335867d0d122e745c583a7244a2e6c3ee84ff02e212a45c98a9701f62bbc05f8b9f16fe1c0430d83452cc611e4324896712be0f4447a89272bb2502c2908b9889ff2e7427f87010a1a2bbca37891b16fe258430d83451a6113fe5cf91d1152e02fc577417d8a1e05f2279caef04722e543448b8b0cfa2e743ec946f23e62dfa255c23d09e647ac2558aee89e7207c48e946f15dd11b6202846e817f0b545ce87c10f96270405f849d02e22e545c986890d0a1a0400c95310e9e18b40128a29067a27841fd8997172e0f44af584f32be63b442bd813f08d913ce2878b9904762e849fd8b3526fa554205fc2d5173a1f7411d866b0f9602fc5cb817b0a1e540c48e894b0d3e184cb1a8b8717420cf40c1d56300da100a05fcb7f05aa2e7408489c1030606cc279802500fe01f409183f9177e00b45738951011a02fc90244f385aa2e74201820f07f6184c5ca83d112fe03cc1678b8a83671f7433587cb13fa2e84b1a8a170c262e6434f894f0b5105f611d87dd0cd6270c25496512662245c48e892310ea232c40f894b0d3e1774265803117161a245ca8b71239a35bc9b28071089e0254a6d9333018900c62ee84a90476161c1d380e912da48d44c6811900a217e432280310126188449791670fe606cc9ea817d1081132e48e881f00e647cc8f58b8b0d122e52263c2d5152e1f6c5b884ab80e62dfa0d1c1a31721117e3e387c10a8e1e649fd41a381a203ec03f8f9681772e6c0b88b9308be10745cc841f138211445ce87dd09522a5c2ae8d9515de0f441f18b970476143c0bd85a1123613cc41988f30966543c5cf801909ba05440d181a1067a02ea22fcb9b0f522a5c2548b9d08a32bbc16a8d0917222e6c33e8b7f08a22e5cb2f965307c2587c5cf8b8b07f22e3c3ed85130c26550a228cb7f05aa2a5c22883f90c2618bc5cf87db2a9d11465bf867d05aa2a5c1e88d0d12562e7a1ecc67d02121ed49ec840307f618bc1e883e1173e2dfc6868b96833f151c0cf841d08d9067e9b193fa817701b406340b5952e15543eb8171047a168c48e894b0cba246c4448833138627f434d87b30f6219b430980210d9a177c5bf8db5173e23e45778b8f22ca01cc19f8179017602d40cf8de706460c84132895328f505c625184a502cf2e7416a8a96828712cc8d140f78fb61f5c65540e188ea005c12280e10f9209240b240e1823e005c07b80f50ef204d44eb814301f203840b8816702a2091419e8249143a117c1ec4171826a005c228822501ea03ec0b84451802e04d40b38f97048a047c4dd9485010e1f24292805f137905c64eb8143114d059e00b89dd02e2050c1678e0901c209143e480fb00aa047c0f34165802e0ea409a806702a2091419e81650036059c76041658752059409a8017048a30f4016807d14810f6616a8c7f162e31e43a98c7c82cf151c2bf8c43189a311caa88b0e80cf05b41ec8123075204d4122816700ce36720b3c3d9059e091428d805b00be06ecb26816687b3005c1d4813502ca09141ec80c914810f6600b83a9026a05944eb8245132237a411741679c660d5a070c1831b4e0d5a03bcbcb02da0c2409a835500ee005c0a8833d0492059c4eb84cb09c61144af780e11b2a0f8435095f311d605cc1ec84aa88a30c2403b824906aa0d3c25684cb002e0c2409a816713ae01dc12482cf069e091416a8109098e09dc27f921d15b613ac22880cb01464b9467144ff804a4da45e844cb861201dc0b6830d02a20cf412487a117b62bfc5eb8b7f17ea2f82070c07704920d541a78309095901de03b816d01c112ae5ef84ab17b512b616a8221288a3612070d37901c1088611087dd2a25088660f87d91841038603b8309095a005c09a81670996088418680e1044609140848cd1019600b4561804d23ad132e03b830906aa005c0b38151067a2f6c5ef8245026a275c11781730a8e12ae57f83b78a2608ec1db81a2844312b41108077061a0bfc1aa84d10b5a37ec7998f0f1e623ce45768b070bda138c435943b0956531a256c077061a0bfc1aa834f0a8e054419e806d004a048c2688dfb095a411488744ad895a2c1c8808f9500762f5c57f8bdb2aa21ae2256c4e3095a440483a8f95287651e44d044ad85aa57bc1fc83e1095a1c9ca2290fa895b0b546128c1316162fcc6108179093a) (ReplayFast.packedGroup 6 0x4c1c2de811f049617245b1822105aa137c2a383c2866f0dcc19b42e78496472c1c78a210a663742110c07d004a1fac27c420b851a2432076c025067a03b43f5807d09f2082c688946300fe37546e08e3a8417009419e80ed1a222f2a076c33d01da580476a40ed84162c841058b230442073c1058123059e0cf4093811f00fa01fc16a848124723b546ae8b0d163e2c7441c82e7074e19cc58985210eb62c6c07680fd094614ac28f448189020e3476a4481870208840e7820b02460b3c19e8127023e01f403f802505aa3b541cc8d5d00622c4c5868b1f05ce0e8c3ad86730c36264c240851f0a56148458d80ed26f203f2290c2cf067a2312240c75b0cba156c29087230f09088657f820b84160d141108ed5179e20e46ae422184423b540188123024e01f403f839915a9088616a820b068a0cf476a960126f208841678481118a3572240c34517c20e8c1a2875b17ba2f245eb8bdb0ce62722105ced517be0cf4b008cab05aa01fc03e811f024e0cf4167820b090258040e78ca706b208cc6ae8c3705ce19cc29a851f13fa14e229ac2cf024630dc6ae848106b2082c19e807d00fe14ac64580f30a6a14e69bc8ca28a6b1f540d783a3067a224424e82d9242a46bc64a448189023b52295cd4b0a550b9e01182e7030234744e887bf1ba114ae0168c01084226c448544819aba20e4632420b97be048c093807d00fe073c105803113e61202290c75b0fb22b3c4a3896f0d321ca43c3432d976224ca194c7c50f7e12d419642f78f7e0ca417b44ff8fd60d4c7b844f9a4a22e1c5a444838bd200ec24144f3951a283226dc1d30061132e9b09058898f0cf406342578bda00d41458256810b00941fb8084898b017474844c18bc60a3c26d8dcc8957178c26d919c890b0ea4189413f827e39b2241c0c510a24ac2062c09310de20548da9447018a0e0c2c2446d808a52bc04181210d650fce5e183f288a30194b3a4415847e01fc03e86c287b3334c1ec8cd488231e9c262864a881f19cca33440d826a14e2200ccd519a633341eccd0f157d0f563c9878d0dde3eb20d6c5e9125101e601d9469235100ce587851304761f6c2cb872113c6138c380817b07b23124200845128de37c427c8a77264e4e2c1ea89170bee177c35680530c3600cc09988cb120211b4404882712a601e48d38f290ab21034a728847117a22e4007916b035a12fc20892f8881b12cc2c38671239a2b3c2028c3b10e63114207840d082911b609980330bee22cc4718efb1096539425f840d2a6e120a228c4a9094612745528c3f1882114422fc61b1795114607d87010a2608ec3ed91390c921ce403683d112ce345caec891f006226cc62244018e423b521ecc7211daa0f6416a8aa5161e144c3ed932700e62f2a1ecc2d5154a165c24f8c41188e2c3c3ed87f505aa2a94309954f17950bbe33e83e107f21234ab5862b0c4a3a320eac0170f91067e0e3877105de08ba0c1c22503762f920bec55b0aae32920b3c20703aa00c2002c2d5000902ee0918810806300c457740b5880e33d2018cb7f033e2e749128b9b02ce2e843eb823b00620f645cf80bb02fa2a5c05a84a900e62e4c0c18b95020a21848aa840517324fec3ac852b042a283a0c1d2251736067c5ce84a902ce2e843eb823b01d619c45b891eb141e143c40d93fb172e232c2608711090a0f44281417d859e02ee1ec8b9f16fe2e440cf8b9d244a2e6c0b38ba104762e2c33989fd172605f43098401152e02ec4d58b8f098e05e40c18b8b16fe0f645cf817d0c26100454b89ab171e09740cf8b9d02ce2e849128b9b047619cc4fe8b9301762e44018850f172e36542018b95024611b40b04401833e2e749128b9b047612a403989ad13562e3a0bec19f173a2e2c3398b7f244a2e6c11d8401152e12a40398a31104605f2200c19f173a059c5d09225173608ec5c5867313fa2e4c1ec8b9f16fe2e4401880bb28ce28c42878947172e21d40d98d95171e456c5ca40bb9722067c5ce8167244a2e6c018849d01762e521eccb7f1722067c5ce8167174248945cd823b0062144c30d83d9171625cc3398521152e519c4fe8b95172602ee05d80fb22aa4fea1ecc19f173a2dfc9128b9b07b22e3ca97845e87b3059c5d0819f173a2dfc30d9225173608ec289834517221f5c1ec806d22722e5c29081890e3a47dc5ca43d9971a0d3c063419f9722067c5cf80311255067e912845105aa2a5c5bf92251736059c5d087d70a2608ec2d2891d103e01cc1a293bb2ac5059e0b38b9082e32fdc46988f882cf48945cd803107b22e7c0b38b97033e05c416a8d952c19067e1ec8b9f16fe0d149128b9b0fb6067c11d85a5123625842008b9d0c3634c43d99466880348945cd83d9173e1f6c0cf823b0b4a247440f8b7f068a0b5454b807327764cba0b3cb7f068a48945cd87db033e08ec200938b264e186c039816688032dfc1a2922517361f6c018817105aa2e7430d849d09550f660cf8b7f244a2e6c01889c10fbe1ba433b89150d622e3c20d8179067e1bf43888b9707b21004446832304b6132c3178459173a031c3ee806d004a05c499744cb80621f7c0cf8b7f0d622e3c19f81790dd248945cd96550a8e132c48d88331bae4fda265c19f244a2e6c11d859f059e05c2200c17911ea20dc98c93f707a201b4063874108010f6601887df033e)))) (q (q (ReplayFast.packedGroup 6 0x12649768bd287cf0f9c1ff458ba8de246c4b085130fb64cfc3818bb927e1059612281d502ca038403e45758a7210146398c6917a230b454f8e38881f36cc16a8c6f162a31c46168e790476103a0b2c57502c9162619f825d0525161e39085b28b0b1d843cf4563928a260a2afc41705aa047a2adc3052a7514e629c8447088243ea2a9c28b2879154639586d88a9f0c6413e454182621abc44045399c364482257c853128a215401f86ad283e19921dfc3bf293502562f480948123089404840ab8c9e02aa177c9d305dd007e00f84ae8a6b00a41fd4285844a0a12299c029080514ae014820e85ef1f2c17b452187222b92175c1bf05d5063e11b818e89f300a43b544df804a0222265c1ed12a909ceae782728983012459444b5847e27d2258c7d70b1112be0088d42895b04d46f2449b8bbe1b52246c1351b0d0de609a8378890f14a4243940a890317642118d3a88ef331c6608a53093e2af222dc07327764f92218c0311d0a2a62053c437014e10c2212c02908430b545a8441588f228e21f1c119104628c21e9c6ed0c5a1d421e7c035007e3bb21e1c02f01ae3b721b9c5e30bde43ea1b5c1d3049508362be8b4c812b113c04a957b041a190c22780790aa62f1201bc0371c7d0cde1478053006a2fbc12a91d70abe130411c884d0fb248a4405433188b2031a173c5e30d2a116c8c28666854f118474d429785a20a9a127c3f70111092e7f68ff504963a6c7f6424b88a63fe2113c5c913a61c6ca09859505f1070e018855117f248020d5c7c71b5a36820cfd3df195505ce91080c68293061419941278faa0e1a08fcb79023e2ad424b8aae823f126c2528c8681db03b4611854f180d03b62a48a6c814b02941658d4f08b1030e24682cb091d03061468d7c81570b04b10409184460daa047ce031ffd01fe01480c680fb09141da40678d823faa014c029059e049c03e807f004a0fe49128ae700ce0d3c1a9882f0065019e09180290752009403f807d07f24894047809106aa51541f383e100ce105401882cf15ce12b49b08eb480cf0d54a2a82cf15ce04d41d882d500ee019c18682ff09d617cc5ad808d015610ec2da89210c0e06aa055c5f32c0e04d474b846f1aea0bb49b09111240a042460c8ce51472318480b409180520b3c01283f915ce048c47880ab012201da055c08f0182030c01482cf004a0fe457383a9026a0ec40918127023e01f403f82d5082a00c47b480ab0c0e0c540a2875503862d0a061c02907520b3c0918355004a0fe457383d1244a03b4366830d02ce10542a386e500623da451c823701ee168448d88f312c2315453440c1824623c4014808f06aa0b3c01283f915ce48941d483e1095a024674d8eac811f048c01483a9059e00941fc8ae7244a023c20a809106ae0ec4060874b1cca38ea060c123018211bc4908c3e818300a41ab873f024e047c0a482d50752489404782cf004a0fe409a83b100fa01fc6ba8bbb0c0e1d1437780c107ce0f8c46d9635045e0ddc5a18bb10ee633f421a40c1826a0062055c46f12423144617825d17a5024601880ab1ed1023e0918127023e05940ea40418aee00c2014c19f01da048c012962f00523dfc7be8f811ebe3de434a8b3c8053048c0768041033e049c08f807d00fe00940478029011a025403f807d0082093404880c103860b3c72f40918122030616782a281234f44076819f008201fc126807d005a4f340918127023e0b540e1822f13220b3c1d68d7515d62b8c23790991baa105a014d62f05aa042417390892126424480683310bba17e404880c1102620643fc88d91286187425784b12336477439084770b2e421c31e8b3100510246126962f00723f4409e822718fd023eb178109011e0b9c198824a811f262416a81090002023404a8091011e024c82790531ff637e4265904d20aa17842fc83cf01861a543fd8b3b115235c432f863d0c8218fc0e787f9046e11dc46d802d0c3a08bc9e687db02e62644665924c8083067c0768123024e047c03e807f004a04241278041052e0cdc0468e7e866f58bc125833105ce3dfc7be86951f010cc684490930d2a4242173cf612731092eb17960705ce092c7bf8f5f167a3de2125cce51afa092a173d0a705ce3df2020c07f049e01f408f812701da0514016812308de58bc0cf808d024600945e9804111ad0b9e807803b289e55ea14bc24f015a39fa125d09123564132110c2d517b901060848bd30082269a0cfc221024601f4093960301da047c03f802505ce067c19b846f049646bca2a8297252e0fe2125c24b028a0cc457b802c8067312c623803318850a5e12584930842107c30782971006176219bc12301da067c110807d2c06096c03682d52c5e00a45e98c7f19023a5c6ca8dbb127d067e0cf923885cf01f46e9419f80fa374c110824b01da048c08f807d00fe0b5416783ad26f24c1c57384b50b7a17243068b6306da067cb00838d13a2374471e842528aa105c850419f80fe0b3c98385bd075a12d41b682d5023e092c2e48b630c1a171c9bc8319024601f4093960301da0cdc19889b107860b9c0c487c9033d0b9e1c7930d1ba2105c28e8537213e2214836419f84420b3c983812300fa049cb0183ad0c1a16f408f824b0b922d8c25a836d00fe171c19b89b107862cb49bc82e70742067c1e9837287874d8c6968cc286e7) (ReplayFast.packedGroup 6 0x19ea401c39d0fa11d3e014921c8b9b106c92885cd0e9d1fee5668f8f158d048600d80110242048ca57851a8097035402544999606594c2cd4275a44a2ffc5e88db305aa18e424c87fb04ea03ec1678c3d069e1ffc6ec449997fe09d407d82cf0932521457584df244a36cc16a8e790212419c7de91330126338c21d89648fff2b9c30484928ff7048c04447d1826a0f6c91b47cf891e2ef42494779826a49d405081e303da1de40168b73057e04f23e5c5f726851f2620f8eb2810f17b4395943304ad020604080868a7b0dbc29e427990b209e208fc11f175e129a250cb6709411eee05d80c683df137c06341e583ca07bc11747b9a47a17aa3dac19900051ac67b98ad681db03b460286b11839150686a908120ca3fcc89e854122450b9eabd934105cd1ec65bd8d5b219635a2220cf3b08823d323d5ce75011627e21f1c23d07c514e6b3488630b11110e22185391f4d1e9e7ac8fe308c23fca03cc5e900f114e6393853921650026a1e88550012294235bc87d0d6d1c6e7e98fd11cde3f52325c2410c950d9e1b28d5f014234f42e7871b05f20d9c7618015030213d451f471984ba25b43d983228e2f1cf45dd86988df709fc81d41a38d4a0cf4b2c833d05a2068c98580c68347068c16886a5067a0904580813b0d461bec16a89d329a61c649e687170666088c0638a4b0a4a38aa38cc47305aa1c643a641a385aa18bc0d1479d805229023ccc55919051e561a287031d7605e412e94cc8f231e7c37987608d63155460d406180c22ed2041c0830d6225649e74509892608a428447878a2233fa3c2c41b0f56392a1cfcab9154e0e7c55a46c58b9e1b123b9c8530b721ffa3b8c0352bd11dae7a3877d1e891da658a8c73189e4cfc6374753922620aa3a5c0a127b1084e254823d0fb601cc289834528ce4f9491387b9042e084c9ed47498f220b5a361c83b0d851d16063802505ad1ce618287970722570a343c39d0d0d1c6e15f82a28e3311ec0634705803a1d52343c57f0d7e09043f283b50a420c049a982f881c303841da41918d0e06422cec6870b39142e343850a8dcb1a1c92646dd8d0e45ea36cc68719bd1b5e3438ace8dab1a1c42246cb8d0e2092361c68710851b0634388048d7b1a1c42046b98d0e1eea35bc68712f51ace34389268d63016c9e740bd817a00c234fc4bb1b6d0e7e54285130e4208ec18c869f123658b42a386b115760e7c018854d15661d945128aa4873f472c1cf83568d6358b42a3876d0a9600c455981bd14b62a9234fc703068605e43ed8513106622244b093f706462ee454c442188422a3234cc5f10dde1762265c05b00b2132a343d36113291a166db93ea895f17b425742df86360b7a2aec0fb096a239a229c32f018d082e343855d04161a1416b862f04820e6466c845312d11a1e105808888a709fc057c453015d157619e820b14961a142ae8399187d15768df855c8d0b1a1419e8d148d0b082c16b44c7898e0d1445744c799e22d82105c33d098e29ac0148123004a082c63346838ad636b2340d4031891197e1e8931885970b2c30489fe8c9706ec1c782028c831f1c6c188608abb157406042498a8e092231fc0290db9170e136806a8b2729cc75b44b78e8e18e222ac5e925e209520c8c191032a12da060c0c11af9114e229845508c240fa229cf6d08a63d9a060c0c1148915762ae88d708c2269a2aec27f051a3dac23090468417082cb174283a0ee0a0c80244e9962e32042748aac86df0b14b0d436994fe4ab401489ba85ef564c38242cb95ce58142ae416f8f8a2f1a052c14105fe0bdc1658749014a02a41b8845917e205bc1938368814b0b2c32782c11cd2556c052416f8e920bfc22c8bf10ece0bfc0a082f7175a2fc40b7859285970bfc0a082f7075e0b2c1d8863e85970c9c1b7893325320afc16586a511bd059635185c2814b1d2417f824d014a0d4c1d781651c6a359416b463fa2a62eb435183388b631c449eb42539d1e277a128c89b113e45cc429825304a216c4000829c8c6b00fc44e461d89aa43e2061d3e31aea030a307d4e5289902a66fb82bd00360ca4054460d9fbe18347ed84531fad183674d8fd686db1a546384091857a0db41d583ad01222292165c2cb015117f64cc8853128a1ca43be85b28be70b54063862f011117be39585b282af04c40ab45e5804a403c6be8123134e115474d8d7c8bc72b9c56845e180ba364c014927c8baf0ebc41445d586b62aa45898073179d174e286962c809f013c04b87f28b5b44dc831907f226a28f486745ab9e4a3d3c3bf8f4c8b5309040ff45a59f22074c85b45a18efe179453a4597a37e15de0918a4a810300a4040457596324f7c58e4499875e487413a440fa9d61f8c92e43cfa2e621fc3578dfe87770eec2fb8dfc84eb09d416782d5079e2d445ff840e84eb31a416a8c7118ce126403b82cf04ea15d489d82831cf20a3c81f8353285a3d122bacc6905aa31c4633849904ea0b3c5ff8e790ae909d616a827487fb0cac3ca43cf87624bb2137c355069e361203bc57707622f542cb922500ee048c1678bd115fe2f6c1e782d517ba2f24079826f0c260ff498f88d5119621f448b92cb28de17522bbc07707520ec416782d517922f545ee8aff01e619c42cb922517b61f7411d8bd10052336c01885770a8e376ca0e95288b2f0b545ee8bd5288a)) (q (ReplayFast.packedGroup 6 0xa1c62480311a8a0a4462c82f3122e240441c881918c6326c0d7875f0a9a050c29442f38a260f049ce8c9a85cb144c48d83c11032326a148c5130466285c64d83c112360e6c1a042878f8a1efc4f68c4884df0b64172836118c509269dc888f0ba502f605e8c7e848f0a441448322844f15ec61f4221904a30fa10ad36121f1008e0118013048a1e720f6c54703da03b41ce91cb02d615e45ec854917b503b60f692f501d908061d4816b848206f42768019040503b610a854703da10ec07681bd048205ac05d8241018e0064539820282d709040de84ed040205ac409421583da10ec2a3824701da08540de8a5b17d90856123855517b507b60f6824913d507b60f6963b17b507b62ab80308367159c984411797b603c40d9811703bb12942518221153106ce0788569179600c45ed8be11d7a247440f89191076246c44487d703662a6407889d50ace2f4c21893dd145a32e410a821701ce03a40728035179e565c1c688390fc62f3416c8aff032a054c190831f0e121eda0d9c0f100622f6c11b82d517ba15a45f082cf179219cc4fe81178ace2f4a078cbdb01e2045c54c82d517ba1f742bd8bd3094606cc5e5839b04dd06ceb008bca82ff091413a874f00ed05c62488bd4822f0424078803117b206c45ed82370a8e15ec5e9843101ba129408b87a50f5a1f6c3ee8bdf17ba1ba40b8895d120a2424480881f107e245c08a81dd0b3e065c57f41718362101c5ea867d02e22f340bf86d502f22bfa0bfc0e90365045e5ed857b17a612945ec81b1046e27542a3918f0b46245c48c891d1202232440f8117022a4d9407380e901ca00d45ea8bc90ba212444e384051ede149c233930f0c8a450414c40f197b200c45ed82370a8e2f842c187d70eb205fc5eb80f117a207b44ba92fb09522e0c4808bdd122e174c30c8bde83db00c45f08bd101e204240bf8bd717b61f5c11b8547080a07b42548b8317ba176c07f8227018e4f642374227867a001430c86cd0a1a2f7a0f6c40501e22f6c3eb82370a8e168c48e881f03da045c9ef80e917aa12445e441ed880a02c423741b385a22f22078c17f17ae151c54c80f1036505fe5ed82370a8e05fc54c81ed17a106ce0d98bcc83db0b545ee8bdb0052100c295861317aa5114338952682ff05fc07480eb17922f54b298bd082ff2f6c5e8817f1d7a48cc5c182ef17b905fe0d88bdb046e245c491890129ea12cc8d18bcd0db22bfa078c17f0e16138c1d2875917b608dc16a8bdd26f603c423f84b1258e2f5448d866b01c623cc32f849283672f6c16a8bdd15fe0b3c5e483a70ce607b45ef87eb0eb20d4c03e838103664dec28b86cd09fd07b611d851304be12c448b87010e0624045eb8bcd028653d20f1c7130de20d44a0b41858c5e06120d5c5c7085906163f38d3529f1047e1fd8ac8803307dc09a811f013a130402481ed03f24d4c50d81e3017605b4755801907f611da030c8ff044d00660fb8135009207b40fc9353023e275c4fb8a1b00c20274260816d045200640f180bb1d560614b2681ab07f62cba0d5d5f507f62f9a0c2c35718960c6471e8b390f0244dc79f903b2bea447425985ed087e22ec1ef8bea823f00640f681e302da3aac0fb8135009208bc0d5835703122674195832f030a0c9c50180cd0142047c4c585ac844f029417941ab83ee23fc0f681e3045e006405d81f902da135c1138bb109fa06aa113c1f703da078c05d816d026a13040d5c3fb187900660f681e3017607dc0fc935302da3aac09a804909a6089c117886911fe1fac37486df0dda1d1c39f9151080609d41f88e95098201943a3801912c6172c42040198e8e04d43e784030e7e449c00c86230c222b243e38bbf035611ac7a18286803304d400c88cd0a890fc609a801b014602845d8853f1c9e449c2818a79247a0fc2434c13506ae06244ce832b065e061450180cd28aa047c431d5f51afd089e26981ed03c602ec0fb81f926a605b47558135009208a404e89f71436275c260806114fa0fec431835727ea2f9c6ec86392cf6344c96f86a3044e4aaa431c1ed03c602ec0fb8135013a13041fd804903f24d4c4eb89f7143601842698eab11fe1fac8a885450c460b5a143cdad050d151639f87470dda04d400c884117761514893846b0ff62a1a3c0d5f5219e3cfc8989137225a00d43c0450d8a1a4fcc94185d290c31dfc1c5414f899e053a345c5cf0d1507ce0f98843018d206e09a881a90b30d0c7244079889e01e2109c61b0425211625489c4830f17a48de416f8f7a05ba035c18700d50ff611183fc8a772eec29d4771824648822dec5bd10891a4e31784de8087010c3b840ab8d4602aa00fc01d003d0a160248284844f16f411345238a22148a240c9d30901109e10d842687d300441f4459d97c608ba1eac6930b390f4e2f883d482e3266c0b841d5848a0752176c13505d90f2e1e983ca908b17245b1484382463362236c12308d921061268e72906f0b9419948279e2e0c52412c0bd1549208e96693649037560437189be90331d942b48a24902b5a045f347638fca1ebc3b1879a902720a453947878f0e3412408cda9128115162e38bbb0a89202e10380408ef3048c06e44cb808a1d2c5d484cb0ef1015e814805721b92026327865308b120163128e008e1f1e6c70846998d461a6233dc04300763e42311c70f0c46) (q (ReplayFast.packedGroup 6 0x69418181e50292091c040805b149611ec03683ab071a20a43a481c914560762123c2790df634ca0eccb1718062a24123833f1d9d06960ff808100b2016c0128089008217845258b17028a097c04289d300da184c0d287212c9a139c206844503b2300c5448247067e42248549083214e1dfc1368e171ef909b601e873b1e3d091e6778ced01d633aa0ecc279226a44dc86786fb0efe30320d2c025028a292c0ff804104be385c0ec81a502da00c20ecc08516b239ac71e84c71d9d069601281450082178430990f704f23ebc89a9137219e1bec01e81d90efe301c6048a9b2a3619b48dc414584be0d54123404184be07fc0128145069e0d5419c847b0bae0ea418a82fb03761ebc3bc8e250081051601281ff04da097c042831706260eb41d58145034a38f41748e551051069618b838d06262b143aa85c1034909b6112821f1051097e0ff8085004a01b4309826d199a4f8c6698cd5157e32b4339825e84db09b40ff80250c2611ec2eb83a9050e29fcb2081bd11de0f62143c4e10a8e0f62136c1ff010a0094124ccd319aa092455f425f81d20f8a075c0eb0ce20f8a124c7dd17d201b458b80810426016c02e8c4b2c9a139c6678cb7067e28420ffc1ff162e011c5068e9b148507fe02384df008a0ea40ff80311c9a3a5c1aa8c3e83ff0ea44058547075e0fdc012861303fe35344de848f08025994123ce97141908ee012820d959a0fdc35841df8482192c00c925e82bb0f9416941438fa608cc12f851305610046008801b04da27a209dc6710fba4732086c653078d03e602380811ac6015205fd455017b534c6ae40b7851a2f7a03ec95b0101014e2f48f1c809f292417a400f8276072c086800f156e02f463f8b1f017e324c0a181cb01ba143c2528fae801f003c19e8c710052164c58f80f9194d003e9128b1f027608cc0868c7f017e324c0bd8a071942143c2ab815d19521db43eb8bf51236245c48c815502a620cc44a89572606003c653807d07461d6c461836106c606bc1c191a1238a50bc0278952801f08cc287876d123620cc98189191192245c480896111e62fd40a981550fae155c38082f10d9e1b44a05950f2cc6014c2fb81df097e23b4472916b001e22d445685bb016e0f741e6840b092e11920efd2fb134a1024423415d9892328409d810d18fe155c05f8c93163e143c119817b140e1dd440c8c9b0362077c6538d450e0214342e983b705ca11e448b815502a620cc47985df119650e4a87815d0db6014c1ca8953080e125c64f95370789077e62486f707361f944e9879b0cee31c209dc03102760a1c653413b806204ec97a8ca0827702fc649810d18fe2c7c11d87db03be32a409d856f073a326c2a48de30a19077e3ed8b1f047602fc649810d18fe05ec2aa8c490732077c62c834304920edc3ae850c83bf2c7c0868c7f03be02fc649851112363124479950f07a2245c4808555047605ec41c889718c61f041d1820d193625e498781b51912101424a86c0841b02fc6498b1f021a31fc0ef891b1892225c3de88f3281612cc341410d841a32a49128ca1021a1f6c05f8c930e022c7c287823b0876091c2a3857d0ace58b40188c9b1236245c3ac81b1090e20cc479888912c22404624950f25f60a2462c883918c6230c70a86d70bf60ef2144c1b10eb21f6c380850f04760e941a18c8f1d7650043f484b109de0a2415983ee848f083465480bf19260434380922519422c7c0bd82cb052231241a78bdd18b20bcc018825f0ab2246c23c88331112091c75d42f3852231241a78c59041a32a49128ca1021a1f6c05f8c93163e143c11d8a5b073206f41a08c9b1236152c2e94291859648941488ca08597043407c8b1e841b043458f80f90596326c2bd810d163e489465080bf1926274c106861318e21f6c287823b0a46246c4d9803104820e749a993630da64d64936846b019a3bdc538420d8596326c2bd9225194204343ed80bf19261c0458f850f0476274ca4a8649227211e49c5815107a201b42a68031073a273c106859b24da124a165c819189104360868ca9194e31241cd8a18821b329c1438031017e324c58f92251942143c21d87d70eda156448b8919112a255c03e83830eb60d844618e1506c64714357810c80fb02fc6498b1f0a1e1db448d88330fd605ec6318c4906aa0e3441c807d18b22adc5ee833f00e64fda148cb1f017e324c287827884df192c00c8d9a84a7094c7224143a44a328205fcb1f028602fc137849905ad050e05f8ab70522329c1378ca1047651bc48e881f17ba0d1422d40f9868a2f7205fcc71052209bc0a189d3005202fc16782f301f203ec2ae82cb00d50bce62c8ca71942162c5ee40f9805209bc0a189d305e502fe0148291194e09bc650814313a60624190946f122e232c191831f191202fc61a80f90b8612d2191c029059e30d405f88e7191102fe05f931e8643050c4e9802904de0624179831f8052345c56c83e1137a2d4a179c9cf0abd0a460a18287acca3122137d2f5028748940a18ca9006232843eb8c4902b2329c584825f123620cc444896104de0d3c143426f828632a4650803118920564653825f122e225448d8961111220cc58487d704de0a1e62c94010e063aec5dc8bdc84df09bc8d741598e221bc43f58158828731240a187df0dd60d5451a4143828658ec6504143994e) (ReplayFast.packedGroup 6 0xc040b5804b0c4a06a409a85f102de0dec10d85af044a0bb414a82d5013600dc3a3833d0d9a184c0f285990b9e195437e8253069e1bdc237846b0162151c0d581c10372144c06f8bda83732f7c06fc07301bd06ae0d581b90aea07020dccaf115f22bcc7a88a8083572dec5958a951ea22daa0d4c1351d5e07920cfc16b029e0c041d485f10c0a067c15e82ec833f0dfc0254181869e08b20b5c747029e026c0b588df05a20b54346863d069e012c9128181061a0ea401b86cd0c261bdca2a84bb05de06a40cf877108ea045c15980310356144c5008ca518ae31841088c988357322c62d8539186d067e0d4819f0162372c0188edd03a63bc48db8eea8353065c3068c6124de144c0398bde833f372c159803118c2144c0cf8c8a830305ac0a7809b009600dc3a3922511be060416a868d0dee0bbc58c8b1d150a127c5918031133e4ce458941818e8e4894a2a416b8762053c025809b061a0ea409a85f10dce1bdc40285d9196a1ee42b384d90a6e11aa0a7c09b07521d1c0698113a54203fe3a38e93165a0a22069c3a9026a00dc3a385f10af61f94936934f0a42161469695c30c0618141ab833b1c7a0874114818109e2561c23a40af87521d1c9b581a906ad026e3a3809a80971d1c2f886370c02180c069804b099e140c05793f50ae21e1c58b40af81a612dc633804b0ae2034c05782d509e5012e06980af00960c343a385f10c6e180c300967b075204d401b84d90c72166416a87ed01fe059c06e846b014614dc21c40ffa7ea2d14342846b1b8e11d2069c0af0e8e17c431b8601006e18e421d82d501ba16644908d730b6902be25b82d50d1a012c18683010e8e17c431b86030c02172426f9287075204d401b8e4527c6030c071821f045203fc2d7888b08ae0f0c6d280311e4a0acc7778f0d1e9a3bfc0e981d71a02044c51c404b80961d1cb3d83a9026a17c431b85ff165a0f4c30186010b92391411484b70b2a0d5cae184568097012c3a385f10c6e180c26f928706ae4ffc5f384212be9012e3a3967b075204d42f886370bfe2cb41e985a6806f012c01b87470afe08645968e9303ca4a82025c3a9006e1d1c2f8804b0c6604d43a381e5050e3a4a025c241006e1d1c302835703be4d4ca9d941304e600647db40378e8e17c41858301026a00dcb3d86370c02180c2ff804b015e0f4c267856b0a0609041a78a5d05a248f41069126815f00dc3a385f10c6e0c341858fb7169a348c120816b09e1012e3a38639006f012c3a3814f01a6189414885cf06160c346a68a59040e012c09a83010e8e48941a785a9116e06f40dc84cf05a20a8c0d580370a0e248405741ab8e8e17c438f8d1b0d4210ca0a7c5f101d9034e02587470be2034c076c0410455034e37b830d0616034c076814f041d03b63a386250d4a090c02581ab06020c2c44b82d104ee165c68591270abe3a5c07685470ad625c450941ab8c4a1a94121804b112e0b4413b85970abe218a069c2410e8e1894185813503ca173c12182d500960c0406981eb099e02ec1fd81ab00c6079c158822909124844334859d28aa3044530813726c2110483a85d520b90ac635186a50c822d1c2cc84531f25034e312830b026a07942e7830d0d8e1362025c30d0616561406680d30162012c980830b061a1d1c19e86cd0c260ac42be84d908d605ac21c88df006e1a9437e889705a213ec1fd806d02230acc06f8bdf15fe2f6c42c8bcc81bf037c6188b0d186e30cc615849f0b15037e5e080df190e315c29c8b1c81bf03dc11e8111103a21944b082930e66037a159cded15322a145518aa70f2a2ae2158c0cd061616049a7926d08d600dc696843885230c2c144c13503c9012e025830b061a00941fb93e305ae053e1fb936d24960f246a6404b861604d42f8830d06021d1c02583fb0c0608ac33e85f10d4a0794377841f04a6053c235423789420d1456f4215846e075c2ac8cab1646525464b40ed842a117407641959e5e06547f14287a69e1392136c34f104d097e16a8088849f1c0c1a18734849314bc7128e112635091e87d9029124a3cba11dc019027d08361968d4e83ff57dc89941e58d4a1a620ecc0c9019e264418f41a58ed63d020a4c81b128105162bd87d081b7048c3a540afa8aa04da004c5e9032e0024af34041a44a0104022802501b5010601280af08f60102057c025049d01060128089008216d4490802513a602bc2e783390e1a35b45258d831cee10d447593e3261605143f5841b09162d0c1d783ca815f08ec33d804111e2248401289d302924b2405781a5145238fc328864d2c5e113413f921704aa215441685b503b21e9c0cc8dfb0006106454141d983e2045a0d2c04111e216d4490802513a6237c6b68a4b1b0610dc73b843511d62c1c2b5827f2c5e0ec41d483af196a14943874149808216d449080251c7a052498593e31ae60dbc0d288df149610d20d2c025089a248452585e11d5105260208921004a274c0a4862d0c4e28a43898a4b0c9a1fac3c24149808216d4490802502920d3c52583b1085e360c65a8cf88293010405788f12c5e09fc5834041804a083402041458c5a0d4c38984ff066a139c35f8dc8808307fc0128a4b008217c404289d3028a237c5118b59141905160ff8025008202143a386f1049101060a2804104be07fc04280250c2602042f0805b00b2))))) (q (q (q (ReplayFast.packedGroup 6 0x9c08e858e81db1a04347854081c32b643a780fb1dea040c2c78df3193a13d43969598817b2ffc3a0835506a6013c00887eb026a137410480ad017a202415282c11d4502f6070804f00222ffc31784dd06a604d41d782d708a23b9405e80ed01e208bc163810113e211ec0f340f1826a137407681472b360fea076c4c32c9a349451440bd97fe18bc16b80e106a60ebc2288ee506aa4d7c9128ac1017903861a98355009e00445ff862f09ba08240568627044a052c16b80e101da173c4668ef31ca903b6008804f06a60d545ff862f081a138426e8209015a052c29887eb01c203b434082d70e8204d45148ea3139a1a24370922515821502076c43b0afa0724009806114ce372a070c809055102b65ff87410fd604d41bc84ad1a6e088c21382c108b10296021825880c321c45e540558032561a027c01100aa0d54188966500c217cc02740618fd60ed410d81411d6e49d427f8a091a4e0df43aa404f802201541aa8b5f002201541aa831102821fac1da821b00c2173c027804109fe0bec3b7933d0c9e0cc2027c5cf08de39645dd933d0e26013a030c01100aa0d5475b91190fd604d403083cb16050186008805506aa3adcb329119006201842da8475162e2ab46418c7d008215640d290f900e6577a030c01100aa0d5475b9665223204d40528a2900c2045c0448a6f2be102962e08f7680c328a416b8da501120ab46cb405580aa3ae405292ad018d01560528061244a0d4c19e80a502a2184c1d7823b00aa03845528bcb18722c3c623823902f201cc1318831106a20cc43a8887103e219c48d871923d60a4c6148c4104b60b44772849118922024056840f083a4ad46c08afd2465038611d80e080ab01549569675017a03860708c3c817b25c45e540a5817a3ada030c14106a601848a987cd244a4f1410480551c3a561c2e784d72cea1d040a08165014a0b5c77295091c52160a070c62f05ae126407083fb008210bc23a40e18c5e0b5c31686272c66455c908813d193a08bc0708ee50b350386160810d066102f63f58135004a09d412280170c4e0fec11d80e1148231ec2688e7a81570b041b8409b8caa233203fc2370fe1004e00d80130101012e21e80a32c5d004603f8011006e17c4abf863311be4a04063804b0c060094525804127c638a40b980450482060c414407f802200dc16a86a50d46274c377807f100a031c525809b08764bac055842305a20dfc07681a327b211d405e945501e23a6cb1840ed8d4a00dc04d801125d609e4076945481ff04841e440ed806e01fc063801105aa1a8c1fb809b0d4a1bbc97585f113a620143e480ab05a20dfca698bbb0dfa01b4366861301da02c4234877110060442076c01105aa00dc03f80c700da1a8c1fb809b0d4a1bbc97585f113a620143e480ab08460b441bf94d3056609e421d861308ea4c340788ecf01a6315c58e8c870a7230ca069c49f1632144c64540ab85aa292c235846f0792016c02c8b4727b1026e04d80ed124201fc01b80c707ee0044069811301fe02aa089c113098e2c12089ce9704f1034e03f8037018e0fdc71e80ab813601fc01b801101a60b44912837f015503b64e986a50d461bbc03f88051776026c01b80c707ee00440768d551aba09e4b178e9701ff1fb4267850481db1c74069851f244a1402069c2792c5e391a057d45504f102ae05f88f10a3d026e01b80c705aa3a2203fc2d5006e2ff2008c0370be60044025c0370e89004601b81ef009600dc39e8011013601fc02080c6813700dc1e480c680ff189c23782ad11461cf43a180370be21c5c5dd82c50855012e05585f1009658cc9f18041006e026c03f847b14961cf43a183ab108624b423a846f089a2eeca4482c71ace2d0a055c09b0c4e17c4025963327c602ac01b82ad11461d0c1da821f15a60f2a055c73d0e8600dc05585cc813700dc0f7406780ce42fa025c0c7006f489401b804b0e8e17c416a8025045500de04d804b075204d401b8747067a1b3430980af061a034c346862503ca18f4089843b01da0d3c16881810a8e045c07f90431cc63f2207fca3901fe0492076c43b050e11ac21180ec822700dc06e80370752026c057830d0e8e0cf4366861302ce151c4788c7d190203fe39b92831db1034e06980410e8e17c40a740d38e8e17c431980d3076232d4057830d06020ebc04d804b075203fc26785670f720d6421d8c11022611a4115813706ea02ea089ce9b1fce32ec7ca40ff8e8e17c431980d3087602bc30186010602026c1d48037067a184c07f87e327d63044961803118c235ac10a40ff887603b62f392c281a71bdc057c04b0e8e17c405792a101a603b2057c09b00960ea409a80370c4a079407f8145050e037447882268137012c1d481350e8e026c37b963b02d6279c057945481370ea43a38113244a026c21d804b075204d401b830d0dce05ac16a880501ba16d44908583085200c42af93610b4a1e9a0b5c7470be2026c21d8041029f08ac02540df8bd236ba04dc14f069e012c3a380df1eae180c04d83a9029e237c91285350dee18042f8957f033e05ac1808135067a184c115806d14960ec42f583af0eae05bc1bb80bb052a11d4714854727c614242de8b07053e2dbc59280e3246a0e9c3398a0f10ee21e43d888650faa0a4c35c825d19e633da0b7c37513960b5a06fc3a9029e) (ReplayFast.packedGroup 6 0x3f8c01f801d1e5e00ec844819504b221348b9829d0016154a01dcfe3007643ec00e8f2f051e373442a880f002a19144269173053a001c4fd90f68077005400890ff129a214c44f83a9009a42da00ecfe3007e00542f4801d075242dc12c8853113e00ec00890ff009b1dfc1c3403b802a00fc2f48259109a45cca238f91008a191414c82ad053a0034003924922ce22cc19e90fb009a00ec81482af0bf2182c6fe805700be020202bc70721f600fc72990dd015a24c48ed84ab0fb24d2446788d111121ae435a93b8809b481401dce5d098900767f1803f002a19142f4908904b2213442a9173105a511c14e829924923e44005808d0132439c091801d002243ec146804d216e470c01d81cb154a466411c818d0a1501360918fe3009a072c0eb80bd164d01367f1803f04b2214c44f838480773f8c01f8305238641c40e5812502ad00764e980451fc600fc8448259109a21fc8b390ff02224c8c87a9071029a00b402f805d205209fc02b83190412048418b401586b200ec7c8804d002a00748448093022243d4a2b81330516052e13f8f2f08fa40a2099c31921fe3f8c4a68853112642240998125069504ce87f811382264222088d0ff1fc604444a64093802a43fc00e9089009a0d6432285e91ca6050409993c528ae0bec18183b90d5242dc1ae877f029620ac5c4884d10a246d4049866082970a2c13f828d1e5e40a496490fa826700ec7c88049003a4224099828b04fe3cbc814805d010104ce18c8132828b1dfc84490ff0bde43da099c01521fe0074844882b10a246d44298893009a00ec7c8864517960c0c85b922d087607b487c81f90ef23cbc87b872b033a0d2a00ec04d00763e4400e810d85fe08ea00ecfe3002a43fc0268359003a43d48ec834f28ad00764a68853128a46c40704015809a0d642f48011166e1afc87d8fe3007e043484483011b7a0be417a9029240a005400e831904aa21348b38ed701023cba086c04d06b22cdc7f1803f002243ec2f4899910aa20b4086813303ae43e426790f51db643da099c04d06b22cdc7f1801121f6266442a882d067a0494001410d86b22cdc7f1801121f60a3485b855b060a1ce40a683a121ea072cab0404da0e20d6c85b804d1fc6043400890fb07524224146812511f50436838804d1fc600fc2f4825910a6251401d8f9106b642dc1af83590c8a394c87f86af130a43e40fe8137067a0c4c08683a0809b00ec7c8835b216e013401a80ff81fe3cba089c72b21ed013601d8f9106b642dc2f483a9211209644298945009a43fc357855121ed04362f48259109a1dd41cd80df1bea278c049cefb022501360fb830f027d00ee1ac86450076024c02690ff002243ec0a29089051a55ec426885322e6224c14d82ad021a2cdc0999070828f04ac683413382661cbc87b4133a1f60a341a380ad06320c6ca3b9028821b0d6402690ff002243ec0a29089051a55ec42a8817028e3f8c049810d0f2e052c322884d22e60a6c15683a1060a41c4099831906360b6c814947707764372099d0712112004487d828d0ea604ca0a5c3991795051e02690ff002243ec0a29089051a55ec429889f01620d6485b835b090641c459b8fe30b4a136c68a838b0cba003a0a2c04d21fe02c41ac83a9216e0d6c8388301166e54ec7f18015003a340c26d4133899e43d2086c03b016243e42da91ac81df054419e90ff002243ec573833721b901361ac80ef1fc601348388141021a0bfc17c85c90b82038436683810efe31341d8848c821b013483880ef1fc600ec1ac86450bd2394c84482592456214c4288945236a24f487c810d216e0d743bf86610ce616cc089c7230e4a1ca436e410da112050418181fb05f21aa453f8101a1ee021c797404d812600ec32285e91a521abc12c922b216e213442b82ad10fe0ea48448101077243d442483bf08e20b842fa804d0a9e40a2080c0ef1fc600ec2f4825910a246d449e84d121f103be049803b06b219142f48151129a48ac426887f020242dc08681cd03a203bc0898153026641c48bf85c5068604de1d490888267476417e8125948643da089c5e90c8a00ec049922b021a07340e880ef055a040485b894d10a6224c1ac812520e2476417e908921ee1cac0894125929a215c42a884d02a21b3416c8125090a278a092c87f026245fc18c86af10022124132804d0bea09f4814411386b241c4a2b82fd06320d2484440ef929a214c4a2884d11c6215c42a8e53077243d435692450266467c332884910023ca43ac87d30dfe19d40bb80ef0dc9044625790f6821b0d644a68101216e00ec42a882d234e43d408691d90c6241c2086c15124ae000c87b813114860bf48384101929a214c44f877f03a60e2a078c09327263a02076ceb90ee103861d490b6817b11a487c40ada1ba1f2c87d404f83360642013c02703de009c75b862f05ae013c460862d0c5e1fac01383b5043e3ae475b8011026a031c7bb817300823964569404f802202b402784ff28ad013e008804f09b902b601380110c5e18b431387eb076a086c75b804f026a34dc1be84dd1eba55d2013c04f00220d4c1aa8b77017a1fac12282cf17fe00441aa8353009e02b426e802507f618bc3a08135004e2eec3038ea2804f00941fd9507081a18b4313862f0e8204d407082f714522024076863f115613e42358f8d005a)) (q (ReplayFast.packedGroup 6 0x37a010cae71f3d007660b8020802b4fd413c400b8246132a004c3250e0a5382003c7ef12c61a9a000c00120b6002c87d801d000e0a3c14692051e5e422415e942d08260d4c1a783f91991001e0048dbf000e000482d925d06ca41c40278136800f43f40048f912af6215440b884d22ce0074007800b06e643ec000905b216e00547f185a500f2439c6ba89c724ba0ab4814835922ea18d4003865d0d2d005687e80091f2200d48448015007641c402790e7012a1872027d0fd00123e44abd884d22ce002c87d800120b635d44e382ad205217e4133403b860e2f2a00ac03521fa00247c8957b10a625140058cfb002900d685b90fd00123e44abd8853128a002c87d8bcb05fe0c3483890ff0efe1abc24d90f6801343f40288f2f006a015c004800120b6014400590fb1e5e373442691670076195402780691fc6024c063406982a20ea4797803500160dcc8448cfb032a0d3202bc00120b6014400590fb1e5e37344269167007619540278853128a028487e90f908d6384c7f1805721fe17f44c290890d5e41c417e836680af000482d80a100a2002c87d8f2f1b9a21348b3803b0caa013c2358e131fc6002c87d8f2f00ae1ce483891d3032e43da02bc01d118e43f2027d0fd216e0144797803521ce013ca3990f8809f43f48738643216e01440058057087601a402786f71dd1013e85b90fd21ce190c02b804f0cba014400590fb1e5e3734429894500e901a687e8051001600740344075a1fe002c87d85b30e4e43da034c4031161015e87e8051001643ec7978dcd10a246d401a922d21fe002626a8fe3001243da01dc00b0002416c734890700750146000905b0142093409180450e964cb426581cb1fc6014485b805708d607ac0fa851b08f600b202bd0fd00160dcc000905b08d2497487c83590f0618d2028c00120b6048c2658fe30e96072c050804500160dcc1268121028e00b2027c01d001d00ee1568246803b0b4400590fb00763cbc147868d0002416c6ba87ef003a25dc353403b85a21a34005800120b635d43f786a712ee19fc902801da1fa439c3218f911242199a005d0fd003a4224000905b00160144814827f002243fc01d804f0d521abc356907121ea05344158853128a161c3bf877d216e43e41b2836703fa0bec0f1811680a30244013404f802243fc00e908900161c840278df5171200d40a5404f8002416c050801d2112004487f877f0efa42dc87c81fd2386040201dc03b001e43f400890ff00161c847c8867b009e1dfc3bd8777216e50d400890ff256221348bb86130002416c72986af0d5641c436e83650ce24974a6c90e6809f43f400890ff1f224ac442989450b0e002a01dc00b0be60076005800d8752009a005c01121fe184c000905b21fa002c0368025001a43dc00e90891496489401d863907ee0ea43b180c3216e1dfc0078ca5157603ac646403b8016004487f800d21ee0074844800509bd0076000905b0e5609fc6258a6f205100365ef801121fe044c005802521fa004487f800120b6292c1d490b70efe1d8c5f0400b802243fc2f68f2f006a00342e385f50c06181481b90291c3e002c1568542802b43fc87e90b70efe16ca006c00d0d461a9400a80c705a243f400890ff00160ea42df90b7091a1dfc5f040159e5e000482d828b1c3e02a4844400d8002416c31985bf1f0e387c797800120b618cc2df8f87205243f400890ff00160ab40068051006a17b412a854310a616dc4a2898301c1003631985bf00160ab4797800120b63e1c8148051002243fc844825721ee21348b382690b6e021a005c00120b635d47348dbe800343f43228015003a002c797800d216e00ec091804f2112015c87f801121f60a344888251109a45cc14e924900020234873863b21f21e0c22a83890876072c06c40578c8a17a43bf805722e60a74000808d04b2214c428889f236a0e2491681cb08764c5202bc77f113624e41c4922d039610ec3bc404f80163cbc01d8123001a42dc00e8019255a0bfc1869071147a43fa01dc0150075003600a800d00773e4468f9446801b03fc005c01d002a19142f48e53006a015c7c880ad21120a2c12a884d10aa45cc407829d000e023404b8099001642dc0fb8e990062042402780748017005401a85e9015a42241458255109a45cc924803b0c8a0a64339829d012e0234006800710a6227c43f91671166007402b8f910092394c093800b20e2050405e80ef0b6e09ac8148161057601a443a860f21b903be84480350bd20a2c12a8853128a21348b38049109603bc87d8011130643fa077c60b0bee40a403490dc817b0c648a880bc80170a7404b800b000e0a646ff82dd05be0c7435a86b7057502f684480350bd20a2c12a8853128a051487f40ad80ae3e4401a801d0c8a17a404990b7015a0bfc186825920e243fc1e7884c815b007401a80150c8a17a405690ff002243ec6e6884d22e6459c14c82ad01de40a476b831922a241c492d84d321e902b600e80571f22024c85b8019009200d432291a5109a0f3c704907081270c2411d4057806a0054a239173109a373487d8011234a43fa01dc0350c8a00ec145828f211243ec00890ff01be1dfc070403b806a007400a86450bd209540d692bb109a10ec8b99447053a3e44046803b009b0b54007403b9f4231dc85b878321f1007600a86450bd2) (q (ReplayFast.packedGroup 6 0x34600a8da4819f0054a5d40cb93a63afa064c9d30a4902b600a92748117274c3b04077802a022a036c9d3133901ae00a80d680c7005406e404d802a0b5a016c9d3005900ce00a8a988053005455d4025802a2a92011c015150900864e985d8802f2aac00ac017047e009400a8023243a006401081bd0ad600a41014021802e08fc00a8023243a03240128019019e03ec010843b05a600cc0fe81eb026a164426e8037020100ce05680210876005c11f8015243a0574012801900521ff2011c01725ea008421d80968043005c97a802114d6005a010c017047e009400a80212bae2ba4094862913a603d474a8a7a8043025c0808017047e04740128019015a0b5401b89db0042003419c8d771c55008600b823f002a076490e4017804a0ea4012810104ea0b3c1bf80250202009c01083570046005c00a82cf026a032c0688275048a00cc1f4882e80674de40194021804a008c00b8101006e01dc2348015059e0b5401388df1cd20ce409a8613009a09d49bc834f0af6038403182eb0a2a01ac0818025067a020416a800f28aa008407e80ef00da1c045d98415130d018e2b381350046032c0128275048a09b409e84eb0392018c29a40e1823a008a03bc023002e04040138025006e032c21d804d04ea01dc0708025006e04d400a80f307d213ac27040f3a6f2515496140e1804a008c11d84e080ef009400a82cf1e2209d2010cc85093a324200bc02504ea0054167807700464de404082d5021203cc07d95a719ce0ea401081110b06542400b88bf18c2003c01884a319060e0c62f4017a6f204240888583004a09d40798023022613d4070801709a243c425c40e1802a091407980fb0046009413a810902220b541d48027022613d419c82cf19ce4de42c1950901c2569c0108077010209b41ab81890d02262c9ba8821174e128c5d2411381c2008c9bc8a051c490446012827501e6008c00a82cf2b4e00841d48109009a01dc16a8f011e4e00dc013833911be044450284e08223008c07d94b12b4e009413a84f5022207541a7852b03150446012824501f60ea4013803705aa4de401182cf19ce003c13a8081022247bca848c6104da128c5d14111810256e46578d40821300941d487e501e6042408887a08213009413a802307521f9407095810f3632cc3d440e1804a005407f404d8a8e013408d804d0a8e00943f2810907521e7c08980d8809b0384026803081c34de42f3404d804a0ea402693790242151c16780f323920382079d379012d038600a82cf00ee008c0589379163a321c6198ea518c208cc1d380f301c2048c0cb81930d86076a091c015059e009413a853306fe406a090c1b302fa31f2026c54726f202040908123009a128c2f3803126121e62091c2d5001e00c4040849d0ab23232090c7e50a8e009408d81210752044a090c547023600941d485470fca1e7c3b280d8823700943f2937901020ea43d081110abd04263b28029246d01de040937901f20424012807707620ea45f081138046044cac08d590f41044e2bd8111804a09d407d81350b7a1e4203bc07700490426084802507522bfc0188bcb069e0d545e6814317bd04269bc8bda804700940bf81cf015a0054080937901020b541228a73004e008c90e88df1c52157a080c015080602b207fc037080503e65ed81dd17a503be645849d194503ae6af864f17f5022600a808881c33c847918e6f1e55014615e8329069e0ebc1d882c90c12014206fc0df01c200440a440df81c200446bd87e101c21e3c3cb89d301bd03863f082d50f5e0b44070861301d60ea45b48a0b1b4a2c545558bd1185a31746368239074e03a40da8c3d069e313c0bc858910ca1b2a075c0e10c26013c3f089d32396489407780f901d63b544be8c3d13ce4d8cb1785990386320463e8d47162d03e65b48c3c81df038416a839b16d22ff2075c0e10d2629ca070c0e1073636aa070cdab01c2138402787e105aa0ea453987511496480c625897d1da2089c219844281c336ac1cd80f914e5013e02782d52759021e3b880c6809f013c04383a90f41013e0708087009e1e82070c9d307b6473c043c011010d037e6d4841a81b311ac5a08474817b4cec1cb86870f4102b600a8275018d02a634a800e80db315c24e8c5280530ea4012c0c7002b00a413a8025002a1d4400a80290de230f200ad22500da109416785e3002a534c6ae806d0052109416785e30bca2f4200ac06d084a00a400a93f500520b3c2f1802528c62f42036c029009a009403680a918e6186c8528345162902a605480c7059e0ea403b80fb17962bfc1a78355179a1ffc5ef82351dfa489451c40a980522f42050d0bd21a639bc86c407d808e048c03e409980ca046a04bc55f0101012e04c80a104f2097c912809700963a5a050c1a30132489416a80810fde0b443fa86a712d60dbc10540999a2a0904421930c812f18bc6e1405f9af6274c98693590c8e033437c841100bd025621d804a80bf05b44e9857d0c8e03341fc846b09b21b9c02f8e8f1c4213241f6404b85aa012c996962e811b09242c14083a7c62f5203ec07d0105021e4e9881081034d8400040798022001406340758d2600340634035a56600d442985b90ac501a6023808080af4d847c84053837a16c475f821d22c501461fe82ab045d013e23680c6807717b402940358efe) (ReplayFast.packedGroup 6 0x310a054c025161e003c0268c4700a648cc48e881f26ce0394626865b0cba09840004053815209040e58547188e009411e800f009a2c3c061806f189a2bf42aa81bd187e014c621850f02f6594448d891d1066207c0308115034202c496c40c3961e311c012800f016f312c1098bca8153311c0188eb10aae15346228c3f01861f940548c4b12fa1b34012800f188e02dc39840c38fca25f437980a91316051450b40b788be003a037c14f073a00c2025c06f009502a6374856c809b489407b400d801a013201fc0c317a500ee33989b88007002c001803b0e561cbc9b09116807700ec14687291bf6443a001c00b0ea2000c05b803ba6c2442a001c00300161d4405b93611fd1000e0058199007e1d446258313007609649b0884d10aa45dc41688fd00063b6c7538519039604ac27180b7222a440c364950b11c21474296806321de06347cc40a781024894002400ba6c2002a03ac2ad008d00f61ce96410ade0e748e58241007a1b4c93680751292035400c80d9036e049203ac39d269e49b42b787e50482287c29d820480bb01d47a940578c36069a01ec57b0ad201742bf84d50c7a15cc3cb877500c600c405480570002395c01e846123710176379878d0f261b8c088880d014d0016002805c81ef001409340f3800a05ca06fc005250101fe002807e8083001402040d7800a047a007c005001d03260028680818700140a340af800a39e2054c005024501e6002833880eb0014458406d800a035a027c00511bd01360028638808f0014026401f800a2df2003c00527ea05846648f4a800b013c03a8005003e001c3f786a70cf2011c00280c2808f004c7144005802201d4002804f000e01d423a854705a211bc6ba80df00f248943f780110c5e189431580a90102007c71180c706fe02bc00980f5008e38a407981c50462086c10e83ab0d1613741be833302a20b64018811702ca059c41e83451625011e0278075000e4d8c03c862f0c4a02a400f801301ea4c1c00886a51c52041c0e2868b09ba011c064893700da20dc0e440a9809e001c986407580ea04a2042c1412bb901d60ad8075243e1fbc06f801501a236cc63780f7047a02149018613162a313c0d38c7280eb020403a87e7015105063bf80e795ba2d9203dc2b9089240e202fcf651eda111c7b1404f810201ec00f922518ce005c2528c6e8097039c08c4007809e097c0c2804f000e012c3b84007800e060402785770282017c8df41418ee2013a003c18106ae0ea4002963f1af6013c2bb80f5079251f4003953b278e470a076cd4904d9013e06380c3006e001402740e18eaa0d3c3a640db82ee0b32027c0c314e6009c91280c7006e013c63a80d11b6616aa02ac30900a9030e04084030fde02a69129203084102565ef8be10fa63612042c421010101ee9128096805707cc076400b8016031c000802b244a0172015d093005641343228011170a425434680950cc6250c42b894d0e3601f49588f7880bb01340a080d707ee4f8a015c0010022017403e804501c2036c042804b01864c040158a8e80bb000402e900d21263de4b17922501520fdc84280c300f6157c8438e59166102a6912814118ce521472c829680bb017415e801329dd002e06380a900160004848836d212502a6005853d01822f42005c001001602a4912801f0abd02a6000909301524242005c43b2126002c060847d1ef2061c826841307f1061e00090910d2a061c49c91731d020ab472e400ba122424c21d88f700021a54005871b233a214442791b50ff24614331400b80020b9c7bc8695001641340c38645056a24ec99582ad0ff2421430f8ae7201906362278b3283070a3c81841758a1e0684a8f84f681e3208c6b740d38ab248cc48c89571076245c44a892309521f5c1d1878b06c206bc0f0875b113202cc3c486af02ea034c36080e701e105fe0318056824f311c0938024829f1ba45a78e51001a28220a4c5e925621dcc97941278952003a081cce90841008635d876f004103ee38a8a8a81a70e9c07486bc811b07a407e40798c5618944d7801f0102031c91280f500260fdc02586a50d4600448e18e3d0292053c03c8b01158a011c07d84d108ea16d4263810280f3031c912808104f2157c025801323864894040892d08de3964240840502ca00c400a812701a62c7464c8c57190e06c42c692fa803f1fd40c0801f00f20044270401f80f219f400f80c701ea004c91283f700960f2435280111f1e34bc754817f01be023203cc7ef0cfa1a9c00f806900f10606008800482ff0fd40a7417d9e860ada0bbcaa104f505ce671965b082d05be887905d176e3f9a00ac015073d05ae00a93ac80a7274c0294167802a0eca0b2c01516b9018600a806080ff005403f4161802a20520aec9d31eed047e00a811e82af00543fd414f93a620120a6c0150441052e00a87aa8293274c3624147802a13a20a2c9d30d3d050e00a843082830054581413d93a6094a053c9d3014d04de00a85d6826b274c1f94107802a041a099c9d3099904a600a8bfc824f00540c7412593a63bda091c015094d048600a8e70823b274c6d8411b802a39d2089c015181504464e98a9c821300542314103802a25aa080c01503e103f600a8b5681f7274c53e40f5802a11ea079c9d315f503be00a8b6c81c3005499b40dd93a6201a06bc0150b35)))) (q (q (ReplayFast.packedGroup 6 0xe8c0079233122e232c48d88f30faa00f447f803b17be2f5ca87870107a21acc3388083008d00f60128031001e12a401e8eb91aba002a01ecbcd004a00c457f803d17be08d41ab403dacca0072013c241001e48cc48b88cb0376001c01f820502a20404063833d2aa22f5c01d8bcd02f20edc5ef87eb004e1354b30403b801e38f4b0f83d11ade2f52017c03917c1009601c8be10066489401c8aff001e2f6c22589d5095200bc01d8bcf004a2f7c00e838d06aa009c6884025801e009400e8839179900ee75e891d1296207c48b88750ab21f54339803b145e2114074923528560aec2ee85f9288e21b442d87f91dae18841a187030a26013201cd63b007203e4025839d029e2f7cb1d856f00722bfc5e8803d008e03e40078bd317b600cc5ec946f122e232c05a81708097050c0bf40399d8a007200cc3f7003100be1c18038804b12a4012402b818e00441fb8041009600ac07d802e80570da4015930c80970044693804b008218b4030846f0056011403b865702b90186008804100c200bc0ac8a8a80c318b400885e100d201640ae809b008d015e04288be805300a4591807317c10156591808b00510126915905e807306bc3ea84a90ab200e201fc007116d00be189801c804303b400e4009802218140048315003900669f18046802b005411d8285027e09043dd4015802a024c0b68086802b05b40318019061a34641aa834f009201ac04e80ef021a028c912807701fa011c1d787a30f86032c01086132cea052c335806d001e00542f380952a362c746518a5f190d00860238121020604846d985ac803301f40634007800e06ec04f91c3018e0ea400381bb013e470c06380b3000e071c0dd80192c4a0dd404f91c3018e086c111811300c6489421d80fd037e089400e8315006e008402383b112c60a8437c8133023a04d49fa849301ae07fc6994021800e06ec04f91c3018e071c00c96250436088c08980ff062900660038225008e00643e382cd0042124c03791568043001c11281bb0446018c07e809f2386031c00c87c7008e0b3405987c5244a10ec010806f23250086210967f1116283200cc007038e027c0108047044a06ec07e91c3018e036c3448da100c611ac023806308d2124400c4021800e06ec04f91c30762031a003c007018e008412080ba8043021c003c007008e041400cd22500da0202003c0190236001c0568055021a0dda003c019244a1dc4054802f006e0ea41d7822f004220e40c48403000d008601b877101fa046c1ab8b4b03160dec1bb80990df200841f5803e805f0ea4054801d069e0064912877100e202c4023802f2a120df43e382cd22ae124c1fd80611b66015a017c019023603f400e834f075e08bc0c583b1008e0c546ab80aa803300740178047057e09bc2be8018807f00dc0368f4308060ada00cc02f048202641d8826f168e02ec1a78019071e02a40678109031600fc18a803708064abc079817c807f033c1a7810903160ec402380ab0602355a017c01904de0e3c12080a906b2449c9e3933d0f7a1f1c023801d069e0bac18080bb012e00bc5a382cd04b6455ca59845100ca02dc549857d28be0f9c95781570ed100be15681cb020a240c8fe802f01aa00fc561816f1c0e0e142b088a0812f090400e838f069e4f1c3de804701524abc04b40b7968e0b347718a92812f02ec17593c70f8e025c1668065232636ca04bc1051206035404b40a9815202ce1aa801c81531fac239808680e30e443b3816b246d015e0188233001e179c038801d069e022c3ea80a917b6328c62b807300ad02a600784a91c1601cc04a408b801e32ac5f08213194901c600a806f90720072030c00f00462c7458c80f10fee0f4430983f91629014e12081bd0ad6080406380bb01ea004c06e402d8732090453285811aa2472c3f286f5061a02f49a78163040e05a4045804701d60334138802c803b489400e40398072054c43d404d874e59444b9891b122e0f544b09168809749440088a08804b009499f4039a466246441d823d01a6055409c40258e060e94919891912ae246c4b088891066245c3ee85130686354c75d92a9049e53ec357813100e21854492885f10ba20b44a2888302be1b6c17183d50f1500760078c47004a2c3c05b8c47004a003c0299233123a207c11e804d0096313400e80c900c200e408c91eb0dda1b7c0718c41027a30f201cc0390702311c00787dd009a018401387eb01862c3a01cc04b189a0074064806f00621c845878c47004a003c0299233123220ec48b8895047a278c0548c45016630ec1b081390262078401c80d28167159c5878025001e311c50a92e925ce310c62084050a1e04ea054c65d0cb2196c919891912ae20ec48b890111962eac5aa875929ea4bec01c81530166493c33286ad12a645dc471884b0fe6538c25e83d71add012e0378031188e009400780532466246441d89171202289c374814f188a1ebc1c08bab16aa30ec0a8814d2ade15eca53401d80de00c43f58b0f188e00940078053246624744a5881f123623cc419823d13c61f740268bcb00c21a7434d801d00964d9c08a87b30cde19b430986170d9a085c07280b92cc205d4621406f8fd62c3c6238025001e014c919891d1296207c11e87dd009a072c0378c4d1796018408a80a90d36007430986cd018723e4b308ecb1422) (ReplayFast.packedGroup 5 0x741aa834f000600dc02780112cea11448ab801b27c6359a008c0011da62b0c00580011d360964717802f005a335c42986af0ac5000e0008ed32c0e096474d884d006645cc0288002801f003c00b8c73162a084c9758c6e80170074009801100320bfc0118047006a009c02880df24ce0d649b0800115860294426917310aa0ab43d78007001e00fc00580310052019c32e89d9003e1dfc57a824a804f004c008800100320bfc012802326c2335c0168ac3014a214c017877f0056227c013403586aa0062015c34f0031004e00e80192c0e011c156802300020c0417f80a5109a45cc1d783b1069e0094015805105860b14010800726c2000e0008013051e000a019c0330502060a019c0011c4d009e0138386805f000479b8281206500b60008e308057000456180a510a6227c4a28043004622fcaee805701ce0e1c1ac945726c200d42d98f291979009e1ac8e2c80173b840058f3680470ea400cc001018d004e7708f371d023c22005d4471e11001603d805e800300040124003a22a01247cc4001a6c2000c0448121244a00140004003803a03d400c8d3f00064d840058317062a2b0c1d8834f075e004c1b78051008e3a1c6a480e1055a214c428839306b2003c44f803100ce007c1c3877f0cba27640629060803f3e0c91590568027000c9b08013014e585a009c019003a000c9b0800b00260c5c1a7835515860c5407a8e8710a621444a2889f236a007c020807908760bec1ac8387070a019c2d0836b13b1007e5618e8710a6227c88b8eb510c2009a009c6132c2a585c75692cf004e1c9c3bf8e411299002e9b08003003234fc00e80110016030475a92cf004e0c04141801122224ac442a882d23bd002e008960726c2000c00c801d1d0e2154416801301423fa488a910b1f32074c00f87b50015007e008830100a241dc694905e80270074044828d00160d3c5314003a6c20ea4005828d0032000c00880c1222a3e64048905f00ea48aa001c00b0112004c00c8003008200ac1fb8081009e10ec00f930b27c6159403f401f84fe58c46ee8fc720663d8c81a81990e5605243bb925516ea008c00f877b025e04b4355810b021e1a4437240198032002c022807d0ee2165c09b847d03d6007401684e106aa10ec91283a900223a6c02a9617205e1e0c013ce9d2229006600c827f051a0cf41e4847d00b60164820808d003a48e4688833d017d006619e808900560064912807f010100969128bdb004a00c401392250072014c5584027806600bc012800f246624644ab8031004e0e041c78bcf0eb62b849278bd30d9a15f452b84e0804f00bc57f8bd1004a00c40138bcf0eb6)) (q (ReplayFast.packedGroup 2 0xd3c8c980d1015e0172006c017001a000400e834f28b5005e000801d069e455c1ff80d1015e3d4c79a82a71dcd004e005800126c200b4717802f19ae28f4047400fa6c200ca001c001018e10ec005800107520ec40018015004a00741aa834f062a00dc0078e9b26e600ca001c3af0752011c156843b004a) (q (ReplayFast.packedGroup 1 0x7418a801500220004001840f002500060008b3f05020012004c00f000f0ec41d783a9008e000c00082c3058a003400a8109000e0024010801d0dee) (ReplayFast.packedGroup 0 0x6401280b30752001c00480370016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33113 : (runProg 6 (evenMask 217) (s33113,get4 s33113 0) p33113).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2392 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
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
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3009 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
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
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4059 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4060 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4088 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4260 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4279 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [30, 46] 0 1 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5930 := (m.poolC false [40] [30, 46] 0 1 (by decide))
  have Z5934 := (m.poolC false [43] [30, 46] 0 1 (by decide))
  have Z5938 := (m.poolC false [45] [30, 46] 0 1 (by decide))
  have Z5942 := (m.poolC false [51] [30, 46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [18, 33] [30] 0 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6301 := (m.poolC false [20, 27] [30] 0 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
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
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h18 h22 h26 h36 h76 h82 h84 h86 h88 h96 h98 h104 h106 h108 h118
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u32 := (R u96 Z1606 96)
  have u42 := (R u106 Z2136 106)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have u95 := (R u127 (R u96 (R u79 Z1589 79) 96) 127)
  have good : Claims4 f s33113 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3325,(R Z7300 u104 104),(R u1 Z4 1)⟩,⟨Z719,(R (R Z4299 u22 22) u86 86),Z719,Z719⟩,⟨(R (R Z1869 u104 104) u108 108),(R Z5277 u84 84),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,⟨(R u113 Z2622 113),(R Z6312 u98 98),(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R (R Z188 u76 76) u84 84),Z3557,(R (R Z7616 u104 104) u118 118),(R (R Z188 u76 76) u84 84)⟩,⟨(R u18 Z973 18),(R Z4733 u76 76),(R u18 Z973 18),(R u18 Z973 18)⟩,⟨Z1990,(R (R Z5388 u22 22) u86 86),Z1990,Z1990⟩,⟨(R u127 Z2846 127),(R Z6596 u118 118),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u79 Z343 79),Z3733,(R (R Z7754 u98 98) u108 108),(R u79 Z343 79)⟩,⟨Z1318,(R (R (R Z4923 u26 26) u76 76) u84 84),Z1318,Z1318⟩,⟨Z2235,(R Z5757 u36 36),Z2235,Z2235⟩,⟨(R u63 Z3024 63),Z6775,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z550 79),Z3883,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1500,(R Z5067 u84 84),Z1500,Z1500⟩,⟨Z2394,Z5988,Z2394,Z2394⟩,⟨Z3196,(R Z6980 u118 118),Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3397,(R Z7351 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z746 79),(R Z4400 u26 26),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z1901,(R Z5308 u84 84),Z1901,Z1901⟩,⟨(R Z2671 u36 36),(R Z6455 u98 98),(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3603,(R (R Z7668 u104 104) u108 108),(R u65 Z226 65)⟩,⟨Z1064,(R Z4781 u84 84),Z1064,Z1064⟩,⟨Z2040,(R (R Z5412 u22 22) u86 86),Z2040,Z2040⟩,⟨(R Z2885 u24 24),(R Z6643 u104 104),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨Z390,Z3763,(R Z7800 u104 104),Z390⟩,⟨Z1364,(R (R (R Z4950 u22 22) u76 76) u86 86),Z1364,Z1364⟩,⟨Z2301,(R Z5784 u36 36),Z2301,Z2301⟩,⟨Z3071,(R Z6829 u98 98),Z3071,Z3071⟩⟩,⟨⟨Z587,(R (R (R Z4060 u22 22) u76 76) u86 86),Z587,Z587⟩,⟨(R Z1551 u86 86),(R (R Z5087 u22 22) u86 86),(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2477,Z6052,Z2477,Z2477⟩,⟨(R Z3228 u118 118),(R Z7007 u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3460,(R Z7389 u108 108),(R u1 Z44 1)⟩,⟨(R u96 (R u79 Z787 79) 96),(R Z4574 u36 36),(R u96 (R u79 Z787 79) 96),(R u96 (R u79 Z787 79) 96)⟩,⟨Z1927,(R (R (R Z5332 u22 22) u26 26) u86 86),Z1927,Z1927⟩,⟨(R u49 Z2705 49),Z6512,(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R Z270 u22 22),Z3663,(R Z7696 u98 98),(R Z270 u22 22)⟩,⟨(R u88 Z1159 88),(R Z4818 u26 26),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2110 106),(R (R Z5543 u26 26) u36 36),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u113 Z2952 113),(R (R Z6684 u108 108) u118 118),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u65 Z440 65),Z3816,(R Z7852 u118 118),(R u65 Z440 65)⟩,⟨Z1403,(R Z4983 u76 76),Z1403,Z1403⟩,⟨Z2344,Z5812,Z2344,Z2344⟩,⟨Z3106,(R Z6865 u104 104),Z3106,Z3106⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z4126 u22 22) u86 86),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5183,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2527 113),(R Z6131 u98 98),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3250 127),(R Z7032 u118 118),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3506,(R Z7452 u98 98),(R u65 Z126 65)⟩,⟨Z925,Z4644,Z925,Z925⟩,⟨Z1943,(R (R Z5359 u22 22) u86 86),Z1943,Z1943⟩,⟨(R Z2775 u22 22),(R (R Z6552 u98 98) u108 108),(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨(R Z299 u86 86),Z3696,(R (R Z7736 u98 98) u108 108),(R Z299 u86 86)⟩,⟨(R (R Z1259 u17 17) u26 26),Z4890,(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨(R (R u106 (R Z2188 u98 98) 106) u108 108),(R Z5577 u26 26),(R (R u106 (R Z2188 u98 98) 106) u108 108),(R (R u106 (R Z2188 u98 98) 106) u108 108)⟩,⟨Z2995,(R Z6721 u98 98),Z2995,Z2995⟩⟩,⟨⟨(R (R Z485 u26 26) u42 42),Z3860,(R (R Z485 u26 26) u42 42),(R (R Z485 u26 26) u42 42)⟩,⟨Z1470,(R Z5027 u76 76),Z1470,Z1470⟩,⟨(R Z2374 u42 42),Z5864,(R Z2374 u42 42),(R Z2374 u42 42)⟩,⟨(R u127 Z3151 127),Z6921,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z695,(R (R (R Z4258 u22 22) u26 26) u86 86),Z695,Z695⟩,⟨Z1796,(R (R (R Z5207 u22 22) u84 84) u86 86),Z1796,Z1796⟩,⟨(R u49 Z2544 49),(R Z6256 u98 98),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3292 127),(R Z7128 u98 98),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3351,(R Z7325 u104 104),(R u1 Z9 1)⟩,⟨Z723,(R (R Z4304 u22 22) u86 86),Z723,Z723⟩,⟨Z1879,(R Z5282 u84 84),Z1879,Z1879⟩,⟨(R u113 Z2633 113),Z6340,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R (R Z192 u76 76) u84 84),Z3575,(R (R Z7645 u98 98) u104 104),(R (R Z192 u76 76) u84 84)⟩,⟨Z980,(R Z4742 u76 76),Z980,Z980⟩,⟨Z2016,(R (R Z5394 u22 22) u86 86),Z2016,Z2016⟩,⟨(R u127 Z2852 127),Z6608,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨Z353,Z3741,(R (R Z7759 u98 98) u108 108),Z353⟩,⟨Z1326,(R (R Z4933 u76 76) u84 84),Z1326,Z1326⟩,⟨(R Z2240 u108 108),(R Z5763 u36 36),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u63 Z3036 63),(R Z6783 u98 98),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z3911 u22 22) u86 86),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5072 u84 84),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z5999,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3200,Z6986,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3415,(R (R Z7355 u98 98) u104 104),(R u65 Z31 65)⟩,⟨(R u79 Z751 79),Z4456,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1911,(R (R (R Z5313 u22 22) u26 26) u86 86),Z1911,Z1911⟩,⟨Z2684,(R Z6467 u104 104),Z2684,Z2684⟩⟩,⟨⟨(R u65 Z237 65),Z3633,(R Z7672 u104 104),(R u65 Z237 65)⟩,⟨(R Z1074 u86 86),(R (R Z4787 u22 22) u86 86),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨Z2050,(R (R Z5416 u22 22) u86 86),Z2050,Z2050⟩,⟨Z2912,(R Z6656 u108 108),Z2912,Z2912⟩⟩,⟨⟨(R Z401 u104 104),Z3771,(R Z7813 u118 118),(R Z401 u104 104)⟩,⟨Z1371,(R Z4964 u76 76),Z1371,Z1371⟩,⟨Z2318,Z5791,Z2318,Z2318⟩,⟨Z3086,Z6836,Z3086,Z3086⟩⟩,⟨⟨Z591,(R (R Z4084 u36 36) u76 76),Z591,Z591⟩,⟨(R u96 (R u88 Z1643 88) 96),(R Z5151 u36 36),(R u96 (R u88 Z1643 88) 96),(R u96 (R u88 Z1643 88) 96)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6068,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨(R u63 Z3234 63),Z7012,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3465,Z7396,(R u65 Z66 65)⟩,⟨(R u96 (R u79 Z794 79) 96),(R Z4588 u36 36),(R u96 (R u79 Z794 79) 96),(R u96 (R u79 Z794 79) 96)⟩,⟨Z1931,(R (R (R Z5337 u22 22) u26 26) u86 86),Z1931,Z1931⟩,⟨(R u49 Z2717 49),Z6532,(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨Z275,Z3672,Z7706,Z275⟩,⟨Z1167,(R Z4860 u36 36),Z1167,Z1167⟩,⟨(R u106 Z2116 106),(R (R Z5548 u26 26) u36 36),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u113 Z2958 113),(R Z6695 u118 118),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3827,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1417 u26 26) u32 32),(R (R Z5012 u36 36) u76 76),(R (R Z1417 u26 26) u32 32),(R (R Z1417 u26 26) u32 32)⟩,⟨Z2350,Z5826,Z2350,Z2350⟩,⟨Z3115,Z6873,Z3115,Z3115⟩⟩,⟨⟨Z669,(R Z4152 u36 36),Z669,Z669⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R (R Z5193 u22 22) u84 84) u86 86),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u113 Z2531 113),(R Z6144 u104 104),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3255 127),(R Z7063 u108 108),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3515,(R Z7568 u98 98),(R u65 Z130 65)⟩,⟨(R Z940 u17 17),Z4686,(R Z940 u17 17),(R Z940 u17 17)⟩,⟨Z1959,(R (R (R Z5374 u22 22) u36 36) u86 86),Z1959,Z1959⟩,⟨(R Z2779 u22 22),(R Z6560 u98 98),(R Z2779 u22 22),(R Z2779 u22 22)⟩⟩,⟨⟨(R u15 Z308 15),Z3703,(R Z7742 u98 98),(R u15 Z308 15)⟩,⟨Z1265,Z4899,Z1265,Z1265⟩,⟨Z2193,(R Z5585 u26 26),Z2193,Z2193⟩,⟨(R u106 Z3003 106),(R Z6729 u118 118),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨Z502,Z3864,Z502,Z502⟩,⟨Z1480,(R Z5034 u76 76),Z1480,Z1480⟩,⟨(R u106 Z2380 106),Z5871,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u127 Z3162 127),(R Z6927 u108 108),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨Z705,(R (R Z4266 u22 22) u86 86),Z705,Z705⟩,⟨Z1800,(R (R Z5226 u26 26) u84 84),Z1800,Z1800⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6272,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨(R u127 Z3296 127),(R Z7134 u98 98),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3359,(R Z7338 u108 108),(R u65 Z19 65)⟩,⟨(R u15 Z730 15),(R (R Z4312 u22 22) u86 86),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z1891,(R Z5289 u84 84),Z1891,Z1891⟩,⟨Z2645,(R Z6411 u98 98),Z2645,Z2645⟩⟩,⟨⟨(R u1 Z199 1),Z3582,(R Z7649 u98 98),(R u1 Z199 1)⟩,⟨Z990,(R Z4748 u76 76),Z990,Z990⟩,⟨(R Z2027 u104 104),(R (R Z5404 u22 22) u86 86),(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨Z2862,Z6620,Z2862,Z2862⟩⟩,⟨⟨(R Z374 u24 24),Z3747,(R Z7763 u98 98),(R Z374 u24 24)⟩,⟨(R Z1336 u82 82),(R (R (R Z4939 u22 22) u76 76) u86 86),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨Z2252,(R Z5774 u36 36),Z2252,Z2252⟩,⟨(R u127 Z3050 127),(R Z6811 u104 104),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z573,(R Z4012 u36 36),Z573,Z573⟩,⟨(R u96 Z1530 96),(R (R (R Z5078 u22 22) u36 36) u86 86),(R u96 Z1530 96),(R u96 Z1530 96)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6016,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3213,(R (R Z6994 u98 98) u104 104),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3432,(R Z7359 u98 98),(R u1 Z36 1)⟩,⟨Z758,Z4492,Z758,Z758⟩,⟨Z1918,(R (R Z5319 u22 22) u86 86),Z1918,Z1918⟩,⟨Z2694,Z6484,Z2694,Z2694⟩⟩,⟨⟨Z247,Z3641,(R Z7685 u118 118),Z247⟩,⟨Z1145,(R (R Z4793 u22 22) u86 86),Z1145,Z1145⟩,⟨(R Z2056 u36 36),Z5495,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R u49 Z2926 49),(R Z6667 u118 118),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u1 Z414 1),Z3794,(R (R Z7823 u104 104) u108 108),(R u1 Z414 1)⟩,⟨Z1381,(R (R Z4970 u26 26) u76 76),Z1381,Z1381⟩,⟨Z2328,Z5802,Z2328,Z2328⟩,⟨Z3092,(R Z6842 u98 98),Z3092,Z3092⟩⟩,⟨⟨(R u15 Z622 15),(R Z4098 u76 76),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u96 (R u88 Z1650 88) 96),(R Z5156 u36 36),(R u96 (R u88 Z1650 88) 96),(R u96 (R u88 Z1650 88) 96)⟩,⟨(R u49 Z2510 49),Z6088,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3238 63),(R Z7018 u104 104),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3491,(R Z7429 u108 108),(R u1 Z91 1)⟩,⟨(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),Z4608,(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z885 u17 17) 18) u22 22) u26 26)⟩,⟨Z1935,(R (R Z5343 u22 22) u86 86),Z1935,Z1935⟩,⟨(R u113 Z2743 113),(R Z6540 u98 98),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z286,Z3684,(R Z7714 u104 104),Z286⟩,⟨(R u96 (R u88 Z1217 88) 96),Z4868,(R u96 (R u88 Z1217 88) 96),(R u96 (R u88 Z1217 88) 96)⟩,⟨(R u106 Z2169 106),(R Z5554 u26 26),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z2976,(R Z6703 u118 118),Z2976,Z2976⟩⟩,⟨⟨Z459,Z3832,Z459,Z459⟩,⟨Z1424,(R (R Z5017 u36 36) u76 76),Z1424,Z1424⟩,⟨Z2357,Z5834,Z2357,Z2357⟩,⟨(R Z3121 u108 108),Z6878,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨Z682,Z4184,Z682,Z682⟩,⟨Z1765,(R (R (R (R Z5198 u22 22) u36 36) u84 84) u86 86),Z1765,Z1765⟩,⟨(R u113 Z2535 113),(R Z6163 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 (R Z3263 u95 95) 127),(R Z7108 u98 98),(R u127 (R Z3263 u95 95) 127),(R u127 (R Z3263 u95 95) 127)⟩⟩⟩,⟨⟨⟨Z152,Z3524,(R (R Z7590 u98 98) u104 104),Z152⟩,⟨Z962,Z4696,Z962,Z962⟩,⟨(R (R Z1974 u104 104) u118 118),(R (R (R Z5379 u22 22) u36 36) u86 86),(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u63 Z2814 63),(R Z6568 u98 98),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u15 Z318 15),Z3718,(R (R Z7746 u98 98) u118 118),(R u15 Z318 15)⟩,⟨Z1277,(R Z4906 u76 76),Z1277,Z1277⟩,⟨Z2204,Z5623,Z2204,Z2204⟩,⟨(R u106 Z3007 106),(R Z6746 u118 118),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R Z506 u76 76),Z3874,(R Z506 u76 76),(R Z506 u76 76)⟩,⟨Z1491,(R Z5047 u76 76),Z1491,Z1491⟩,⟨(R u106 Z2385 106),Z5930,(R u106 Z2385 106),(R u106 Z2385 106)⟩,⟨(R u127 Z3166 127),Z6959,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z710,(R (R Z4279 u22 22) u86 86),Z710,Z710⟩,⟨Z1814,(R Z5238 u84 84),Z1814,Z1814⟩,⟨(R u113 Z2569 113),Z6284,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u127 (R u96 Z3300 96) 127),(R Z7154 u104 104),(R u127 (R u96 Z3300 96) 127),(R u127 (R u96 Z3300 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3380,Z7345,(R u65 Z23 65)⟩,⟨(R u15 Z741 15),Z4348,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1896,(R Z5302 u84 84),Z1896,Z1896⟩,⟨Z2662,(R Z6432 u108 108),Z2662,Z2662⟩⟩,⟨⟨(R u1 Z211 1),Z3596,(R Z7660 u104 104),(R u1 Z211 1)⟩,⟨(R (R Z1045 u17 17) u22 22),(R (R (R Z4768 u22 22) u84 84) u86 86),(R (R Z1045 u17 17) u22 22),(R (R Z1045 u17 17) u22 22)⟩,⟨Z2033,(R (R Z5408 u22 22) u86 86),Z2033,Z2033⟩,⟨(R Z2881 u24 24),Z6628,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R Z378 u24 24),Z3759,(R (R Z7768 u98 98) u118 118),(R Z378 u24 24)⟩,⟨Z1341,(R (R (R Z4944 u22 22) u76 76) u86 86),Z1341,Z1341⟩,⟨(R (R Z2266 u36 36) u42 42),(R Z5779 u36 36),(R (R Z2266 u36 36) u42 42),(R (R Z2266 u36 36) u42 42)⟩,⟨(R u127 Z3061 127),(R Z6822 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z581,Z4036,Z581,Z581⟩,⟨(R u96 Z1538 96),(R (R Z5083 u22 22) u86 86),(R u96 Z1538 96),(R u96 Z1538 96)⟩,⟨Z2465,Z6027,Z2465,Z2465⟩,⟨(R Z3224 u118 118),(R Z6998 u98 98),(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3451,(R Z7375 u118 118),(R u1 Z40 1)⟩,⟨(R u15 Z763 15),(R Z4560 u36 36),(R u15 Z763 15),(R u15 Z763 15)⟩,⟨Z1923,(R (R (R Z5327 u22 22) u26 26) u86 86),Z1923,Z1923⟩,⟨(R Z2698 u84 84),(R Z6496 u98 98),(R Z2698 u84 84),(R Z2698 u84 84)⟩⟩,⟨⟨Z258,Z3647,(R Z7691 u98 98),Z258⟩,⟨(R Z1153 u24 24),(R (R Z4797 u22 22) u86 86),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R Z2104 u42 42),(R Z5523 u26 26),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u113 Z2940 113),Z6672,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u1 Z426 1),Z3810,(R (R Z7828 u104 104) u118 118),(R u1 Z426 1)⟩,⟨(R Z1392 u95 95),(R (R Z4975 u26 26) u76 76),(R Z1392 u95 95),(R Z1392 u95 95)⟩,⟨Z2339,Z5807,Z2339,Z2339⟩,⟨Z3096,(R Z6847 u98 98),Z3096,Z3096⟩⟩,⟨⟨(R u79 Z646 79),(R Z4108 u76 76),(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5168,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u49 Z2518 49),Z6099,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3245 63),(R Z7025 u118 118),(R u63 Z3245 63),(R u63 Z3245 63)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3498,(R Z7445 u98 98),(R u65 Z115 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),Z4628,(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨Z1939,(R (R Z5349 u22 22) u86 86),Z1939,Z1939⟩,⟨Z2755,(R Z6545 u98 98),Z2755,Z2755⟩⟩,⟨⟨Z295,Z3690,(R Z7730 u118 118),Z295⟩,⟨Z1235,Z4877,Z1235,Z1235⟩,⟨(R (R u106 (R Z2184 u98 98) 106) u108 108),(R Z5560 u26 26),(R (R u106 (R Z2184 u98 98) 106) u108 108),(R (R u106 (R Z2184 u98 98) 106) u108 108)⟩,⟨(R (R Z2989 u26 26) u42 42),(R Z6711 u118 118),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨(R Z481 u42 42),Z3848,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨Z1447,(R Z5023 u76 76),Z1447,Z1447⟩,⟨Z2364,Z5857,Z2364,Z2364⟩,⟨(R u63 Z3127 63),(R Z6894 u104 104),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z691,(R (R Z4198 u26 26) u84 84),Z691,Z691⟩,⟨(R Z1786 u36 36),(R (R (R Z5203 u22 22) u84 84) u86 86),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2540 113),Z6248,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3269 63),Z7119,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3540,(R (R Z7595 u98 98) u118 118),(R Z164 u36 36)⟩,⟨(R Z966 u84 84),Z4716,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1978,(R (R Z5384 u22 22) u86 86),Z1978,Z1978⟩,⟨(R u127 Z2834 127),(R Z6584 u108 108),(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z334 79),Z3726,(R (R Z7750 u98 98) u104 104),(R u79 Z334 79)⟩,⟨Z1286,(R Z4917 u76 76),Z1286,Z1286⟩,⟨Z2214,Z5683,Z2214,Z2214⟩,⟨(R u106 Z3011 106),Z6768,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3879,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R Z1495 u95 95),(R Z5052 u76 76),(R Z1495 u95 95),(R Z1495 u95 95)⟩,⟨Z2390,Z5960,Z2390,Z2390⟩,⟨Z3184,(R Z6972 u98 98),Z3184,Z3184⟩⟩,⟨⟨Z715,(R (R Z4290 u22 22) u86 86),Z715,Z715⟩,⟨(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R Z5269 u36 36) u84 84),(R (R (R Z1865 u98 98) u104 104) u108 108),(R (R (R Z1865 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2598 49),Z6301,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3320,(R Z7172 u118 118),Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3326,Z7321,(R u1 Z5 1)⟩,⟨Z720,(R (R Z4300 u22 22) u86 86),Z720,Z720⟩,⟨(R (R (R Z1870 u98 98) u104 104) u108 108),(R Z5279 u84 84),(R (R (R Z1870 u98 98) u104 104) u108 108),(R (R (R Z1870 u98 98) u104 104) u108 108)⟩,⟨(R u113 Z2623 113),Z6316,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R Z189 u76 76),Z3559,(R Z7636 u104 104),(R Z189 u76 76)⟩,⟨(R u18 Z974 18),(R (R Z4734 u76 76) u84 84),(R u18 Z974 18),(R u18 Z974 18)⟩,⟨Z2001,(R (R Z5389 u22 22) u86 86),Z2001,Z2001⟩,⟨(R u127 Z2847 127),Z6599,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u79 Z344 79),Z3735,(R Z7756 u98 98),(R u79 Z344 79)⟩,⟨Z1320,(R (R (R Z4927 u36 36) u76 76) u84 84),Z1320,Z1320⟩,⟨(R Z2236 u108 108),(R Z5758 u36 36),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3025 63),Z6776,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z551 79),Z3884,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1510,(R Z5068 u84 84),Z1510,Z1510⟩,⟨Z2398,(R Z5991 u98 98),Z2398,Z2398⟩,⟨Z3197,(R Z6982 u98 98),Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3399,Z7352,(R u65 Z28 65)⟩,⟨(R u79 Z747 79),(R Z4408 u26 26),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1905,(R Z5309 u84 84),Z1905,Z1905⟩,⟨Z2678,(R Z6456 u98 98),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z227 65),Z3613,(R Z7669 u104 104),(R u65 Z227 65)⟩,⟨(R Z1070 u86 86),(R (R Z4784 u22 22) u86 86),(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨Z2044,(R (R Z5413 u22 22) u86 86),Z2044,Z2044⟩,⟨(R u88 Z2892 88),(R Z6644 u104 104),(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u88 Z391 88),Z3764,(R (R Z7801 u104 104) u118 118),(R u88 Z391 88)⟩,⟨Z1366,(R (R (R Z4951 u22 22) u76 76) u86 86),Z1366,Z1366⟩,⟨Z2313,(R Z5785 u36 36),Z2313,Z2313⟩,⟨Z3075,(R Z6832 u104 104),Z3075,Z3075⟩⟩,⟨⟨Z588,(R Z4064 u76 76),Z588,Z588⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5106 u26 26),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨Z2478,Z6056,Z2478,Z2478⟩,⟨(R Z3229 u118 118),(R Z7009 u104 104),(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3462,(R (R Z7390 u108 108) u118 118),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u79 Z788 79),(R Z4576 u36 36),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1928,(R (R (R Z5334 u22 22) u26 26) u86 86),Z1928,Z1928⟩,⟨(R u49 Z2706 49),(R Z6516 u108 108),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R Z271 u22 22),Z3665,Z7697,(R Z271 u22 22)⟩,⟨(R u88 Z1161 88),(R Z4822 u26 26),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨(R u106 Z2112 106),(R (R Z5545 u26 26) u36 36),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u113 Z2953 113),(R Z6687 u108 108),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u65 Z441 65),Z3817,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1404,(R Z4985 u76 76),Z1404,Z1404⟩,⟨Z2345,Z5813,Z2345,Z2345⟩,⟨Z3108,(R Z6866 u104 104),Z3108,Z3108⟩⟩,⟨⟨(R u79 Z658 79),(R (R Z4127 u22 22) u86 86),(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5186,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2528 113),(R Z6132 u98 98),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3251 127),(R Z7034 u118 118),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3508,(R (R Z7469 u104 104) u108 108),(R u65 Z127 65)⟩,⟨Z926,Z4676,Z926,Z926⟩,⟨Z1944,(R (R Z5360 u22 22) u86 86),Z1944,Z1944⟩,⟨(R Z2776 u22 22),(R Z6555 u98 98),(R Z2776 u22 22),(R Z2776 u22 22)⟩⟩,⟨⟨Z300,Z3697,(R (R Z7739 u98 98) u118 118),Z300⟩,⟨(R (R Z1260 u17 17) u26 26),Z4892,(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2189,(R Z5580 u26 26),Z2189,Z2189⟩,⟨(R u106 Z2997 106),Z6723,(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨Z491,Z3861,Z491,Z491⟩,⟨Z1471,(R Z5030 u76 76),Z1471,Z1471⟩,⟨(R u106 Z2375 106),Z5865,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨(R u127 Z3152 127),(R Z6922 u98 98),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z702,(R (R (R Z4259 u22 22) u26 26) u86 86),Z702,Z702⟩,⟨Z1797,(R (R Z5212 u36 36) u84 84),Z1797,Z1797⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6260,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3293 127),(R (R Z7130 u98 98) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3352,(R Z7330 u118 118),(R u1 Z12 1)⟩,⟨(R u15 Z726 15),(R (R Z4306 u22 22) u86 86),(R u15 Z726 15),(R u15 Z726 15)⟩,⟨Z1881,(R Z5283 u84 84),Z1881,Z1881⟩,⟨(R u113 Z2634 113),(R Z6344 u118 118),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R (R Z193 u76 76) u84 84),Z3577,(R Z7646 u98 98),(R (R Z193 u76 76) u84 84)⟩,⟨(R u18 Z984 18),(R Z4743 u76 76),(R u18 Z984 18),(R u18 Z984 18)⟩,⟨Z2019,(R (R Z5395 u22 22) u86 86),Z2019,Z2019⟩,⟨Z2855,(R Z6612 u108 108),Z2855,Z2855⟩⟩,⟨⟨Z357,Z3743,(R (R Z7760 u98 98) u108 108),Z357⟩,⟨Z1327,(R (R Z4935 u76 76) u84 84),Z1327,Z1327⟩,⟨Z2241,(R Z5764 u36 36),Z2241,Z2241⟩,⟨(R u63 Z3037 63),(R Z6786 u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z562 u76 76),(R (R Z3986 u22 22) u86 86),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R Z5073 u22 22) u86 86),(R (R (R Z1526 u22 22) u26 26) u32 32),(R (R (R Z1526 u22 22) u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6004 u104 104),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3201,(R Z6987 u108 108),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3417,(R Z7356 u98 98),(R u65 Z32 65)⟩,⟨(R u79 Z753 79),Z4460,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1912,(R (R Z5314 u22 22) u86 86),Z1912,Z1912⟩,⟨Z2685,(R Z6468 u104 104),Z2685,Z2685⟩⟩,⟨⟨(R u65 Z238 65),Z3635,(R Z7679 u108 108),(R u65 Z238 65)⟩,⟨Z1075,(R (R (R Z4789 u22 22) u36 36) u86 86),Z1075,Z1075⟩,⟨(R Z2051 u36 36),(R (R Z5417 u22 22) u86 86),(R Z2051 u36 36),(R Z2051 u36 36)⟩,⟨(R u49 Z2914 49),Z6660,(R u49 Z2914 49),(R u49 Z2914 49)⟩⟩,⟨⟨Z406,Z3773,(R Z7817 u118 118),Z406⟩,⟨Z1375,(R Z4965 u76 76),Z1375,Z1375⟩,⟨Z2319,Z5792,Z2319,Z2319⟩,⟨Z3087,(R Z6837 u118 118),Z3087,Z3087⟩⟩,⟨⟨Z618,(R Z4086 u76 76),Z618,Z618⟩,⟨(R u96 (R u88 Z1646 88) 96),(R Z5152 u36 36),(R u96 (R u88 Z1646 88) 96),(R u96 (R u88 Z1646 88) 96)⟩,⟨(R Z2503 u108 108),(R Z6076 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨(R u63 Z3235 63),(R Z7014 u118 118),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),Z3467,Z7412,(R (R Z87 u82 82) u98 98)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4592,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1932,(R (R (R Z5338 u22 22) u26 26) u86 86),Z1932,Z1932⟩,⟨(R u49 Z2719 49),(R Z6535 u98 98),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z277,Z3680,(R Z7707 u108 108),Z277⟩,⟨Z1171,(R Z4863 u36 36),Z1171,Z1171⟩,⟨Z2121,(R (R Z5550 u26 26) u36 36),Z2121,Z2121⟩,⟨Z2961,(R Z6696 u118 118),Z2961,Z2961⟩⟩,⟨⟨(R u65 Z450 65),Z3829,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R Z1418 u26 26),(R (R Z5013 u36 36) u76 76),(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2351,Z5828,Z2351,Z2351⟩,⟨(R Z3118 u108 108),(R Z6875 u108 108),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z671,Z4156,Z671,Z671⟩,⟨(R Z1735 u36 36),(R (R (R (R Z5194 u22 22) u26 26) u84 84) u86 86),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u113 Z2532 113),(R Z6152 u108 108),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3257 127),(R Z7097 u98 98),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨Z139,Z3517,Z7570,Z139⟩,⟨(R Z941 u17 17),Z4688,(R Z941 u17 17),(R Z941 u17 17)⟩,⟨(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z5376 u22 22) u36 36) u86 86),(R (R (R Z1971 u98 98) u104 104) u118 118),(R (R (R Z1971 u98 98) u104 104) u118 118)⟩,⟨Z2806,(R (R Z6563 u98 98) u118 118),Z2806,Z2806⟩⟩,⟨⟨(R u15 Z309 15),Z3704,(R (R Z7743 u98 98) u108 108),(R u15 Z309 15)⟩,⟨Z1267,Z4901,Z1267,Z1267⟩,⟨Z2197,Z5617,Z2197,Z2197⟩,⟨Z3004,(R Z6738 u98 98),Z3004,Z3004⟩⟩,⟨⟨(R u106 Z503 106),Z3866,(R u106 Z503 106),(R u106 Z503 106)⟩,⟨Z1481,(R Z5035 u76 76),Z1481,Z1481⟩,⟨(R u106 Z2381 106),Z5872,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u127 Z3163 127),Z6929,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z706,(R (R (R Z4274 u22 22) u36 36) u86 86),Z706,Z706⟩,⟨Z1808,(R (R Z5231 u26 26) u84 84),Z1808,Z1808⟩,⟨(R u49 Z2549 49),(R Z6276 u108 108),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 (R u96 Z3297 96) 127),(R (R Z7135 u98 98) u118 118),(R u127 (R u96 Z3297 96) 127),(R u127 (R u96 Z3297 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3373,Z7340,(R u65 Z20 65)⟩,⟨(R u15 Z731 15),Z4320,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1892,(R Z5290 u84 84),Z1892,Z1892⟩,⟨Z2647,(R Z6412 u98 98),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3585,(R (R Z7650 u98 98) u118 118),(R u1 Z200 1)⟩,⟨(R Z995 u24 24),(R Z4749 u76 76),(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R Z2028 u104 104),(R (R Z5405 u22 22) u86 86),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2870,(R Z6623 u118 118),Z2870,Z2870⟩⟩,⟨⟨Z375,Z3749,(R (R Z7764 u98 98) u118 118),Z375⟩,⟨(R Z1338 u82 82),(R (R (R Z4940 u22 22) u76 76) u86 86),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨Z2261,(R Z5775 u36 36),Z2261,Z2261⟩,⟨(R u127 Z3051 127),Z6812,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z574,Z4016,Z574,Z574⟩,⟨Z1532,(R (R Z5079 u22 22) u86 86),Z1532,Z1532⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6020,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3215,(R Z6995 u98 98),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3434,(R (R Z7360 u98 98) u118 118),(R u1 Z37 1)⟩,⟨(R u15 Z759 15),Z4500,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z1919,(R (R Z5323 u22 22) u86 86),Z1919,Z1919⟩,⟨(R Z2695 u84 84),(R Z6488 u118 118),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨Z249,Z3642,(R Z7687 u118 118),Z249⟩,⟨Z1148,(R (R Z4794 u22 22) u86 86),Z1148,Z1148⟩,⟨Z2083,Z5497,Z2083,Z2083⟩,⟨(R u49 Z2929 49),(R Z6668 u118 118),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u1 Z415 1),Z3795,(R (R Z7824 u104 104) u108 108),(R u1 Z415 1)⟩,⟨(R Z1388 u95 95),(R (R Z4971 u26 26) u76 76),(R Z1388 u95 95),(R Z1388 u95 95)⟩,⟨Z2329,Z5803,Z2329,Z2329⟩,⟨Z3093,(R (R Z6843 u98 98) u108 108),Z3093,Z3093⟩⟩,⟨⟨(R u15 Z630 15),(R Z4100 u76 76),(R u15 Z630 15),(R u15 Z630 15)⟩,⟨(R u96 (R u88 Z1652 88) 96),Z5160,(R u96 (R u88 Z1652 88) 96),(R u96 (R u88 Z1652 88) 96)⟩,⟨(R u49 Z2511 49),Z6092,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3241 63),(R Z7019 u104 104),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3493,Z7431,(R u1 Z92 1)⟩,⟨(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),Z4612,(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z886 u17 17) 18) u22 22) u26 26)⟩,⟨Z1936,(R (R Z5344 u22 22) u86 86),Z1936,Z1936⟩,⟨(R u113 Z2744 113),(R (R Z6541 u98 98) u104 104),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z288,Z3686,(R Z7715 u104 104),Z288⟩,⟨(R u88 Z1218 88),Z4870,(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u106 Z2172 106),(R Z5555 u26 26),(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨(R Z2986 u42 42),(R Z6704 u118 118),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨Z460,Z3842,Z460,Z460⟩,⟨(R u96 Z1427 96),(R (R Z5019 u36 36) u76 76),(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨Z2358,Z5835,Z2358,Z2358⟩,⟨(R Z3122 u108 108),(R Z6881 u118 118),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨Z688,(R (R (R Z4190 u22 22) u84 84) u86 86),Z688,Z688⟩,⟨Z1782,(R (R (R Z5199 u22 22) u84 84) u86 86),Z1782,Z1782⟩,⟨(R u113 Z2536 113),(R Z6164 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3265 63),(R Z7111 u104 104),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨Z158,Z3525,(R Z7591 u98 98),Z158⟩,⟨Z963,Z4704,Z963,Z963⟩,⟨(R (R Z1975 u98 98) u118 118),(R (R (R Z5380 u22 22) u36 36) u86 86),(R (R Z1975 u98 98) u118 118),(R (R Z1975 u98 98) u118 118)⟩,⟨(R u63 Z2815 63),Z6572,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u15 Z320 15),Z3719,(R Z7747 u98 98),(R u15 Z320 15)⟩,⟨Z1282,(R Z4913 u76 76),Z1282,Z1282⟩,⟨Z2210,Z5639,Z2210,Z2210⟩,⟨(R u106 Z3008 106),Z6764,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨Z512,Z3875,Z512,Z512⟩,⟨Z1492,(R Z5049 u76 76),Z1492,Z1492⟩,⟨(R u106 Z2386 106),(R Z5934 u108 108),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨Z3175,(R Z6961 u98 98),Z3175,Z3175⟩⟩,⟨⟨Z711,(R (R Z4280 u22 22) u86 86),Z711,Z711⟩,⟨Z1815,(R Z5245 u84 84),Z1815,Z1815⟩,⟨(R (R (R Z2593 u82 82) u98 98) u118 118),(R Z6288 u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118),(R (R (R Z2593 u82 82) u98 98) u118 118)⟩,⟨Z3317,(R (R Z7156 u104 104) u118 118),Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3392,(R Z7348 u108 108),(R u65 Z24 65)⟩,⟨(R u79 Z742 79),Z4356,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1897,(R Z5303 u84 84),Z1897,Z1897⟩,⟨Z2665,Z6436,Z2665,Z2665⟩⟩,⟨⟨(R u1 Z213 1),Z3598,(R Z7662 u108 108),(R u1 Z213 1)⟩,⟨(R (R Z1046 u17 17) u22 22),(R Z4775 u84 84),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨Z2034,(R (R Z5409 u22 22) u86 86),Z2034,Z2034⟩,⟨(R Z2882 u24 24),(R Z6632 u104 104),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R Z379 u24 24),Z3760,(R Z7774 u118 118),(R Z379 u24 24)⟩,⟨Z1343,(R (R (R Z4946 u22 22) u76 76) u86 86),Z1343,Z1343⟩,⟨(R (R Z2268 u36 36) u42 42),(R Z5781 u36 36),(R (R Z2268 u36 36) u42 42),(R (R Z2268 u36 36) u42 42)⟩,⟨(R u127 Z3062 127),(R Z6824 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z582,(R Z4052 u76 76),Z582,Z582⟩,⟨(R u96 Z1539 96),(R (R Z5084 u22 22) u86 86),(R u96 Z1539 96),(R u96 Z1539 96)⟩,⟨Z2471,Z6028,Z2471,Z2471⟩,⟨(R Z3225 u118 118),(R (R Z6999 u98 98) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3452,(R (R Z7378 u104 104) u108 108),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u15 Z765 15),(R Z4566 u36 36),(R u15 Z765 15),(R u15 Z765 15)⟩,⟨Z1924,(R (R (R Z5328 u22 22) u26 26) u86 86),Z1924,Z1924⟩,⟨(R Z2699 u84 84),Z6497,(R Z2699 u84 84),(R Z2699 u84 84)⟩⟩,⟨⟨Z260,Z3649,(R (R Z7692 u98 98) u108 108),Z260⟩,⟨(R Z1154 u24 24),(R (R Z4798 u22 22) u86 86),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R Z2105 u42 42),(R Z5528 u26 26),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u113 Z2943 113),(R Z6676 u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨Z429,Z3811,(R (R Z7830 u104 104) u118 118),Z429⟩,⟨(R Z1393 u95 95),(R (R Z4977 u26 26) u76 76),(R Z1393 u95 95),(R Z1393 u95 95)⟩,⟨Z2341,Z5809,Z2341,Z2341⟩,⟨Z3097,(R Z6858 u108 108),Z3097,Z3097⟩⟩,⟨⟨(R u79 Z647 79),(R Z4114 u76 76),(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5179,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6108,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u63 Z3247 63),(R Z7027 u108 108),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3500,(R (R Z7446 u98 98) u104 104),(R u65 Z116 65)⟩,⟨Z917,Z4634,Z917,Z917⟩,⟨Z1940,(R (R Z5350 u22 22) u86 86),Z1940,Z1940⟩,⟨Z2764,(R Z6547 u98 98),Z2764,Z2764⟩⟩,⟨⟨(R Z296 u86 86),Z3691,(R Z7733 u98 98),(R Z296 u86 86)⟩,⟨Z1248,Z4879,Z1248,Z1248⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z5562 u26 26),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6712 u118 118),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z482 u26 26) u42 42),Z3849,(R (R Z482 u26 26) u42 42),(R (R Z482 u26 26) u42 42)⟩,⟨Z1452,(R Z5024 u76 76),Z1452,Z1452⟩,⟨Z2368,Z5859,Z2368,Z2368⟩,⟨(R u63 Z3128 63),(R Z6896 u108 108),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z692,(R Z4218 u84 84),Z692,Z692⟩,⟨(R Z1787 u36 36),(R (R (R Z5204 u22 22) u84 84) u86 86),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2541,Z6252,Z2541,Z2541⟩,⟨(R u63 Z3270 63),(R Z7121 u104 104),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3542,(R Z7596 u98 98),(R Z165 u36 36)⟩,⟨(R Z967 u84 84),Z4720,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1980,(R (R Z5385 u22 22) u86 86),Z1980,Z1980⟩,⟨(R u127 Z2837 127),Z6588,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u79 Z335 79),Z3729,(R (R Z7751 u98 98) u104 104),(R u79 Z335 79)⟩,⟨Z1287,(R Z4919 u76 76),Z1287,Z1287⟩,⟨Z2229,Z5694,Z2229,Z2229⟩,⟨Z3013,(R Z6769 u98 98),Z3013,Z3013⟩⟩,⟨⟨(R u15 Z519 15),Z3880,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1496 u95 95),(R Z5053 u76 76),(R Z1496 u95 95),(R Z1496 u95 95)⟩,⟨(R u106 Z2391 106),Z5968,(R u106 Z2391 106),(R u106 Z2391 106)⟩,⟨Z3188,Z6974,Z3188,Z3188⟩⟩,⟨⟨Z716,(R (R Z4292 u22 22) u86 86),Z716,Z716⟩,⟨(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R Z5272 u36 36) u84 84),(R (R (R Z1866 u98 98) u104 104) u108 108),(R (R (R Z1866 u98 98) u104 104) u108 108)⟩,⟨(R u49 Z2606 49),Z6304,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3322,Z7295,Z3322,Z3322⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3327,(R Z7322 u98 98),(R u1 Z7 1)⟩,⟨Z721,(R (R Z4302 u22 22) u86 86),Z721,Z721⟩,⟨Z1871,(R Z5280 u84 84),Z1871,Z1871⟩,⟨(R u113 Z2624 113),(R Z6324 u104 104),(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3560,(R Z7643 u98 98),(R Z190 u84 84)⟩,⟨Z978,(R (R (R Z4735 u22 22) u76 76) u86 86),Z978,Z978⟩,⟨Z2002,(R (R Z5391 u22 22) u86 86),Z2002,Z2002⟩,⟨(R u127 Z2849 127),Z6600,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3738,(R (R Z7757 u98 98) u118 118),(R u79 Z346 79)⟩,⟨Z1321,(R (R Z4928 u76 76) u84 84),Z1321,Z1321⟩,⟨(R Z2237 u108 108),(R Z5759 u36 36),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3030 63),(R Z6777 u118 118),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨(R u79 Z555 79),Z3885,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R (R (R Z1521 u22 22) u26 26) u32 32),(R Z5069 u84 84),(R (R (R Z1521 u22 22) u26 26) u32 32),(R (R (R Z1521 u22 22) u26 26) u32 32)⟩,⟨Z2401,(R Z5992 u98 98),Z2401,Z2401⟩,⟨Z3198,Z6983,Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3403,(R Z7353 u98 98),(R u65 Z29 65)⟩,⟨(R u79 Z748 79),Z4436,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1906,(R Z5310 u84 84),Z1906,Z1906⟩,⟨Z2679,Z6460,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z232 65),Z3620,(R Z7670 u104 104),(R u65 Z232 65)⟩,⟨(R Z1071 u86 86),(R (R (R Z4785 u22 22) u26 26) u86 86),(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2045,(R (R Z5414 u22 22) u86 86),Z2045,Z2045⟩,⟨(R u88 Z2903 88),(R (R Z6648 u104 104) u118 118),(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u88 Z393 88),Z3765,(R Z7806 u118 118),(R u88 Z393 88)⟩,⟨Z1369,(R Z4960 u76 76),Z1369,Z1369⟩,⟨Z2316,(R Z5786 u36 36),Z2316,Z2316⟩,⟨Z3084,(R Z6834 u108 108),Z3084,Z3084⟩⟩,⟨⟨Z589,(R (R Z4068 u26 26) u76 76),Z589,Z589⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5111 u26 26),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨Z2479,(R Z6063 u98 98),Z2479,Z2479⟩,⟨(R u63 Z3232 63),Z7010,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3463,Z7392,(R u65 Z62 65)⟩,⟨(R u96 (R u79 Z792 79) 96),(R Z4580 u36 36),(R u96 (R u79 Z792 79) 96),(R u96 (R u79 Z792 79) 96)⟩,⟨Z1929,(R (R (R Z5335 u22 22) u26 26) u86 86),Z1929,Z1929⟩,⟨(R u49 Z2707 49),Z6524,(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R Z272 u22 22),Z3666,Z7699,(R Z272 u22 22)⟩,⟨(R u88 Z1162 88),(R Z4823 u26 26),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨(R u106 Z2113 106),(R (R Z5546 u26 26) u36 36),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u113 Z2955 113),(R Z6688 u108 108),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u65 Z446 65),Z3823,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1414,(R Z4987 u76 76),Z1414,Z1414⟩,⟨Z2347,Z5814,Z2347,Z2347⟩,⟨Z3110,(R (R Z6867 u104 104) u118 118),Z3110,Z3110⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z4128 u22 22) u86 86),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5189,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2529 113),Z6136,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3253 127),(R Z7036 u118 118),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3510,(R (R Z7472 u104 104) u118 118),(R u65 Z128 65)⟩,⟨Z937,Z4678,Z937,Z937⟩,⟨Z1946,(R (R Z5361 u22 22) u86 86),Z1946,Z1946⟩,⟨(R Z2777 u22 22),(R Z6556 u98 98),(R Z2777 u22 22),(R Z2777 u22 22)⟩⟩,⟨⟨(R u15 Z302 15),Z3699,(R Z7740 u98 98),(R u15 Z302 15)⟩,⟨Z1262,Z4894,Z1262,Z1262⟩,⟨Z2191,(R Z5581 u26 26),Z2191,Z2191⟩,⟨Z2998,(R Z6724 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R u106 Z492 106),Z3862,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨Z1478,(R Z5032 u76 76),Z1478,Z1478⟩,⟨Z2376,Z5869,Z2376,Z2376⟩,⟨(R u127 Z3153 127),Z6924,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z703,(R (R (R Z4260 u22 22) u26 26) u86 86),Z703,Z703⟩,⟨Z1798,(R (R Z5222 u26 26) u84 84),Z1798,Z1798⟩,⟨(R u49 Z2546 49),Z6264,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 (R u96 Z3294 96) 127),(R Z7131 u98 98),(R u127 (R u96 Z3294 96) 127),(R u127 (R u96 Z3294 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3355,(R Z7333 u98 98),(R u1 Z14 1)⟩,⟨(R u15 Z727 15),(R (R Z4308 u22 22) u86 86),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z1885,(R Z5284 u84 84),Z1885,Z1885⟩,⟨(R u113 Z2635 113),Z6404,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨Z194,Z3578,(R (R Z7647 u98 98) u108 108),Z194⟩,⟨(R u18 Z985 18),(R Z4745 u76 76),(R u18 Z985 18),(R u18 Z985 18)⟩,⟨(R Z2024 u104 104),(R (R Z5396 u22 22) u86 86),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨Z2859,Z6616,Z2859,Z2859⟩⟩,⟨⟨Z366,Z3745,(R (R (R Z7761 u98 98) u108 108) u118 118),Z366⟩,⟨Z1330,(R (R (R Z4937 u22 22) u76 76) u86 86),Z1330,Z1330⟩,⟨Z2248,(R Z5765 u36 36),Z2248,Z2248⟩,⟨(R u127 Z3045 127),(R Z6788 u108 108),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z568,(R (R Z3988 u22 22) u86 86),Z568,Z568⟩,⟨(R u96 Z1527 96),(R (R (R Z5074 u22 22) u26 26) u86 86),(R u96 Z1527 96),(R u96 Z1527 96)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6008,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3209,(R Z6992 u98 98),Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3418,(R (R Z7357 u98 98) u108 108),(R u65 Z34 65)⟩,⟨(R u79 Z755 79),Z4464,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1913,(R (R (R Z5317 u22 22) u36 36) u86 86),Z1913,Z1913⟩,⟨Z2687,Z6472,Z2687,Z2687⟩⟩,⟨⟨(R u65 Z239 65),Z3637,(R (R Z7680 u108 108) u118 118),(R u65 Z239 65)⟩,⟨Z1129,(R (R Z4790 u22 22) u86 86),Z1129,Z1129⟩,⟨(R Z2052 u36 36),(R Z5422 u26 26),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u49 Z2920 49),Z6663,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u1 Z408 1),Z3774,(R (R Z7818 u104 104) u108 108),(R u1 Z408 1)⟩,⟨Z1376,(R (R Z4966 u26 26) u76 76),Z1376,Z1376⟩,⟨Z2326,Z5793,Z2326,Z2326⟩,⟨Z3088,(R Z6840 u98 98),Z3088,Z3088⟩⟩,⟨⟨(R u15 Z620 15),(R Z4088 u76 76),(R u15 Z620 15),(R u15 Z620 15)⟩,⟨(R u96 (R u88 Z1647 88) 96),(R Z5153 u36 36),(R u96 (R u88 Z1647 88) 96),(R u96 (R u88 Z1647 88) 96)⟩,⟨(R Z2504 u104 104),Z6080,(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨(R u63 Z3236 63),Z7015,(R u63 Z3236 63),(R u63 Z3236 63)⟩⟩⟩,⟨⟨⟨Z88,Z3488,(R Z7424 u98 98),Z88⟩,⟨(R u113 (R u65 Z856 65) 113),Z4600,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1933,(R (R (R Z5339 u22 22) u26 26) u86 86),Z1933,Z1933⟩,⟨(R u113 Z2738 113),(R Z6536 u98 98),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨Z282,Z3682,(R Z7712 u104 104),Z282⟩,⟨(R Z1181 u95 95),(R Z4864 u36 36),(R Z1181 u95 95),(R Z1181 u95 95)⟩,⟨Z2135,(R Z5551 u26 26),Z2135,Z2135⟩,⟨Z2965,Z6699,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z452 65),Z3830,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R (R Z1420 u26 26) u32 32),(R (R Z5015 u36 36) u76 76),(R (R Z1420 u26 26) u32 32),(R (R Z1420 u26 26) u32 32)⟩,⟨Z2352,Z5832,Z2352,Z2352⟩,⟨Z3119,(R (R Z6876 u108 108) u118 118),Z3119,Z3119⟩⟩,⟨⟨Z676,Z4168,Z676,Z676⟩,⟨(R (R Z1736 u36 36) u42 42),(R (R (R Z5195 u22 22) u84 84) u86 86),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u113 Z2533 113),Z6156,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3258 127),Z7098,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨Z141,Z3519,(R Z7571 u104 104),Z141⟩,⟨Z960,Z4692,Z960,Z960⟩,⟨(R (R Z1972 u98 98) u104 104),(R (R (R Z5377 u22 22) u36 36) u86 86),(R (R Z1972 u98 98) u104 104),(R (R Z1972 u98 98) u104 104)⟩,⟨(R u63 Z2808 63),(R (R Z6564 u98 98) u118 118),(R u63 Z2808 63),(R u63 Z2808 63)⟩⟩,⟨⟨(R u15 Z315 15),Z3706,(R Z7744 u98 98),(R u15 Z315 15)⟩,⟨Z1268,(R (R Z4904 u76 76) u84 84),Z1268,Z1268⟩,⟨Z2198,Z5621,Z2198,Z2198⟩,⟨(R u106 Z3005 106),(R Z6741 u104 104),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u106 Z504 106),Z3868,(R u106 Z504 106),(R u106 Z504 106)⟩,⟨Z1482,(R Z5043 u76 76),Z1482,Z1482⟩,⟨Z2382,Z5874,Z2382,Z2382⟩,⟨(R u127 Z3164 127),(R Z6930 u118 118),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z708,(R (R (R Z4276 u22 22) u36 36) u86 86),Z708,Z708⟩,⟨Z1809,(R (R Z5234 u26 26) u84 84),Z1809,Z1809⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6280,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨(R u127 Z3298 127),(R Z7136 u98 98),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3375,(R Z7341 u118 118),(R u65 Z21 65)⟩,⟨(R u15 Z732 15),(R Z4332 u36 36),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1893,(R Z5299 u84 84),Z1893,Z1893⟩,⟨Z2658,Z6416,Z2658,Z2658⟩⟩,⟨⟨(R u1 Z201 1),Z3589,(R Z7651 u98 98),(R u1 Z201 1)⟩,⟨Z1023,(R Z4750 u76 76),Z1023,Z1023⟩,⟨Z2029,(R (R Z5406 u22 22) u86 86),Z2029,Z2029⟩,⟨Z2871,(R Z6624 u118 118),Z2871,Z2871⟩⟩,⟨⟨(R Z376 u24 24),Z3756,(R (R Z7766 u98 98) u118 118),(R Z376 u24 24)⟩,⟨(R Z1339 u82 82),(R (R (R (R Z4942 u22 22) u36 36) u76 76) u86 86),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z5776 u36 36),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u127 Z3056 127),Z6817,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z579,Z4018,Z579,Z579⟩,⟨Z1533,(R (R Z5080 u22 22) u86 86),Z1533,Z1533⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6023 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3219,(R (R Z6996 u98 98) u108 108),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3436,(R Z7361 u98 98),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u15 Z760 15),Z4508,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1920,(R (R Z5324 u22 22) u86 86),Z1920,Z1920⟩,⟨(R Z2696 u84 84),Z6492,(R Z2696 u84 84),(R Z2696 u84 84)⟩⟩,⟨⟨Z251,Z3644,(R Z7688 u98 98),Z251⟩,⟨(R Z1150 u24 24),(R (R Z4795 u22 22) u86 86),(R Z1150 u24 24),(R Z1150 u24 24)⟩,⟨Z2095,Z5504,Z2095,Z2095⟩,⟨(R u49 Z2930 49),Z6669,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u1 Z420 1),Z3797,(R (R (R Z7825 u104 104) u108 108) u118 118),(R u1 Z420 1)⟩,⟨(R Z1389 u95 95),(R (R Z4973 u26 26) u76 76),(R Z1389 u95 95),(R Z1389 u95 95)⟩,⟨Z2330,Z5805,Z2330,Z2330⟩,⟨Z3094,(R Z6845 u98 98),Z3094,Z3094⟩⟩,⟨⟨(R u15 Z634 15),(R Z4104 u76 76),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u96 (R Z1655 u95 95) 96),Z5161,(R u96 (R Z1655 u95 95) 96),(R u96 (R Z1655 u95 95) 96)⟩,⟨(R u49 Z2514 49),(R Z6095 u118 118),(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u63 Z3242 63),(R (R Z7020 u104 104) u118 118),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3495,(R Z7432 u118 118),(R u1 Z103 1)⟩,⟨(R (R u18 (R Z887 u17 17) 18) u22 22),Z4616,(R (R u18 (R Z887 u17 17) 18) u22 22),(R (R u18 (R Z887 u17 17) 18) u22 22)⟩,⟨Z1937,(R (R Z5346 u22 22) u86 86),Z1937,Z1937⟩,⟨(R u113 Z2745 113),(R (R Z6543 u98 98) u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z291,Z3688,(R (R Z7716 u104 104) u118 118),Z291⟩,⟨(R u96 (R u88 Z1228 88) 96),Z4872,(R u96 (R u88 Z1228 88) 96),(R u96 (R u88 Z1228 88) 96)⟩,⟨(R u106 Z2181 106),(R Z5556 u26 26),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨(R Z2987 u26 26),Z6707,(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z470,Z3843,Z470,Z470⟩,⟨(R u96 Z1433 96),(R (R Z5020 u36 36) u76 76),(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨Z2362,Z5853,Z2362,Z2362⟩,⟨(R Z3123 u108 108),Z6882,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨Z689,(R (R (R Z4191 u22 22) u84 84) u86 86),Z689,Z689⟩,⟨Z1783,(R (R (R Z5200 u22 22) u84 84) u86 86),Z1783,Z1783⟩,⟨(R u113 Z2537 113),Z6167,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3266 63),(R Z7116 u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z162,Z3536,(R (R Z7592 u98 98) u108 108),Z162⟩,⟨(R Z964 u84 84),Z4712,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z5381 u22 22) u36 36) u86 86),(R (R (R Z1976 u98 98) u104 104) u118 118),(R (R (R Z1976 u98 98) u104 104) u118 118)⟩,⟨(R u63 Z2824 63),(R Z6576 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u79 Z328 79),Z3722,(R (R Z7748 u98 98) u104 104),(R u79 Z328 79)⟩,⟨Z1283,(R Z4915 u76 76),Z1283,Z1283⟩,⟨Z2211,Z5640,Z2211,Z2211⟩,⟨Z3009,Z6766,Z3009,Z3009⟩⟩,⟨⟨(R u15 Z513 15),Z3876,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨Z1493,(R Z5050 u76 76),Z1493,Z1493⟩,⟨(R u106 Z2387 106),Z5938,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨Z3177,(R Z6964 u104 104),Z3177,Z3177⟩⟩,⟨⟨Z712,(R (R Z4282 u22 22) u86 86),Z712,Z712⟩,⟨Z1817,(R (R Z5248 u36 36) u84 84),Z1817,Z1817⟩,⟨Z2594,Z6291,Z2594,Z2594⟩,⟨Z3318,(R Z7157 u104 104),Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3394,Z7349,(R u65 Z25 65)⟩,⟨(R u79 Z743 79),Z4364,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z1899,(R Z5306 u84 84),Z1899,Z1899⟩,⟨(R Z2668 u36 36),Z6440,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z221 65),Z3601,(R Z7665 u118 118),(R u65 Z221 65)⟩,⟨(R (R Z1048 u17 17) u22 22),(R Z4776 u84 84),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨Z2038,(R (R Z5410 u22 22) u86 86),Z2038,Z2038⟩,⟨(R Z2883 u24 24),(R (R Z6636 u104 104) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u88 Z382 88),Z3761,(R (R Z7777 u104 104) u108 108),(R u88 Z382 88)⟩,⟨Z1345,(R (R (R Z4948 u22 22) u76 76) u86 86),Z1345,Z1345⟩,⟨Z2295,(R Z5782 u36 36),Z2295,Z2295⟩,⟨(R u127 Z3063 127),Z6826,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z585,(R (R (R Z4058 u22 22) u76 76) u86 86),Z585,Z585⟩,⟨(R u96 Z1542 96),(R (R Z5085 u22 22) u86 86),(R u96 Z1542 96),(R u96 Z1542 96)⟩,⟨Z2475,Z6032,Z2475,Z2475⟩,⟨Z3226,(R Z7000 u98 98),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3456,(R Z7380 u104 104),(R u1 Z42 1)⟩,⟨(R u15 Z767 15),(R Z4568 u36 36),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1925,(R (R (R (R Z5330 u22 22) u26 26) u36 36) u86 86),Z1925,Z1925⟩,⟨Z2700,Z6500,Z2700,Z2700⟩⟩,⟨⟨Z262,Z3651,(R Z7694 u98 98),Z262⟩,⟨(R u88 Z1156 88),(R (R Z4816 u26 26) u36 36),(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R Z2107 u42 42),(R Z5529 u26 26),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u113 Z2946 113),(R Z6680 u108 108),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3813,(R (R Z7832 u104 104) u118 118),(R u65 Z434 65)⟩,⟨Z1394,(R (R Z4978 u26 26) u76 76),Z1394,Z1394⟩,⟨Z2342,Z5810,Z2342,Z2342⟩,⟨Z3099,(R Z6861 u118 118),Z3099,Z3099⟩⟩,⟨⟨(R u79 Z648 79),(R Z4116 u76 76),(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5181,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2525 113),Z6112,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3248 127),(R Z7028 u108 108),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3503,(R (R Z7448 u98 98) u108 108),(R u65 Z117 65)⟩,⟨Z922,Z4636,Z922,Z922⟩,⟨Z1941,(R (R (R Z5353 u22 22) u36 36) u86 86),Z1941,Z1941⟩,⟨Z2767,(R Z6548 u98 98),Z2767,Z2767⟩⟩,⟨⟨(R Z297 u86 86),Z3692,(R (R Z7734 u98 98) u104 104),(R Z297 u86 86)⟩,⟨(R (R Z1256 u17 17) u26 26),Z4880,(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨(R (R u106 (R Z2186 u98 98) 106) u108 108),(R Z5563 u26 26),(R (R u106 (R Z2186 u98 98) 106) u108 108),(R (R u106 (R Z2186 u98 98) 106) u108 108)⟩,⟨(R (R Z2991 u26 26) u42 42),Z6713,(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z483 u26 26) u42 42),Z3854,(R (R Z483 u26 26) u42 42),(R (R Z483 u26 26) u42 42)⟩,⟨Z1456,(R Z5025 u76 76),Z1456,Z1456⟩,⟨(R Z2369 u42 42),Z5860,(R Z2369 u42 42),(R Z2369 u42 42)⟩,⟨(R u63 Z3136 63),Z6919,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z693,(R Z4232 u84 84),Z693,Z693⟩,⟨(R Z1788 u36 36),(R (R (R Z5205 u22 22) u84 84) u86 86),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u49 Z2542 49),(R Z6253 u98 98),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R Z7123 u108 108),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z174,Z3543,Z7611,Z174⟩,⟨Z969,Z4724,Z969,Z969⟩,⟨Z1983,(R (R Z5386 u22 22) u86 86),Z1983,Z1983⟩,⟨(R u127 Z2840 127),Z6592,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u79 Z340 79),Z3730,(R (R (R Z7752 u98 98) u104 104) u118 118),(R u79 Z340 79)⟩,⟨Z1315,(R Z4920 u76 76),Z1315,Z1315⟩,⟨Z2230,(R Z5753 u36 36),Z2230,Z2230⟩,⟨Z3018,(R Z6772 u104 104),Z3018,Z3018⟩⟩,⟨⟨(R u15 Z524 15),Z3881,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨(R Z1497 u95 95),(R Z5054 u76 76),(R Z1497 u95 95),(R Z1497 u95 95)⟩,⟨(R u106 Z2392 106),Z5980,(R u106 Z2392 106),(R u106 Z2392 106)⟩,⟨Z3194,(R Z6975 u104 104),Z3194,Z3194⟩⟩,⟨⟨Z717,(R (R Z4294 u22 22) u86 86),Z717,Z717⟩,⟨(R (R Z1867 u98 98) u104 104),(R (R Z5273 u36 36) u84 84),(R (R Z1867 u98 98) u104 104),(R (R Z1867 u98 98) u104 104)⟩,⟨(R u49 Z2610 49),Z6308,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3323,Z7296,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3328,Z7324,(R u1 Z8 1)⟩,⟨Z722,(R (R Z4303 u22 22) u86 86),Z722,Z722⟩,⟨Z1873,(R Z5281 u84 84),Z1873,Z1873⟩,⟨(R u113 Z2632 113),Z6336,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R (R Z191 u76 76) u84 84),Z3572,(R Z7644 u98 98),(R (R Z191 u76 76) u84 84)⟩,⟨Z979,(R Z4738 u76 76),Z979,Z979⟩,⟨Z2015,(R (R Z5393 u22 22) u86 86),Z2015,Z2015⟩,⟨(R u127 Z2850 127),(R Z6604 u104 104),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨Z349,Z3739,(R Z7758 u98 98),Z349⟩,⟨Z1324,(R (R Z4931 u76 76) u84 84),Z1324,Z1324⟩,⟨(R Z2238 u108 108),(R Z5762 u36 36),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u63 Z3031 63),Z6778,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u79 Z556 79),Z3886,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R (R (R Z1522 u22 22) u26 26) u32 32),(R Z5071 u84 84),(R (R (R Z1522 u22 22) u26 26) u32 32),(R (R (R Z1522 u22 22) u26 26) u32 32)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5996,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3199,(R Z6985 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3412,(R Z7354 u98 98),(R u65 Z30 65)⟩,⟨(R u79 Z750 79),Z4448,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1907,(R Z5312 u84 84),Z1907,Z1907⟩,⟨Z2681,Z6464,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z233 65),Z3632,(R (R Z7671 u104 104) u118 118),(R u65 Z233 65)⟩,⟨(R Z1072 u86 86),(R (R Z4786 u22 22) u86 86),(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨Z2046,(R (R Z5415 u22 22) u86 86),Z2046,Z2046⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6652 u104 104),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u88 Z396 88),Z3767,(R (R Z7810 u108 108) u118 118),(R u88 Z396 88)⟩,⟨Z1370,(R Z4962 u76 76),Z1370,Z1370⟩,⟨Z2317,Z5790,Z2317,Z2317⟩,⟨Z3085,Z6835,Z3085,Z3085⟩⟩,⟨⟨Z590,(R Z4072 u76 76),Z590,Z590⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5112 u26 26),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R (R Z2501 u104 104) u108 108),(R Z6064 u98 98),(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨(R u63 Z3233 63),(R Z7011 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3464,(R Z7395 u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z793 79),(R Z4584 u36 36),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨Z1930,(R (R (R Z5336 u22 22) u26 26) u86 86),Z1930,Z1930⟩,⟨(R u49 Z2712 49),(R Z6528 u118 118),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R Z273 u22 22),Z3670,Z7704,(R Z273 u22 22)⟩,⟨(R u88 Z1165 88),(R Z4859 u36 36),(R u88 Z1165 88),(R u88 Z1165 88)⟩,⟨(R u106 Z2115 106),(R (R Z5547 u26 26) u36 36),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u113 Z2956 113),Z6692,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u65 Z447 65),Z3826,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R (R Z1416 u26 26) u32 32),(R Z4989 u76 76),(R (R Z1416 u26 26) u32 32),(R (R Z1416 u26 26) u32 32)⟩,⟨Z2348,Z5824,Z2348,Z2348⟩,⟨Z3112,(R Z6868 u104 104),Z3112,Z3112⟩⟩,⟨⟨(R u79 Z660 79),Z4140,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R (R Z1733 u36 36) u42 42),Z5192,(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u113 Z2530 113),Z6140,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3254 127),(R Z7058 u98 98),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3512,(R Z7480 u108 108),(R u65 Z129 65)⟩,⟨(R Z939 u17 17),Z4680,(R Z939 u17 17),(R Z939 u17 17)⟩,⟨Z1948,(R (R (R Z5373 u22 22) u36 36) u86 86),Z1948,Z1948⟩,⟨(R Z2778 u22 22),(R Z6559 u98 98),(R Z2778 u22 22),(R Z2778 u22 22)⟩⟩,⟨⟨(R u15 Z305 15),Z3701,(R (R Z7741 u98 98) u104 104),(R u15 Z305 15)⟩,⟨Z1264,Z4898,Z1264,Z1264⟩,⟨Z2192,(R Z5583 u26 26),Z2192,Z2192⟩,⟨(R u106 Z3001 106),Z6728,(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u106 Z495 106),Z3863,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨Z1479,(R Z5033 u76 76),Z1479,Z1479⟩,⟨(R u106 Z2379 106),Z5870,(R u106 Z2379 106),(R u106 Z2379 106)⟩,⟨(R u127 Z3154 127),(R Z6925 u104 104),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨Z704,(R (R Z4262 u22 22) u86 86),Z704,Z704⟩,⟨Z1799,(R (R (R Z5225 u26 26) u36 36) u84 84),Z1799,Z1799⟩,⟨(R u49 Z2547 49),(R Z6268 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3295 127),(R (R Z7132 u98 98) u108 108),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3357,(R Z7336 u104 104),(R (R u1 Z18 1) u17 17)⟩,⟨(R u15 Z728 15),(R (R Z4310 u22 22) u86 86),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1886,(R Z5288 u84 84),Z1886,Z1886⟩,⟨(R u113 Z2636 113),Z6408,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3579,(R Z7648 u98 98),(R u1 Z195 1)⟩,⟨(R u18 Z986 18),(R Z4747 u76 76),(R u18 Z986 18),(R u18 Z986 18)⟩,⟨(R Z2025 u104 104),(R (R Z5403 u22 22) u86 86),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2860,Z6619,Z2860,Z2860⟩⟩,⟨⟨Z368,Z3746,(R (R Z7762 u98 98) u108 108),Z368⟩,⟨Z1333,(R (R (R (R Z4938 u22 22) u26 26) u76 76) u86 86),Z1333,Z1333⟩,⟨Z2249,(R Z5766 u36 36),Z2249,Z2249⟩,⟨(R u127 Z3049 127),(R Z6808 u98 98),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z569,Z4000,Z569,Z569⟩,⟨(R u96 Z1529 96),(R (R Z5075 u22 22) u86 86),(R u96 Z1529 96),(R u96 Z1529 96)⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z6012 u108 108),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3210,(R Z6993 u98 98),Z3210,Z3210⟩⟩⟩,⟨⟨⟨Z35,Z3420,(R Z7358 u98 98),Z35⟩,⟨(R (R u79 Z757 79) u95 95),Z4468,(R (R u79 Z757 79) u95 95),(R (R u79 Z757 79) u95 95)⟩,⟨Z1917,(R (R Z5318 u22 22) u86 86),Z1917,Z1917⟩,⟨Z2690,(R Z6476 u108 108),Z2690,Z2690⟩⟩,⟨⟨Z244,Z3639,(R Z7683 u118 118),Z244⟩,⟨Z1142,(R (R Z4791 u22 22) u86 86),Z1142,Z1142⟩,⟨(R Z2053 u36 36),Z5484,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u49 Z2921 49),Z6664,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u1 Z411 1),Z3793,(R (R Z7821 u104 104) u118 118),(R u1 Z411 1)⟩,⟨Z1377,(R (R (R Z4969 u26 26) u36 36) u76 76),Z1377,Z1377⟩,⟨Z2327,Z5794,Z2327,Z2327⟩,⟨Z3091,(R (R Z6841 u98 98) u104 104),Z3091,Z3091⟩⟩,⟨⟨(R u15 Z621 15),(R Z4092 u76 76),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u96 (R u88 Z1649 88) 96),(R Z5155 u36 36),(R u96 (R u88 Z1649 88) 96),(R u96 (R u88 Z1649 88) 96)⟩,⟨(R (R Z2505 u104 104) u108 108),(R Z6084 u108 108),(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨(R u63 Z3237 63),(R (R Z7017 u104 104) u108 108),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3489,(R Z7427 u104 104),(R u1 Z89 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4604,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z1934,(R (R (R Z5342 u22 22) u36 36) u86 86),Z1934,Z1934⟩,⟨(R u113 Z2739 113),(R Z6539 u98 98),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨Z284,Z3683,(R (R Z7713 u104 104) u108 108),Z284⟩,⟨(R u96 (R u88 Z1216 88) 96),(R Z4865 u36 36),(R u96 (R u88 Z1216 88) 96),(R u96 (R u88 Z1216 88) 96)⟩,⟨(R u106 Z2168 106),(R Z5553 u26 26),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨Z2966,Z6700,Z2966,Z2966⟩⟩,⟨⟨Z455,Z3831,Z455,Z455⟩,⟨(R u96 Z1421 96),(R (R Z5016 u36 36) u76 76),(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2356,Z5833,Z2356,Z2356⟩,⟨(R Z3120 u108 108),(R Z6877 u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z679,Z4176,Z679,Z679⟩,⟨(R Z1737 u42 42),(R (R (R Z5196 u22 22) u84 84) u86 86),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u113 Z2534 113),Z6160,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3260 127),Z7101,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨Z147,Z3521,(R Z7588 u98 98),Z147⟩,⟨Z961,Z4694,Z961,Z961⟩,⟨(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z5378 u22 22) u36 36) u86 86),(R (R (R Z1973 u98 98) u104 104) u118 118),(R (R (R Z1973 u98 98) u104 104) u118 118)⟩,⟨(R u63 Z2811 63),(R Z6567 u98 98),(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨(R u15 Z317 15),Z3716,(R Z7745 u98 98),(R u15 Z317 15)⟩,⟨Z1274,(R (R (R Z4905 u22 22) u76 76) u86 86),Z1274,Z1274⟩,⟨Z2203,Z5622,Z2203,Z2203⟩,⟨Z3006,(R Z6743 u108 108),Z3006,Z3006⟩⟩,⟨⟨(R u106 Z505 106),Z3873,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨Z1490,(R Z5044 u76 76),Z1490,Z1490⟩,⟨Z2384,Z5890,Z2384,Z2384⟩,⟨(R u127 Z3165 127),(R Z6939 u104 104),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z709,(R (R Z4278 u22 22) u86 86),Z709,Z709⟩,⟨Z1812,(R (R Z5237 u36 36) u84 84),Z1812,Z1812⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6283,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨(R u127 (R u96 Z3299 96) 127),(R (R Z7153 u104 104) u108 108),(R u127 (R u96 Z3299 96) 127),(R u127 (R u96 Z3299 96) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3378,(R Z7343 u98 98),(R u65 Z22 65)⟩,⟨(R u15 Z735 15),Z4336,(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z1894,(R Z5301 u84 84),Z1894,Z1894⟩,⟨Z2660,Z6428,Z2660,Z2660⟩⟩,⟨⟨(R u1 Z206 1),Z3595,(R Z7655 u108 108),(R u1 Z206 1)⟩,⟨Z1038,(R (R Z4752 u22 22) u86 86),Z1038,Z1038⟩,⟨Z2032,(R (R Z5407 u22 22) u86 86),Z2032,Z2032⟩,⟨Z2873,Z6627,Z2873,Z2873⟩⟩,⟨⟨(R Z377 u24 24),Z3758,(R Z7767 u98 98),(R Z377 u24 24)⟩,⟨(R Z1340 u82 82),(R (R (R Z4943 u22 22) u76 76) u86 86),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R (R Z2264 u36 36) u42 42),(R Z5777 u36 36),(R (R Z2264 u36 36) u42 42),(R (R Z2264 u36 36) u42 42)⟩,⟨(R u127 Z3057 127),(R Z6819 u98 98),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z580,Z4034,Z580,Z580⟩,⟨Z1536,(R (R Z5082 u22 22) u86 86),Z1536,Z1536⟩,⟨Z2454,(R Z6024 u118 118),Z2454,Z2454⟩,⟨Z3222,(R Z6997 u98 98),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3437,(R Z7363 u104 104),(R u1 Z39 1)⟩,⟨(R u15 Z762 15),(R Z4556 u36 36),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z1922,(R (R Z5325 u22 22) u86 86),Z1922,Z1922⟩,⟨(R Z2697 u84 84),(R Z6495 u98 98),(R Z2697 u84 84),(R Z2697 u84 84)⟩⟩,⟨⟨Z256,Z3645,(R (R Z7690 u98 98) u104 104),Z256⟩,⟨(R Z1151 u24 24),(R (R Z4796 u22 22) u86 86),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2096,(R Z5512 u26 26),Z2096,Z2096⟩,⟨(R u49 Z2932 49),Z6671,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u1 Z424 1),Z3799,(R (R Z7826 u104 104) u108 108),(R u1 Z424 1)⟩,⟨(R Z1390 u95 95),(R (R Z4974 u26 26) u76 76),(R Z1390 u95 95),(R Z1390 u95 95)⟩,⟨Z2338,Z5806,Z2338,Z2338⟩,⟨Z3095,(R (R Z6846 u98 98) u118 118),Z3095,Z3095⟩⟩,⟨⟨(R u79 Z645 79),(R Z4106 u76 76),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1659,Z5164,Z1659,Z1659⟩,⟨(R u49 Z2515 49),(R Z6096 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3244 63),(R Z7021 u104 104),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3496,(R Z7434 u98 98),(R u1 Z104 1)⟩,⟨(R (R u18 (R Z888 u17 17) 18) u26 26),Z4620,(R (R u18 (R Z888 u17 17) 18) u26 26),(R (R u18 (R Z888 u17 17) 18) u26 26)⟩,⟨Z1938,(R (R Z5348 u22 22) u86 86),Z1938,Z1938⟩,⟨(R Z2750 u118 118),(R (R Z6544 u98 98) u104 104),(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R Z294 u86 86),Z3689,(R Z7723 u108 108),(R Z294 u86 86)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),Z4873,(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨(R (R u106 (R Z2183 u98 98) 106) u108 108),(R Z5558 u26 26),(R (R u106 (R Z2183 u98 98) 106) u108 108),(R (R u106 (R Z2183 u98 98) 106) u108 108)⟩,⟨(R (R Z2988 u26 26) u42 42),Z6708,(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R Z480 u26 26),Z3847,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨(R (R Z1444 u76 76) u84 84),(R Z5021 u76 76),(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨Z2363,Z5855,Z2363,Z2363⟩,⟨Z3124,(R Z6891 u98 98),Z3124,Z3124⟩⟩,⟨⟨Z690,(R (R (R Z4192 u22 22) u84 84) u86 86),Z690,Z690⟩,⟨Z1785,(R (R (R Z5202 u22 22) u84 84) u86 86),Z1785,Z1785⟩,⟨(R u113 Z2538 113),Z6244,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3267 63),(R Z7118 u98 98),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3539,(R Z7594 u98 98),(R Z163 u36 36)⟩,⟨(R Z965 u84 84),Z4714,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨Z1977,(R (R Z5382 u22 22) u86 86),Z1977,Z1977⟩,⟨(R u63 Z2826 63),Z6580,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z331 79),Z3725,(R (R (R Z7749 u98 98) u104 104) u108 108),(R u79 Z331 79)⟩,⟨Z1285,(R Z4916 u76 76),Z1285,Z1285⟩,⟨Z2212,Z5648,Z2212,Z2212⟩,⟨(R u106 Z3010 106),Z6767,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u15 Z517 15),Z3878,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R Z1494 u95 95),(R Z5051 u76 76),(R Z1494 u95 95),(R Z1494 u95 95)⟩,⟨Z2389,Z5942,Z2389,Z2389⟩,⟨Z3182,Z6970,Z3182,Z3182⟩⟩,⟨⟨Z714,(R (R Z4284 u22 22) u86 86),Z714,Z714⟩,⟨Z1854,(R (R Z5268 u36 36) u84 84),Z1854,Z1854⟩,⟨(R u49 Z2597 49),Z6292,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3319,(R Z7163 u108 108),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3395,Z7350,(R u65 Z26 65)⟩,⟨(R u79 Z744 79),(R Z4388 u26 26),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z1900,(R Z5307 u84 84),Z1900,Z1900⟩,⟨(R Z2670 u36 36),(R Z6444 u118 118),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3602,(R Z7667 u104 104),(R u65 Z225 65)⟩,⟨(R Z1049 u17 17),(R Z4780 u84 84),(R Z1049 u17 17),(R Z1049 u17 17)⟩,⟨Z2039,(R (R Z5411 u22 22) u86 86),Z2039,Z2039⟩,⟨(R Z2884 u24 24),(R Z6640 u104 104),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u88 Z385 88),Z3762,(R (R Z7798 u104 104) u108 108),(R u88 Z385 88)⟩,⟨Z1362,(R (R (R Z4949 u22 22) u76 76) u86 86),Z1362,Z1362⟩,⟨Z2300,(R Z5783 u36 36),Z2300,Z2300⟩,⟨Z3068,(R Z6827 u118 118),Z3068,Z3068⟩⟩,⟨⟨Z586,(R (R (R Z4059 u22 22) u76 76) u86 86),Z586,Z586⟩,⟨Z1545,(R (R Z5086 u22 22) u86 86),Z1545,Z1545⟩,⟨Z2476,Z6040,Z2476,Z2476⟩,⟨(R Z3227 u118 118),Z7001,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3458,(R (R Z7381 u104 104) u118 118),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u79 Z786 79),(R Z4572 u36 36),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨Z1926,(R (R (R Z5331 u22 22) u26 26) u86 86),Z1926,Z1926⟩,⟨(R u49 Z2701 49),Z6504,(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨Z269,Z3661,(R (R Z7695 u98 98) u118 118),Z269⟩,⟨(R u88 Z1158 88),(R Z4817 u26 26),(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R Z2108 u42 42),(R (R Z5542 u26 26) u36 36),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u113 Z2947 113),(R (R Z6683 u108 108) u118 118),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3814,(R (R Z7846 u108 108) u118 118),(R u65 Z437 65)⟩,⟨Z1402,(R Z4982 u76 76),Z1402,Z1402⟩,⟨Z2343,Z5811,Z2343,Z2343⟩,⟨Z3101,(R (R Z6864 u104 104) u108 108),Z3101,Z3101⟩⟩,⟨⟨(R u79 Z656 79),(R Z4120 u76 76),(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5182,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2526 113),Z6124,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3249 127),(R (R Z7029 u108 108) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3505,(R Z7450 u98 98),(R u65 Z118 65)⟩,⟨Z923,Z4640,Z923,Z923⟩,⟨Z1942,(R (R Z5354 u22 22) u86 86),Z1942,Z1942⟩,⟨Z2774,(R (R Z6551 u98 98) u108 108),Z2774,Z2774⟩⟩,⟨⟨(R Z298 u86 86),Z3694,(R Z7735 u98 98),(R Z298 u86 86)⟩,⟨(R (R Z1257 u17 17) u26 26),Z4881,(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨(R u106 (R Z2187 u98 98) 106),(R Z5573 u26 26),(R u106 (R Z2187 u98 98) 106),(R u106 (R Z2187 u98 98) 106)⟩,⟨(R u106 Z2994 106),Z6720,(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z3858,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1465,(R Z5026 u76 76),Z1465,Z1465⟩,⟨Z2372,Z5861,Z2372,Z2372⟩,⟨(R u63 Z3140 63),Z6920,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z694,(R (R Z4254 u22 22) u86 86),Z694,Z694⟩,⟨(R Z1789 u36 36),(R (R (R Z5206 u22 22) u84 84) u86 86),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u49 Z2543 49),(R Z6255 u98 98),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3291 127),(R Z7126 u118 118),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z180,Z3553,(R (R Z7613 u104 104) u108 108),Z180⟩,⟨(R u18 Z972 18),Z4732,(R u18 Z972 18),(R u18 Z972 18)⟩,⟨Z1989,(R (R Z5387 u22 22) u86 86),Z1989,Z1989⟩,⟨(R u127 Z2841 127),(R Z6595 u118 118),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u79 Z341 79),Z3732,(R (R Z7753 u98 98) u104 104),(R u79 Z341 79)⟩,⟨Z1317,(R (R (R (R Z4921 u22 22) u76 76) u84 84) u86 86),Z1317,Z1317⟩,⟨Z2231,(R Z5755 u36 36),Z2231,Z2231⟩,⟨(R u63 Z3023 63),(R Z6774 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨(R u15 Z531 15),Z3882,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R Z1499 u95 95),(R (R (R Z5057 u22 22) u84 84) u86 86),(R Z1499 u95 95),(R Z1499 u95 95)⟩,⟨(R u106 Z2393 106),Z5984,(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3195,Z6979,Z3195,Z3195⟩⟩,⟨⟨Z718,(R (R Z4298 u22 22) u86 86),Z718,Z718⟩,⟨(R (R Z1868 u98 98) u108 108),(R (R Z5275 u36 36) u84 84),(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u113 Z2621 113),(R Z6311 u98 98),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3324,(R Z7297 u98 98),Z3324,Z3324⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33113 ok33113)
