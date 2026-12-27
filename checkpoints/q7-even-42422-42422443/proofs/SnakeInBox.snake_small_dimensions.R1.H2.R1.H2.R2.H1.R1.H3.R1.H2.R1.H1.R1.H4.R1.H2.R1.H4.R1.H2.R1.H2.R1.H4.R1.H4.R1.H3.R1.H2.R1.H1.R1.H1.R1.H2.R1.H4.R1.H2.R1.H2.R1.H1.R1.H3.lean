import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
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
private def s27279 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080949679992504348) (lf 57349) (lf 57349)) (node (lf 15772115115) (lf 12818677808) (lf 15772115115) (lf 15772115115)) (node (lf 104576584825608357357895706) (lf 1098955282677825548) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3277077) (lf 7674737350748855124028) (lf 3277077) (lf 3277077))) (node (node (lf 1946296333) (lf 1135039055815114804) (lf 1946296333) (lf 1946296333)) (node (lf 135801968320663) (lf 1099000918181838922) (lf 135801968320663) (lf 135801968320663)) (node (lf 1126030764498567338) (lf 9002956945263654748180) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3440973)) (node (node (lf 29139004465171) (lf 860285394489851912) (lf 29139004465171) (lf 29139004465171)) (node (lf 532543) (lf 6789167505832317108232) (lf 532543) (lf 532543)) (node (lf 8121147479) (lf 936842187961401386) (lf 8121147479) (lf 8121147479)) (lf 3539327)) (node (node (lf 8117414157133615890572) (lf 945837291984273428) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1495254456089575498) (lf 6936642381429482881036) (lf 1495254456089575498) (lf 1495254456089575498)) (node (lf 1056891) (lf 7305739413381651562546) (lf 1056891) (lf 1056891)) (lf 117657408552976))) (node (node (node (lf 1409392645) (lf 9298239962830412316700) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664260774) (lf 1004406083345154104) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 16980353181) (lf 846758097833033748) (lf 16980353181) (lf 16980353181)) (node (lf 3326247) (lf 990895279363031100) (lf 3326247) (lf 3326247))) (node (node (lf 13892706443) (lf 117660227125306) (lf 13892706443) (lf 13892706443)) (node (lf 11511308769138242387992) (lf 115455969452114) (lf 11511308769138242387992) (lf 11511308769138242387992)) (node (lf 16175194287) (lf 990883183661023270) (lf 16175194287) (lf 16175194287)) (lf 3342681)) (node (node (lf 12282159239) (lf 74773770788872) (lf 12282159239) (lf 12282159239)) (node (lf 1153027620231151800) (lf 990866690986606600) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 8121131065) (lf 97863514603568) (lf 8121131065) (lf 8121131065)) (lf 783705503086870544)) (node (node (lf 1564827) (lf 860285396503117862) (lf 1564827) (lf 1564827)) (node (lf 1712209) (lf 7305676342096147333132) (lf 1712209) (lf 1712209)) (node (lf 2056383) (lf 7674755359649806499890) (lf 2056383) (lf 2056383)) (lf 95661001654296))) (node (node (node (lf 13356032135) (lf 105564793733166) (lf 13356032135) (lf 13356032135)) (node (lf 133603213631667) (lf 1004413780195098684) (lf 133603213631667) (lf 133603213631667)) (node (lf 1925351) (lf 9002812830075578630164) (lf 1925351) (lf 1925351)) (node (lf 3391797) (lf 936859780415881290) (lf 3391797) (lf 3391797))) (node (node (lf 82209907429036952849055752) (lf 9298276011418640646208) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 102816351084699) (lf 5460866824533992112136) (lf 102816351084699) (lf 102816351084699)) (node (lf 140753663541456) (lf 891803992932794406) (lf 140753663541456) (lf 140753663541456)) (lf 3178861)) (node (node (lf 14698127515) (lf 1004406080392364044) (lf 14698127515) (lf 14698127515)) (node (lf 14430036103) (lf 7674674271766769500168) (lf 14430036103) (lf 14430036103)) (node (lf 8255135803) (lf 990895278289027120) (lf 8255135803) (lf 8255135803)) (lf 8855139796094808195088)) (node (node (lf 12953329821) (lf 91266445205542) (lf 12953329821) (lf 12953329821)) (node (lf 16309215443) (lf 6789203536828359393292) (lf 16309215443) (lf 16309215443)) (node (lf 17249050817) (lf 1098976173398786098) (lf 17249050817) (lf 17249050817)) (lf 1080963973643681816))) (node (node (node (lf 5033517067) (lf 12214255668) (lf 5033517067) (lf 5033517067)) (node (lf 64325255864341) (lf 108864469794886) (lf 64325255864341) (lf 64325255864341)) (node (lf 1108016365720617126) (lf 846758101054357524) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3178813) (lf 990907373990936658) (lf 3178813) (lf 3178813))) (node (node (lf 1812111379) (lf 138553095848026) (lf 1812111379) (lf 1812111379)) (node (lf 68723839311901) (lf 7305577260705321746440) (lf 68723839311901) (lf 68723839311901)) (node (lf 16846315699) (lf 93465736511530) (lf 16846315699) (lf 16846315699)) (lf 3424633)) (node (node (lf 85837127663780156267462668) (lf 1004393986301149204) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 129207314768011) (lf 909801898499457032) (lf 129207314768011) (lf 129207314768011)) (node (lf 114852675792889672658419804) (lf 945870276460675120) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1080943082922737680)) (node (node (lf 100617059360903) (lf 1099000916034355242) (lf 100617059360903) (lf 100617059360903)) (node (lf 134155184259220) (lf 891789699013197836) (lf 134155184259220) (lf 134155184259220)) (node (lf 3227913) (lf 909828287046959160) (lf 3227913) (lf 3227913)) (lf 1117010363385823256)))) (node (node (node (node (lf 90119) (lf 102265050841116) (lf 90119) (lf 90119)) (node (lf 1548459) (lf 134148203995184) (lf 1548459) (lf 1548459)) (node (lf 8191345281055680184474) (lf 7305658332095684329492) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3375389) (lf 8117477222917199183932) (lf 3375389) (lf 3375389))) (node (node (lf 10537279629) (lf 9150449851752004452406) (lf 10537279629) (lf 10537279629)) (node (lf 1515577) (lf 990906273606893648) (lf 1515577) (lf 1515577)) (node (lf 8389533805) (lf 81371109064724) (lf 8389533805) (lf 8389533805)) (lf 3408207)) (node (node (lf 10182836929063844724740) (lf 891817738707189768) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1581247) (lf 7674611221371986198536) (lf 1581247) (lf 1581247)) (node (lf 16712130803) (lf 945849387484594218) (lf 16712130803) (lf 16712130803)) (lf 95660598911000)) (node (node (lf 221199) (lf 105013293416468) (lf 221199) (lf 221199)) (node (lf 100949364644900102929465414) (lf 666609717644263436) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1007727) (lf 7305757427780161077298) (lf 1007727) (lf 1007727)) (lf 131951059927056))) (node (node (node (lf 2617319431) (lf 1080959575597154350) (lf 2617319431) (lf 2617319431)) (node (lf 35737416622097) (lf 1004413779926663224) (lf 35737416622097) (lf 35737416622097)) (node (lf 778327) (lf 945837291111579668) (lf 778327) (lf 778327)) (node (lf 3260715) (lf 1098981670956924988) (lf 3260715) (lf 3260715))) (node (node (lf 7600842263877932630150) (lf 138550948364346) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16711688377) (lf 120959097700444) (lf 16711688377) (lf 16711688377)) (node (lf 16040911023) (lf 7305712385186817523750) (lf 16040911023) (lf 16040911023)) (lf 3514795)) (node (node (lf 1677910025) (lf 122604674187272) (lf 1677910025) (lf 1677910025)) (node (lf 614467) (lf 6936777487219280986120) (lf 614467) (lf 614467)) (node (lf 141303956283577) (lf 891813885987192880) (lf 141303956283577) (lf 141303956283577)) (lf 864770297587499024)) (node (node (lf 1826967) (lf 860290894061338662) (lf 1826967) (lf 1826967)) (node (lf 7583965201) (lf 765688909715030028) (lf 7583965201) (lf 7583965201)) (node (lf 1958111) (lf 9002920932959310135346) (lf 1958111) (lf 1958111)) (lf 1080959575597105176))) (node (node (node (lf 13745036271621) (lf 117659421818926) (lf 13745036271621) (lf 13745036271621)) (node (lf 133053390700723) (lf 1004423675799896124) (lf 133053390700723) (lf 133053390700723)) (node (lf 7315726437) (lf 7674674278363839266836) (lf 7315726437) (lf 7315726437)) (node (lf 3408183) (lf 111057923014730) (lf 3408183) (lf 3408183))) (node (node (lf 88520417976457) (lf 119860592590926) (lf 88520417976457) (lf 88520417976457)) (node (lf 9224227824150620029082) (lf 6789032397843495747592) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140753663541456) (lf 936839988938145830) (lf 140753663541456) (lf 140753663541456)) (lf 3285391)) (node (node (lf 14698111115) (lf 936825694683004940) (lf 14698111115) (lf 14698111115)) (node (lf 1035945575865442438) (lf 828737105475076104) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16980598971) (lf 909835981346619440) (lf 16980598971) (lf 16980598971)) (lf 6715398548333900709904)) (node (node (lf 352291) (lf 91266713640998) (lf 352291) (lf 352291)) (node (lf 16309182611) (lf 7305739392490930634764) (lf 16309182611) (lf 16309182611)) (node (lf 1157563659344281792) (lf 8117414170323392626744) (lf 1157563659344281792) (lf 1157563659344281792)) (lf 1080966172666970136))) (node (node (node (lf 13624254603) (lf 1080966172666970164) (lf 13624254603) (lf 13624254603)) (node (lf 93091568025198314593337364) (lf 122608834936902) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1621361843598311524) (lf 891794097328144404) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3408193) (lf 1098999263142936668) (lf 3408193) (lf 3408193))) (node (node (lf 5570453523) (lf 138554572243056) (lf 5570453523) (lf 5570453523)) (node (lf 11658900736126696718364) (lf 666607518621007880) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 68727329415221) (lf 9002812842170206535722) (lf 68727329415221) (lf 68727329415221)) (lf 3219847)) (node (node (lf 88521223348365) (lf 801722103908155412) (lf 88521223348365) (lf 88521223348365)) (node (lf 128657491845258) (lf 936823496532164616) (lf 128657491845258) (lf 128657491845258)) (node (lf 114852675792886373586534460) (lf 1098992666072973360) (lf 114852675792886373586534460) (lf 114852675792886373586534460)) (lf 8855256889685120040976)) (node (node (lf 12416508041) (lf 122608163455024) (lf 12416508041) (lf 12416508041)) (node (lf 1108007568553951430) (lf 909804097791148044) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3178765) (lf 936849884542795832) (lf 3178765) (lf 3178765)) (lf 16912449560)))) (node (node (node (node (lf 286739) (lf 9150449837458353291292) (lf 286739) (lf 286739)) (node (lf 12617859212) (lf 1004406082942500914) (lf 12617859212) (lf 12617859212)) (node (lf 1810525) (lf 765693303735009300) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 8117504244514963456060) (lf 3522845) (lf 3522845))) (node (node (lf 3154255887) (lf 131953610063926) (lf 3154255887) (lf 3154255887)) (node (lf 35737953558553) (lf 122609505992784) (lf 35737953558553) (lf 35737953558553)) (node (lf 7584211051) (lf 7305676356389798494246) (lf 7584211051) (lf 7584211051)) (lf 3195219)) (node (node (lf 10470203538) (lf 1004413776705437704) (lf 10470203538) (lf 10470203538)) (node (lf 1581121) (lf 9002776794681489833992) (lf 1581121) (lf 1581121)) (node (lf 16577880279) (lf 1098971775352274986) (lf 16577880279) (lf 16577880279)) (lf 105557411520536)) (node (node (lf 86441664369572614215221262) (lf 122605479493652) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 131405666967755) (lf 6567788564747913576460) (lf 131405666967755) (lf 131405666967755)) (node (lf 2105595) (lf 9002857882564526833714) (lf 2105595) (lf 2105595)) (lf 9298239956233342550032))) (node (node (node (lf 4765048839) (lf 8855256906177794457646) (lf 4765048839) (lf 4765048839)) (node (lf 1369155862660497424) (lf 990896933730746424) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 1827023) (lf 1098959680723877908) (lf 1827023) (lf 1827023)) (node (lf 3440943) (lf 945864780378947654) (lf 3440943) (lf 3440943))) (node (node (lf 26939175837705) (lf 8855401031261475225664) (lf 26939175837705) (lf 26939175837705)) (node (lf 67624059232307) (lf 1098999263142862940) (lf 67624059232307) (lf 67624059232307)) (node (lf 62129722695761) (lf 7305757421183091310630) (lf 62129722695761) (lf 62129722695761)) (lf 3309923)) (node (node (lf 3825410057) (lf 860268902083624972) (lf 3825410057) (lf 3825410057)) (node (lf 12027664488512300269574) (lf 7748434226463977652232) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 136905708437688) (lf 990893079265738800) (lf 136905708437688) (lf 136905708437688)) (lf 1116971880478343184)) (node (node (lf 1318945) (lf 1004411579695415334) (lf 1318945) (lf 1318945)) (node (lf 131955422773392) (lf 891789696731316236) (lf 131955422773392) (lf 131955422773392)) (node (lf 8658067577) (lf 9002947954557074407474) (lf 8658067577) (lf 8658067577)) (lf 102258474123288))) (node (node (node (lf 1188963496839159814) (lf 9298140893534214635566) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 33538930286643) (lf 1004413780866187334) (lf 33538930286643) (lf 33538930286643)) (node (lf 7047274567) (lf 828743702544842772) (lf 7047274567) (lf 7047274567)) (node (lf 3178809) (lf 945870278205522000) (lf 3178809) (lf 3178809))) (node (node (lf 720655664502898824) (lf 9298276019115222040654) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 35738222026805) (lf 7748263089678137262088) (lf 35738222026805) (lf 35738222026805)) (node (lf 7852679219) (lf 990883184735125542) (lf 7852679219) (lf 7852679219)) (lf 3506545)) (node (node (lf 18143888187405) (lf 105012756545548) (lf 18143888187405) (lf 18143888187405)) (node (lf 1712265) (lf 7674692286165279014920) (lf 1712265) (lf 1712265)) (node (lf 16846250171) (lf 108858631045168) (lf 16846250171) (lf 16846250171)) (lf 8043564121643404345360)) (node (node (lf 10847144912193109418018) (lf 122606955397162) (lf 10847144912193109418018) (lf 10847144912193109418018)) (node (lf 1810643) (lf 8117396131735627300876) (lf 1810643) (lf 1810643)) (node (lf 3219847) (lf 7674737348549831868472) (lf 3219847) (lf 3219847)) (lf 1116998268757737496))) (node (node (node (lf 13624369291) (lf 1116998268757737524) (lf 13624369291) (lf 13624369291)) (node (lf 93694038668630720082395158) (lf 936859785985917002) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 7315742795) (lf 909808495569223700) (lf 7315742795) (lf 7315742795)) (lf 3522881)) (node (node (lf 14161191059) (lf 1004379691844468744) (lf 14161191059) (lf 14161191059)) (node (lf 12685107357) (lf 6936723444023752441864) (lf 12685107357) (lf 12685107357)) (node (lf 112434676557187077582389300) (lf 846770195413827626) (lf 112434676557187077582389300) (lf 112434676557187077582389300)) (lf 3473789)) (node (node (lf 121506572181645) (lf 1004406080929234964) (lf 121506572181645) (lf 121506572181645)) (node (lf 5436432397) (lf 990866692060708872) (lf 5436432397) (lf 5436432397)) (node (lf 141304224719037) (lf 1098993765584617520) (lf 141304224719037) (lf 141304224719037)) (lf 8855274904083629555728)) (node (node (lf 10994520702000933650442) (lf 122609103093808) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 9076798001593970114710) (lf 936825695555420172) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3375377) (lf 945857084065988664) (lf 3375377) (lf 3375377)) (lf 7084333436405832597532)))) (node (node (node (node (lf 1204363) (lf 131951865233436) (lf 1204363) (lf 1204363)) (node (lf 91277957943850287122137102) (lf 105015306682418) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8389369885) (lf 765693307761541140) (lf 8389369885) (lf 8389369885)) (node (lf 3162407) (lf 8117513251714218213436) (lf 3162407) (lf 3162407))) (node (node (lf 9731956871) (lf 105565599039546) (lf 9731956871) (lf 9731956871)) (node (lf 66524816023605) (lf 1004423677276291154) (lf 66524816023605) (lf 66524816023605)) (node (lf 7449731119) (lf 891803990382477350) (lf 7449731119) (lf 7449731119)) (lf 3178841)) (node (node (lf 3691175955) (lf 1004418174752014344) (lf 3691175955) (lf 3691175955)) (node (lf 96718788228421268019740704) (lf 891787497708060680) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16577650871) (lf 909824986230177840) (lf 16577650871) (lf 16577650871)) (lf 548916)) (node (node (lf 1564833) (lf 860280998456541222) (lf 1564833) (lf 1564833)) (node (lf 8191291231262545068174) (lf 8117315066942334484492) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2105535) (lf 8117459203021131530290) (lf 2105535) (lf 2105535)) (lf 963856087935844376))) (node (node (node (lf 11208351879) (lf 8855274920576303972398) (lf 11208351879) (lf 11208351879)) (node (lf 30240126951443) (lf 122607895412792) (lf 30240126951443) (lf 30240126951443)) (node (lf 843843) (lf 7674647256766074994708) (lf 843843) (lf 843843)) (node (lf 3326257) (lf 1098987168515031110) (lf 3326257) (lf 3326257))) (node (node (lf 82209907356971112272592904) (lf 136352327729216) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 94905178124558541550600218) (lf 134153237332072) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 111225344864161882050265136) (lf 846767996659007526) (lf 111225344864161882050265136) (lf 111225344864161882050265136)) (lf 3228009)) (node (node (lf 6107389979) (lf 1004396184787566604) (lf 6107389979) (lf 6107389979)) (node (lf 14430101703) (lf 9002812823478508863496) (lf 14430101703) (lf 14430101703)) (node (lf 8389615731) (lf 891816085010481200) (lf 8389615731) (lf 8389615731)) (lf 6715317483540607893520)) (node (node (lf 2214797329) (lf 1004418176765280294) (lf 2214797329) (lf 2214797329)) (node (lf 12470512451469747699730) (lf 990868890009862156) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 8658034753) (lf 990889781536456754) (lf 8658034753) (lf 8658034753)) (lf 136347495333912))) (node (node (node (lf 1187977) (lf 9150666020136072118318) (lf 1187977) (lf 1187977)) (node (lf 64325524299827) (lf 1004418178912763974) (lf 64325524299827) (lf 64325524299827)) (node (lf 16040911015) (lf 7674692292762348781588) (lf 16040911015) (lf 16040911015)) (node (lf 3359035) (lf 114356457898064) (lf 3359035) (lf 3359035))) (node (node (lf 936836693155233928) (lf 136353804124246) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 68723570860085) (lf 9002641686692668473352) (lf 68723570860085) (lf 68723570860085)) (node (lf 16846332147) (lf 846770192460939306) (lf 16846332147) (lf 16846332147)) (lf 3277173)) (node (node (lf 51131384569869) (lf 1098983321835044876) (lf 51131384569869) (lf 51131384569869)) (node (lf 5302214667) (lf 846751503984590856) (lf 5302214667) (lf 5302214667)) (node (lf 68727329366109) (lf 945866977925742640) (lf 68727329366109) (lf 68727329366109)) (lf 9297942718657935556624)) (node (node (lf 11745419399) (lf 1004423674591936554) (lf 11745419399) (lf 11745419399)) (node (lf 2007261) (lf 7674692288364302270476) (lf 2007261) (lf 2007261)) (node (lf 3326211) (lf 9002902921859335503928) (lf 3326211) (lf 3326211)) (lf 1080977167783411736))) (node (node (node (lf 15944059559947) (lf 14630469684) (lf 15944059559947) (lf 15944059559947)) (node (lf 101717107957911) (lf 1004423676739420234) (lf 101717107957911) (lf 101717107957911)) (node (lf 16040943787) (lf 936830093333495828) (lf 16040943787) (lf 16040943787)) (lf 3260743)) (node (node (lf 14161240211) (lf 1004393985495842824) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472861) (lf 747672312182259720) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712114419) (lf 7748542331546732412970) (lf 16712114419) (lf 16712114419)) (lf 3383707)) (node (node (lf 8117288054694580748428) (lf 1004413777510744084) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 7315628113) (lf 6124985642184786214924) (lf 7315628113) (lf 7315628113)) (node (lf 1153060609606975676) (lf 7248609328) (lf 1153060609606975676) (lf 1153060609606975676)) (lf 9150449830861283524624)) (node (node (lf 12550791339) (lf 122609640030256) (lf 12550791339) (lf 12550791339)) (node (lf 189124053745688) (lf 945832894810177548) (lf 189124053745688) (lf 189124053745688)) (node (lf 3522833) (lf 9003002001051137835064) (lf 3522833) (lf 3522833)) (lf 9150368772665060474908))))) (node (node (node (node (node (lf 90117) (lf 1134992876326256668) (lf 90117) (lf 90117)) (node (lf 102816082649227) (lf 7248535600) (lf 102816082649227) (lf 102816082649227)) (node (lf 121510733439179) (lf 1098955282677858316) (lf 121510733439179) (lf 121510733439179)) (node (lf 3293461) (lf 8117459208518689669180) (lf 3293461) (lf 3293461))) (node (node (lf 9887580933094851559428) (lf 102266795671606) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 9076653869361651925142) (lf 945870277333106768) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 68727060930667) (lf 990873288862040084) (lf 68727060930667) (lf 68727060930667)) (lf 3457357)) (node (node (lf 29139004497941) (lf 860288693024784392) (lf 29139004497941) (lf 29139004497941)) (node (lf 516155) (lf 6936741458422261956616) (lf 516155) (lf 516155)) (node (lf 8121147447) (lf 936842188229836842) (lf 8121147447) (lf 8121147447)) (lf 702640711203520528)) (node (node (lf 270363) (lf 1004418175557320724) (lf 270363) (lf 270363)) (node (lf 1495245659191197708) (lf 7305577262904345001996) (lf 1495245659191197708) (lf 1495245659191197708)) (node (lf 1056887) (lf 7674674294856513683506) (lf 1056887) (lf 1056887)) (lf 8855401004873196158992))) (node (node (node (lf 1105927) (lf 819750793317351470) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 891817741928415288) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 138553297944732) (lf 891794094777827348) (lf 138553297944732) (lf 138553297944732)) (node (lf 3162411) (lf 9003002003250161090620) (lf 3162411) (lf 3162411))) (node (node (lf 11745222791) (lf 119859250413626) (lf 11745222791) (lf 11745222791)) (node (lf 12953526455) (lf 122609640243282) (lf 12953526455) (lf 12953526455)) (node (lf 16040943823) (lf 91266444820518) (lf 16040943823) (lf 16040943823)) (lf 3391835)) (node (node (lf 14429642887) (lf 122604674154504) (lf 14429642887) (lf 14429642887)) (node (lf 1153027620231151776) (lf 74773770403848) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 8121032761) (lf 97863783039024) (lf 8121032761) (lf 8121032761)) (lf 79168327057424)) (node (node (lf 1826971) (lf 1004400584578973734) (lf 1826971) (lf 1826971)) (node (lf 7583965263) (lf 7674611223571009454092) (lf 7583965263) (lf 7583965263)) (node (lf 2023663) (lf 7748542335944778924082) (lf 2023663) (lf 2023663)) (lf 819750793317302296))) (node (node (node (lf 7305658333200028598407) (lf 9150449847353957941294) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 133602945163411) (lf 936852082962071612) (lf 133602945163411) (lf 133602945163411)) (node (lf 1990887) (lf 6936804515414115024916) (lf 1990887) (lf 1990887)) (node (lf 3424565) (lf 9002947967751213940810) (lf 3424565) (lf 3424565))) (node (node (lf 79724190736521) (lf 117661569302606) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001260109995) (lf 6124949611188743929864) (lf 138001260109995) (lf 138001260109995)) (node (lf 17181843694) (lf 9002902911963730853926) (lf 17181843694) (lf 17181843694)) (lf 3195245)) (node (node (lf 12550627475) (lf 891789698409218060) (lf 12550627475) (lf 12550627475)) (node (lf 15503777927) (lf 7748461248061741924360) (lf 15503777927) (lf 15503777927)) (node (lf 16980599027) (lf 103361072824368) (lf 16980599027) (lf 16980599027)) (lf 9150287701274697891856)) (node (node (lf 12953329809) (lf 122606687420454) (lf 12953329809) (lf 12953329809)) (node (lf 14430134419) (lf 801717706465624076) (lf 14430134419) (lf 14430134419)) (node (lf 17249018097) (lf 7305757431078695960632) (lf 17249018097) (lf 17249018097)) (lf 1116992771199516696))) (node (node (node (lf 9597722763) (lf 1080963973643681844) (lf 9597722763) (lf 9597722763)) (node (lf 64325524299797) (lf 108858631249990) (lf 64325524299797) (lf 64325524299797)) (node (lf 66528037642341) (lf 9002857866071852417044) (lf 66528037642341) (lf 66528037642341)) (node (lf 3326269) (lf 115455969525842) (lf 3326269) (lf 3326269))) (node (node (lf 3422724115) (lf 9298239996915272777818) (lf 3422724115) (lf 3422724115)) (node (lf 68723570810909) (lf 7674512142180183867400) (lf 68723570810909) (lf 68723570810909)) (node (lf 16309182643) (lf 1098971775351783466) (lf 16309182643) (lf 16309182643)) (lf 3449251)) (node (node (lf 85837127663781805736230924) (lf 1004396185324437524) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 128657491869899) (lf 909801898767892488) (lf 128657491869899) (lf 128657491869899)) (node (lf 114852675792889672658419772) (lf 990906273405468720) (lf 114852675792889672658419772) (lf 114852675792889672658419772)) (lf 1134986279256490000)) (node (node (lf 1035927981531652230) (lf 122607492284464) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 1761367) (lf 891789699281633292) (lf 1761367) (lf 1761367)) (node (lf 3260681) (lf 9002920936257845018680) (lf 3260681) (lf 3260681)) (lf 14630469656)))) (node (node (node (node (lf 155655) (lf 8855274910680699322396) (lf 155655) (lf 155655)) (node (lf 1400973) (lf 134155384815664) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029675162) (lf 747678908983590932) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3391773) (lf 909830485801779260) (lf 3391773) (lf 3391773))) (node (node (lf 85771571798154) (lf 113261912113206) (lf 85771571798154) (lf 85771571798154)) (node (lf 35737953558581) (lf 1004423677142073424) (lf 35737953558581) (lf 35737953558581)) (node (lf 8389501029) (lf 1098959680724336660) (lf 8389501029) (lf 8389501029)) (lf 3440975)) (node (node (lf 10182836931262867980292) (lf 891787499385962504) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1564859) (lf 7748398197666958622728) (lf 1564859) (lf 1564859)) (node (lf 16712130791) (lf 990885383489945642) (lf 16712130791) (lf 16712130791)) (lf 100059182293016)) (node (node (lf 778267) (lf 81370840555540) (lf 778267) (lf 778267)) (node (lf 100949364644900102929465358) (lf 666609717912698892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1007711) (lf 7674692309255023198258) (lf 1007711) (lf 1007711)) (lf 136349106503696))) (node (node (node (lf 4764803079) (lf 1135002771930906670) (lf 4764803079) (lf 4764803079)) (node (lf 62126769446959) (lf 936853738202202168) (lf 62126769446959) (lf 62126769446959)) (node (lf 778319) (lf 990873288056373268) (lf 778319) (lf 778319)) (node (lf 3309867) (lf 909835983359918150) (lf 3309867) (lf 3309867))) (node (node (lf 1187857) (lf 9298239979323086733370) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 122610311299164) (lf 136352328261814) (lf 136352328261814)) (node (lf 16040714415) (lf 7674647266661679644710) (lf 16040714415) (lf 16040714415)) (lf 3162467)) (node (node (lf 31337759285257) (lf 1098983321566609416) (lf 31337759285257) (lf 31337759285257)) (node (lf 680003) (lf 7305712368694143107080) (lf 680003) (lf 680003)) (node (lf 140754200477940) (lf 909828284765110320) (lf 140754200477940) (lf 140754200477940)) (lf 927820693310210064)) (node (node (lf 1564815) (lf 1004406082137194534) (lf 1564815) (lf 1564815)) (node (lf 16174948559) (lf 801717702841729036) (lf 16174948559) (lf 16174948559)) (node (lf 1958079) (lf 7748569357542543196210) (lf 1958079) (lf 1958079)) (lf 1116988373152940056))) (node (node (node (lf 9739988966106397196292) (lf 8855401021365870575662) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 133053122240658) (lf 122608163848252) (lf 133053122240658) (lf 133053122240658)) (node (lf 7852597349) (lf 7748461254658811691028) (lf 7852597349) (lf 7852597349)) (node (lf 3424567) (lf 1098989367538286666) (lf 3424567) (lf 3424567))) (node (node (lf 114908697043081) (lf 131955220676686) (lf 114908697043081) (lf 114908697043081)) (node (lf 9224227824150619963546) (lf 6936606350433440595976) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 17181843664) (lf 936839989206581286) (lf 17181843664) (lf 17181843664)) (lf 3375473)) (node (node (lf 14698373275) (lf 1004417075508805644) (lf 14698373275) (lf 14698373275)) (node (lf 1712327) (lf 9002839845076273135624) (lf 1712327) (lf 1712327)) (node (lf 16846315739) (lf 936857579513495600) (lf 16846315739) (lf 16846315739)) (lf 6862972500923845558288)) (node (node (lf 417827) (lf 122606687453222) (lf 417827) (lf 417827)) (node (lf 133605092909203) (lf 7453313345080875483148) (lf 133605092909203) (lf 133605092909203)) (node (lf 3162371) (lf 846777891995222072) (lf 3162371) (lf 3162371)) (lf 1135009369000722456))) (node (node (node (lf 11476787339) (lf 1135009369000722484) (lf 11476787339) (lf 11476787339)) (node (lf 11363716799950966136852) (lf 1098987173548294214) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1621361844068098150) (lf 9002902902068126203924) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3440961) (lf 1098999263142969436) (lf 3440961) (lf 3440961))) (node (node (lf 10134659219) (lf 138555109113976) (lf 10134659219) (lf 10134659219)) (node (lf 12953559227) (lf 666607518889443336) (lf 12953559227) (lf 12953559227)) (node (lf 68727597867061) (lf 828755796904312874) (lf 68727597867061) (lf 68727597867061)) (lf 3375485)) (node (node (lf 103914654638229) (lf 1004400583371014164) (lf 103914654638229) (lf 103914654638229)) (node (lf 1053962173398212746) (lf 945830695518486536) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 139105067245757) (lf 990907372917112880) (lf 139105067245757) (lf 139105067245757)) (lf 9150404794865009737744)) (node (node (lf 1515657) (lf 108864469516336) (lf 1515657) (lf 1515657)) (node (lf 999917328870719638) (lf 7748569336651822268428) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3195149) (lf 936849884811231288) (lf 3195149) (lf 3195149)) (lf 1117024657037197336)))) (node (node (node (node (lf 77978150488493595035746308) (lf 113260167282716) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1004411580500721714) (lf 1433647) (lf 1433647)) (node (lf 8389369947) (lf 6936741465019331723284) (lf 8389369947) (lf 8389369947)) (node (lf 3359007) (lf 936852083566051388) (lf 3359007) (lf 3359007))) (node (node (lf 5301739535) (lf 136351656640566) (lf 5301739535) (lf 5301739535)) (node (lf 66524816023607) (lf 114356457824336) (lf 66524816023607) (lf 66524816023607)) (node (lf 7584211047) (lf 765703203366191142) (lf 7584211047) (lf 7584211047)) (lf 3277139)) (node (node (lf 1237015) (lf 936823495659749384) (lf 1237015) (lf 1237015)) (node (lf 35738222010417) (lf 801715503818473480) (lf 35738222010417) (lf 35738222010417)) (node (lf 16577880247) (lf 828760191729549360) (lf 16577880247) (lf 16577880247)) (lf 117653515821080)) (node (node (lf 1319067) (lf 1098983322371915796) (lf 1319067) (lf 1319067)) (node (lf 114912858300559) (lf 7305658327697637818380) (lf 114912858300559) (lf 114912858300559)) (node (lf 2105591) (lf 7453376416366379712562) (lf 2105591) (lf 2105591)) (lf 783712100156669976))) (node (node (node (lf 9597689991) (lf 9150404811357684154414) (lf 9597689991) (lf 9597689991)) (node (lf 1369155863667154960) (lf 1004423675531460664) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 843877) (lf 6789203541226405904404) (lf 843877) (lf 843877)) (node (lf 3506479) (lf 945864780647383110) (lf 3506479) (lf 3506479))) (node (node (lf 44531361882121) (lf 119859653066816) (lf 44531361882121) (lf 44531361882121)) (node (lf 94902964506261946789871642) (lf 1099000919389798492) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 62129722695729) (lf 7674692302657953431590) (lf 62129722695729) (lf 62129722695729)) (lf 3342691)) (node (node (lf 84626873552489231146975240) (lf 1004384090159480844) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 12027736546106338197510) (lf 8117369107938839773192) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 140754200477880) (lf 101162049536048) (lf 140754200477880) (lf 140754200477880)) (lf 1134986279256260624)) (node (node (lf 2214830105) (lf 1004413778718703654) (lf 2214830105) (lf 2214830105)) (node (lf 1728595) (lf 909804095509233676) (lf 1728595) (lf 1728595)) (node (lf 8658067569) (lf 8117513246216660074546) (lf 8658067569) (lf 8658067569)) (lf 105557411659800))) (node (node (node (lf 1188963496839159812) (lf 131953073193006) (lf 1188963496839159812) (lf 1188963496839159812)) (node (lf 31339638579221) (lf 936857580520210502) (lf 31339638579221) (lf 31339638579221)) (node (lf 7047274535) (lf 9002839851673342902292) (lf 7047274535) (lf 7047274535)) (node (lf 3277113) (lf 990906274210873424) (lf 3277113) (lf 3277113))) (node (node (lf 7674566190327676371080) (lf 119861129461846) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 35738222026781) (lf 8117197971152999383048) (lf 35738222026781) (lf 35738222026781)) (node (lf 8255332403) (lf 91266713714726) (lf 8255332403) (lf 8255332403)) (lf 3539313)) (node (node (lf 33537050976269) (lf 76972794044428) (lf 33537050976269) (lf 33537050976269)) (node (lf 13960265864) (lf 7748479262460251439112) (lf 13960265864) (lf 13960265864)) (node (lf 16846119099) (lf 108858899480624) (lf 16846119099) (lf 16846119099)) (lf 95667175669776)) (node (node (lf 10847144907794593103878) (lf 860285396771553322) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14832787605) (lf 828739304229896204) (lf 14832787605) (lf 14832787605)) (node (lf 3285391) (lf 8117459206319666413624) (lf 3285391) (lf 3285391)) (lf 1135012667535654936))) (node (node (node (lf 13624500363) (lf 1135012667535654964) (lf 13624500363) (lf 13624500363)) (node (lf 93696104730989123407855638) (lf 1004417079669555274) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 7315742763) (lf 909808495837659156) (lf 7315742763) (lf 7315742763)) (lf 3547567)) (node (node (lf 12013723795) (lf 860268901815189512) (lf 12013723795) (lf 12013723795)) (node (lf 16980091067) (lf 7453232278088559411208) (lf 16980091067) (lf 16980091067)) (node (lf 13724918087124272316468) (lf 846770195682263082) (lf 13724918087124272316468) (lf 13724918087124272316468)) (lf 3506557)) (node (node (lf 121508719730837) (lf 891817739512496148) (lf 121508719730837) (lf 121508719730837)) (node (lf 7315628107) (lf 74774039298056) (lf 7315628107) (lf 7315628107)) (node (lf 141304224522429) (lf 120953259130928) (lf 141304224522429) (lf 141304224522429)) (lf 7896071233846752313360)) (node (node (lf 10994736881380318601250) (lf 114362027737136) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 8120885273) (lf 9002947933666353479692) (lf 8120885273) (lf 8120885273)) (node (lf 3440913) (lf 9002956965054864048184) (lf 3440913) (lf 3440913)) (lf 8043564128240474112028)))) (node (node (node (node (lf 9799024774) (lf 136349911810076) (lf 9799024774) (lf 9799024774)) (node (lf 96218744414351) (lf 105015306715186) (lf 96218744414351) (lf 96218744414351)) (node (lf 16980353243) (lf 9002776801278559600660) (lf 16980353243) (lf 16980353243)) (node (lf 3211559) (lf 945859282820808764) (lf 3211559) (lf 3211559))) (node (node (lf 11745239183) (lf 8855301948771138011194) (lf 11745239183) (lf 11745239183)) (node (lf 66524279119897) (lf 115461539561554) (lf 66524279119897) (lf 66524279119897)) (node (lf 16175194347) (lf 909818389160394790) (lf 16175194347) (lf 16175194347)) (lf 3211609)) (node (node (lf 5838921751) (lf 990896930509520904) (lf 5838921751) (lf 5838921751)) (node (lf 106115557171361) (lf 909801896485978120) (lf 106115557171361) (lf 106115557171361)) (node (lf 2039929) (lf 936846584397054000) (lf 2039929) (lf 2039929)) (lf 16107044899)) (node (node (lf 1826977) (lf 1004396186532397094) (lf 1826977) (lf 1826977)) (node (lf 8781650092566125297806) (lf 747674510937079820) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 2056439) (lf 891810589734125618) (lf 2056439) (lf 2056439)) (lf 981870486713761816))) (node (node (node (lf 13355835527) (lf 9150422825756193669166) (lf 13355835527) (lf 13355835527)) (node (lf 92487031301390908245950482) (lf 1098983324787834936) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 843811) (lf 7748434233061047418900) (lf 843811) (lf 843811)) (node (lf 3162419) (lf 1098987168515063878) (lf 3162419) (lf 3162419))) (node (node (lf 82209907429028706310520840) (lf 138551351017536) (lf 82209907429028706310520840) (lf 82209907429028706310520840)) (node (lf 103916399648939) (lf 134148204068959) (lf 103916399648939) (lf 103916399648939)) (node (lf 111225898279995991998988336) (lf 7748524314949199642662) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3260777)) (node (node (lf 10537361555) (lf 122604942131212) (lf 10537361555) (lf 10537361555)) (node (lf 15503843527) (lf 6936804508817045258248) (lf 15503843527) (lf 15503843527)) (node (lf 8389615723) (lf 909830483788398640) (lf 8389615723) (lf 8389615723)) (lf 6862891436130552741904)) (node (node (lf 4362346521) (lf 990896932522786854) (lf 4362346521) (lf 4362346521)) (node (lf 12470512453668770955282) (lf 76972793659404) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 8657969217) (lf 990889781804892210) (lf 8657969217) (lf 8657969217)) (lf 138546787024920))) (node (node (node (lf 1138699) (lf 9298239972726016966702) (lf 1138699) (lf 1138699)) (node (lf 64324987412501) (lf 990900782491205702) (lf 64324987412501) (lf 64324987412501)) (node (lf 16577781959) (lf 7748479269057321205780) (lf 16577781959) (lf 16577781959)) (node (lf 3391803) (lf 1098992666073170000) (lf 3391803) (lf 3391803))) (node (node (lf 936836693155217544) (lf 138552827412566) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 68723570860061) (lf 666607514862911496) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443662547) (lf 891806189405732906) (lf 16443662547) (lf 16443662547)) (lf 3309941)) (node (node (lf 85835946946058649289785356) (lf 1099000914021089292) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129207314800843) (lf 9002857859474782650376) (lf 129207314800843) (lf 129207314800843)) (node (lf 68727329366077) (lf 990902974870536240) (lf 68727329366077) (lf 68727329366077)) (lf 819734300642934800)) (node (node (lf 15503581351) (lf 105014769811498) (lf 15503581351) (lf 15503581351)) (node (lf 1810581) (lf 8117414146134136815628) (lf 1810581) (lf 1810581)) (node (lf 3350935) (lf 7674755362948341383224) (lf 3350935) (lf 3350935)) (lf 1117005965339246616))) (node (node (node (lf 1140957195) (lf 16107044916) (lf 1140957195) (lf 1140957195)) (node (lf 135802102669491) (lf 111063493050442) (lf 135802102669491) (lf 135802102669491)) (node (lf 16846250187) (lf 936830093601931284) (lf 16846250187) (lf 16846250187)) (lf 3293511)) (node (node (lf 14161436819) (lf 1004396184519131144) (lf 14161436819) (lf 14161436819)) (node (lf 16980091037) (lf 9002758780282980319240) (lf 16980091037) (lf 16980091037)) (node (lf 16980549875) (lf 909820590465564714) (lf 16980549875) (lf 16980549875)) (lf 3408255)) (node (node (lf 8117414157133615939732) (lf 936853735786283028) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 6241787917) (lf 6272559594774731063308) (lf 6241787917) (lf 6241787917)) (node (lf 1153060609606779068) (lf 134148204068912) (lf 1153060609606779068) (lf 1153060609606779068)) (lf 9298023783451228373008)) (node (node (lf 11745452171) (lf 120959097602096) (lf 11745452171) (lf 11745452171)) (node (lf 23086432280) (lf 990868890815528972) (lf 23086432280) (lf 23086432280)) (node (lf 3178773) (lf 101162318364728) (lf 3178773) (lf 3178773)) (lf 9297942725255005323292))))) (node (node (node (node (node (lf 155653) (lf 100066027552796) (lf 155653) (lf 155653)) (node (lf 129205167022219) (lf 14966161456) (lf 129205167022219) (lf 129205167022219)) (node (lf 138003407790235) (lf 747678905225494548) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326229) (lf 891816087292264508) (lf 3326229) (lf 3326229))) (node (node (lf 9731940491) (lf 105565330604086) (lf 9731940491) (lf 9731940491)) (node (lf 9076653869361651826838) (lf 1004418179583852624) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8389501035) (lf 990873289130475540) (lf 8389501035) (lf 8389501035)) (lf 3539277)) (node (node (lf 10182728842672787832836) (lf 846751503112175624) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 516151) (lf 7305676339897124077576) (lf 516151) (lf 516151)) (node (lf 7986896951) (lf 9002947950159027896362) (lf 7986896951) (lf 7986896951)) (lf 783705504496336912)) (node (node (lf 270351) (lf 990896931314827284) (lf 270351) (lf 270351)) (node (lf 1695823) (lf 7674512144379207122956) (lf 1695823) (lf 1695823)) (node (lf 1056879) (lf 828760194950823986) (lf 1056879) (lf 1056879)) (lf 9298122862643030704144))) (node (node (node (lf 1006706695) (lf 864786790262145070) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 891813887665029176) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1826911) (lf 909808493555744788) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 103361341620284) (lf 3195179) (lf 3195179))) (node (node (lf 13892706439) (lf 131953878499386) (lf 13892706439) (lf 13892706439)) (node (lf 136902151184567) (lf 1098993770618060882) (lf 136902151184567) (lf 136902151184567)) (node (lf 16040943791) (lf 91266713255974) (lf 16040943791) (lf 16040943791)) (lf 3490139)) (node (node (lf 14429905047) (lf 74774038962184) (lf 14429905047) (lf 14429905047)) (node (lf 1153027620231119008) (lf 74774038839304) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 113643749955258445950943288) (lf 1098976173398310960) (lf 113643749955258445950943288) (lf 113643749955258445950943288)) (lf 819734300642705424)) (node (node (lf 1237135) (lf 860288695038050342) (lf 1237135) (lf 1237135)) (node (lf 5436465169) (lf 8117333081340843999244) (lf 5436465169) (lf 5436465169)) (node (lf 2023647) (lf 8117477217419641045042) (lf 2023647) (lf 2023647)) (lf 864786790262095896))) (node (node (node (lf 1122313) (lf 9298023799943902789678) (lf 1122313) (lf 1122313)) (node (lf 133603213598867) (lf 1004418178241675324) (lf 133603213598867) (lf 133603213598867)) (node (lf 1990891) (lf 7305739396888977145876) (lf 1990891) (lf 1990891)) (node (lf 3506485) (lf 945866979402203210) (lf 3506485) (lf 3506485))) (node (node (lf 114908697059469) (lf 8855401038958056620110) (lf 114908697059469) (lf 114908697059469)) (node (lf 7010609527555859234970) (lf 6272523563778688778248) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16175186128) (lf 909818391442309158) (lf 16175186128) (lf 16175186128)) (lf 3244397)) (node (node (lf 14698111123) (lf 1004411577950584844) (lf 14698111123) (lf 14698111123)) (node (lf 127007486173319) (lf 8117396129536604045320) (lf 127007486173319) (lf 127007486173319)) (node (lf 16980599019) (lf 103361341259824) (lf 16980599019) (lf 16980599019)) (lf 9297861653864642740240)) (node (node (lf 105563922071696) (lf 91266713378854) (lf 105563922071696) (lf 105563922071696)) (node (lf 16309248211) (lf 9002812825677532119052) (lf 16309248211) (lf 16309248211)) (node (lf 17249018049) (lf 7674692312553558081592) (lf 17249018049) (lf 17249018049)) (lf 864793387331960856))) (node (node (node (lf 10403029131) (lf 1116992771199516724) (lf 10403029131) (lf 10403029131)) (node (lf 11363464596172608782356) (lf 122608834904134) (lf 11363464596172608782356) (lf 11363464596172608782356)) (node (lf 13282196226605860044900) (lf 7453376399873705295892) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3350935) (lf 1098993765584797778) (lf 3350935) (lf 3350935))) (node (node (lf 5570207763) (lf 9298276025712291807322) (lf 5570207763) (lf 5570207763)) (node (lf 11658630518499585720348) (lf 7748299118475156291592) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 9224480056519836713138) (lf 7305712387385840779306) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3506553)) (node (node (lf 86322065875085) (lf 105013292957716) (lf 86322065875085) (lf 86322065875085)) (node (lf 119860593516682) (lf 8117504215927661133832) (lf 119860593516682) (lf 119860593516682)) (node (lf 114852675792889672658288700) (lf 114356189265968) (lf 114852675792889672658288700) (lf 114852675792889672658288700)) (lf 7084369458605781860368)) (node (node (lf 1515687) (lf 105015708942384) (lf 1515687) (lf 1515687)) (node (lf 5839151175) (lf 8117477196528920117260) (lf 5839151175) (lf 5839151175)) (node (lf 3293449) (lf 7748569360841078079544) (lf 3293449) (lf 3293449)) (lf 16107044888)))) (node (node (node (node (lf 286727) (lf 105563585773596) (lf 286727) (lf 286727)) (node (lf 12684976269) (lf 860288695843356722) (lf 12684976269) (lf 12684976269)) (node (lf 9224371956933029609626) (lf 747678909252026388) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3440925) (lf 909830486070214716) (lf 3440925) (lf 3440925))) (node (node (lf 1140973579) (lf 117659958689846) (lf 1140973579) (lf 1140973579)) (node (lf 31339772813337) (lf 114362027933776) (lf 31339772813337) (lf 31339772813337)) (node (lf 13429788193594314408036) (lf 1098959680724369428) (lf 13429788193594314408036) (lf 13429788193594314408036)) (lf 3490127)) (node (node (lf 10182836931263069331460) (lf 1004411577682149384) (lf 10182836931263069331460) (lf 10182836931263069331460)) (node (lf 1564855) (lf 765686710423339016) (lf 1564855) (lf 1564855)) (node (lf 16712130775) (lf 990885383758381098) (lf 16712130775) (lf 16712130775)) (lf 100060054863896)) (node (node (lf 188431) (lf 122605479460884) (lf 188431) (lf 188431)) (node (lf 100949364644900102929432590) (lf 9002677717688710758412) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 974943) (lf 8117414167024857743410) (lf 974943) (lf 974943)) (lf 138548129792016))) (node (node (node (lf 2617368583) (lf 7084369475098456277038) (lf 2617368583) (lf 2617368583)) (node (lf 62125695688721) (lf 936849883938816056) (lf 62125695688721) (lf 62125695688721)) (node (lf 1827035) (lf 81370840170516) (lf 1827035) (lf 1827035)) (node (lf 3326251) (lf 8117504250012521594950) (lf 3326251) (lf 3326251))) (node (node (lf 26939175854093) (lf 113262583201856) (lf 26939175854093) (lf 26939175854093)) (node (lf 1531963) (lf 120953527591004) (lf 1531963) (lf 1531963)) (node (lf 8855513644349823500462) (lf 801732000116785190) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3195235)) (node (node (lf 1677893641) (lf 1098953083654496264) (lf 1677893641) (lf 1677893641)) (node (lf 1630279) (lf 7453286321284087955464) (lf 1630279) (lf 1630279)) (node (lf 1153058410315284664) (lf 936849882931986480) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 9663873040)) (node (node (lf 1826959) (lf 891817740720455718) (lf 1826959) (lf 1826959)) (node (lf 14027448465) (lf 828739301008605196) (lf 14027448465) (lf 14027448465)) (node (lf 9445859000902036996286) (lf 8117504239017405317170) (lf 9445859000902036996286) (lf 9445859000902036996286)) (lf 1135002771930857496))) (node (node (node (lf 1188959098322862084) (lf 9298122879135705120814) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 133053390676114) (lf 1099000917242314812) (lf 133053390676114) (lf 133053390676114)) (node (lf 7852630117) (lf 8117396136133673811988) (lf 7852630117) (lf 7852630117)) (node (lf 3506487) (lf 8117513262709334491216) (lf 3506487) (lf 3506487))) (node (node (lf 114909770817677) (lf 136353267253326) (lf 114909770817677) (lf 114909770817677)) (node (lf 9224227823600260169882) (lf 7305541231908302716936) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990771) (lf 945847188192903206) (lf 1990771) (lf 1990771)) (lf 3457393)) (node (node (lf 1286173) (lf 1004418175020449804) (lf 1286173) (lf 1286173)) (node (lf 1630345) (lf 7305757404690416893960) (lf 1630345) (lf 1630345)) (node (lf 16846315707) (lf 945864778902454320) (lf 16846315707) (lf 16846315707)) (lf 7084333429808762830864)) (node (node (lf 1368103) (lf 1098983323579875366) (lf 1368103) (lf 1368103)) (node (lf 133605361344659) (lf 7674674273965792755724) (lf 133605361344659) (lf 133605361344659)) (node (lf 3187075) (lf 846777892263657528) (lf 3187075) (lf 3187075)) (lf 12885426200))) (node (node (node (lf 13624270987) (lf 12885426228) (lf 13624270987) (lf 13624270987)) (node (lf 1499191) (lf 1098987168514957382) (lf 1499191) (lf 1499191)) (node (lf 1621361844068098148) (lf 7674755343157132083220) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3473729) (lf 134148204101736) (lf 3473729) (lf 3473729))) (node (node (lf 10403094675) (lf 9298276037806919712880) (lf 10403094675) (lf 10403094675)) (node (lf 106115557187741) (lf 9002677715489687502856) (lf 106115557187741) (lf 106115557187741)) (node (lf 68727329300533) (lf 7674692304856976687146) (lf 68727329300533) (lf 68727329300533)) (lf 3391869)) (node (node (lf 121506840682637) (lf 860288693830090772) (lf 121506840682637) (lf 121506840682637)) (node (lf 6241787979) (lf 945830695786921992) (lf 6241787979) (lf 6241787979)) (node (lf 139105067049149) (lf 115455700910128) (lf 139105067049149) (lf 139105067049149)) (lf 7084387473004291375120)) (node (node (lf 12349390984) (lf 122608834625584) (lf 12349390984) (lf 12349390984)) (node (lf 1108007568553951382) (lf 8117504218126684389388) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3244301) (lf 9002947957855609290808) (lf 3244301) (lf 3244301)) (lf 1135043453861691416)))) (node (node (node (node (lf 1138823) (lf 117658213859356) (lf 1138823) (lf 1138823)) (node (lf 26941189349415) (lf 990889780932476978) (lf 26941189349415) (lf 26941189349415)) (node (lf 6241869853) (lf 7748398204264028389396) (lf 6241869853) (lf 6241869853)) (node (lf 3440927) (lf 936852083834486844) (lf 3440927) (lf 3440927))) (node (node (lf 5301985295) (lf 138550679928886) (lf 5301985295) (lf 5301985295)) (node (lf 66524279136281) (lf 122609506025552) (lf 66524279136281) (lf 66524279136281)) (node (lf 7584211023) (lf 801731996492890150) (lf 7584211023) (lf 7584211023)) (lf 3293523)) (node (node (lf 3691192343) (lf 945860934235734024) (lf 3691192343) (lf 3691192343)) (node (lf 96718788228421268288241696) (lf 828737101985349640) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781975) (lf 846774590507466800) (lf 16577781975) (lf 16577781975)) (lf 11677319203)) (node (node (lf 1319063) (lf 1098959680724262932) (lf 1319063) (lf 1319063)) (node (lf 131405532717255) (lf 7674593209172499939340) (lf 131405532717255) (lf 131405532717255)) (node (lf 2105583) (lf 7674737345251296985138) (lf 2105583) (lf 2105583)) (lf 85765396856856))) (node (node (node (lf 10134560903) (lf 7084387489496965791790) (lf 10134560903) (lf 10134560903)) (node (lf 1466419) (lf 105015709335608) (lf 1466419) (lf 1466419)) (node (lf 942181) (lf 6936777493816350752788) (lf 942181) (lf 942181)) (node (lf 3211569) (lf 990900776652734534) (lf 3211569) (lf 3211569))) (node (node (lf 44533509398541) (lf 9298140903429819285568) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550665770) (lf 7248609375) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 62129722499121) (lf 8117414160427787976742) (lf 62129722499121) (lf 62129722499121)) (lf 3178857)) (node (node (lf 3959660571) (lf 860278797688422412) (lf 3959660571) (lf 3959660571)) (node (lf 12027736550504384708614) (lf 801715507442368520) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 140754200461496) (lf 101162317971504) (lf 140754200461496) (lf 140754200461496)) (lf 6420169578360718196752)) (node (node (lf 2214830097) (lf 936853736994242598) (lf 2214830097) (lf 2214830097)) (node (lf 12470512453668972421186) (lf 936825693676109836) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 8658067521) (lf 945853785262669874) (lf 8658067521) (lf 8658067521)) (lf 426008))) (node (node (node (lf 9731907719) (lf 136351119769646) (lf 9731907719) (lf 9731907719)) (node (lf 64325255864371) (lf 945864786217418822) (lf 64325255864371) (lf 64325255864371)) (node (lf 6912794663) (lf 7305757411287486660628) (lf 6912794663) (lf 6912794663)) (node (lf 3309881) (lf 990906274479308880) (lf 3309881) (lf 3309881))) (node (node (lf 936828446616682632) (lf 9150566962934502342742) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 68723839311931) (lf 630578721601978376) (lf 68723839311931) (lf 68723839311931)) (node (lf 7718199347) (lf 1098969576329019430) (lf 7718199347) (lf 7718199347)) (lf 3178869)) (node (node (lf 51129237020685) (lf 122604942589964) (lf 51129237020685) (lf 51129237020685)) (node (lf 1663051) (lf 8117414143935113560072) (lf 1663051) (lf 1663051)) (node (lf 9298289549712696230074) (lf 1098987168514752560) (lf 9298289549712696230074) (lf 9298289549712696230074)) (lf 8855220860888101011472)) (node (node (lf 10847144912192639614982) (lf 1004403883382341674) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 2007251) (lf 828739304498331660) (lf 2007251) (lf 2007251)) (node (lf 3293443) (lf 891813888269008952) (lf 3293443) (lf 3293443)) (lf 963883575726948376))) (node (node (node (lf 7453250302387237781643) (lf 13825065012) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 93696104730989123407757334) (lf 945866985240674378) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 7181262891) (lf 9002920916466635718676) (lf 7181262891) (lf 7181262891)) (lf 3162439)) (node (node (lf 14161207443) (lf 666607518017028104) (lf 14161207443) (lf 14161207443)) (node (lf 12953559197) (lf 7748380183268449107976) (lf 12953559197) (lf 12953559197)) (node (lf 13724936101522781798452) (lf 891806191687614506) (lf 13724936101522781798452) (lf 13724936101522781798452)) (lf 3539325)) (node (node (lf 121508719730829) (lf 891794096455729172) (lf 121508719730829) (lf 121508719730829)) (node (lf 6241738765) (lf 1098953083654569992) (lf 6241738765) (lf 6241738765)) (node (lf 139104664395965) (lf 120953527566384) (lf 139104664395965) (lf 139104664395965)) (lf 105562780467216)) (node (node (lf 10994736874783047434250) (lf 122609505796144) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 23086432342) (lf 8117513225325939146764) (lf 23086432342) (lf 23086432342)) (node (lf 3457297) (lf 990893080071340088) (lf 3457297) (lf 3457297)) (lf 95667980976156)))) (node (node (node (node (lf 872488965) (lf 138548935098396) (lf 872488965) (lf 872488965)) (node (lf 131403384971431) (lf 122607492759602) (lf 131403384971431) (lf 131403384971431)) (node (lf 14832853149) (lf 801722100888240148) (lf 14832853149) (lf 14832853149)) (node (lf 3227943) (lf 945859283089244220) (lf 3227943) (lf 3227943))) (node (node (lf 13892722831) (lf 9150449853951027707962) (lf 13892722831) (lf 13892722831)) (node (lf 66524816023577) (lf 115455701016658) (lf 66524816023577) (lf 66524816023577)) (node (lf 16175194343) (lf 936839987327270950) (lf 16175194343) (lf 16175194343)) (lf 3277145)) (node (node (lf 12282159251) (lf 1004423672310235144) (lf 12282159251) (lf 12282159251)) (node (lf 141300197728441) (lf 936823494652854280) (lf 141300197728441) (lf 141300197728441)) (node (lf 8121131113) (lf 945853783786012720) (lf 8121131113) (lf 8121131113)) (lf 16107044931)) (node (node (lf 1269911) (lf 105014500917286) (lf 1269911) (lf 1269911)) (node (lf 8781650092566125265038) (lf 747674511205515276) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056431) (lf 891810590002561074) (lf 2056431) (lf 2056431)) (lf 10469212184))) (node (node (node (lf 11208417415) (lf 9297996778346138517550) (lf 11208417415) (lf 11208417415)) (node (lf 92487031319405306755432466) (lf 1099000916973879352) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942115) (lf 8117369114535909539860) (lf 942115) (lf 942115)) (node (lf 3227955) (lf 8117504252211544850506) (lf 3227955) (lf 3227955))) (node (node (lf 82209907429036952849072140) (lf 9150666030031676768320) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 103916399648923) (lf 134148204101727) (lf 103916399648923) (lf 103916399648923)) (node (lf 111225898279995991730552880) (lf 8117459196424061763622) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3309929)) (node (node (lf 10537361547) (lf 1004400582834143244) (lf 10537361547) (lf 10537361547)) (node (lf 13893165191) (lf 7305739390291907379208) (lf 13893165191) (lf 13893165191)) (node (lf 8389615707) (lf 936852081955274800) (lf 8389615707) (lf 8389615707)) (lf 7084252365015470014480)) (node (node (lf 4362346513) (lf 1004423674323501094) (lf 4362346513) (lf 4362346513)) (node (lf 102158438020456222074355730) (lf 76973062094860) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 17249050873) (lf 9003001997752602951730) (lf 17249050873) (lf 17249050873)) (lf 864791188308672536))) (node (node (node (lf 2885787659) (lf 9298276001523035996206) (lf 2885787659) (lf 2885787659)) (node (lf 33538930286613) (lf 990900776048754758) (lf 33538930286613) (lf 33538930286613)) (node (lf 16577781927) (lf 8117414150532183326740) (lf 16577781927) (lf 16577781927)) (node (lf 3440955) (lf 1098992666073202768) (lf 3440955) (lf 3440955))) (node (node (lf 1204243) (lf 131956025983066) (lf 1204243) (lf 1204243)) (node (lf 35738221977629) (lf 6789068426640514777096) (lf 35738221977629) (lf 35738221977629)) (node (lf 16443662515) (lf 945849385739485226) (lf 16443662515) (lf 16443662515)) (lf 3342709)) (node (node (lf 85837127663781805736280084) (lf 860278798225293332) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410416439435) (lf 891787499989942280) (lf 120410416439435) (lf 120410416439435)) (node (lf 68727329235005) (lf 111057922768944) (lf 68727329235005) (lf 68727329235005)) (lf 864770297587728400)) (node (node (lf 12282290311) (lf 105014769844266) (lf 12282290311) (lf 12282290311)) (node (lf 16443482261) (lf 846753702739410956) (lf 16443482261) (lf 16443482261)) (node (lf 3178761) (lf 8117477220718175928376) (lf 3178761) (lf 3178761)) (lf 981902372551442456))) (node (node (node (lf 1946263563) (lf 16643981364) (lf 1946263563) (lf 1946263563)) (node (lf 100617327796375) (lf 122609103339594) (lf 100617327796375) (lf 100617327796375)) (node (lf 16846250155) (lf 9002947938064399990804) (lf 16846250155) (lf 16846250155)) (lf 3342663)) (node (node (lf 7748434236364146507923) (lf 105012487651336) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1135012671898730652) (lf 765686706665242632) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 16980582645) (lf 9002920928561263624234) (lf 16980582645) (lf 16980582645)) (lf 3441023)) (node (node (lf 8117414157133615939724) (lf 936830092729516052) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 7315529741) (lf 666609713886167052) (lf 7315529741) (lf 7315529741)) (node (lf 1139548161054572732) (lf 134148204101680) (lf 1139548161054572732) (lf 1139548161054572732)) (lf 7896134284241535614992)) (node (node (lf 15772016811) (lf 122610311200816) (lf 15772016811) (lf 15772016811)) (node (lf 1794139) (lf 990868891083964428) (lf 1794139) (lf 1794139)) (node (lf 3195157) (lf 1098979471933636664) (lf 3195157) (lf 3195157)) (lf 864776894657495068))))) (node (node (node (node (node (lf 286725) (lf 8855256896282189807644) (lf 286725) (lf 286725)) (node (lf 1053944579064422538) (lf 134153237332016) (lf 1053944579064422538) (lf 1053944579064422538)) (node (lf 9224371956933029675210) (lf 6936723450620822208532) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424537) (lf 891816087560699964) (lf 3424537) (lf 3424537))) (node (node (lf 10537246859) (lf 8855301946572114755638) (lf 10537246859) (lf 10537246859)) (node (lf 9076653868811560468630) (lf 990906280049344592) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 7584194661) (lf 9003001981259928535060) (lf 7584194661) (lf 7584194661)) (lf 3359055)) (node (node (lf 10182836931263069331474) (lf 1004406080123928584) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 516143) (lf 7453250292487068925960) (lf 516143) (lf 516143)) (node (lf 7986667575) (lf 945849387216158762) (lf 7986667575) (lf 7986667575)) (lf 1080943082922860560)) (node (node (lf 221207) (lf 1004423673115541524) (lf 221207) (lf 221207)) (node (lf 44535523139655) (lf 7748299120674179547148) (lf 44535523139655) (lf 44535523139655)) (node (lf 1007735) (lf 9002839868166017318962) (lf 1007735) (lf 1007735)) (lf 119856431841296))) (node (node (node (lf 1543577607) (lf 11677368366) (lf 1543577607) (lf 1543577607)) (node (lf 8781505959233624260750) (lf 1004411580903374904) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 778331) (lf 936830091722620948) (lf 778331) (lf 778331)) (node (lf 3244331) (lf 1098981670956892220) (lf 3244331) (lf 3244331))) (node (node (lf 13892968591) (lf 136351925076026) (lf 13892968591) (lf 13892968591)) (node (lf 16711622839) (lf 1098993765584724050) (lf 16711622839) (lf 16711622839)) (node (lf 16040911055) (lf 1098969576328527910) (lf 16040911055) (lf 16040911055)) (lf 3318163)) (node (node (lf 963870385950048390) (lf 74774039224328) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 581699) (lf 1098953083654111240) (lf 581699) (lf 581699)) (node (lf 136905775554745) (lf 846777889042399280) (lf 136905775554745) (lf 136905775554745)) (lf 837748699420622864)) (node (node (lf 1564823) (lf 1004403883113906214) (lf 1564823) (lf 1564823)) (node (lf 62127843434513) (lf 765688909446594572) (lf 62127843434513) (lf 62127843434513)) (node (lf 2023615) (lf 909824988243640370) (lf 2023615) (lf 2023615)) (lf 11677319192))) (node (node (node (lf 13745036271623) (lf 113261375242286) (lf 13745036271623) (lf 13745036271623)) (node (lf 102266796662930) (lf 990895278490615868) (lf 102266796662930) (lf 102266796662930)) (node (lf 16242262246) (lf 7453313349478921994260) (lf 16242262246) (lf 16242262246)) (node (lf 3359031) (lf 990902975675990090) (lf 3359031) (lf 3359031))) (node (node (lf 114908697059465) (lf 9150548944137946316878) (lf 114908697059465) (lf 114908697059465)) (node (lf 9224227824150620029098) (lf 630578717843881992) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 140753663541456) (lf 8117504232420335550502) (lf 140753663541456) (lf 140753663541456)) (lf 3342701)) (node (node (lf 12550627467) (lf 1004413776973873164) (lf 12550627467) (lf 12550627467)) (node (lf 127008023044231) (lf 828737105206640648) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980599003) (lf 1098981670956531760) (lf 16980599003) (lf 16980599003)) (lf 783705503489703952)) (node (node (lf 319523) (lf 105014501408806) (lf 319523) (lf 319523)) (node (lf 14698569875) (lf 6936804511016068513804) (lf 14698569875) (lf 14698569875)) (node (lf 17248952513) (lf 7748479288848530505784) (lf 17248952513) (lf 17248952513)) (lf 12482723864))) (node (node (node (lf 11476770955) (lf 12482723892) (lf 11476770955) (lf 11476770955)) (node (lf 11363716799950966136882) (lf 108858899685446) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1621357445551800420) (lf 891794097059708948) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3375425) (lf 120953527664732) (lf 3375425) (lf 3375425))) (node (node (lf 3422773267) (lf 136355548954736) (lf 3422773267) (lf 3422773267)) (node (lf 11658900734477227950108) (lf 8117233999950018412552) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 2007157) (lf 7674647268860702900266) (lf 2007157) (lf 2007157)) (lf 3187075)) (node (node (lf 103914386186389) (lf 860285395295158292) (lf 103914386186389) (lf 103914386186389)) (node (lf 128656686538890) (lf 936823496263729160) (lf 128656686538890) (lf 128656686538890)) (node (lf 114852675792889672121417788) (lf 114356457701424) (lf 114852675792889672121417788) (lf 114852675792889672121417788)) (lf 100065222246416)) (node (node (lf 1368201) (lf 105015977410608) (lf 1368201) (lf 1368201)) (node (lf 118211661586583) (lf 909804097522712588) (lf 118211661586583) (lf 118211661586583)) (node (lf 3326217) (lf 8117504242315940200504) (lf 3326217) (lf 3326217)) (lf 16643981336)))) (node (node (node (node (lf 155659) (lf 8855301932278463594524) (lf 155659) (lf 155659)) (node (lf 1548429) (lf 1004403883919212594) (lf 1548429) (lf 1548429)) (node (lf 9224371956382669815962) (lf 9002758786880050085908) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3490077) (lf 7748569363040101335100) (lf 3490077) (lf 3490077))) (node (node (lf 1140973575) (lf 119858981978166) (lf 1140973575) (lf 1140973575)) (node (lf 66524279136309) (lf 114356189388880) (lf 66524279136309) (lf 66524279136309)) (node (lf 1957999) (lf 765703199339659302) (lf 1957999) (lf 1957999)) (lf 3162451)) (node (node (lf 10537312403) (lf 909832137216704520) (lf 10537312403) (lf 10537312403)) (node (lf 1564847) (lf 765686710691774472) (lf 1564847) (lf 1564847)) (node (lf 16712130743) (lf 93465736970282) (lf 16712130743) (lf 16712130743)) (lf 102259078152216)) (node (node (lf 778263) (lf 81371108990996) (lf 778263) (lf 778263)) (node (lf 114912858300615) (lf 747674507178983436) (lf 114912858300615) (lf 114912858300615)) (node (lf 115457138689183988937637950) (lf 846774593728774194) (lf 115457138689183988937637950) (lf 115457138689183988937637950)) (lf 9150666003643397701648))) (node (node (node (lf 2617434119) (lf 100067235512366) (lf 2617434119) (lf 2617434119)) (node (lf 62126769446929) (lf 1004418177973239864) (lf 62126769446929) (lf 62126769446929)) (node (lf 1827031) (lf 81371108605972) (lf 1827031) (lf 1827031)) (node (lf 3359023) (lf 936857581124190278) (lf 3359023) (lf 3359023))) (node (node (lf 26939175854089) (lf 117660629778496) (lf 26939175854089) (lf 26939175854089)) (node (lf 33539064487979) (lf 122610311331932) (lf 33539064487979) (lf 33539064487979)) (node (lf 1974385) (lf 9002812839971183280166) (lf 1974385) (lf 1974385)) (lf 3260771)) (node (node (lf 3825410069) (lf 1099000913752653832) (lf 3825410069) (lf 3825410069)) (node (lf 12027736550504854511682) (lf 7674647250169005228040) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 1153058410315284664) (lf 945857082320945200) (lf 1153058410315284664) (lf 1153058410315284664)) (lf 1080943082922508304)) (node (node (lf 8191210140627507527822) (lf 891803992060379174) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 16174948497) (lf 846753699786522636) (lf 16174948497) (lf 16174948497)) (node (lf 2105473) (lf 936846586007912498) (lf 2105473) (lf 2105473)) (lf 100059182432280))) (node (node (node (lf 1188963496369373188) (lf 119858445107246) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 1089973376620322962) (lf 909835989198389318) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1892455) (lf 828743702276407316) (lf 1892455) (lf 1892455)) (node (lf 3522871) (lf 945870277937086544) (lf 3522871) (lf 3522871))) (node (node (lf 114909770817673) (lf 138552290541646) (lf 114909770817673) (lf 114909770817673)) (node (lf 1548349) (lf 7674476113383164837896) (lf 1548349) (lf 1548349)) (node (lf 7852679251) (lf 945847188461338662) (lf 7852679251) (lf 7852679251)) (lf 3482023)) (node (node (lf 15944730714125) (lf 1004423672578670604) (lf 15944730714125) (lf 15944730714125)) (node (lf 14027382921) (lf 7453331357280361742344) (lf 14027382921) (lf 14027382921)) (node (lf 16846250203) (lf 990900775847247920) (lf 16846250203) (lf 16846250203)) (lf 7895990169053459496976)) (node (node (lf 56628540137479) (lf 1099000915765919782) (lf 56628540137479) (lf 56628540137479)) (node (lf 1089990970954113170) (lf 7748461250260765179916) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 3195139) (lf 9002857885863061717048) (lf 3195139) (lf 3195139)) (lf 1080969471201902616))) (node (node (node (lf 11476885643) (lf 1080969471201902644) (lf 11476885643) (lf 11476885643)) (node (lf 31339772796967) (lf 1099000917913403462) (lf 31339772796967) (lf 31339772796967)) (node (lf 1925227) (lf 7748542319452104507412) (lf 1925227) (lf 1925227)) (lf 3506497)) (node (node (lf 12013707411) (lf 12818677855) (lf 12013707411) (lf 12013707411)) (node (lf 139101174472891) (lf 747672308155727880) (lf 139101174472891) (lf 139101174472891)) (node (lf 13724936103172250681444) (lf 8117414162626811232298) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3416479)) (node (node (lf 103914386137229) (lf 828743701672427540) (lf 103914386137229) (lf 103914386137229)) (node (lf 7315529803) (lf 990866691792273416) (lf 7315529803) (lf 7315529803)) (node (lf 141304224719069) (lf 115455969345584) (lf 141304224719069) (lf 141304224719069)) (lf 102264245534736)) (node (node (lf 1400875) (lf 111063492804656) (lf 1400875) (lf 1400875)) (node (lf 1108007568553853078) (lf 936825695286984716) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3260685) (lf 945857083797553208) (lf 3260685) (lf 3260685)) (lf 783712100559470620)))) (node (node (node (node (lf 1204359) (lf 119857237147676) (lf 1204359) (lf 1204359)) (node (lf 91277957943850287122169870) (lf 1004423675128807474) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 68725718605853) (lf 765693307493105684) (lf 68725718605853) (lf 68725718605853)) (node (lf 3490079) (lf 9002947960054632546364) (lf 3490079) (lf 3490079))) (node (node (lf 9731956875) (lf 9150666024534118629430) (lf 9731956875) (lf 9731956875)) (node (lf 35737953542169) (lf 1098992666073096272) (lf 35737953542169) (lf 35737953542169)) (node (lf 7584210991) (lf 846767993437683750) (lf 7584210991) (lf 7584210991)) (lf 3342675)) (node (node (lf 5838675991) (lf 945830694914506760) (lf 5838675991) (lf 5838675991)) (node (lf 96718788228421268288176160) (lf 846751500763267080) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 16577781943) (lf 891810587452260400) (lf 16577781943) (lf 16577781943)) (lf 11677491246)) (node (node (lf 1319055) (lf 1099000914557960212) (lf 1319055) (lf 1319055)) (node (lf 8781650092566125297862) (lf 7748380185467472363532) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105567) (lf 7748524321546269409330) (lf 2105567) (lf 2105567)) (lf 864776894657298456))) (node (node (node (lf 13355786375) (lf 102266258800686) (lf 13355786375) (lf 13355786375)) (node (lf 32439284441139) (lf 101162049855544) (lf 32439284441139) (lf 32439284441139)) (node (lf 942183) (lf 7305712375291212873748) (lf 942183) (lf 942183)) (node (lf 3244337) (lf 108858899759174) (lf 3244337) (lf 3244337))) (node (node (lf 44533509398537) (lf 131954281152576) (lf 44533509398537) (lf 44533509398537)) (node (lf 94905178124558541550665754) (lf 14966161512) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 62129454063665) (lf 846767996390572070) (lf 62129454063665) (lf 62129454063665)) (lf 3211625)) (node (node (lf 6107144219) (lf 1004393985764278284) (lf 6107144219) (lf 6107144219)) (node (lf 98531217821735768159698950) (lf 801715507710803976) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2056315) (lf 1098979471933243440) (lf 2056315) (lf 2056315)) (lf 702640710196887568)) (node (node (lf 4362346525) (lf 1004417077253636134) (lf 4362346525) (lf 4362346525)) (node (lf 12470404365078690807826) (lf 945832893065068556) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 8658034801) (lf 9002956961756329164850) (lf 8658034801) (lf 8658034801)) (lf 131948911951896))) (node (node (node (lf 1122439) (lf 138550143057966) (lf 1122439) (lf 1122439)) (node (lf 33538661834773) (lf 945864779774967878) (lf 33538661834773) (lf 33538661834773)) (node (lf 16040911047) (lf 7453331363877431509012) (lf 16040911047) (lf 16040911047)) (node (lf 3326265) (lf 9003002014245277368400) (lf 3326265) (lf 3326265))) (node (node (lf 936836693155233932) (lf 131955757547606) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 33539064504349) (lf 630578721870413832) (lf 33539064504349) (lf 33539064504349)) (node (lf 16577896691) (lf 828755793683021866) (lf 16577896691) (lf 16577896691)) (lf 3195253)) (node (node (lf 51131384569877) (lf 122604942622732) (lf 51131384569877) (lf 51131384569877)) (node (lf 6107553867) (lf 846751503716155400) (lf 6107553867) (lf 6107553867)) (node (lf 2072701) (lf 936859778536783920) (lf 2072701) (lf 2072701)) (lf 9150368766067990708240)) (node (node (lf 12282355879) (lf 1004406082405629994) (lf 12282355879) (lf 12282355879)) (node (lf 1728661) (lf 9002839847275296391180) (lf 1728661) (lf 1728661)) (node (lf 3318163) (lf 891813888537444408) (lf 3318163) (lf 3318163)) (lf 13825064984))) (node (node (node (lf 1155085) (lf 14362001460) (lf 1155085) (lf 1155085)) (node (lf 101717107957927) (lf 1004418179181199434) (lf 101717107957927) (lf 101717107957927)) (node (lf 16040943819) (lf 8117504222524730900500) (lf 16040943819) (lf 16040943819)) (lf 3211591)) (node (node (lf 12013756563) (lf 860278797419986952) (lf 12013756563) (lf 12013756563)) (node (lf 16980123837) (lf 747672311913824264) (lf 16980123837) (lf 16980123837)) (node (lf 139104933028083) (lf 9002902914162754109482) (lf 139104933028083) (lf 139104933028083)) (lf 3359103)) (node (node (lf 6936696433977169445004) (lf 1004411578487455764) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 7315480589) (lf 1098953083654602760) (lf 7315480589) (lf 7315480589)) (node (lf 1153060609606975708) (lf 1098999263142838320) (lf 1153060609606975708) (lf 1153060609606975708)) (lf 8855301925681393827856)) (node (node (lf 10994736881380117200906) (lf 115461539381296) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 23086153752) (lf 945832894541742092) (lf 23086153752) (lf 23086153752)) (node (lf 3490065) (lf 990893080339775544) (lf 3490065) (lf 3490065)) (lf 8855220867485170778140)))) (node (node (node (node (lf 1409359877) (lf 9150666010240467468316) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 1098983324385181746) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 139103053766813) (lf 828743699055116308) (lf 139103053766813) (lf 139103053766813)) (node (lf 3309863) (lf 990895279094595644) (lf 3309863) (lf 3309863))) (node (node (lf 11745222795) (lf 113262180548666) (lf 11745222795) (lf 11745222795)) (node (lf 11511308765289750364184) (lf 122609640210514) (lf 11511308765289750364184) (lf 11511308765289750364184)) (node (lf 16175194319) (lf 945847186716229670) (lf 16175194319) (lf 16175194319)) (lf 3293529)) (node (node (lf 14429642899) (lf 105012488110088) (lf 14429642899) (lf 14429642899)) (node (lf 869299194305118368) (lf 945830694041813000) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528306077753) (lf 990889780730806320) (lf 66528306077753) (lf 66528306077753)) (lf 702640708586242064)) (node (node (lf 1269903) (lf 122606686961702) (lf 1269903) (lf 1269903)) (node (lf 8781650092016033906830) (lf 6567806579146423091212) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2056415) (lf 9002902918560800620594) (lf 2056415) (lf 2056415)) (lf 1116978477548142616))) (node (node (node (lf 13355901063) (lf 7896071250339426730030) (lf 13355901063) (lf 13355901063)) (node (lf 102816619585683) (lf 1004411581171810364) (lf 102816619585683) (lf 102816619585683)) (node (lf 106994141370981130044981282) (lf 801722104512135188) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3375413) (lf 936859780147445834) (lf 3375413) (lf 3375413))) (node (node (lf 82209907429036952849072136) (lf 9298239982621621616704) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 138001394393267) (lf 134155384815724) (lf 138001394393267) (lf 138001394393267)) (node (lf 111225898279994892218925104) (lf 891803992664358950) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3342697)) (node (node (lf 12550643867) (lf 1004403881369075724) (lf 12550643867) (lf 12550643867)) (node (lf 15503909063) (lf 7453313342881852227592) (lf 15503909063) (lf 15503909063)) (node (lf 8389615675) (lf 945859281344233520) (lf 8389615675) (lf 8389615675)) (lf 85771570872336)) (node (node (lf 10805813393) (lf 105014501376038) (lf 10805813393) (lf 10805813393)) (node (lf 14698602707) (lf 1098955282677366796) (lf 14698602707) (lf 14698602707)) (node (lf 17249050865) (lf 1098976173398753330) (lf 17249050865) (lf 17249050865)) (lf 12214255640))) (node (node (node (lf 5033271307) (lf 864791188308672564) (lf 5033271307) (lf 5033271307)) (node (lf 64325524332597) (lf 1004423676470984774) (lf 64325524332597) (lf 64325524332597)) (node (lf 15503777959) (lf 846758100785922068) (lf 15503777959) (lf 15503777959)) (node (lf 3506491) (lf 990907373722501202) (lf 3506491) (lf 3506491))) (node (node (lf 1543675923) (lf 136354072559706) (lf 1543675923) (lf 1543675923)) (node (lf 68723839311925) (lf 6936642379230459625480) (lf 68723839311925) (lf 68723839311925)) (node (lf 16577880243) (lf 990885382684278826) (lf 16577880243) (lf 16577880243)) (lf 3252619)) (node (node (lf 85837127663781805736280076) (lf 747678908379611156) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129206509461643) (lf 891787500258377736) (lf 129206509461643) (lf 129206509461643)) (node (lf 68726792364093) (lf 1098989367538040880) (lf 68726792364093) (lf 68726792364093)) (lf 9664102416)) (node (node (lf 15503646887) (lf 122606955888682) (lf 15503646887) (lf 15503646887)) (node (lf 2007189) (lf 846753703007846412) (lf 2007189) (lf 2007189)) (node (lf 3211529) (lf 909828286778523704) (lf 3211529) (lf 3211529)) (lf 14362001432))) (node (node (node (lf 1140957189) (lf 16912449588) (lf 1140957189) (lf 1140957189)) (node (lf 135801968418983) (lf 122609103372362) (lf 135801968418983) (lf 135801968418983)) (node (lf 15772246187) (lf 945837292588253204) (lf 15772246187) (lf 15772246187)) (lf 3375437)) (node (node (lf 1220629) (lf 122604673695752) (lf 1220629) (lf 1220629)) (node (lf 1564735) (lf 6567806576947399835656) (lf 1564735) (lf 1564735)) (node (lf 138555110105330) (lf 8117504234619358806058) (lf 138555110105330) (lf 138555110105330)) (lf 3506559)) (node (node (lf 8117414155484147122316) (lf 945860935041040404) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 7315628045) (lf 6789068428839538032652) (lf 7315628045) (lf 7315628045)) (node (lf 1153060609204125884) (lf 6936804531906789441586) (lf 1153060609204125884) (lf 1153060609204125884)) (lf 113259361976336)) (node (node (lf 12550758539) (lf 12818645040) (lf 12550758539) (lf 12550758539)) (node (lf 51133398278219) (lf 76973062553612) (lf 51133398278219) (lf 51133398278219)) (node (lf 3227925) (lf 1098979471933669432) (lf 3227925) (lf 3227925)) (lf 10469408796))))))
set_option maxRecDepth 524288 in
private def p27279 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xc9c1984333864e0cca19bc327066d0ed619583b4877b0cac1de43b786560eda200c42708010e2e215838a8ce319cc338464f8ce6193a2fcc6730bf1064635481908c1f1aa4307468d8d521a32332c6a90d4917de35485f68027199400946638cca198a31cc6650c71179e33285e68bab1a9c2ea469f8d4e1a7a34ac6a70d291b3636786cc8c871b8c32146d98dde1bb2351c6ef0d45196e377865a8c831bbc32046af8df21aba2ecc6f90bb11a1e37c86868cb31be432c46478df2191a364c6c90db11a76364869c8ca71b2432946378dbe18da2f6c6df0bd91a6e374869a8c6b1ba431a46ab8dce1aaa2e5c6e70b951a3e373868e8b1f1c042c746f78df6163a359c6ff0b1d1ac637e858e8d5f1bdc2c7443f8d5e10fa356c6ad087d1aae355843e8c2f1acc21f46158d6210fa0c8c6170321184e30a81908bb3184c0c840138bb2004a2eac5d50025173e2e780128b97172c00942b386060aca15bc303056d0ae618182b8871310ac1c4438d88560e321ddc32b07753ad62168eb49e030c2c78f4ef388ea3c0276bc4e31de53b4e1818ed28bbf0c9c2ef4eb7885a3b5a758c30f1d6d3a3e1858eb0883f107c7474221861e0882113c30f044d0e7e218839e880f10b4203439988620e621cbc431072d0e76218839c850b0c341424287861a0a1a166c30b05990b1e18582c6858b0c2c16243f1885e0fc21f7c42f07dd0fb621783ec85070c341414e8b86163a2a1f4c42f07d10fae21783ea86430c24190431f86120c7a207c42d081d102e216840a881310b4204440d885a103217cc1c105f13afe2178ebe9d8b0c3476246078dc6181a7a1c18902b53d0622184fe8c971b8c3254f3f8942130a79ec13f02ed3cee0e083229e73180c36d4f3788ba14b279ac04108be0d22799c0a3013e006a798cc2b1a82054c5dc4e7b828e39ea797c1b705a604d40ae46118ce61842796c49d0936111a370c6e30dc12b9e7968ae702ae05645604ae795ce054c5694f2d95be2b2c0aa8b549e57164c2cd85769e5304f404381769e4f16fc2bc4f25885e145419f83ee85930c2c164462d8cca18b2791c45d08b216b2790c1f9058d08ee0e5823a908708b44214f1f8a920b22767c5bf1d9d3c76228802b08d23c6e02786758d7a179635385e48c5f19d43174f1981220862165c30b05953c5e185854905953c5609f817c9e2716c42758564844b0c3c1124f118612070418f4f0f839201740f84f0d84423c2e25484a5088d3c261f283f89e0f072402e81f690e304c40968b7e90cb079414181e290bf217c58a80b31759217e05a80b715911ee660f812d16291ebe3e187af0f72217c14e88648f730a4414a88708f5f1f0c3dc87af05261eca782c59b0b2214ca781c30b09b213741634f01839201840fb46038d4e180a302c6650c093bfe2e0857a842f125c183822d0122085a17cc2f91dfb17041914efb8b6a0c5277cc1c3064515fe04480870afe00e400d4ef7886210bc1a44ef5825a042231dc06103e9036e373863a81ab036c0cb80d49de703ec1e74273860a09ca778c03b014e0d22777c1c90396339a776c01b1d26090c1414eeb80d20d92774c141027a0d92773c6f90c5d182e377860a8a8715142a184469dcb070c04d80d89dc711dc2564ee180d20d9a76fc47b06c6152c223432586120c9276ec18901793b6e0e180da873710c4053839a9db301a41b44ed78a960f142054ed585ee15e2769c54102720ada768c30b0aa23b3e24d85ac9d9b138c07d824a9d97026c0c0c1c301a105fe0bf81930301177e22a8031066914d637485de8a6314d42c985309d9316fc2bb46c58dbe1b12763c55b09e93b1628c812505053b0e270855304993b06072810a9d7f146409283ec9d7b0cac26780e50775180636486009d77127c2634eb9832e065411285a305093ade25082249d6b151c2054eb38a420fea265cead0221131626285950995175e23f807306cd174622585df0bca17442eb86d70d7a13cc21b84689d6315441634ead81da03ac0d7400788a6001c737c4690c333ab430c439b89560e6a111c30f044515fe0b28169010e06bc0758e6e8afb15f42c8857e9cdf022c00d816502d239ba310c4310735176e2ed86208d97187c33dc6a70cf519d637c86ca8b9b173433a4ea39d462fba003c0070002114c0e94eaf8cea3ab637386b48d071b3c34146238dce188a755c67b08d2175c35e4ea9800e000c23981f48caf176c32b46938d6a1b5475245d38ba61a4a753c45106651ade2e886b69d4b11a421b84ee9d470d2c5f046778ba219da750cbb51d3f0d2c5d84e9d8a3a2efa30dc6e90c35087e187821e9d37186c37486249d331b9c30c463d8c7a189e36f86269d2f114c23445f58d9e17d274ac11f0246006a749c121023a006a748c42d013a026400d83c70816102423d836686470c241914e8f8a8e05042054e8d812208a405f4e8b85da0704191431786020c5a444c0ef0495015602a801a8f871f0c444829b051e1ef2444c7c311120a343e847c385320a2c14b87c29d1312dc25a8dfa9d0f03bc742c4dd04953a0e0ca819d02f93a06225851f09dd39fe0cb819f02f939f613b82aa9cf716642c881ff059539e62cc8591027e0b2273bc22b0e9708bc3a54e759cea12d42588d429ceb351425b8e249ce7372c2588dcc9ce300e4737c03d035d1d5e115822f0ead) (q (ReplayFast.packedGroup 6 0x12cc3b045e9926a26744e3895d0b5606ac2cc8199137626940f588f701a226fc26180b109661d04081872e821705cc4e3895d204a0c2c2d581ab0b32066418482fd029a08241078999133a24d40e4805d021617fc2f489bb134a07ac47b80d1137e130c05884b30e0e0df42e589b500560d2c4d649bb86160c341298261137517fe02e8083016202d447b83511369042e49a814d061221b40b989c708e626744ae9025021601742fd85ff0c4617b40fa822901052736185830d04c6095c4ddc9cd134221ae26e824882e7271c0b983df139a0c341858fc5134216842cc8309137626a42bc82590ab621cc40182d310d526ee1ef8173061616842cc830905fa0f6c2bb4173938e0c341858fc513420f7c81f89992082083c0b9893506fe26ea820c9cd0b420c2c2cc89a90af209642ad82af10d540fe4e685a10b5616641878309041226744e38579135209642ad8873105608ac2618880a07b11cc783503b861a40e618482aaa06f12cc437882904521d8281ac52b2067147443e503188a240be0158334a05b148443e502b89aa03a41dc50298b32169c297502793520abc4cc502586160c3406e80e3048e26827e7c5990b4e14aa283c4971f9d0c0e181853f0d5d046e16a811b0a0e08dc14582730c76408e3238666a0430f2c1f8501f8b86130a7b7c4e11edd3ea600d8f331f51407604081b502bd406e27d8f0aa033088c112901783fa076c2234f73812a3dca80ac5d3087d404e2c985a3098540461d584c4a01f052c2a9840aa01b16f427e852ea017025c04c801aa0133bec18c5007826a14fc15b500585e63c5a801c517050d400617a83229fff070c7fdc2a91ff53ff6325865c9e8b10647a24ffb8b8a0c927a2c2db1e893fe674a83ee9fef0a5408a8ff58a0609d27f9cff31bf614847364ff38a3a148c6ff4fed914e23ac40d82db1fd93fc609283f0827704ec0bb40f581f203d40d74fef877e0fa27f6c8cd11ce23ac46f866510353fae0dd82df0b6a0a5c18a4fe98f160e944664fe7827e0b2a7f2c59109913f8e473878b074e23327f0c4ab014e0e727dec11b1f793ab60b58eac9fbf196c3344fdd80b203627edc78b0752239a7ecc1bd042e16ec773866706313f5e0da85b3010217e276ec1b50bee183c76e41e18236141c0c8864d04e5028e05181e1044902be1df83ec815b04d418181b5015e056c05680b10c2604ce3038132815f183430486070bb202bc0994fd5805207527dfc4ab1f7d3f4e0c381329fa314f42b34fcf845a12ea7d8cfb102b93f3620c881a9f97093476184e308153f2609d810f02f13b4e11b8ed29f8f08dc15b464f8236193a7e2c0ef048d3f0e09283ee8c9f10a41818507046e09cc2c7c64f0b1d3f0679982249f7f029c1124fbd8a0e09ca7ddc01702213ee637684469f6f16442ca8fb5881a3ece0cf86209f430a8c19285930b2a3e827d8c60f0cbd3ebe24b81cd0dbd3d1609a853f1e8a057a7d6c0291f57114c7484fa983f6088a7d3c3030cb2176415b8113046a0a0a7d2c19f08193e8e35b86ac9f3f075c110821f0b463e7a7d0c1d7044a3e7e0d282849f3b0efc75f4f9b8c86099a7afc2eb1ebd3e660fc8ea7814e3a9a7cbc5d50c553e562d0857a9ee30c2c7b84f93806a006a7c8c19f01b13e1e0ff8f869e3f16d42448f1e9f1f057c7c6c60f0cdd3d7e7af81f90646064c0cb8f5a9e8f16747a34f8b832e0c8a7c4c197063d3e1e11f801a827b04ec09e80549eb304d47ac4f85827604f400d4f83839a07b27acc2db1eb13bf60e18efc9f0305040be4f7f8d461a227bec13b021e05ea7bdc5930b3615ea7bcc5bf09853dde28885ac9eeb0d5c7b9c49907153dc62a682c91edf137c2d64f6d8382171c1914f1583823c527b5c59504493d7609f8f5c9ed311f41034f678aa20b2a2fcc4890122125c2fc4f6585c216d418b4f638b7e3cfa7b0c091045202f27afc1f90b221654165819f1e8d3d760fc8f5b9e8e16741654f598a7e0ae27abc6d90cd13d567aa85931e7d3d560eb8285034a3ac22f8c0bd042e3b9c2f844018a820d5c2004f539d260a12363c5e70d8d3d462a9840e9e9f021400d4f4d877e103a76dc20f03d63b6a7a5c22901220c5c77d80bc9e9315340a1824505993c7e24b822b1e3d3d1e0fc82229e3f3c7c36984ba8ccb12242d98419026e14f41ab85670cca10027a2c5670deb184437a4f218742131276ecedd02bd199633286f28b0b052c2a9840c897f0ce41ce85a307dd12e625f858509713c7e0db8f198b760c5a786c5670b1212ea77dc5f70cdd3bd604d82229ddb1b3425e46d38ce21b4a767c08102c53ae625082229d4f12ac1114ea583820c9201ac033006a06ba748c5d50c293a360c886b28bf302f425d85f90da51c0619c83ee8dff024c05f43af875e131237ec4a104411bee07d84e304991be636c85688ddf025c74846ed861a3bb2374c44b1d491b9e1878f0c8d27112c34946e3803e3bd22a2c5451d9d1b7e1838f188d9f0c3c790463b86023bea23ac4750c751aa60cc8eb88d4f0c9c75346a58a1614aa18cc301063107ce0e481f283ef07240fb41f5839207d2339c1bd1d190cbe193832e866b0c9c19a4275860a09d20eac1c703a907460e381d083a7071c0e94219860e0862138c30504e10ad618182b483e307240f8423d839608f218ac30106290ee619583b88663) (ReplayFast.packedGroup 6 0x3f124bfc4b108cd25ee026896d8cea119a4b3c52308d1256622884668f4b08b411787a4925704c448a491f8cf6185248dc30b061a1d843b882370ed1243e00e890e8c27192c30949158056013a28fc51f10f9243e058804c91e7111427f470f88fe01cc103470b8966119a384cfa308d117fe23986aa849f038c12d85ff02173ce437140df8216079c06f85a71376069c1f787090e1e1c2c479891f049e24ac1ea83d91352245447980e507ca246c2288903120213541dc86910cee0cbc1c28999121e24c61ff88d292070c2c186886a849f1144225851d08d21ad435d868f0d9217fc480824f122a0f9407284cf077117fe225825b0bfd1c2e19387090b420684015890312da1c2c4c4893113261144225851d08d21ad42e686a7066a0e141f2897f049e0f444b389850396134449a86ab081a11bc770470b80560c34184801f025a013c2f186010d3a1c2c155812d061a0c244d08a351e121f0c54d86e3049e038c50c470b803e00ac096804f0bc61804186830901c21c2c4ac824f143e038c08482570f8607941078dce92db240c1ea89a912da007c015812d009e17742e6868f12f62a6c1f280e5137f0cd421b83b892f711443538335070a0f944cc8a7506ae1f8a4b6c5a71376069c1f7830d061226244bf83e511b2148c155896c920716642d3890292e70ee4484c5d30cf11c3e08589bb0b32169c530890912e61c3c481c1e50a651c3e4dd812d061a0c243f385230556288a384c1e7137616842cc81a10b4e0f7c1ed83d70a56102c387870914c229ac52d8a5508961474267890313761b6c34f81e5144604c47594935889611a435d86c9120713bc3ccc41311bd1c262cc81a10b42102c2d3852b1376069c1f7879915360f9446c85990b4e14ac18683090e111e6601585990b4e14ac4dd81a707de0c341848799154a0f9438488d88f331144225851d08d21ad42e686a7066a0e141f2899914ea0d5c46f470f8b32169c29581a707de1c3a385c02b009e17742e6845101c20cd41f28aa481bf042c49a89bb0b4216ac0d581a101be0f6c1eb840b0e160d444df470b87be0f5c2cc85a70a5626ec0d383ef0e161c3e484891f1256245428e870d87ca2362385c077137606ac0cc80d10e1602c44f589ff13ee281c015845107ca112c28e8eab06691c2e2cc85a70a560c34184878b0e130aac4d042ff87e61e0206fc10b126a042c4dd80df131225ec4b9835111e6007417f813103ca25b217fc02b08a2013c2ee85cd066a0f944bf83d513260386225851d1e39037e08585ab0b32169c187830901be0d4402c81e9099227cc5468a2b0a6604bc29187d10eae1faa06fc5a7021626ec0d383ef01be2424070812f03ca240a070c91f004201dc2cc85a701c2055448d83d907a224ac29589150a3a0f943f040e1923e06642cc81a10b4e038448a83d107aa05e4495852b138d03860cc81a107ca03943cc810502f217f41ec869b1256147478440df834e00842d3810b13760fbc1858599061a0c24096870f0056013c2ee85e30b9a1804386870901ba038406f82ff021a091c0f285330f86283217fc0770b320c342d3830902a2020438589cd05fe0a24389c5330f5d0bfe08582ff0e2609c435387110c9927360d58199061a0344392471383ca28d2388c42b012a0642385c1ab03320c3c06887208e131734193802105fe0c341878309020a04240a8814f00fa172c21d87090e261c2c3888333012a10a414581e08e1b008402785e30c02038c386807d02091c3e03b89bb035616640cc85a714c207942998a2301a227ac29180b10e611c3607181cb06160c3402785dd0bc6172c300870d0e1e08dc08449c78a3a1e7a149c72505261ca24dfc39d150e26641ba8a70934b04b402745ff89a217fa4cec5cb025a17740274935874226ec49a899d133226944d4c5a103420f541ec840a933b26a44ce836d1376293c53d83a1034e16ac2cc85a707de26941ea8a75099227bc1f284b711ad26ee186830f135b117c02081e293530e8449a81a70b4e0f641e883ed1e6a26961d08599126a169c295835300b207a47f489a19342148c2908ab8934328d428e8a3a933b0e840d581991fba2aa42cc83a1126a169c4ce891b03d214cc51885231fd126765548599074216ac26489fb016e12dc3c44999861a0c3c4aec36306ca110400a81e2926b16ac0d5830d061e0e7419d833d03c523de00a808a8e0f114419745ff8a3a13ca127c30b061a03ec271824e8bd31b14246417382123ce4279410b8b320c342d38309021626740b985e9126a007447b81eb134a14cc3e145e9933a05cc185830d0416083c4e38999135227344ae8fc513420f7c8204173937e16ac2cc830902e6271c26184b310dd05ce186830b0bd23f144d089bf0b5616644e384c3096621a40b985ff0416083c8134173861a05cc43145e9937e042c2d58599061a0c244ae801f138e130c47b84b310c607ac43781738e0e2692085c30b0b561664184817312ba271c08589a9139a26744d689bf098617a4259886f10d2022416988008bd326740b9895d021626a44e689c70b5616641878309137e130c81b410b82e6042c10789ad05f617a24dac86f045220a24d6c5ff134a26744e385ab0b320c3418489bf098612cc431886f0e0f0a443db45ff926a26744e385ab035616640cc81eb11ee03444df84c30162))) (q (q (ReplayFast.packedGroup 6 0x172c126805d0576266a513c5a9035a26c451f82770496092400b82bb0446078a50bc45308a241344c380e5025a007c21c843b089e10bc2188f351dee25e44d58023002e17742e5824d0576266c0308a6520ad268e2178431134527d60f289b0934f055c2ae895492e3114c22889a712e223524d3c45108a6269c1ea8986934f269c22989f503a2079409681eb11f127d64d3845108a6113c4fa890d03a20794072801f136204244bc8a138a6a17f24fac9a708a2114c1a681e9136127a651f8f351355276607f81d0934f269c0e849a394263cd44d149a788a2114c4b1812f0b4a165c29989978a461f9a4c3c42f086226e479a8a5892f33bdc011804e921b10bc218890d1e6a23e24b8c4e70b2e169481a4963885e10c45138f35134d258621784311d5524f674c85dc9273072410a847491cb179c33e48d1885e22d676387b490a309dc12441d183a20f6445a843110a210b44cb8eeb12f2248c2cb85a50a5614741078991132e167c2cb842d086225c42bc855b11a20d5c47248e38d6a119245ac1d110a20f740b8859f0b2e10b421188ab841e15e2428c1d101ae0f6c499470d8a3a13ba361c6d514a91b062e685de8bff072422485fe83a3035c491859f0b2e10bc0d184310e1a21442ab85770af6082410790051272255c49d8aab08e61124259893d091a1b043618e990d6e22ac49f81d1126e3cd44a284510e150746229821504de0742455c449041e07944fa893690a31c3406b89230b52167c0d685970346214445a8963041e082c2618223059622ac4718aab03ca25844e58a051496277c50e8983842a0abc41b49618346167c16581ad0b52088c4b089fd142e29244ec89bd09660abc10a883892c306b42d482230abe27a44d5896113ad258e49185a9035a165c4a789570abe250410481e5044624e4261893b126e258610a84b310a5238e55f8ab30abe293245ac597033622d4192904111c624fc51c8a33041e157c51048e38352169427f84dd204922d6455895b157e2acc2af820f149922ae45585590aba255c1078a4a9157253c557855b041e2922428c70d01ae248c2d4859f0b2e066c0d184c312c221444b1894f155e083c10584b30646292416588bf11560b4444048518b5206b42cb819b085a238c2598957041e082c191822310a222d24b1c96111d212cc4ab8a6507ae24d24b0c42d086224ec50289fd06e63bac4f8493594fe0ffc551470d930e264406b8933085a10c4775837312f1035e06b89350e1a248c82f8ff112c611cc0e4844907a2260c1958960a0bf0dfc4c340d781ae24d2241c48308c93b062ac84ee93eb114c38540d787be0f6c06b837f1565035e03b89230a3a16941ef85970a56167c1ed8577124616a426181ad033610c406b83511d81035e0d6819b0862035c7f18a8b13ea156425988ec926b1c344c89049154610b4491905b0b2e16941ef83db157e2abc29584cf0a3a24d282ec2150e21416e217843108a6114455b5059803204424bbc2690c861972386c70d07b625da82ac4530052074a79cc42f086200ac0148ab794d23cd44e5497792f20ddc4c8496192c20f644cb84cf0a3a1c22386c70d156d2586217843108a611444b08f3512ed1c3682a8f3906ea1c32540c51d0a4628f2386c9231502416428e870ca0b3165c2d2852a8e1b0f5c53b9059085e0d2c3868a50a0b30dec5395057885e10c4229845113663cd45284a6f8d1a0e2a46ac42f0862273c79a8a6e918f10bc216843111aa0d5c463505594f20ddc5574f3987be2ada760c0d107612ade4c3837512f12aae26e8a9181de093253ec2ad1e0d299621684311dd526362e6868f07720edc21b8357065d0cce0188455066525562678f391d81248e216843114ca2a444c689551dd629f455b83731245263655b837f12470d44555898d12452996532895506fa2ada532c42d08623bac53e836f156d263653283db025a263201bc0371ded414e0728104a09310bc216843106ca0d8c00c8445079d21461158850a083165c2d285329fe310b4218807308fe0daa54fc4dd049929968208ff120922a441e88a9f07ca0d2c53250498b52165c1d084c120920e8c3f2504988621f5a81bc431206e0d5c3eb5041a0924102828cf570ac5413e058871ea09341245558ab7041e0dfc4aa504d885e10b476b504b850e0aaa824c59f0b2e15ea823c1570f3941160848f399e7213d2821c7e90f6a13ac3f35041955640dc81fc4130fd140de21687e2a04f1e743f184170fd11f0e19287c2a04b0a0c3d747e18a421f82776c3191dda19b27f8c42f0fbd3f567ab85649f471b2435d4ec787e621da759c0ef02213aae4a28f35126d2ae62a9814b05952a962e1853293130bfc3c546958c061a544c48108953700c40e94a8d8dee2a1e32d82b68bdf18042f74a758b3a101a538c5c30a5629ae2d184c094c324241da4a5b8a3a0fd252ac4ef09121192527c47f06d128ee0a0840e946b1144015833294631a543154a2384c626640a986db0c063b0250fc5490af128362298fd4940f114423449ff8c36173a4fdc053010204124fbc277049527ce2388e9093df14647f849eb83fe051c162471183a608c431b861c8bb3176433346b38e221aca4e6c00f0479271e11e866181b619824ddc599061a169c184852b055526a600c808a9333133c763498987e60ee24c2c30b061a) (ReplayFast.packedGroup 6 0x175c16646f582ba1bd478950af832a0fb2856c15d02b60dec1ba8f728cc319841734f2f88323cba855c1a501b142a616b80aca14f0f041f650a583260c8a851c1e303d9428627d8576a13f0ce41f4509d8df63afa181c3030a7e0b6c37585648d471a8c37b4fb194ee0b6c09a8fb0a1370ce484a4979894e25e284cc3c513d1425e1a580d89f43138c22346a985463e840eb86a8a12b0f041f45093815206ba636c35718d9424614b887c9eff04e47bf8ab2a11f103c0ce83f093db27b4459508d86aa103a845c64b04e542264178237106d09c63238270856b006400b80a884e3196413882150569421e09282868b1f163c50b5085805640c4472804ca107418c49e50818d0e0e341968a32a0ff045450b507d809a173e29a85cea08341044ac46f98df219a283dc55f0ab637e283ccb7316c20ddc56a4475842a24f474d8474a0ef03947315075824a0a1254dc4eb1c5124f622a8a9a857b03dc15e460d927a41522b4c1b705c218ea0c1cb59025a31820b0c56902c2060c0b1456989d616cc306860f0dc21bcc78985690b0e12cc2924ef19e6a3bc410f475ba0ea1d6c391828f0e491d6e14a829b0eb541d63b5887d051a1cc2839d07110fa218c14a87b6a0e341c414d828f0f8141c644b828d0fd541be7448deb096637a2836c14b059919063208648a0bf027c82f461988a6415430c8466a04716e40dd9022857b0af4126464f8a7e193a835d06b096e12d4644506b98f612cc63c50698b2a168c2995067869e0fba832ce9b03a5418e30f867b0bbd41861bb838aa0473fdc8118314a0bf019c10f505b98022e2412d8bc2a0af114c233504d834a0342820c675009940de0e18324a06b12ac1d85025875a0362810c5950b4614aa80cc09b043d401e803901905320a5c3f5501990fa0a743db5007917a21bc14d87cea00313ac14c8dce9fcb064c0cf80d09fb3085449c8e9b20a93f5e49e804c9f8706fc0bb4f7587223b827b2c4d101c608f27b0c1bf01a11bbe0cf86ee9ebb3c2c80c41e1885207827a5c59d1fc928fe2888a3e9d831134760497f889225fa4ccc2631331288e2268a228e1711243854ec787523f5a755c1bd1e952ade1178fd8956702547ba440185e23d7209cc13908012a660de8f60950b171c19249b9824226e253cc511204129de16d9006938706dc7b24475839211d220fc42d083d231e46389c294b3017423981f494ab100c1b44a3f9d2a006c1a083ee946714647e14a27838240024f6c41d13d9285e281827293eb019c031822293db0efc4f4c1410815272e2d1859d09ca3cb24dec19d032a05e21b5c47706d500ee01d81ae9373077414249b7837e02640d749b388a6074a4d8cf6f049926ae218809d035d269e22f8542934706dc0de81bb0e3d267e0dc878a93370b4416987fe932f08dc134498785ee3bf24bcc4a3088d25c604983a7092a0e3249bc5950b3a15da498c5bd0a551f56268823a870f0f543ea838707b22a621c3c7d5079e0e1c1f283d9129e07442178aaf06fa2a2c1a8890d12391f561e78387085e066c0d1842d08221f541f283df02f2246420a88d2923310bc40a47d588220e1c1ea819b0346253406b80ff02f205543ea896112311f561a8837b15090e1e1ea83cf14ca0f641c387d514ee24c41a8836d150924c61e783d503a21f5448c812d14ca40dc53b47d587aa0f641c381d114ca10bc21683e50faa0d4449b893114e524de2d48597085e10c446183a30992235a3eac42f0faa2444486c12d0fbd1f56217842d12610e1e0e88a65085e10b42188a9914f20f941c38351123a04b43ee83570fa90e1e217843115160e1c46148f987ca40aa46ac4dd09fd231e47c89b3079e165c2d2890d137a0f6429588d5118d243647c89b306e6272a463c3d1121a231a47cc3cf064e00dc7f8899b0392299449b80d711f2272c224847307b20f444e789b901ca0f942678963a02a0ee247cca65126e035c07f89bd0336068c532893702f205541bd89b706a223e44b0c12d0f3924361f289b891ab14744e743cf879e11244c3443b84c6269a1e7c3cf11aa074421d890d0b2e1694096851d0a561f9a1e7c43b121a074400f8037085e10c41ec812d12c23cd452f83cf0bfa1adc0f284690a46258a4b0c43b121a074409683d9003e26f41e785fd0a6a26c421d890d03a204b400f8053069626dc05b8978879f0f3c082815702aa25c41078960930f10bc2188ab692f310bc21889ed1e6a267a1e7c0e501c60f3c4c384e3134525c6217843113d110ee1a6843a879f10bc21680dd01ca0f3c4c342bb84c2147a01bc44f08a6114415d890d006e114c22882bb121a10ee0f389b0857725c42288453087210ec22782bb1346265c4d88ef70046074400f812d04ae038c4bc89ab0bba083c2e5820912c201744cd499788a6114415d89a3132e07944b1499792e2094c0e842bb88a2114c2cb85a50576258c2998131132d0aee022845108a616a40d685970336169415d88d50a5614740f289f5069613244db80d91fb50aee0cd81d108a61144826898701ca04b44b8844f0b52167c2cb81a309ba0aec1678a1720b6082c0f2899f0646130c16584b30f9e0b443e44a17803e25840a9810503ca17f44d8853512f10aee2298451209a261c0e880e5025a007c21c843b089e10bc2188a271e6a3bdc4bc8a171356008c00b85dd12c2)) (q (ReplayFast.packedGroup 6 0x58417b8323032a0fcc8ac88d70e02232e1d288caa2ab04948a6915522a604948ad4e6d896e12d47364c6d824a165463690e3944e1ea2636c1250b2a45340b0915305ee0c8c0ca915b228244cc2d189a90222456440c90e3020602bc3808f25211e0ec44658ee318d945662d1822d22561fd40819158a2b7165417b8323032a44cc2d1875f0f121cfc08189a902221dcc8acc3ef06720ec48355157837606cc39e416182c204948994161824a45348ab915900ee06e42ce85a32282058440c88e921c6040c17186f511ba02bc7f7819d08ae0ce47718f4ca2b30a6c8a04161845a45043fa88570206058242dc8450452216a8abc125229a455603b91330f121cfc3c6875f02060a6c0b0c41902c1454e09287a8a2a30194165416185c605828a7cde90a3a37b28a6d12f0f1522ae0a0841d081905b62d5859d0b520504206816d035d20fe41f877a906316742ca88aa905b20b41178830a297083c8a4d0e51e59451e1519145841e0c828a1c22911814506413822d10f544fe1168832a27b3afc3b9513b9352044289cc22b0e691de619c8a328e9f0fcc3a74729a27244ec3bc829b0e5144ee14b82990e6144e643e875d053a1c8a416c82d110d407640787f1845a1fc2422c8bf045a21123b5c41920391d9610a90828e931d943a4876885271dac149829d052a1d923b5c7790e620a443b5482d845a20b289bc2f71dfd1d163a282df05c21cda3a2c74505ba1d8a418c22910611d261158748a26b44d43a349b5936a08bc1168824a26b1d84115875ca25f2154458c22d11cd212e2ce85951da920fe3ac822b0f2109c627582708ee72624899474f907e1dcc3a747a98f5244ba41fc83f045a08a445847a98f5208bc89a483f907e08bc425512fa25e1e223b9c77304561e0a896c7cd10b308a43d3484390aa08a445c47d18fa208a43d547a9916e08a442947578f521d5c45e822910b11d5e3ab88428f5344b43c747a58fd61eac11687308e431ea43d2872904561c8289ac22d10811ea63e7872f04521ea2899c7a70fca08b43965131a26208a43fd8826a2631d7c16e873ea25f1d4c1158774a25b1d5c3bc509b8b46426c4bc512b87e62122894c33d0085449e15585a321f23a4c12090dca24b0f5c272512393520932850c59d0b2a4282890c1590e89423e3c388dd045a213a821c59d0b46423a181c79d0f7e1f5c82187e90f8e140c21585b10605447e44988eb1db6229c85bc2371f61223e4028861112a42dc447511d8b6222ea88dc23f05f91c46018871084e3040c29f8270824b016409246b38ffe209c43f887510c21acc43350b7836642da88cc59d0b2a445e17d84210af544560ff8074a1ef07ac0f382848d6706cc18381350a7e140c21586b2a1e712d473350bf9d7e0aaa7f6c5b9062928fe2d183ed1e5a0f2c51f4fcd901a226416d88ba9db73f3447541258b2a04947f68ef91db640da7f6c12501aa42ac1d785a3218e0fbc1f6834107863d3a092c595075e168c1d68125206e431c7f6904d07de42fc0f64fed8b5616a42d18085018a033474a8ff9035e0fb41a080f91e9d04961d783ad0a8216542ce85a303ca049477c8a270386261c17582cf041e13fc7f2904d01a2025c80590c9221a3fb487683c307d943b647390e30fc93fb62d18fed06960fba7f6c4231fda199481387e920861224735466587e6230c40a88db0cca234a092c3af0a82168c86382ab14663afc0928457068243b477190f30df603ec87b8f4f00363f9403a430388320c0a871c3f311ad431e85190e307e6431a889c4570691444670a84b31c25443e1158856a21b0f1c207510b82060992879cf8721e643e2884d109096e12cc5b4510996ce12d45b95107813a0e62169c2d310de226c16b880ea20b16e445b51038746204a880c099008542fe02090bf08ae12b47718f3508f23afc76280fb0df63d3c805801b028e01d22e7c0e50b9d43fe228870aa1fb00f485f50fb88460f4420750f988f2081a87bd0ed047e402a86ad0d5101943d60df808901a143ce00c824ca09b065482650f18132048402150ef802a07747498042a1db412c0f650eb84ae361a874cdcf1886096c6bf50e78f661e5c17187d2a1cb16742ca84fb0af1438e3f287cd04561e9a7dcc86d117620343e690b711651bb64dc86ec8a031ebc4dc8fb88273140409c50ab832a42aa870c99b115220241718866a1bf1f340d9880ca1bb0aac0f28286a18f431c42450db85ba1a8c7c6cf8d02c5436610882c9040d435e45b83a31159435640c822b0fe9400616f9000a1a706dc16e86a31f1a056a7c7c1b705ba3e3c35150c591a6236c20990c4a1a316742d184e50792006a867c7ef05c220aa169d0cf10020b4c43450cf85ba0b4440550cda19a08ac3fdc2dd05be1fea866c2dd05be208285fc5ab0b3a16a42ca90bea1970b3417e50c988ee0d9a851c8e7117208ac42a445988b2428a863c8d7045622ba862c8af11a6230c44688a10b72140c09c50c380ca018c0d750c1846e3ef285fcf2303c5116622c81eca17b0d241a94f9183263e4285dcc5706da317285cc241055542de08186f4a16b0cb41f85025813a016481246f58a7a105c09b86f490470a54411458f822a163a84cc41d213142ce346866e8d4706dc16e831484e304544cb823704e218fa2a0c443088a12b209cc42b0272150435150b1881e) (ReplayFast.packedGroup 6 0x27bc43b4607904e0c1c215859d0b2a123c43081150d660bac1918193059208d4766907f0c9a1a340c8838b026e0d542078878852706e42ca859d10ea040c17183f30dea230c464860711160a8c19083251d8a0bac0c982350df60a4c44f46078372040c17186f511920fcc46185950b46162c44f80af05d6436a2c6c1b9093e206c4668607074a1632303c87d020616742ca85a305120a34190832511260bac0c98195114e0a0c11a86fb1f62104420b840b11bd163624f88cd0856165443e82e3020606e42d1858d05460c8419282eb032a229c14181350a7e42a411a86fb056e045c7d8865f11b2105c34686b111bd163624f88cd085621f4081859d0b2a224c08a90a9114e0bac1918193032a0b2411a8ecd0b1a18fc132458d891e168c32386871f7a0e3485a88d888b3127c475881d10fe233c14d842b08b221fc081829b0b3a16542d18895022a42a445482eb0646064c0ca82c91d9a0fcc1f688da88b3233c215881d0b2a21fc08185a305460c8419282eb032a22a414190a90df6045c75f88da84e304cc0c5849f024a16743c5878d0ebe1cfc14d810305c606cc37a83f30f0e1e0422c876704e20bac0a58ab90bae3d3222cc1b3020616542ce82a306420c9476282eb032608d437d876f05273ec4208840a801b003419a41338316127c092859d0b1a44b42ce81250316127c2c6834f216e210c8528293115a0e94092818b093e16742c68843214a42dc1a7829303720a6c406810307e622bc1718fb9115a31b42d18fef077e3e74057803f0d62044c22c868b008a04ca149c29b037231b4114913105263fac3fa88470cd619bc08186070d1a1bd442783bf0d6202d405b8fd321a51ac6247838d07160cb41aa90428c8300c40ea458d8e521dd43c5872d0f1a1d7c39f89a30e8a3fb427583f3020619ac33787810dea190c307878704d20efc11a8f2f0ede052c858434f917608a442b418b824a165487181250b3a16542d1818b22a60a8c1908325059e0bac17b81b10326065414182350df644f4899834f0fea08b440c434fa25e0d3c43d8103114a23a47d886f50822102c847434f845a450414d810310ae20dc275897714ed063e89c873c831704941a782cf22a60bac17b818f0b1a44cc0c58891045a20ba0c5c48f060a0a5428186410e461c94410880b0b6208dc29f907f0c92192c32d86b103160ada392c8a50b17040c08a82950b151c8e400882910d2220409a87490c121daa320c22d0fea08b43919141020613ac14a88372112265c320907e8e47045414a882b107a040c2c5c237026a42a483f858b150e19222c6c7a50b1a44fc44b458d90fa22c408a828d10761fe442e8237020629dc854865d0b1a422a0c7c48f0eb61e2c3b9872f0e4a1c7c39187270e6616dc1828503046e14fc53b865d0cb6192c37b818f142d1dce3b3878b0eb609c63c6876f0e7e1d4c138875e8e93191c32c8ff7042a3d621a7c749069e02e409287a9226616541918195042211e43b990ed1e4a426c25647738b4608b489583ef2136115c2564749a25e0d3e05c81250b2a168c3d48323032606540cb877307da0fbc1e1845706720d041a7801b1dc611e403a434f8b461dcc1a78f2509590d3e380877285ff20b43a441638f5a08a43e9416185be0b6444e40b98b2a058c5138125017204e63e688590e5902e60b185950b3a445c10781250b2a058c51380b9010e16740b0849f09363b8418184c5074205b4749848f0b46082c7968fe70dda437437d82431476006c09c834107e104e68528293115a210445d88b3115e2264183841302710a4e114912a82db1dd43a9877f0f1a1d7c7f5866f0d1a2acc4558786817305b402281250b2a058c513830302c2127c04380770b3a168c26283a1069e1ebc107820b1ff23f9c17f81b9133e31b485b80b90be6192c83f83f3046e22820b6c163223204940b0849f02c61654513830309363b84043859d091e0a4c4cf8305055611640f6820f041600e487e8fe702da0fcc51f90c4a16f21b41148826a14b16e488e4c6d81260244423499f910a08a441742938eea1e343b3829305561d7c0f682df039a408a181c8430f15058e6368595228e058c3f3859518da058424f859d091e452c4cf830282c705846368163214a16542d1820f06463cb41f98195214e2052852c59518da45141518161024a127c24d8ee12296058c852859d0b2a23dc24e85a3041e082c1918193032a0b2c79690b7214e0d2288fc2e30de942de1f990b70b3a168c208840d212a234c20b88daa16f040c0d985a307e6425444688a1216e236a86dc195064542962ca91470b2a21fc2d8859d091e218408a86b3133f083c10590a50595058e0928161229621f440d899f020616548a3812500ee058424f8fe91db6206c43e88eb05c6058c42a88cd0c121a1c55988df223e0bac8a64c6d82c2452c6364f8d8206436a636cc6d0f9a31b44068c6d1f1a106445d4f8d82c2127c7c6884318da06e424d8ee100ee167445d886d05c6040c7dc816307e6183c45786f31e9a3c4c0a5853f113131b67c6812500ee06f41148c6ca29b082c55c4c6d904e44c43d387f518da215a7c6cf8d229605827c6c12500ee3e3222cc2ab08b13e363ba91310e5a1cfc3af878d134631b67f5810308323e320b0c1250b2a438c63691550b2a454c092914d0b4626a408891332282)))) (q (q (q (ReplayFast.packedGroup 6 0x1c1e21584290e0d293e34e83f6947f109c21480e5076d28ee015833094470f6c50bcab106f22af24f6c5c1064126d600b81dd048d126600e804c812b025424c49a3874e21d24cfc1c320492666186850f0b59265e0398a4e92ef39c40f148d99ede0922459cd751ab60ddc5dc48b1813e088a455c4d909ae16b2451ced90aa211fc165489d821e3cca44bc50b0a12111a447c3390e0206941ce4239847209ca445c22f08b1220e19c835290f3171481b47ef89fa24c21e6c5bd0aed014e1e6840e80a3014c000805088b7116c2d64219812a0862317c9b5226912ee0de83168433125c25d862f0431126624c8f730fde0862434d0090179216e16f85b51faa3faa42cc47b06c5211627e8843884215f241ecb2106e62c6a41dc5910b3614aa416ce751a791fe62ce859109851fbe3468632870f0e1c491410d8b861322083c10d000a041a3e8c02b0966112482047a582aa0564610477ba1c23f323b9c44d13311dae0108a228ebb08b476347498a22429a393c5b722091c9614a907e8e47144484a47118a96426237cc51920e91bde23b8f748deb047c53c469581ca1a522fcc3a90bf11bae1be836f17951b4e22b84468d6714842918d7a8d6311dc1b146a3833a102a345c09b01a10e361c688b887170e2c22c46898746233232fcf1907171b4c1c5465b8af2193e1ec857a8c1704b40704609825a30aa303c4cf09e9163e2518ed9220d163601580291725162e0158029198115960158029193109c613890de8a032f541b88de088b316ec18c438d915e0fcc3e6438b8b7612ea1a7c12d18850c1e3698f188573161c15c40d3832a06940694303882a1f8a138c1bb036e1e72134c0f109c9063e0a2910c83171154388418785be09c4351416d969602c45eb416388ee0e441b1415b822e4334171901c824b285c0c382b6822f216c11788448227106c2bb40b9831e1d02056c0ad223202b42ca8a27024a04e40c58f21015a044c08b8595144e42dc1a784eb214a062c05c849f0b3a123c0ad889910820b6429f83f3115e058c34486d90aca104c4f64163893e165451388ad0b3a2acc4f6415b89d631b41148feb05be20dc423866f0cd214fc34686d91e26158c1b9838a822f16540568a27024a0c0a089c0ad0b2a289c0c5849f024a3c843ba875f0b3a123c3c687530efe05b47f5809506aa29bc33740b9815a02e42ca8a270316127c24e849b024a16742d1813f05e23f9c0ff82c90bae2354089872d02c61f4418384eb04d214045eb8de306ee37fa089c59d024a062c24f80ad0b2a289c1788fe70bae044c181849b093a04fc1648fa11476235408b829b02b622b445988bb04d20d5c2758de282b7045c05682f1027e167416488d50b2a289c114885704d2400208bc0ad0b2a289c85b411383163c84092818b093e16540568a270b3a0bc47f385d702d902b60c58113015a0bdc8a440ad824a04e40c584c50742049424f8459071a0c0c85b80ad101a08a43fa40ad853606e424781030b1a226463688ad026a0b5c2c5842b010202b44cf815b022e182484088ae8b1b040c14d82290b7220dc09a808121a511660c5849f024a1ca48ab8303071a1d7c39f8775020616e416e86a30cde1d4c3bf876f0c1e1a3409a90ac871b044c0c582f322910c1e3d082290f650a4e11487ee84e3106437c42698316127424d80b9042207fc893844683c32f340588b4082671dec171875c8227062c24f81250b2a04cc08987e70e5a1e743eb87e90f4e31b40da842b060e09a417583211e420a240f042698f6a1fa43ce82e30b3a165424785a30f8e04d429f82690f7e0a8c1928fa70326065437582831e261bec208840b204d09a629f85b10a0608dc37b865b14ed0786183842b0f6a0b8c2d8859d0b2a123c19083230546064c0ca87bf0a0607843ef82691d9a0b243e381350a7e08dc54642698b460fb20f0c7bf0f6a167424781e10592193c3e341e18f7e167424782351d9a3ef40f0864d026e1a343f1908d0715044e0c5849f04e2044c13483a5102509a60c5811304e204cc22c849f18da16341d282928227062c0998271093e31b422c858d0b2a168c08987f5060e09a440282a306420c94175819505061bec1f98ebf102909a62ca87ff0536127c409842b0b62127424d848f0b46140c1f9881504d2065419182eb101214fc11b858e84d3429c2234113831604cc138849f18da11642c681b90b2a123c2d1811305120a6c14a8321064a21d44138861059e0bac0ca842b060e197a089c18b026609c422c849f18da16340dc8595091e168c1498607020613ac17183f302260a8c190832505d6065414182350df609a4322863f0d1a19641c68a77065a27bc4504113831604cc1388459093e31b42c681b90526181c08183f305c610ac2d1868b05d6182c447888d110642a408980ae8c1706e408182e30dea0fcc2ce85a30b161acc45088a3033a0efc20586b108221a243058ece8d17062c099827108b2127c636858d03720a4c303810309d60fcc17185950b3a168c1918193032a1a2c16486b3111e02bc44646b38372040c17186f507e6162c45080af11451a2e24785a3046a3b3413486450c7e1a34323838d20fe0cb41f8888c8c0f10ac2d88595091e168c41383070c0e0a8c1908325059e0bac0ca865f90ce0a0c09a853f046a1bec15b865f0d1a06441c68117065a) (ReplayFast.packedGroup 6 0x29546c48d9b0a3a05cc1308d8103ca345c65484b30c32082410a8ce494ab04b4072802100560f941dc8aaf0d2d0cbe3098045065e1114010837d06ee0dfc03b8dad1b4236ac1ec847f1b62339c226812d1b5e14740b982611b06079468d86e7098a035465589fb816212cc10a875492c70cac01583e500261a5c1dc4613865e11bc1be837706fe0e3c1ec83d112c62cbc6d08dab1b620d3423f832b01ca11342678daf1b2a3bbc309496386fe0df4197838f07a20f64237837706a22cc45968b390656039423f844d099e0d2c57f8b2b03922cd4309c3e508a2258a1c7cdad06a22cca197c37d06ee0dfc197861306a20e3c59983d116610e3e1bf837706fa0cbc309802113f60f641e88da31b6e04b41b3838f1b2e03846da49fb86fe0ddc1be832f0c2636946d9836707aa29541c78d990c7f04b401083bb81c236e2197c37d06ee0dfc072832f1b4a36b41b4836706a20ff41c2838f1666366401583e5154d0cbe072837d06ee0f641dd863f06a20d2c59c8b2d166a2cac267836708a20f941c2832f077118fe5978da11b620d341b483671b5e36541fe838508a20f94197863e87770f64072802106fa0ddc1dd8da113f636c21ddc3d901ca0ddc1bf8da71ab6133c07283e507760ee448490309b4f0d2c1ec80e500420ddc6c98d9f13f70da409683fd0c7e1a5c30285e713f5356e0158da906d20d9c1f283fd070a2a9e55383b6865f0cbc3484a559b5229546de4aaf8c0a179c082808100952ab61a58d988c2736b46d08a551b550eee1a58db91b4e366c52a836706d200ac6da838507fa03941f28aa707750cbe33b832e85b70454309872484570a44115838a82bf04d416d815e8fab085452c46ab842a41520e7c0db038e134407186ab0b96073c3ea4a8b85ee0c8a52fc42f1eed292612a887c856704d41594173899e03940b94185828a0f1c20440c1837e05ea05dc0bb030a0302523c7e507461f5a15bc587056d28de2e38320942b152477f49ff85ee27b24fec5c5144d049616c8124854b0a942878532938339641b88e48929f143c141491d9e5a130a477c9ff03a5230e0dd81bd0e591e963d28b7d02ae2eba264c8c3124627f425b85a90b2e0e8426489d90b3e066c0d188ef0416083c52482cb064605ec16948ef955e230c1be894e9187230c54548d3851a0bfa464c0b10fa1230e0e88351123a248c1a58a5f0b52165c21888c309860ec2461c01f015627f43e88aae914310c406583b0911b0f94818463f899e0eea29fc14501f9099e83281f4824b0a3c11b853f09d6049431f82668c8f171c26141258c8e1964092487789f2111a212c1bf011205f21cac1c31fb90d761ca842b084e232421488c3084a0cfc559834106ba0efc1ec86a1881605260a48ec6884b0e542158427119210a41b088c287e3040c3eb4395872a1a84214842507e20e541d089c11f6e0d6c2238e7111ae16fc1ca842913820fc421283a11f6e0d6c2238e7111ae170c27f835c8f03070c18f4425884a109c21488d2884b1a841ca43f1884a109c1d083950b2616541ae84db08520fc4469442586ba136c1ca85911382403c20589e9033a0d7427d84dd0b2610a43a488db102a21dc450841905c62854523823705fa223418e828287e30ce41f8839c872b0e5419c83a1072a0d741ea8a78872b0d7421384290742234c4e0839511b613ec2a389791f6a0d6c223842506760e72212c42906ba0e5446d842711a627042a3819f07aa102a1cac4291382109c469835d07420e541ea8d5a872b10a44e08a370f02235c2448e71084e234c1ae842506b60e5447788ab088d1e0621488d707521e0404e8489084e234c1ae83a1073a167455683d5083227a440a4e7188520e8425383a90f020cec5584de39566111c1ad840c946f0e8475d49c187b20d72496c14b0aa60b22447c2971f191c0619c8a788d430e842ca8593111d0d76738870107421a84496833d078e0f1400d897906ba0284310492d878e0f141e889791bc60e741ae8a768d430e8473886a10e0224b44e0835312422a74546833d0676262c55983db1ab6102c1ae8ec6938310a41a68a63153a265434886770d36177c1fa89c10a4207a451b4e7188561a843808429118639c476783bf06c20cfc5598921153a101c54683db13153b3e738842b0852230c38086a1077e0d841a0833f1566248454e8a8d13160f6c20580711d8f051400d4e718e0210ac21488c3069a0d861df87231fde0fac2cd8515033a3a542238361081d29e61f583e9034a168c1ce4701884e10ac464842911a60e8453c909b073a069404e87010f0e164c1d484c111b90fc60d283f09bc70e5c1cc859d1f49356e20384090b3a3eca636c14b1ea12ace2a5854f088d2ac604e839c954f242419844c78b7e131a550c06901151a86496851d0d4212c42258a170d3a1aec2364a77814a006a501c70714ee285a4c7ca8713291a8649684290a3a0fd434c85cd0e0e299c350834d124d1a8649684290a3a0fd434c868f132a2a8435083d7131e179c0968a0300a129e621584270852234c19c88c894b7003c0414a238d3a1aea50bc42914b5280e05b8a02932b109c21484cf076924b653c892d1446265450b8aa7151b10a409683f7147e2a1e347869894f32aec511899514f22a9c50bc3d1142d29e61a68a6d0e0e242451f4a778d3a19e2537c12d07ed)) (q (ReplayFast.packedGroup 6 0x35e06b891106e6248c4a388f106da22841a5892914d23ce42188abf0896147448c8a068fbb179422d4431925210bc21683d503a22a8c49a812d07ca1f7206bc42d0862035c1b149119246244453f84b313e12446499891106a20db2499c36d12660d2c5284933924629fc2248932928f16a42cb84c2926700ac491803712652516014802b079d24ce23389198d7a179422d81d0921b00ac4df436d86da0de41b98a7286db29fc1b68a9491e323c44ab837514fd23c61bf8373128d035e220842d086241247758365002a3bdc47880d706fe25144ad894d089a004449140d78822255c06b80ff07c123c6208819b03460f7c0bc88f113222a8c4ab8a6907ca055448c48f1885e0de41bf8945129624cc4a6835107ca2434478464d8d1a19327accf0b1f81061e14c84eb0912061a4dfc3e5025a03941fb86990b9a1a3c4df49cd89a211342ad847309ea1b5431180db13993d46130812b02e5296652c811f07d53cfe7668c6c8a0f16cc2448506911f16d4447403f877e0faa01dc03f00753b760408edc9e7b382c1b98e1e9e630da423d857a9e5f021c74a4a5987d228cc288824a8003000400581088907120c52c4f258b6612247e84ef18b4616542964eef85f605fa4d2d0630c8111b625b80b700a2179c35f846b88da10cc235445b803e269222bc45708b522c61e484dd01f90ade33586670c96196415b46b18bae0eec35888b09b8f22d443e4d9585e204422fcceb505f9151e0d08d94882f16cc2fc42398b6a105a089c5470225046608c823892fb050c6e3488b837a222a029c14500a50d7e251835e86bb0d744be491386ba244a547c35d151d2a261ae8a88945b0d74516494986ba2522549c35d15252a0e1ae8a82952f0d7454b4a5386ba294a0c3c5b5030d17e611685f88b1f163c558488f8376223a376c5130dd9029605291289ddb0a448114ed39d4e3bc2767c09d0c41290e1ae8a429d8f0aa46c44e7183823e02735c5951f1512ee10f8595032e0c9220bc2d50975057620b815c856f0adc1394d5b858a064c6ad82c69b8f08fc166493189fa24c26e1c171154136de015845520b9142e28584608f4b1e947984db38c9643026d7cbd91c22055462c4dab8b763bb2395c3a907461caa6d4c4f91eb9369e15489fe9b4b170c79f4da38b8614aa6d0ce9b1de5367e28782848a7314ec29c86ac9b373abc5034d99815a0e5a6bfc5c1206d1976845865c95171704545423d89aa08f2543cd7f1b86371c78483e501d2135454383b89b2f31b421146498db219220aec1b7026e05726cac1a30b5918f6298887c847b03a4157823d0c7a3bca6c9c13f05890ef62148427077936262e283209b07166c2c8852e8c8311543204ce785da339a6c0c5a30441356e2c883229a3b171c79f4d17833a06540bd4ce79cf23cea54fca9f0df603dc75a4ce588862472655cc851b76096c7354ca99eb23f7c2b44c3d85e23cf261dc147222930de861909296572cac1914b3587e6239a50fcfbf2192287a3fbc74104521fda599c0fb1d7d2cc60cb85950445287e2eb822090c7218c50f8291051a21ba4fdc11f13f50d7e050835e89ef13dc2234b2f85ea3c42152c5c505491f163e982d90f891d3e3ab874f0e41287e3db828b0f9d229643d88e7112223a409288a490670a3441949b39cea4442443c5c1143d218e43187c1052e221a0fac21508e626cc00481f4965b085460b48d391a61c82201c4030845063e0c784228d8711143614b2b832e089257fc09d012e0d9a1e5c33f023e0fb41e58446955f164c8574aad894202b2535c59314d5273615789cd03ed0d7e1af8620954f359428e8d6894c316f42bc89318b3624c252ac09b044927ee28683ec8a0f0ea428345198a32421a464c55105991b0e0fe86e68c6b0b6411b8ed31ffa3ef2309ca612061120e3128635046110f600e88c88777265c7538364871f293c33c433580da0e4c1b2432f871e0cbc1bf8335187e30f422483bb187600441ec8c4087770cbc1bf83d118790cd61c7837f07be0f6c6de8db9089a00441eb8db280230f9422883270a3a133c309801100160cd433c85cd0cee1b2435a86ad090613ba1c7c32f06fe0e3c1a58c3707b636621c7c37d06fe0cbc6d683db18710cbe1be838f065e36bc1a58d9a865f0dfc1bb837d065e0e3c1dd80e50656016c0108449087a0d441a58b2b155e364c096851d00e605cc6728261039236040f28d171952114c014863f842a23ba21ec44906fe0ddc1be832f071e0eec01080771b5a36846ca83d900e601b41a68db119ce2cbc28e812d02e609846c181e51a36131406a8cab043e27ea1ddc3bb07a22ab46d643bb9b2e0d2c6d5438f80420df41c783d1077610f431f8dab06a22a9c598463f81ca184e2678451089a0f9428e83b90d221a3c35b86c2887b36d403c8daf06a22cd21ddc38f07a20f641be8db11b6e01e41a88b38871f0df41bf8dad077636f41ea838f087a36ca1ddc37f06fa0e3c1bf863e865f00841be837f0c260cbc1e883d51b5a36f4096834b07763662197c32f14aa2bfc1a58d9695ff0cbc52a8613004236d4553c8c91a392956309837f154e10f203cc12d01ca0cac0108078887b04b4072832b00420d2c557807980560f9452a843d086e0cd433e86050bce004c082807900952abe6cc83d91b3d2a9e309812d004211343b584cf0696) (ReplayFast.packedGroup 6 0x14545204f5b861606b232dc4491eb513062df84c10b3a196a7adc45312d93d4622083489e730dbc5f34f37803e3d42791c12d204d32c61a0801a8dd700ac0148cb08a031bac280443b889610ea453c8df119a229c7bf88549def04943df496d92da0142768d00b1ec118263048b209a472eac1978d22957f04bc0988ada90e3144c141451790e2145a542cabf10f5224e289828690670a344494295852a0a6c43047a183822a12147c7a1051e0a6c419428f851e1eaa756c481088d3a5e1e183ea9d230f142114d198f4e44ac42a4c378b6223a2599c2cd0a9a1542595c069073d29365998ec4885b0c2c0d7842d14992b062cd8ac08a57225c29547a39e6e14b428781e2851f0a3c3d14ac18902144a55fc7e502062062551c55320d92a5623084468937126c50849f3802a27ca540c103223d29fe0cc81ab01a116b62d684fe94e706fc0bc4a218b360afc14345a9899216a22b6c56d144129a606680c50359299628981ae94bf16f42d2421b84360a1a52ccecd14b1294607e801a923321b448c87cc949b15342234a4b94be14542234a458f6a0a544304a41867e11822a8c551088d28f649e8b5e947302c40284a2f826204bc575487190e204bc5604a2997aa2f2c1b98bd0944315cc0d7451790e22b22289c5170a26111a4c4c9890e5928760a4840c895312a42528a1190ee4082507c47b035d282e1ec8530940b147409687e693f3149c29481ae93e7006409349f197a614745eb499981fa3cca2bfc57f02d6059c4cc49cf8262273a4ecc9d90a46148471349e38b3216ac26149e1863e0c840cb8f6a93bf41a480f49d99b9e14746e549d788c2150a4e8c9d117b12756778901e93a302d40588b50939f04bc56f434f869e2cea4dfc29d21ad26de2de85789363067c0cb817a9333049c0d6499188a632c247fc0ef11fd25ee122844692ef1704595496b873e0ec24adc02908a625ea4abc4c903c52536077801a929715642af8d46928f35646a48c9b12123462411ce531caa12cc6b147a190fa208c3d04205847e081400d494580e206b24a0c1a1033205e249fcab3080d24ee0ab855f100524d60a2853f1d6e06947ae49338882081a497c55f0aba3972494d00f0e1d248e74a83ea920f0c9c1958d4c91ff165c12548fb956610322c2c6fb0b0a3b5a472c3e501ca133c4b985de91b303f48054203828e050c00d403d8406051c7ad4039807a00e40d648c78056231a468c44b1d2d231e095801f009d01be03781ac9157070409f82ed02ed20a61b3836508f6102a01dc14b05960b242eb8fa118d900de01b803a88af00dc22b463f806e236230bc037186d174601b89b08b5b00dc45545a9806e25da2d2c0371331167e01b89b68b2f00dc7b7457f806e3ab207ac03701e9151601b8f928a5f00dc7b84035806e00d2265c0370a89132601b8f22885f00dc2bf442d806e3b420e8c037099506be01b85ac835b00dc0d7419b806e059426540d7889613cc7d184688023112c008403781ae07ac01b85970b4a2344299887c81af035c21780371169035e2d280d70b2e24bc297803710f9035e06b84c907b2066c0e88a0b124623fc4a280370a3a174422d419b8b52165c261859f085a06b42d481e5044a00dc2cb819b0416082406883230c5d167e0d685a903ca08944638923006e165c10a859f098624a425988288b3f07944638215124607444a2836d20a910c607283ce885b074449180370b52165c47d84c313be12cc09687b6879f0ca40e380610c7d06a626785fe834713341264037834600dc0f288c6806f068c1e7803703d623fa01bc3cf03a2071c00f8029125e282c216842f0862278c76b89f9099e06a40e880e50656083c104893b140a2744491805d089211cc01b8e90879f07340d685a9044a24bc0d485970b4a130c29580d70992165c217842d218e289c17b8422870f23942ef41a98352035c26483d9124616a42cb842f0b4a282c55f84c30a561f0a0d4c1d104c60e1c4a0820b13ae0724216842f13b206a476b81d104c60e1c4a08a4501ca133c1958923089600dc1e786170b3e241c00f8945002601845328a408b3f07ac0d14387885a10bc0d189d903523b5c0e88263148a0394267832b1246112c01b8021070e275c0e4805d079e18542ea894503d6241a1e7c47314950e1e216842f034627640d48ed703a200841318a4501ca133c1958923089600dc7f88a4100be07940f588c71496241c0e3802913e506a62188a1104c625aa0d1c3cf034628f40d48a2104c60742142c05d039200a449941a9879e248c10489d514720f3c0d18a3d089600dc216842f0862283c76b8a2f099e0cac2ff86b5150211a20d1c3cf0862283c26e85a503520e1c0e682850492035c2648597034615d429988d48347167c0d182cb1fe2082c5148a3906ee24fa218c43104ae0742218c0d70992074412d843107b22932218c1d108620f3c12d892f147910c60f581d1086224be06b83d9099110c6491825b046a24bc0f289cf1416083c4ad80b10412278421882150966120a499cf970fa91f0e25990ec879f248c0e8826104ba1f0c1c388c7079e2934107895b14162afc21e81e7125d1f0e14485a5035207341428597033614cc3e1490987ca177c484902a92330a344424911809e23c650981048bbf0f942ef48a1825a3c72218ca1d04b62afa1b6c7dd0c3d))) (q (q (ReplayFast.packedGroup 6 0x9044f5513387922662898c15702b22e127eec70f00e63f72509ca13009d44be3c5876f0ebd0f2637383c922591bd637386f5225b3ccc10f4d8b843a3ea261ccc3918b2385c12d8d8a8edf1e343b381250edd44a612d8d8c97db358c5f680b116c93f0e078811082b718bc0ad81329da33f947688fc2a24f21b4117887aa23f044475980ed05894476088913b01d603b4534510fa21e23a26d8c1e504d130e688e8c3904c636c288ec25704b231f24f5c9eb1eb5446628991169ddf108477751179d6604440758286912723cc44982aa9333087c0cf81a5133144560cf9043832e05da6c0cd81208512a625482209da3043c768511190760b32134c2210dce087c2d1859d1e6603bc13450999e66088a821c6e7043e06948218f328f9714ac15547c58f8a0b4416f87ca919702841cf478991961dfc1d1878894ef1e341d488e88143028453b50958cfa177a76bced70df541b62ca8460895b1f1c1f6405380a6091a22bc457095922267e2888909c23f9a7adce93050d3b0e2ce906c94973b0c4f447b39eb6425416f82d111511ec62c98a4a85ab1ec43dd82d50f653d6e84c886c9497166c2d18a4a8a8309242a0863e90133d6c40446cb8d961902404c81d05b220227adc2e305ae22a21d3c8190e7e0e9c40947c78b36168c2d38a4a8f7f3d6c12546358f7e1f7c3f487c70c6a1f8a393c72710f544363c591058102206a87ec47b1dc142d6559840e9e3700a42298f1a9abf14842918c0099c70d6c289423d9a4a357c6718d7104a208f25e3cd27167602c45e34c35a16a098412a8c34a16b318c1298d908a5f14bc85a90aca1c7150c2bc49d193a202d405b8aca80df2ebc69e80b3162d01ae035806ea15b14bc85645d181de17427b7c35f1edd43862eb82108153005c05480f2932311444c8507ba0f637fc2ae8df69eef16d47bb447d858611f286fcd471a8a15646a04b2b80c62caa562cac3042a2b1286ecaf9042a2c3a848d0910ee94076039901c8e8b085430c41338e8a04cc39e4efb9df62a6286dc01d1ee9434e86d90dd21a61f3286ec29b052e22e242ccfe715722162619c25904c630ca86dc87d10da0a743da50d385321f9a4aac26312a943362cd8460806f043c0b280370035432e1e389e8a18b067c0214f1b9e36119a861c4fb088d028e25080a2a16b080422350b19546108a857c4a11f8125562ad89549bb70dfc5e64abf9bb637ac1b98de690bf0ddc6ed47b9968204b46244555957e1ee223ec47d0aa912ae1a0804283c3217c0f08d2c844f12c423540a78956029c11350ad9ece111a854cfbd11d5284e5098106a14f06ec22c50a581ee0b2a850d00f1d9a24b2393c3a90ebd0c6622c83190e4e239a84cc86705aa21fa2f4c55f0bd141268079048a12b226416c88baa1270f944d248cb8752232a848c78d05aa1dba4ebc93713ad3e2e0a48f8a9c9b0e8c43a4e3d9c9a33fc71e823d1b59423e4cb839a986f067461b508d8292103a845cab3081542262588d749583168c5605087965e022a840c20b043d41fe2c98320a0eb09342a085d09f7330846a3825b1a2903ce0798fb8a0db29042a15065893a1182831c14120c511e623c8876a0c71074539505585ea05fa690ca0f06c50b066168d7b04b6348215ec2bd049a0b041084f5b81ee03cc7ad8248a0a3283c1b4504993d20bf2296c5bd0a59283e23b8a0e942311dc2538a10a087090c1434edfa1923b7a4d1c87b13461d7a61ec1bf18792f965f28e54a08313f4298447988fa11e44fc50378d663f8a5f2ce3d06ee2fb25d9c37d06de2f921b8d03717660dc45de4bb386fa0dbc5d95037976a355c1bb8d6686e30dc46ae502b93120ea48764a65861a299263bce1117da054c63b501d943e407276fcedf035d153e864836706ca153c4fc50239fc2175a80ec997125a1c3a804c5a30b3a13944bc493f878a24fa800c1ff00353fc664e8d4b1a3624246b046b38d6634cc28e8d369fdf25e41ce4fed9e160892051c0a31f513fae2898f529e4b404c7a94c37832a05da4e6c259139908ae0dd822a8937127424d454b88263c9204fc5b7186d00f604f803c80a7152c0294fdf80ae006a264c1cd099123be0e388ee85b70c1416d422b892e08aa40ac81b102a0fcc3ce4fdd803625ee0a1897a9daf2ae476b4fd1994a354c2ef8d6e950306cc540480d9fa2203416f82e10ffd3f5674982829fa7103c1e8840c87e30fc4409480d90da0b8c4064fd1903a22ec16e887e9f9b1fa47dec3f311b523ee20783d111f53bde10490ca92331ed43f387c71dee1fa2148c91905221ed414587be85230a4414b886092f725ec1654fb981ee06b27dbc02908a641726eec3771bb9266e7db899b10da0b5c44c499b93360b744334fb7901a266c4044fb5900a206a7d9c2a905f9201640e8805024a20227d8c21509053e9e42b882f10aa209c09288369f4b16c427585249f3b2acc272497b840225ec1644db79d2a0fb2672cd411c062d5465a8db719dd13de2df89e3202633944ea84cb09ed3e4e79681ae831708540c540cf853a4242063c0cf018e06b2525ca4b035d3e3644b87ee8af716fc2bd4f8b80e20d927c0c33b1bc53dfe2ce857a9eef414418b44c981be13227abd0a11e59158e2da85631eae3faa7bac44b12b53dc61868e93003606b407b82869edf00541a44e97823e3a5a7b5c4471483) (ReplayFast.packedGroup 6 0x121c2418cf519ee2c142598f74890f0ebc65f8cc3181212cc12d887a890708543ea84830c5212cc24386c918ce38e4718825b0c0d035e7198d9d1c7631a471b84cf04b6035a0e5c81d065e072c510803104ce172c07480e31829172e19389630b962c343498b109443072c4eb87d112c603a466649d795ea2bdc0088afa92c70c9c015907c903b20745878c1900f2342240ec1c904ce20746678af912c63352133c2150062099a0e7c1cf0d2525f62408f8d1b2d0b061608ad2903b30340728cce8c2700740108ada8ae711342248d7a8adb007400f8b8916f22e2c7db8b7a879f00a41e742c197322fec5d28fb717f90afe155826d03ca082480c82cf01aa0e848268fe5075e02ac1d6834b22c2440416082fd0b920ab45108ef712fa0afc88d801b091e02b461d81631dc60ff422790ed0ada0f443098b21177200742b9461384e20e3476d865f1f9a122440e4573964235cc6bb8c2b0c16353a2b6c6130ae600742b64573964e2c8c58c8b2500222c7a2b6c565009a177431185cd1d323f440ea903d191d0b06155904d03ca0ebc17982c10b2615cc8988286858303541a581e5058215dc79589d68583044c17980d504e20aac8b0834b075a08240f283d1233a0aac13680d50742413414480ab0ada348413d8dc716262eac86082c10aca00747eb8a0c8adb104480c82cf15820a1c2b68235091e36aa8cec2ab01aa45840f2820920323e6e1d790c69b570ebc8768dc7114e0e3418c8dab0cd614747cd5111838626ac1d782eb2016150407e50cd88a6075285ad1110555338e6718ac0a103166c13d8f2b1ded400e86685878b2a16742bc45258b0e1492416c9b3105924ce28c9003069124b649689332169239e72a8e53107f3edc66345738ae620fa344c68911cd151e0f29080880b0e4403884050a8d466e2a489b6a333397c5fb837f1cc5465e020801a9ee344047b85195881e16748a8519380e20d9a202c40506d117be2f78104a207440c40c519196ee098c5754f958b323e528c7c2631af9446e88d900aa31b402c0c050e38fde43162c9859b1ef60f742bc4f1f8342067c0798e848bf3403c2fc470d88961c32726ce4d10f52a56436887f104e3c7c3ff460d8c1a014246ec59d1529230e20a88dc8eeb230c87181b90ee942360d280fd0141325664a8ca5194e27346474cdf9a8235dc6ba8d1f139a337a2e8c40f218a4232216c42d0ba100ee01d8422a31716fc41884c29f9b10647e650e391861f32866c579219a438a8c4cbf118f6054c70a5187833e3ae28c2c019078636da52cca3314b1460e0eb8fbe97572df45df825b175543066538c0504b63252778cc2b1a3e096c6bb48af90521022442c167022119364208899110a22bc45690c10c9a3dca3d1cef11ff617140cb82230f4546060c783e0a16342c417e517f845234628b1c73f08321e320f1c4c903c541b66898d2704ae307a7c2c01912f6081a2d8c59320d915862d8856094a33e1452851299d6e205a470c2df10ad205e470881d0826205a309cbbf158e2eec5d88bb7099e184a3c3c78708261e32711cc5d2252388a8a8c1af08c22aca70cc6b30ffa21f26c6cd8d1c32380c4848cb4a11f45440454f9d821e10ba14ec29d10f93a462118e911f392fb65f6908f22c545f6415822910e5225e44b8532a2cf01b47f75165847e45920cdc1a1033521662eb885897670de45d945158a2a459a78ac2ed1e29432e20e90ca987b022461e488785de221a0e7c25b039d258e267896291f72acc47d4fb789663eda01dc5530075066e0c9819a850b00741424f3180d23cc22b1c2df0ac53dae1e08f6a96630c84598831ea2f703ec2718f32a2f303ec00d417d9f0a05f2852c10f003536be12590a5049131de6d78c76a11f02dc05a8ad2851f0a3c839822d0eb5029e84780a695c704bc0988ae2a2ef092c12480f71e2d45d60eb86f89e673ccc78582228edb08b43b6442f839a037c21748df9fb61ea435947c78b261f1a40dc81b082a237a8b4d1691db5453e8a785210a46396a090c05703ba0484052516d9d8a371a256cdb71d2a12b23fec7fd22d943a643e8c35986a43a28b9c24b12f609228b8cdf90a3a37d28b7cd271a6e096468947fd8ffa30c412e8d468ffb097c1308c20853b1ff414e8794a2db349c69b8263183d45ae0798246a2d32014470c41911c1459e19f83e8a1f716141f043978676129c1cb4e8f833e445487d4d979b2e0bf24fac9f5044626c404547f1845e1fc2589cb19163e2bbc4848b12918b384c28e8e168f0702844bc86208efb1df41f98fe28efb1df41d483a511891df63c183a30ef9051e7b38e8f0326067c0a3827b00863dc28b2ce7b003544c637d83e09b5f44c46d75163964202cc5dc5161869628ca465c34b11960ec274ece9d1775232675988c89b1707646c54fa983b23ea2309c3e50c2525ae1a5896aa2bf3ea40f148c982220bf407688c8a2bb350c28e8d46a2b703c44915159a042142a8abc51d11a10afe13d82bf035d4556050839ca2a7052485a514d83f644b2256c5930959452e68c8989045a43b28a3c9790761451688f877a907f0c742e44117822e20fa7a4c6e71e9244b289fcd5b059615341254e6ba1de3dc201bc169006d087e10f8e6b0441238620a88e08edf1dbc3c5513d9012371a037c9d100dd3cfe79f8248a26b39fc741804293d7)) (q (ReplayFast.packedGroup 6 0x34406b820b20323e441d780f5059616442ce90ad14821a9486340f581ae03444d9800703ca0224042820b084240648558f9100ee03d41f086fb01120ebc43d847d1c46435420c910e81eb26cc14480ab0822108c1e8840d01ea0aac75f8f9a81eb09c41d7883b081e21ec23e848306b60294295801b0b5e14fc18a82350cd6190c07a8264890711f41d78a4721aa223c887447d875e22da232c099013a3d4457f440d96a238546598c59081a384a210c1e5041640640448f91015615f480283d114c20aac75f8f9b133634f46a28c97162e350c6108e75081b04b432d40f5875e2a1206bc40d000e033406280d103ca0224105834b01ea1dec2108d45162e351c6a18c2101ae34e207ac0891572108c1f080f51e9e43c488082ab1d9a0674810850b16651086003834b075a03142a3820b011210341d080d100ee0794055842108ca339471084b31c3d11961d7848308324352210c3af0822108c1e88ab906c2120c86382a7107610841aa81cf033a1742210c271075e108454a887a88430a241c186850ce218ec326440d81a215f420d8007019a03140f2808504160eb41a58a611dd60aac5608e6a8397007c7ba40d1841e001e0038ed11fca03540e5840d08420342219c55d129635f215fcd750ab635da068c7a5081a3b4406a904d1fca07941d6834b07c2440421982bf03863b2c19180d10b2216c437782111fba119215fc1e5057d119640b88b2857f1dec10885d7057d10ce6108961162d10860f283ad069643840e7440d9da2035482681e51dfa15f41e8834b14c2440480183810b260aac143916513350e0669f8d451a72350c0088d468397001c76880d5209a3f940f281cb03863fec77e832301a226ac2c985910132402c10885d71d1e287419a83478b22164c1a583ef0b6225ec89e4335875e0d2c40b83ef1c3e1f0c71041cb800e07940e542bf8402004c76685851f0e3e841a38a328497165c23e81ae83970844768904d1fca03541d6834b0bae440412581cb039e1dec1f081ff22f2004a125c0d506963b448268fe50156072c0e783e1057e20ec206881718ba387c7018b551c42092c5ed42bf875e0aac8b08585050e168c52a90c6839f108c1e888fb1fa616c42cd9194839703541a5904d075e161c2be8a61200629541e8859300bf0fb486340138592166c41d904a800f03547f280131ec229cc8318335000e0f441a5805f177a2df45df8ac717762ec406bc573025a147400f8f1c80bf0e041bb8b1b1ab2309403c8d48800f004c17a8fe5002606fc53980d520c63d8419a8421012e1a2c0f28289075e02ac02f83d1069630f410489230396431c15383af218e146c05580d70ada001c83c40d789060ebc05580d7091221ec31a81cf20f22b440088ad8839f1f440968b8880bf3f9400981bf14e603548318f61066a108404b868b029a079414483af07a20d2c61e82091246431c15383af0156431c28d8483039e017c1bb848910f618d415f812d160e3ec457942bf98ca31bc638801118e9017e02f80830bd61adc29a82bf20f22be44688b76857f162c026405f80be017467d4013a09a3f9406a81e5075e082480c801303863fec151831d130e060417589ab2222402c2a083d107860f1c15f82c19b8e45a477842bf81560afc40b82c0857f0ebc8768dc722d232ac19a83770966391a125c0210fa1004e7f282bf054e092c0f280d51fca082480c82bf054e004c28d834b08662ef45be8ac717762ec42b9801f114110ce0f2820901aa3f9480c82bf054e004c1e8834b0866304466e8afd00f2336a219c1e501aa3f941049019057e0a9c00983d10696184c1c08573120e0eb40e4847300ba10cc6118d4d1aaa2c6464c8d51099e03942b28faa886701740e483810c260a9c28d81e5075e02ac2328433207a0ab47d985bd0a82348c589890912c6038c6144465980a327c03c8aee8867189435b862b0bca19ec01884550bbe01342348b6a870335bc6a98c2f00f22c92009c2890026092e1f0883b1d9a01f61e68ef6802708241d083d1075a0d2c41d902112fa0d54208851b015601f41c186810d0a190c33881cb002615b456a800795ae2b0c5628449000d072e5668ba117c22e4c7db8be2802720ec810897d04e20b3c1d780d7002642c424182350c761224436880f22161f3a009c0ab01ae0ebc2de82f31f1a106c2a0846f06ca016c0e5801314422e42009c26716f62e7c071801281af2e2c6018bff0c162b5a03ec83b204225f41aa827108220b3c05581cf01ae0bf48588423055a0ff403e8483049612242428381197632446618c091d7a28c478343819f6233d467b8f751609092e7198e3b18d2330471b83810656133c75e81c70896114c80a407d84e20ebc0558483049601f486a424b8a3610cc24484850916119422a824a88cb275c3e88c0b00f23332125c327038e099c00980dd0496133430a86ad0cf61adc2ef84651a0d120e1d78439a21e22ea009c031038e0c9c4b18013212a2c2a219c381103a114422a8cd287030e0434186f10d0a19c4237852b0b5e0c5445d853b0acd035e28d83af0aae16f41798f8d08361504237836500b6035a0e7c56d00422b845768ae515d2004457540d78156035c21c84330396073c197848708a6120c67a41cf9b3a38ec6348cc1039e38da0e5c45108aa32b45108cd281af02ac0e580d7065e) (ReplayFast.packedGroup 6 0x4314421857d15420f4c806902d047919c666b8d351a6e2734689461784be18f2217c20f041610ba2d7c3df2249126e10580330f52083c217d13b04a305a40b88f9d1efa44b2051d16f04a2097c01a4033814644ec043816902ca082c7ce84c50c9a1bf40f680330a8a03ac1d586168147404c051820f2276021c7b68f9d1eb60aac216c49b203d028e21787f901de082c107864d022205c40438889006e3db47f380a3085a2aac37d87f90af61ecc1c0442f81de082c1078111010e22242178f24885b404c3fc828901de08d4105820f0c9a03fc0888171010e222401b8fe70af629641268443054e02b421685af1b8e1ecc338467f84522132338c2650c8619ac3ba83150719199640787f10e79196e08882ab01d6070a326c65b2076193232dc3df1f9d19361ef90290c9a278c1ef830d061201641a889a11fb61ebc515464d9f06037a30cc599061a169c184871285ff037c185830d061e0c2417f862f0c3208544ee89d313b612cc11b889b0452246a30cc30d06120c3c17f80df0c9a08dc4808a1b1432112425986188c9b0c2c187830910721d2c41a4635a0f6373c6e485591b9918a621b843512cd165e2cb8bd08c2b39bc506461183f608742d18f528c1721ec1d7875e8ba304fc44482c48b9703b4442459f825a05ca2cbc3d1179d161e0778d951f8914fe0088de48a03140429f456d81e609f44a2801a8acf080c78b453f9bd6217c5e6417d85ea0704852808702f914ee7a386ce8a5b133c27944c18f620fa2197c1310a4611b20cdc5211e6d041e0ab810682c3143c296403582c2083c01a41619b7e066c6c3832f178a34946e084b309823644189820b0a761fe479389d5058e148c43e8161118114ee0cd8d870982364469283131b8221bc12e8c4107b636f42be855f117d130651b831f1b120c840ca8593050641ca197c32f1b81066e0f58b391b8236fc22481e51a4a32bc25984530052186438582150d7a33a42f2820b121e2f1201acdc1065e2f12019cfbb0066066c0b48034890f07ac003447188e611c467e445988e611c467c441f986643ac62942f985f6159c29d841f0696130429f83d913620f5468b8f7b07da13f427d808900ee43b44c483a905f2434c1c6888b0cde17dc54c8f5d1a31107e17d853f0a76159c1ec89b107aa345c7bd83ed09fa13ec1e68089083e0d4c260839d05f2434c7ae81eb090d107e29d856707aa107c17d853f07b2345c7bd83ed09fa3e541e6808900ee0e842b68ed91e62265c26585c113ea1d3c3ba90d321da262468c838d1df611622b6c5670a760bec29f83d913620f340448f7912d5159e29f8eee8a833c2c87c453f87be14ee17d88428a3f161c7bc45199eb60aaa243c3b10f121d3c69644858eea02f2241cff9230a32c2232d0ef055511566c185768843001c1868fcf0555103e298851e83530cac0d4440da13a14621c5c38b0cde17dc3469061017907de23981f684cf115413343cd8b2a3dfa1c1c2f712ed096e469862e841b06bc13d863e8367096c7b2407d833e4232003c07d01aa022403e80d502be01f400383db10760f341eb811101da102c40b8eb3054e3ffc28d81b305921dec4168e211a82387c23586b503ca082c3118e99196a07d467741b3841a06ca1a3c83b07990cd60268675140d01f603e800701123f948268334850f0efc40b407d800e057c88e8fbb20b23ffc7f2904d00fa079410881111d6603c480e8287125a0f6c1a590e30026205c3bd8d8c80fb057c003911d1ffe20ec7f283db1d6601f2143c09b14aa43447f6415f82be03540af80070706079476881111d660d1c4c390c5050d0d1e1088ed101e240748268fe507b60d2c0c288171b1a0d1c77c80130ef50e0e0af904d1fca001c19a81e50706261c155911707b642021c1c00702be3f948268335041236c408881e5059e0e0c15182eb0302267c1ed80f1209a1bbc40b83a1075e0d2c1f590ed114e199448c43838556232488c43358b3e43d404b90a4850f445c15541c395820a1a0afc335041e001c1d780ab010a02247c881111d6603c40f2820b0706070c77e8323133e164c8c283db115e205c0af8cde870736c41a98eb31f7642ac15591170a3224cc8628ce30846205c7cd8cde866b001c044911c85831afc31c8232839f12dc84441cb935a0d4a0d9d0b505f9063e2ce8fd281eb09dc3df40d79cc601e464440d191862062003c0d1000e079406b82a303860c8c2c885931dfa3fec044820b01ea3e4485580d9059626ac04c900b03660d4c8c2834908ca110c7e9818f1b5e0b020d9d00b1f220ebc0558353230a11947e9818f102e057e876910901f2239c67f40f9896e43ca07ac0850112070c191859514aa16442c98efd01ea03e41d6834b1ff244f455c8d5b1dd6108c87d40f99a8a2c5c6a18c210ae6007c1a5915d025a3c7469c40f5810a022407a83ad06963fe40af819d22023d3c7c580f92301057e165913c829312cc5b740f5818a0e84042808900ee0eb41a58ff91a3203d40ce91010292108c19a40f59b8e0b2c8b580f51c463b6c402891908323ef207ac411039e0d541c1867f0d0a1a1c3088f730fae204c467889f0366057a06bc0d71f22034400381e5015602241058421081a1dec07a8d3d192e2c5c6a38d43184239d40e5440d9572228c16282cb0b2216748568423148243ea07ac00703ca))))) (q (q (q (ReplayFast.packedGroup 6 0xf4472780e507b2396c1a68e2f07ca263436a8773001f083c70940038ce20ddc34183d900060f6c1e8835106962ba45b58b7516ba03941f2898d0daa1dcc1078b5680070f6c33883770d060f64007800307a20d2c63f8c6707ca05cc61f835914b207da1acc1e5185a302c1058b2d210507de2988c4f02621f820b9c34b18ce00ac1e88c7f07ca19c447c86910cee0cc41ac817280cf1c8c033417387a231fc1a58c6711f21a5c316820b182e083c0fb82af18bd019e1f48ebf12460fac74b85930b36019403381951e6616a2007c3770d060d2c1e8801f07b2003c7188e39025a1134267868502e61a5436d877309e91a1613184f5841e3812007c3d107b21a04732800f04c6083c70d400f8056003c0d1c7dd0c55003e1ec83d10d023994226802b08b6178c36486010dc6003c06e80e31b6a083c1058e1b1a0e156c0fb84f5055a068a341c35107a20f6c1a58ad517ee2e245f08681803e03941f2812d131a177448a46718ce22f9c1bf8e4707b619c45f3837f1c8e1a0c71f8c7106a22d841e8834b1c8a01e471546718d0638fc3388c7107b6391c1ef8e4b0ab20f5c7228a7b00660d441a58b611c560f943408131090e377a340c7e90fbe3cac1f446718d0638fc34086711c8e0d441a58b61025a1a14725855905f21fa2342c6871c5519c61ec83d102ea392c72286711c151a0634086831c7e0d445b0834b1c561a14725868787aa243472246859c8e139c1078e0b0afa098c49d468386f2391c1ed8c7107420afc1b783791c8e1a061ec8e4b07a23914338820f1c1519c607284cf04c61dcc36a86db0d1e180c1dc86e307ca2d841a68e2a857f0afc1be8f38857f0afc5f7465b930a23fa30ac443127d0bbe1778a148be7064c78f45e9839a037c2df8f928a8f235444943c7878e24d215ec2cf228903de07b82bc868b3cbc4de43338d960cca120c2011f0e09042898344827b04f47f24345a1ee111c1a290ee8a8b1fe42df857709f6247224dc67508b511c61b4916706c5116604d8fec886725e4767442f81363d721eecf0520d2120216ac00305aa2bb2168c52302623c72001cc31191610bc5c68c8d089212cc00180b718fa0d2c63589590d6a1ae42e686c50416223460d8c8108e60f442468c870abe083c6314003991610bc5c68c8d08b2000c635834b18fa0cbc629820b03ca10ca001c3dd096611243e8895900061ad435f820b041e188c31c8c1b18c61d8411982d103ed11666458c8d09661124022899308b231f41a58c6b08a225b4098800718a51166645832f18a6264c02280068867306c7db8c0e885f322c646843d18d60df41a58c7c87bb0b545768c8d18620f745c68c8b098a10f41a58c6a87bb3234645844905aa2bb426283dd18ea12bc1a58c6b12b21ad42e6888d19020dcc1e88c8687bb32341d784af00d2322c26284490416022c1078c1b18c611cc1a583ab18d60d944ac841d0d7217a464343d3896e02d43bb42d59862079c6078c8d1916114c22484b308ce1ad43118e9903ea306c1058b8d06fa0d4463e40539d9a3cfc6368052857f0ddc71f42958f5a08a43994251a2fa1d8a11ec7c505a90756364870c8387067c0cb817882e30c7c557832082d3437c21982be82cb07ac78841479232028e14a8832806f079478840338c9a01dc107820b0066028c763814707b60f7c1eb857d02e244ec0b28169010e2cbc7be80371112364c2a2828912460d4c8a590ed1a32371c4c483a1012224640dc80bd082e17cc45488db1b6622520a3c2a31e224164759814682e336c45984147854641fc7ea40a381460794019820b041e051c3d485471d4e36c46c086e70442417c128819f07ba3a1c27c8eb706d6196a0a3c0a303ca08f40a38d79194a0f6c1ef83d71aea35f46b7855d0a3a112c26788d11f4613ba0a3c23d01460794105820f0c9a051c651817104da10bc04380371aa226941eb83e51ad905c6051820b047a083c0b84147847a028c105820f028e05c6155913b0ba221143d9414783d60794105820f0c9a09b4153842f02e205a40438f7d214a00dc87780a10046051c0e3845303aa116430d8b1907a6070a0a3ce93194211c40a38f5b192a43144494471888a1c441b4837319351166326820f041610bc043803704da11240e38453141a186c0e18147099a138c48383d30d5a11cc66d442fa22e43148a241c3841605c40b280871d26070c1eb882887a70c9c196820b0892083c7598087028e133422284e30e221374356836908b20044238414784f209ec548814711ba3f9a11ec0a303d60794105820f1a8a350c64b8b17089208f475983d304da22221e9cd4308a618541ef915c847b028c0f5820f162e079468a823d0556083c6a18c9708a635141368a0d1d321ad44bf8d3d07be0f5c1a58380847b083c6a181e5192e114c6a2820b19b2146c1ef8d4709a244ec3268171010e00dc6a08d391d820c9c2ff86d481470f7c217849b0066083c03b80a31a4e35146a3823d1a2a095489d81710afa35044a58763110221cc41583a90b763aaa11ec20b041e08f40778fc5049a1bb404390588147028c10783d310863aca1e9c0ef07a63f14126877b010e1bb21e9c20b041e08f67598165010e22247ce8f671fd5028e105820f0146364c88f40a3841e082c24d86710c9a028c3bd817102ca05a40438f9d1efa15140f640a38146) (q (ReplayFast.packedGroup 6 0x2c43c3402f87ae403c156802f17fe2ea435582150c3a189c77981f103e62fa402d846f06d100be07f801d016200b410a8d0f1a1a1cfc10a8419022e0f7c2578f751a2100b639a874d0e8e1d642b4866b0cde190c3078265046a2a8c0ae8750804b018410882f103ca3d2415681eb020200945758c19185e30345c582150d563a6c787402580c2084417982f105d607947a482ad03d60a240128927124a2c3c5928af921ba2b5c2298f0f0c4a186c0e9893d005a00bc5af814f016a0d2c5b4414f8e6a1d343ac8151029e17642b4402580c2079400f80251752324c67080b109c604b4688800902aa0f64686402580c2084417982f105d60b3c0f28f49051200945de8ca5034635bc1ea836d9afa0ca6014845b0a3a13420d1c1e5194a020e014805d0392007c19580e5133900960d18b9d01620ca40418027004a162c05889c51392007c1a584c5199604b408b83d3001206dc31d814f0bb10ca61958703199e05541e88cd0810701740e480830bd614d422d4083803e020c0aa8cd107a2333c2e7804c834700a41b6410199122dcc6bc8cd31a1e2ffc00f80290162071c10a805d0e6a1d1c3828f0f02023e5a030c30b03d60794107820b1e92138488f81a319122dcc7128d7919a6343c00f8029038e13d4550855d1c921494194806112720a8c6ad862b1d9a41dc2ea44f583ca334c6bc820b1a1e08541078e2503d62dcc24383d91cce055c0968792834707940f584e10416083c27a81a30546022c4d48065227d13d60f281eb09c2083c1058ab91e920c2c15680ab090e0f641ea85ed0c0a13d4303860c8863007c0148453086118365758c19181a3f6463946078c0e17bc86e8b7116da055c3f983ff16c517be00f812d00a218342f182150c0217ba303caf9198a3344667812d07fe055c3cd46059dd6228c0c990248bdf34346798d0902ae414a2f6cb25185e35146528d751ade16a600f802902ae04b422d80e511e1068e7a482ad154215742d48b25185e33846528d5d0052068c77945a995420ab429284f48abb1fe4847452582b623dc2b344f596b233cc65c8e0d1b421aaa270c20b1e92083c6c9813f1fce02247b3859b0b22167427087f90066111c745846106760d2c3c48c7b16d2359c096872086db0db435544ef8162138e014851d0932134633a88d080971574401400989a2012c004800b0bde020a268c5e30bc218042f68a5b0209122e8c38ef6855f02c405b8bf082a735140a98bbc8367156c157866103650fde72d84b31ad10d661ac815702a62ff21accbdf02aa38821abc45311dd05de0e08176866b04b458b42e5938e0b9215fc8f907ca1a4434d83f6852b390c72e837717e50a16015833484f32e2c63082d5190a15f40bf855d224107de05a878e833724c427e89b682e7044475980eb129d057e2c08524821701e470d40fb800a0dfc07d810b07b238d2085c00506fa03ec1bf834b07b2394a07dc00506fa0dfc0af810b01f605cc1a583db1ca505ce1bf837d02be042c07d83db1c69042e1be810b02e60d2c1a68b6682e738bc1a88b5c8217042c1bf8173069638d41e88e3082e70df41bf8e5307a2393a0afce5b069638e2085c0e5025a1dac195837d02160d2c70282091aa233d451c82850bc632fc30081e50dc609846ea410b81ca04b43b5832b1c2608246b28d0114720a142f18cc90c02079437182611bd103ee63c834b18cd001607d8bf7000a2f0c08583db07b22e24600905b089a057c5f0834d15aa007c09681f7091209e20afc0e911f2242434b8b9b0c0a1b8c0f38ad4821700145e1815f01f62fdc5fd837917de0d2c5f088f912121a3c5cd86d502e6300415f8ec0800b03ec5fb810b0912122c0cd8bfb000a0de4751419b87b60f645c48c0101ca133c13c8be107ca0ee434886770bbe2e6c0f281e717a6066c56a427997762e241a5834d17de131406a8ad5016e04b4397410b81f62fdc13c8be106960d345f78ad506f22fec1ed83d917123004096810b089a2f741048bbb174e12d405b847300a21b1c246427981f62fdc00283db07b22e2460080e5089a133c1f283b90d221a3c33b86d50bbe181c5cd82610529001607d800317f60de45f7800502e70f7c13c8b88800b2fdc1f2835115aa30041f080ef000a04c47598bd3149607944cb8b9b17761d945d34005899e0f940158173009e00141dc86910cee1a6c2ef8f0917360afe290829583ca2f4a0b9ca4f0bc503ee1eb83d107aa2e245fd8c0106f215642268bef06960d4456a801f025a07dc07d84e307ae2e2456a812d07aa30044a8817304c609841268ecd17ba2f4c0f2848705460bcc5dd8f59052a1f4a0b9c3d502e6296476682a71b8d05ce600817317a507de6008b891786416c0fb427987b20f548cc8351121a2b520afc4d109aa30041ea8bf6800719c41bb837300062fec10780030ce20dcc1b78e53069638d41a88b6f1e7a057c641801f025a1a0472f83d51cd211342ad826303ee36e452c858483ef038c268904482bf0dcc1b78e5306a22dbc1a58e3500560ddc5fd8aa907be00cc1eb8e691cbe11342ad84cf07ca07dc36a860709de097c28d815f22e107de2e6868f06620d5c1da41738a6240b2007c19d032a069407982791e2e091a001c67106de000c15f83d907a2396c1ed8e4f18f205cc5b3800f02170394131810b0ee505ce1b783db18f2) (ReplayFast.packedGroup 6 0x3dec1e685ed004602e41058aa10902111c22783970f1231ec7288ccb1c82340c00f80e5079d02e626280b9042205640e9870f074e00643c140b3829e13f41ef83d5098a01841ec8025226e0be40f5820f01720d4c26281eb03ca1e2419c80b2817331ec5b48d671caa02e45f8414f804a0f640f581e507aa0f7c27e814f02a61b9c3618f0b0412111c7bd834b08c1054e2a29137016502e60aa80b8829f44dc85f40b3829e431c5928ca51aea17b46b78029041e03940ae81551779018601281e508b20ebc1ec913703d607941ef83d509fa0aac75f814f00c20d2c8638b251ade24346a94061875e035410780b2804b0f640f581e50b2216743fc80250ad6018452a8ef912623b0c1ea83df0167431c2f640618b3a07942cd80250a8611842b587f907b207ac1ea83df06760d2c3c48c7b16d239446658e150b52395201dc2a9002607ac0f2877b1f66351471081830e42409c1e38f58801300246304025802613fc153886b05520f7c1ea87f90b4216742c8859b07b2139c0f581e5004a0d2c230915108f221dc373847b007608447d9804b1fca29ca025c96b00fa0ec201dc7f90a6e083c2f6802f022e18bc390856303060b6444c402f841e02243bd88171c41009600984ff05520f7c1ea87f907b207ac0f28025041e082c2f686e70f5202ac044877b004632e471285ef18c100961ec84ff05520f7c1ea87f9002607ac0f280d5004a08247d986e7029a1ea45928bbd1ace02cc0178c2e804b17b40bf815900461dec1578bdf005e3182011cb5922120b4a009c04b07b200940ff8201002615340fc820908863e1400d80230616121c01d804b00c207ac0f283db02a61ea48098da313d60aaa0a9cb25185e35146be8153003e04b41318a1282672ef40598d66802700940ff8201088e07ac0f28061041207e4025803b00260c2c24381f106a60cec1ed836706a60cec26281330f1246220f8c44707b60d2c2d8891d0a56400c1208b251af2017c61740138076012c0128201041201840f581e5029a04fc20e83d907b63b4461b9115132e004c0f9844702660d2c02185b11f0e1f2a099c4c502660e5c3c481f083e7012c0128209027e00ec0f283d900c207ac1ed8c3700264454768814d03fe091426f89eb00360aac05280431b460d2c3c4813303e32da45f88d67016200ba099cc8915d630bc6068b8b05aa04cc05890da826741ac617405f86da329201dc04b00c200ec1ed88aa80770094104804b07b2221c1e88201007607fc256805e8077191c24f849d0075017e02583db004a082476381f90616121c8a58dc7185e463c6a2404b804a07e40ff820900c2017c02581f107ae403c0998ec71e2a3acc08880ed0592166c3fc8db7102e452c6ba4133804a082402581f100c20f5c80781f303d6017c40b8b711c4235d45fe80b1026507ce03080250412012c1eb81ff03d6079409f8e7f1d0607cc26287f9059225341a580428483056c317811715361d5a0f9d00f004a0824025805f03f207fc100806103d607940f982411d0639fc8528043067a0d2c4cb878917e239041ba8e5484833acc08883df01da20ec86c41f3a01e0094104804b03e2017c0fc82010b9209042cd85a30a26196c164813f03e509060258025041207c41ef85c9201e017c0fc81ff00c207cc852813f04123a0c73f81f904020c2c0f581e508ca004c15582c30496090422b41f3902e38840ad8d7483e30f7c2be404b80be00940fc81ff0412018418581eb03ca012c2a482ef1ef60f342be857b13f20f540e9c1d31b6e431c59241d382b205fc6db814f0bda074c05cc0b10171053e8638c2e80970184012820902b2017c0f581e5029e012c1ea815082b30d646308b8b02b232120a8c17f03e230bc0a88b8a83e305fc0e981f1016217b20f8c12d0e3d074e5ce8bf9034700a4072815d803e04b4488404b82ba0d64025415d985e2e2c0588278809705fc0258bdf1a8a32e471284ef1c51012e0258c031afa0546058873e8097098c02587371aea02c45fe404b84c6012a0a7c061004a08240bf805f03d62d645758b7115ce053c5b683d516ee4644025414f83d6018456b8021004a08245ac8b7301ca053c21d8b76829f07ac592802504122d640fc82ad029e0aa4294815b09f224720a7c8d509fe2cdc266825705ca0a4c39b405f804a07e41048061061607ac0f284871fca413421283df07aa403c2f6814f005a0ebc02f414f83ca07ac012820900c20c2c24383df07aa17b482683af03f2053c02fc2ef1ef613f402f414f8616121c03081eb07aa0f7c8268fe5004a08240a78ec70302235446c414f83d6009410480610616121c1ef83d5201e3f9421280ab020200244068c60801300741ac8008805f0074004c12d00110096030830b03d6079410882f105e6009400383d507be0f64807802d020200bc6178ce1034635ba080cb8b1e462ff2017c01d102e32146688e611a1a399c014832b01ca085402e8356805b205c5b8402580c2084417982f105d60b3c0f28f49055a07ac144802501fe00bc5878b2515f2437456b802d1e1e02d43128b690c360d2c51e402f80c2084401283db05e60bc417582cf03ca3d24144802f1af22ef46708ca5003a072402e81010c3e283413685cb0b0e0aac16683df107504061eb8d6f0656079465280290baa0374088402f87ae403c0178cd1173a))) (q (q (ReplayFast.packedGroup 6 0xcc433c869d07ae0c2217fc42b08520c3433c830f05fe298a187c4290a3a1c1c1fa898f14ad0c3621485d30d3a26541fa851d15390c2e1e88a5c861310a4537898a85ff0cc4015892085db2af454b834b14da0bb43838aba85db173435a8abb08a21c2c50442e5885610a451d42e196922d041be8ac885b304fc176817a85a710241c988ae858b222c8598970858706f443442b985122cba0a4cb7102922c82149c5b31e8900ee0818054801f00ec00740678076019a145c03b0ad909e601d848684eb00ec26040078076001a106c03b0419099601d847884b300ec8b5425780764542125c03b20a1091601d8ede848300ec507423380763482111c03b0a9d031e01d80c683eb00ec2bf41f3807629a20f8c03b13f100e601d803883d300ec31f41d38076132a0e8c03b10c9072e01d81d0835f00ec0d741ad807606b20d5c0af077e1a8a054c03b20ea0064054406b807601ac10341a7837a08bc24a80930716222a0d1c25704b20b520d0d0b70c15066600c8142830719ac333864b0cb20ae413a415383ca02e20a8cf9f03ae184452a414f803245320a1cfa91f8104f628680ae82030a8c4ff40df87de0fa41e883d70689036626481ec8197433c41240c981321dea05ac4c50f1101ce092881e80ab317c6108c610966015462c835115be01cc5c0843d019501ce63084490696082c62a8c13064e25640e484730d6a1ae406c85cd0d8a3174446848d18b615641ea82d480ab037c0f58c431842032460383a1098a3184259844920ae1ad435f86231d3218e40fa836f1826315c039847f1fd601541058b81016a08cc3b4828b0ec1037e61080c9180e3184259844915be02dc3a2895b1826007406f40c99842079c56f81e5019103ce82b86b501df188c74c81f481bf082c5c0405580aa317a065c34b18a90156630805517020df41bf8c5918ba0d2c1e88c5518b631841ec801105a901566308449015601541a580cb1842315456f84b308a225644b686b5041604c43118e991826310c0fa81e5180d015601d83af18c231641bc8c5d07b2015402c8adf148e04c40038c4280ab318462c837901be027462e83d918b2021402a803b15be308400380c9865e310a02ac03b07b2032402a81e901e6276429890e881bf037c6038c21015631847db820b1825037e02c8ade81b311441ec83d105aa316c22584cf123e2232068c7bb05c21e5201ec09b03f2088c2ce803c817307e47a440b3845e270a04cc1f9058a067c29d403d83f200f416581430036025e0ec912c801300240cb80990106402c0d2819f116202cc107808907b202741d786ef1dd6393452390d722060b7408190ba80130264041900b034a067c458808903ca082c061809d018a025c1d780ab00120f641ea86ef1052000c05c8d6316ca20fc67f40b986e603442598d5681670aa454584fe813300ec0618006810700ec061808307be001a041c09b201603bc04c80c3013a031404b81ed01063f540e540838076164c2cd845d12ae3b1485e40619aca34b46b482bb184d012e52691968087128481a402587ca009201dc043007616ac2cc830f0612130c3d4404381be07340d381ab03320684184805914fe0364326834b03da010c2108f4f12060f5407e403b809600ec4dd89e4809700ec4f281eb11fa0c2c18685a70612012c4f383df12ca40e409687ef0479012e1ec820f00762794185819903420c342d383df207205e43f78fb280770a2430c402592e640ba011ca591dad004e00484fb0012136c26c84d709ba11141ec801303d6079401183df09f200b401d820f041602142f689991eb60aac4cf8ee1004900ee27c83df03d607947f2904d116246342a3402d811204f45394023801213e401680230012136c1ec801303d607941ef803b0ef60bf45ac8cb91c3a31840ac81a280770f7c0f289bd0a8d00b6011800909b613740f581e506120aa41ef802d04120c744cc85ad015a2c946528d6f185e2ef40418ce0805b008c00484db09b213741ec81e5042200b480e8406805f2ab4323402d83ca07ac1ec83df0012136c011815920aa054401640238012136c26c84dd088a0f6400981eb03ca083c10580331332008c76385ed015a191c017814d13d2021c4d88369009618843c48060805f2a84012c407004a205c6688d0d130636ea012ce210306409a011c20b0066083c00484db07b2004c0f581e509f217b4011877b15422d6465c8e251c3a318467984311c19008e10781e51a2e151a004c3d9002607ac0f2802500460f5427f83df054e14a4435891d005e002401d820f041617b417f80b280770024017802309fe14a448e82a907be0f5401283d9002607ac0f2803b128202ce8a389f880771dec17e8b5903062f7c2f68159209d0026017802309fe004c153886b05520f7c1ea802507b207ac0f280ab00763f94539840b1dee1dec0168009020100ee107808906961dec7038cb91c3a24246c7402f804613fc15483d5004a0f6400981eb007603547c8840b005d00ee01184ff07b214a448e8013054e21ac1ef83d5004a07ac0f2803b029a01843c4897913f228044a0820b05fd018663d8b691ca2068c665402380c20f640f581e5029e13141ea83df09fa008c37386c303f63efc104820b095a1e242f68b69055e2622011c14f09fa0f7c1ea84c500c20f64012913705f2004c0f581e50166) (ReplayFast.packedGroup 6 0x42121a1c77b1c420dbc704433d8efa0cca19bc38d21da08bc4c443338e561f641d2872e86633854187c5591c210c3625980028613108c3fc8fd2820f041c1a88b4a820f0304096834b1bb200ac1848df91bfa116c2ee85e30b9a18044468a35206237cc1c283e3061a373c083841f0046175c2c2430d841e2f5c69b843d1bfd0c260608351069637f45a58dd9003e04b41e88df3111a19f42f389148183314418680c118920f4462783d906960c2416a430d861a2dfc626837f18a10c36626830d188e0dcc628430d81823124627834b00d23114187836518a20e141a88add061a28d2187c0c118920d2c6228c4f06a22b740158c51061e0e14353830d8b9a0c32187c069061e2a840a082f918a2313c626882907aa0b54298851d0ab223aa187c0c118920d4456e834b188a313c1d78c1f18a21124259836121da146c29883d50606312a060cc1f07420302186c6b521fe307a157c14f143d03066248c4f096e030456e834d18a213141b7837906fa311c6268b7f07b20f440348531124643b2060c4c518a2312405b8c4f096e0de462683d905aa14c428e878f189e312425b80591f2203541d780c105aa14c428e820f01120abc6218781103e0b7445e40c1875e02ac10783d918861e0406088b710320b7430542d983820b62184cc450022312a181cd9b11190abe2738c4f0a6240ca13fc2890f42434c14489de84f739542ad8e5684ef3adc7c08352804b1144012424d84c20ca4096801f0a3a0384126834b179207945c9424d808a09342368bbd096211ac35e85e500a207840f28b8e849b2e540f28bcc84971a741fd42498d863faa106c3db07be15da102c8b109fd06be0d78ab3049504ce157813283e735ac0588bf481eb1e1c4f49162818f22e4114878a81371fc489c400f815213740078193032a026c2a4824d10a2006422c8f69018e07cc10840c7813613742a482490df602a477e82f9075e0a9c07a409b801e064c0548efd05f20ebc04d80c70b7a0aac0f580d504160b2c37d80f59d7e43b44cd882c81b3040c16e8054818f02a4327409b8152026c06c864f01523bf42de85950b26003c0c98195018e065c155823f1cfa1374800820504020d0c22340d98136003c0c9819503e602a477e82f909ba2aac37d824d0492214400c827b08b2150452f81af0ade0d2c1d789ef01b1026e0078193032a07cc0548210801f13740078459013603d2007c00f05f23acc0548efd075e082c27e83d907aa0aac75f80d9a18e1e9440a400f815213748bb800f04f609dc0f582110186021484b8f70815302a4179886a815309b413f84fd09ba15d42b8856b05e61bec1268a9f01523afc00c8017085e036413d8277041a092c4bc80ad2226083c37d8aab002622cc1bf833081b31374054842f0ae215d4179824d003209fc5558a9f05f213f42b580d92186083c06a83ad04120d9424080ad0aaa1e7418188b284ff0164054c4dd05e6092418685710ad6169437d8ebf061e40ac26e82f304920c34184827f0ae215ac10681ed015213741798249061a0c2413f85710ad6169437d8ebf061e0ccc7df82f7218d0cce26e82f304920c3418480a9070a09fc1368351069a32741998d4a815313741798249061a0c2413f85710ad6299418782f90d8602a417b81c4861b15d418684dd05e609344bc8a9f00320dac78584fd066e02b41b8433789ba0c3c8a3433186620cdc566909315a10cde2c683370c3e19ec2f2845b1706177c5c34337a19a19045f0433196f22b0c5cb890d17250cae3cf879705321e5218ecb151a5e307c4868d28861f13742b8891c82ab0554613430d85e6137417c9122840b11942308205088d002e0058e8c85b7002c16d419180160642185c00b0d5d0c262b8856b035d02d61d080b4810739fc04189b085ff16f422a42ed9d4e1ac2061c0c3001207b2172cde71bee12c46fa4083810600ca074c451193103765f784b317e1002e06e800b05da03a4529835112160f5418440e981ba0bb41a5834d12262a3407440dd80160bfc195835c80170bb400580dd06a203a61ea8a8281bb0bb400583df07aa260418789168017002c348867701ba0d4417240dd80161a4433b8707151d002e2158427085228fc07483b7076a002c06e8437099a0cdc33e86790bb61a74176842907ea0bfc1ae896913160d4429188f512de3a144fb826d141a257a184ca8d14ad0bfe1ef82ec85cb1c1c172892081d3135407483bc85db0c2417f830b05da0d2c4a18a0312a50bfe17f83d1063a0c32195c34b12e90c76185834b05da285c34d86d70a3a1a7435d88d11406297453389af1d8207943148a24861b0c34185898b0696298c187835112410c3e214812d071e0b9217fc30f008a0c2c176834b05fd0c3e185830f06a2245a187c30b05da265434786d506a20bb4186892711ea1dcc1078904861b0c2c1a882ed06960f5c17f430b86160c244a48a9305da0c3c54189950d1e1b541ed830d06b90c3e1e8830a861b1dcc1078a4286172a2454982ed151e1564214851d07ea1a7434d86bb0dae1ba2184c30915260c2c1bf8a8886170c241768a9306160f44541430b88520dfc54489950d221a6c1ed835d151a0fd4489852103d628b2184c30905da0d2c5338a0315690c26176842906960d4417f83090a3a0fd434c85cd0e0e0dfc1854309885610a453189210056)) (q (ReplayFast.packedGroup 6 0x36ba02dc1eb13fe0f5421082eb01fa0d3402d40fd91aa0a94435405b83d60f7c1ea81e7084213141048b2f13fe0f642138fff02120e747fd846f032606540cb908b01fa09bc3c480011fbe205c02d8e2d19fe099c663442783d6079c1ea842104120a744ff88f304ea0164262824e88432cbc4ff80611d8e0c7c190817111aa064c2c882c92279107e170841f084a0f4421083db018110862108bcf121a2f22212c42506fa0dec6fb442597aa0de45e8442186fa375c03c8df0883f37445e680db1bce0f6c1e880c100f23792171c2fd05c50a7e14f88350eda0a7c44d44059b12452a195c5310f5e3e7c298914f0ead0a7625d822084370a74195829b0435056663b8bb302b10f1e81183c687ff145c1b6837d145d0ff64df8688874f1d3c00043a59232040c7da4147828e0e92199cfe313460e9c19981030536030208bc1170832026a15bc103018106de24b85b7097902761d6809c82ab04d414b81b705ba045411b82b7062a16042c1865d02a90b8e3bd806080770b8c01d43f785e63c021dcc12d05a90e762e28896848f40dc00041e9848e07a20a5c5b905323e3a01fc14b007e154c55c8f4d0672175a1b4d10901620372165c50909c9026e332809b0fed0a7e73b883904521dc212cc5430b823b52124cfe11b31091e123829f04b1059602e8266825f44bc7d3822d1149047608e820f041601640f581e702ca3b1c4ff831f13c20c840c981950b26164487b82cb025e0da4833914b227a351a097c11d041e07ac18f81950642164c87b8ec703ce0164105812f049234dc744834d07de43b21b4cded06d20002124c5950b8a0884839828f0491047608e81eb0a620164097835107fa1d6c83983a907ed047602c82a503d6079c35486f9023a06540cb90f70b460d341a8839d077104760f581e70df21aa41528059064a164c2ca90f7023a0d341a8915507710ff65eb837d1bd909262588d7a83ef3e7c0fd8248825f01640978033180607ac1a88ff30a6239747908d7d1cda07da097c2d503d60d447f985311bfe39740978f210fd639b46be434f939e0d3a1e0c7c7095a46141e08f5887f3139c290861687eb106476e43a5948a21f2149c3a5186906d60da80810525010e02180ac87a72ab47bc417b89d213b438441418382050473883bd02f50f3e2208f6e878f24a44cb43bd811200ca198c3311c2d0ee63c4914b00010ede00c915a876b11442298cbc8747098c60e41a383463ee20aac2d702a905861538160834f0e8c0d34123824612aa1d2c36b083d0d962dd8364815302a446a429f875e0a7a1cdc4431d210e6615487a2872f3bd44fa4391803e167a18cc3110631047e1208404800b00145ff40d389f63cb204ec059013a12fc08f812301a50e3e7ab84c685271224149438b8e7e206428387f484371e7c14b8810834b069410d41af872206ba1c3c4cf07ca0ee20d6c0a1003606b431041cfa042128c253887681f303e40e741ad80e206b21c0c50f1ea5012e37c804b1ff10a7e250849f056909b60088bb082ab04d47e3406183d60d440aa806104da01643c48a6b154909b61a680610a620f7c02a8dc5025e384c1ea8e0f1c2a146c70084511e120004511870a80c3055403083df07ae276402c8351069a3fa47008e171c2a383c0088e1280c3055402c835104da02d4030426d80aa0d4402c8155098a20b43f58fe3025e37120aac05906a20d347f081eb098a20b414f805504da0e7413780ad1a4e055409787ea84db01641a8834d03d60a7c0f3819f034a09b42988f050212367c1ea84f922e6423214fc4c51fc20f7c1eb853113b20e0405687571f120e72137c39914220e72136c351098a0d441a6815d1fc20164127d14b205600020aeca7921360f0c8aa41559a4e148c6a14109a0d2142a06dcddb1bd501866e285231c250006000824f163a042461380611ad20f546b080e507b2358c64e802902ba055c06d8154800307941278353008204246138b1d025a01846b483d91ac60f546968001070e3c1427e86a1207e1f8a127c34d03ce08ee0308d6907aa35846a583e50212309c07283d91ac6359464e8ff10bbe269426e86790b9a09b42e986b507720edc21a83fd07fe281c6ab851b132e11c42f988f310d602a478b406189ce04246138061163a08ec0f28d650652327211dc109184e139c696852104c218f2030c10903d60182084c23b021232746b383df1ad20f5c1ed8d611ac6133c76086d70d6e23446b2423b87be2a9a084c3df1ad2359c0f28d2d0a4214c443e825f1a7a083c5da83db06fe358a071c6b112b9036e1078d3c80032c740958d1b04a6038c6b280010a460a7c328865301b61aec314823a8003000464e8d65163a04ac00f8d1b04a6038c13681090bfa14d44638d4b135a000464e801f1a36038c0958253021217f429a88c71a96117c34d80ff0a46093c1fc8d6907c60f6479a8ed30736362c1e389968003359468d826f04a604bc291829f0ca2195474c860300024332030c53100c10e1e07f806111aa0be405489ed1a7a09740ab829c86db2b8c3dc436b84be097416a43698f0236244f0828e81a73d3c069416782ce05ac0d643678f5e0aac060415582aa2ed21b2c5b90b6a23b2018c031070e116a1aec37d0009073e0e78d7286b3101c4f48aa0868b000c73341c7838e3eb2010c0c11ba62d146fa85970042) (ReplayFast.packedGroup 6 0x14c40108001041e26cc835914f20de097443e40cd80420f6441180cb00420004107808913660334835812d02ae12cc3ca801304ba37aa066c02118f204b482340cb80b2008406a40c585fa1dec02a40ab8ff6032a033c2f3233500f608f9192804b0c1c25c402180b202ac1a580250042001c7f9803d1bf62d246eb8dff08960c0c1428df1003e0f5c060403d804a008402c80071fe614c401e8d7f165e3b6c3f38a2f02620f6c5b8403d80b2009400380211fe614c401e91610f5d00f602c800703da07341d683a1075e43b41c685bb0f5e033c0a887db0f56431c10c4021819a45841f180c5004a0d2c1d680590156001c0a481ed14b23a5c1b080672016038c1eb83b307a243d40018287035a21f41498ef1041e00f401041ad8a4645c20a4c05906960094066800703da019c1e8857d1e56083c82683ee819b031401283ad00b20ebc8768489000e014417c8987037e24dc0d680cd029106fe1d790ed091201444c38059000e0eb41ed841b0302431c25986b100050606359816f8aaa1f9a0a4c41106e60dfc2be8f2b07c2083c75985cb20b2413414188290f5e2f2a066c0c5004a016400383af21da371c2448051130e0f441eb857d035a083c10482f306fe3bd437d90c71755031601282790a61014685487e8807b0ebc05584b3200e11ac18882c0805b13fc30a8816804b00b41ef834b075a01641d783d907aa00f40f2801300a2031406684ff099a1c8c30a90ed102e000c0a484b31856353c6b580e50049033602c83af130e003c27d82ab085e28cc863883d128e0dcc6158d4f1ad6347c09682be818b0a24273805907420ebc1aa82af00e2261c0078271055628cc8788dc7218e34641c68f8b06320fdc335866f0c861a344cd826b1ee60fc2038c8f31e820d8c8c9908a80a3016401e84e70a3613f42938529055201442eb822300e208cc04285f9042101461d78051000612cc224887b08fa11ac35b80c5102e29d412b40c5875e0ed447487e50e3a1c6c29c885a80a30164001844900a220f4096801f1e3a353c1b98d4880a32b6c6118303185100f60df90f50112067c0bc402d86960f541ec83df005a0ebc01e887900a221ec23e87e5150a0a5c0604051805a01640f6851b10f213f478280c5015605240b7813100a2092c2f140c580b2205c82486a1201e1bbc87789b50ef60d3c1488a86807b01641a583d503da019c1ec83df005a0ebc6e38181018a0334107831f0386431c7ae8151007a13ec1d283668387434c18e4181875e43b46e3802d00b23f948268181071a06b40e184fb1d6a10bc40d90c705320c720e1d12909fd06064c38181040a402a033c3eb00ce41320d6d0d302df37d469884b31bed056e46a8ef682b3010408ec3db0af903e608e8dc502b203e40308b5102621fb429083df1c2d056607c811d1b8a131441689ed200d047670a8e13089201845a881e5000220b465980f30052415c67686bd041617945ec806f093103e60cd83df00c214c45388279000220b401989d10f2103261ed804101920f7c050830f1c2d032670a83df014324bc13d404181f20f7c02081e5229d01060f283df0a62047422f804107ae0f6c02b815b01423afc19c89ad0d621f9c1078abf02620322050c3db07ae0474020845f02b6015c0ac838f134e43b4050881b1045056e55986a082b30f6c0ac8f4b21da056c3cc88ea82b33cd41ed81591d7643b4050881702b72d9472a8de7091204c43f640a19e6a117c02083db02de05ac7e490a501420f3c0b381f5088e0a040ad41599e6a117c02083db0b2616540ac816f02d63f2485281ad079e27cc223815b84fa16ba0acc3db07be3acc40b8e571bce29246d6411d80ae0d4a084c3df0a6103e61ef8209041e000407c8109000a3964680805d08e6099c07d41098002015c08480f31cba2da409984e317e104266828ba309de2c22079c4b3089203ca07ccccb172a0dfc1ed8cc681932da45b2837f159d026e1de808a80af131406481eb00ae14c404d81e700b20d3407c88df1f7e1bd419e40f98a62453c11d832b0eae37b46e88de91bd60f2429f40c9898a07ac02b8531069a01640648fe102ba093a064c059069a079c0f580570a62026c064829d2296091a064c05903ce026c02b81eb0df20d843c4914f03ce14c44ff8b2f053a091c76d8423051e379a05ccd7b04c230b204dc1eb00ae14c4104809b0d6621f43fe83db0afa05a4475409b83d6015c298820900c21314105834d00b2026c05c906f0a02175c0ae90ec817314c41b5887d0e4e453a04dc1eb069a015c298820900c2131410583db07ae0f1c280824906260fe414a811d21ad016e3bd80b902b5015e1ef83d900b6015c084820b041201840bf809b11aa23cc06480f881370f64084820b07be08240bf84c500b6079c1ea84fb1ef60f341a6805908c20f1c223837102b21b0c04d410980ae016c0f383d903d604242a284fb0dce016486987a9000234c4086c3791a69042602b81e707aa0f7c46a88f3133203e602b805b07aa0d3402c84c504ea40ac1d3405780b6079c1ea83d907be07ac8348f0509f213f4086826f09520d3402c805702121a8443b82e31fde45541af81c313520e0440b825b084a03e4431425b8002096c6f342e38f121ea400041c38386083c4d8426f83d641a4105820902fe0b8c1008447069a142a07ec20f0416)))) (q (q (q (ReplayFast.packedGroup 6 0x1c81540c7800e031a05ac007016904e600381388067001c019424f800e0942125c007090909260038774848f001c147423f800e25aa11dc0071195089e003876e8447001c8a5421b800e29da10cc0070e4d0856003910c840b001c84841f7800e1e220efc007210d07760038988838b001c6e141ad800e2a820c3c0070c5d05ce003872882b3001c47b414b800e1ea20a0c0070eb504de00389a8823b001c7ed408b800e022a086c0070389042e003872e81df001c3af40d9800e1dc206ac0070ea50346003877e8197001c3bb40c5800e1d9a061c0070e59027600387308137001c3a04089800e1cea042c0070e71016600387428097001c3c84021800e1e32007c0070f09002620e8140800f008402c80d5011200244cf804b00b2001c010809d1f220214061800f07ee266c04d40c380120274042899f0042203404dc1ad10590216042809b075e2cd446b40858012012c02c800700420d4c19d808480130ebc00480c321ae440c04d804b00b2001c0d68e4d07be0362061c04b00b2032c0ac80211dca0a8c1ca89ad0185026e1d78009148e1f944cf87cd00420164025835306761e7400380850fce031404d8433088e10541ad87e2818b13ec3da81870fd1026e1d78009148e008402c80cb06a60ce44cf87cd06761e7403b8433088e0d6c3f18137029622d2042c04b004221dc293852909f20904219404b809606b43c0404b80120ebc04d80cb011202140d6820b009603140688a850181034600482bd1b9a0f6c1bc8dc8818b2034739404b852203bc869802100b23e448558381129e282c02580c501a103be00483af1c9a291c14b90d681a306b401080590012163c8cb823f0ef603bc1978060818b06b4062800900b2008455c83430df609dc41440c580b2008440b8ab904ee1bec457404ba1a60e0450581730a1e008402c8f91035a002406281dd0dda077c02580d106a60d246f1881681a301645908d410256097406890e6818b30bc06283791572108c615409b81364104869409b80120ebc04d8e4d013a41046e3409b85f200241d7809b0216291c8818103018206b408e410b81360be41d7810b067206b40cd838d21da043416e8814821b39cc004410b80b2008455891070b2a11dc20f81131db1026e27e82f9001200841d783df07b20f54085870121da0b9404d810c83eb28a41bf8ddc82bb0ce40ae41eb884a379a0f3cbaf0aea2efa07ec4f707a5015e1a8805681e72d640778acb00c203f41bf80f281df2d640778b4f00c203f41b980f396aa0f441a583d916a62d340088b5a81df03cc59d80ef00c203f40108069162e421c04584b304fe401a079c0f304162c0a079c1e515e22d6403080f3162d03be28d81e7162e082c5818b5900c212cc22481e515e2114c07788e283cf14c407e842d004200cc1058b171b120f64834834f072e1c820eac021076103f603080fd16b22c5c22481e515e207545a890570d6a03bc0f340fd81fa2ca459d81eb16b60954207806083d7131459d81d501fa2ca41ef8055069e094c3db41d596a22c5c25a8b5881fb03f45a88b5907b6075207ecb5116b203f41ec81d481fb01545ad806116a22d6407e82611676079458b8af101e6079e581837d04162b2a07ec06116b614745a88b59044e1aec364844910fa13cc1be85311076133456582a701f907561bc8b5483a70f6477f41c385ee45247bc40d3a316034c7bc41bf83a6430a0d6c02100b2083c06a415980b200841a9410b80120ebc0859103148e0adc726410b80120ebc1fe8a46820b0454282830b09a609ca04dc02120dd018604d8e2500c20dfc0d64061820a01540308b57013605641a58e0507a2042a082c09b0386389204dc1bf17ba075404d805503ce389c0f583d1020a386a0f5c1bf17ba075404d805503ce389c0308b57025a2a8417c8e251c3e15643f441e7837e2f740ea8159013601540308b57069638141ea890d1c3507560018e2483870dfc70f4159898a384c0ac81bf1c2601845ab81d51b9600cc02a812b0386350a0eac1d517ba384c0df806103ca13145ab8d43105a082c65b80b719e200a410a818b20ba1d54702844f225a1b0c3738ed30a220f2a0eace2506fa384a082c10500c22d5a082ce25000604145ee807901f5041600f80e5037e2a840a6812d1a8604142fd868f070e38141a58e13098a070e41680b70e5d06fe0108e1300c22d5c71283791c3e0f441ec8e1b1c4e11340df805504f2372c4ec8f36837f00847098e2506f206b61ed8e1e82b30d74712415786a21312050c0a1066105460968f1a81bb055c5c28057159e04b45f78151179a148c00080dd08d61af434f83fa82a3015c5678bef02ae2e14096815103ca2fc40008b95089212cc78d415787be03240208bf117b22fcc2268157179a148412f8057159e04c40ac84f10dba195c15083130001056626783d717d5055e06481e517de2e541eb915717d61aec26781d482a3007c02b8ace8293020410d413f8c92158204dc0690135047e104848a81f307e4178813f0802174482140cd83ae07da004c059019a008400091090011033607c80cd0013008406580f900020224107820b023e07940049019072a06841d7814921aa036423e4149875e1f9208fc02100b20ebc1b687e481f30084065808907be0104064827902b21e0407c820b0579033606682790196) (ReplayFast.packedGroup 6 0x13141a580c701a2159401e83d107aa0f5c00180e3095e044c22584670d7a179422d8c2f16fa0dfc61540d1807a0f440638157158e2c941bf8b20807b000c06384c5069600640f2803d1ef212bc0ab842d202203a45928b19163e03441ec807081d3000c06384c5069600640f280e3007a3de4257842d2022175c2b280e9002632947e88d7d1d5e455a074c9070892119c35e85e508b601b45db8c2909320f6c1bf81f280db112423386b50b9a01b44468cda81c7114c074406d8892119c35a85cd035217fc44684cd09fe355201ec019098a0d2c21690110bae08440718f2d20260794832816300da165401e87f90e223bdc85c82fc8227031c0ab8003095e2efc6be82d5194e184c086c44902a1038e26290130b8e0a8c32382eb063600f4119891d03d20f1475b83d91395006600c815703da031c80987f9000612bc55280e30d6611ac35d86c9022609fc08685570b7e17a4764851f041a133416785551d021e7c0f380810139044e69a8bad06ee34aa086cedb11660f6c0b740e382ae006406387f907be0f541ec85551166101c2a2902704fe01a204ac34b098900660ab81ed20261fe480880190b7e1324119806d8b7e06fc089401981c601b400c85c3202213141d0835502ae07b406380030696458404a8d35175a0dfc69883db08060c7204ac1cd1a32148c04a88cc81c7055c03680190b8640440f680c70ff2038c08683db07b20602086c10d0aaa05141ea815e828b01c41f0410d87ae102c0a2811080db13140ab80c704fe34d45d6834b06fe34c41e883db063900660ab81ed00321fe480884c3219200540f184c52022130c864806d002a404c01e8233123a1c4475b83d9073604341454019a022055c0f680c720261fe42e381c31d4a0c9432384c904820654864801500320744088814d13aa06020afc6b30fcd053643b88d4818f13141a5842d005e031c06bca330099031e216802f098a0d2c0ab90130006031c15587af001a035c07e8bd1087a374a07ec2ab06960f641e883db07d20d9c0838dc703ba02c412640d79bee2f541e880b107d20772068c44912b200441f286b50d822bea063c411085a00bc808815720261fe415587af03da01a407181ab009901a620881f514520dd46f0404d871a45fc0ee404389fa0d1a001c42d098a0e848088043051212bc07e83d3005e0d2c1a88069000a000c1aa85d70422079416786fd01ae03ec1bf804d15ee2c342398164809b0074058802b009a178431b823101a2068401080c71ee61a340af40d7895e38dc5b98d0f19a602c40c5400380d20014262834b053a000c0e28e3707b60f4406b40fd898a010c0348bbb1af20dfc6b9835101f60f4459181e51ada328c1ed8031185901a62628043069601a2072c1f111e5010e0ab90110086000c2eb80fd06fe05cc699814d01c905ce4ef81b32022010c00185d701fa01dc108837f02ae03ec0b98d730a8a2dbc685802f003a24ac23982fd02ea17720b9c9df036603f41ec83db029200bc35980b910f905260a48172836706cc13f8d32836706cc0ab80fd2022010c00185d704fe03961bf8077168e33ac6fa8def003a02c40e4805d07b603ec4b180e5018106ce02180fd06fe09fc0a6c3d11be903f680880430006175c0ab80fd029a1e8417c81df168e34cc5e98ceb085a00cc1078ee101820184479801f1bfa0a1c2ad81b304c637bc6c2917b049d077e13f80fd8086000c0d68004808713146fd8d7901fa077c5ff842d041e010c017806104fe130c14c877a83bf35e40ab8b731bf602c46bc842d005e05ca0e2c00304f227040024069a02610b480887f9041e082c0f281c5035a3bac0348ee910b23db4865841d1f9614620e2c0031af238dc6878e4908ea334a0bac62314f9003e02b800d969200345a183d1168a003c1b98b3e801f05d45a0820515922d1c0068b4307aa2d2c28e83d1168a156429881c504161bdc0d68069041e0be458a81df072e21748a18020801b081456481751682082c580847306962cf41938b470892071406083b301ca0f940068b4b07b2083c5a280f30abe0dcc59f86f7035a01a417c8923162a077c1cb800f0cfe22ea102c07704090036267845107ca0e1c34885d30cee003421f420582ea2d041a58b3d168e0a7c1e883d9168600445a541c580660f6c14f417596920e841bc836f05c22d1459f83d907a206b40e28b4b1686053417c8175018203cc13187730ab60a1c36a86dd0c46198c17482e704160c441568b01162a3aa41148204853f2b241bf8b44804f009c0148ff4853b000c002834506ea392214cc20f1cf6022a14ac4fd05fd0a3e593826315b5091617c899a812f449c077403d848200f200bc017012d06be0d78244850f11344aa40f5882203d2142c19f05a506ce13181b284e307dc13842839d660f82140cd5f13e109f68b885230a4239a213dc06101e612cc0588bde84f30d4483c415f89d61b94379815f1e2509de26c855084e70e8444181f684e307540004073900e20844008073101509be0ea804306722caa0c7c35307560982032c08b00ca018c0d682610846063c1cf42679d4e0752130c08b00ca06b418481d4800f001c199425f800e0a7a12ec0070809096e003833680b7001c02d4117800e045a021c007008504be003812e84af001c1c54255800e0ad2129c00706b103d600380f484a3)) (q (ReplayFast.packedGroup 6 0x1e7c0408065177d028601e8d3701420f44697834b002234a2050c03d0046021a00ec01d05a102663598057164634cc6bd803d0ae6008c5dd80fb06fe00744958d730bc60f6c1e886c9017214b46b6409587be0f6c1eb8033011700f4031808b17722edc5dd837900223a82045c03d06fe0df46b58d7300020d2c0088d4e810f2eb41bf8d3080cb2edc1368bba80c72efc1bf8d7680bf2e3c1bf8ca08053114c014849b08d1014658c8adb15de2c9c4728b1e8047000c107802300a20be40d6808b00c6019400081f700be1882032c00305f206b4045806303aa08fc02fd0e512f101460018051041e008c0cd82f9026e021c056808b03aa2cac19c822280a3000c01182f9026e021c107819b015a082c0ac85670116018c0d6805f00ca014431084fb04b207dc46290a2810f008c1059099203620c2032c19b05f2019479990e50285019600180ad00a213ec12c818721aa0b5c12f405f8046083c105800305f204dc2218f330336015c1a9833f044501462a18eac805b000c43f848910f5008e02f803d00fa017c0118001007a015c107803300a2019430483d900590196001855f043500b60018051043608642ad83b9051d008e04a805f007a015c105820f006601dc1a5802307b20f440328087124601f40168ec710763f9c3d98051866a0152016c00303ba06e468c8051082e43b2011c0030696017c038803d00ae082c1078033005a073c595808b136208fc01180990aaa01f204cc1e50a4e14a428581ae80fb000c3f484890fc900b61a5805f0416083c019802d00470f840b48023006a21fa016c34b00be01c402b820b041e00cc1ea88d509fe23cc03e8f0309b21c8c1298ed9073e165404c8087005a44f46a04099806601f4107808b1a2e3cec528812108ca1ebc8368dc6812b017c1058ea700e3000c138405f8006015c105820f006601c41ea80951d4e07dc0ea805f09f23ccc37389fb03b63b4c1a9405f80be235404c913303ca075c1b687af047a371204ac00300ae01c41ea83d90416083c019808f1d8e235427f88f31ab6136412980950546028468b81ad017e09d41a5881704e638444048e3c817f27cc04540a18006083c038808f1d8e13fc3a48222812b000c0b8825c80e3000c038820f012a3b1c0a540958006025401983e100e2088c05b80a1074205740fb40b78006450407740a180060f0c03880ad00ae082c107803301420d2c0ea826f00463a5400d829303ca0292050c003012a01c4105820f0066028461c843900461bec19f834105b20a64101852e812b000c038820f07a2025476380b7010e3cec2c98db7044502de00183d1035a056421191530a2a088a04ac071011f000c0a54071841e082c02f803300e20f448bd83c903ca075c14985310f5e03040078635025a1eea038c03307c2000c1058017041e017c7538057006601c41a9809503ca075c0478a0b0f5e0d9c0078a05025a291c6f4409584163a9c361822120be0f04889408f80060b540f281d714161ebc007906f1bda02dc096810a80e3000c133406d80060752034c5550d6614c43f640359f72068c1d1803480bf087c0f28b30808b0e4c12a403d807a015c592403d808a00cc5de8d7900be34d40f28013194a35f4271803d0265017e0228033177a00746bc83df1afa0f6c0988d7501c2354c1a5837b000101160228c2f00ae2c9400981e500be35e2022c00300d2354c1a580011a6a35e42918057185e2c940958045013a0ea43f540458006000429890411e0a282c1ea8d75008a03d2034cd79185e015c5928d350256007c48a80e10bba35f42e6888d07aa35ba026c00304a101161d487e4807b01140f6834b007900be17d819a805701a40fa8df68033023c05f4003803200cc02b80190416000c0f286fd098a0d2c216802b005e035c1554003898a0064808842d01a6000c02683d904c209fc00680c1140a041a026c02b0032083c262842d155a082c1cb834b005e12bc02683d500460a4c0d0404d898a0d2c216802f20260fa4026402b803210b406987f900561554808820f041628dc70c83d907aa235403882c7047a351469d83731a8100ae00c80d30ff2000c257802b00da05640d681e5143a205c6158b211aea328400f810c80db00ac2628019041e10b406990131eda345c1a5820b03ca0aac04385471eb6008c1f0402b87a200ac26280190696241c1078f6d085a034c3fc8003095e082c0f28fe701c61ecc0798d4500da34fa015c4c50032034c1a5818e80331314015801906a202547aa8da51ec6128468e9013000606643d78ff9001a371c0ee838d00a20b7c5e382091d72067c0cb80c701f222740bc891901fa1552063c019098a00ac04a9013094206647fc8da51eaa34740ee83510f5e371c7b18051071a0b7c5e382091d72067c00687f90006047c0ad917b0b0e0a0c07e831c8057025400c8da51a3a404c0f286fd215e3ac483281fd088e0aac12181a48033000c0ab80c7003200ac5928095007b354c0f28013194a35f4225851d06520c0c61783d71add00ae01e80c7098a000c01584511d3e000c228809506ee3522015c003089212bc23386bd0bca1ad42e684c50696031c0ab80d1158e2ec4446802b176e116c1eb8b7c81a3000c22484af08ce1af42f284c5069600f400c80c702ae0dfc1bb88b3163607941ed856508b6309201ec01903ca) (ReplayFast.packedGroup 6 0x17dc335864b03760ea4023807f00f60124033882f003200ba033c00b0f4e035400880cf034e019c423404980ee0002023c00b0f4e035400880cf034e211c1d480250fea0c44853866f0bee19ac00080bb04960124023808d00ce00bc03bc2f911c1019e00587a710aa1de4895402f80161e9c38b88550dc2192c0678001105e0be428181191dda215c1ab8fa4804b002c3d380cf0022429c33785f70c1e06ec000831105ba040c06a83a901023d0c125400b804a066c42b800b0002004406a822f037a0b7c78c86690db2152c427400b800203540de802503360044017841d0f4e215c005829705be12244248dcd054e20bc850811b106d00be00880d5045e06f4012819b062202ac78c866d0d9a215c03b80ca804b009427e8161005e019c41787a70fea00040aa8836804b146c16780110622215c04780d50e2e1c5424481bd0752009432f85890922124c7bb817b000101463d3805110ae014403c883710aa040417b882f05f2000407082370fea07bc39282d71ffa0aca03ccda710ad01462ab805103822cbc7fd807880a301443fa407985463e9a028c837002206d406a401d809601e400e8ca900a1003600680c1025a07840614095812a031c45c4097a26a3eea014c0c30f7a08bc01440778b660ea4244841900ed024e1ee887680ef0fd436886f31e19017602b81ec806313ec7ae402d83f20382005c50d015e0efc0d580f51d06427c87e400180020a24016800b13fe21fa005c02d00161ffc01880ef0eba06d44138f5f10cd00b604b802d012e21b407781bd006216ec02e83170cde0004144809900ee0bec3ff8edd08220a54869407780ee000202ec001059e017403bc19b21a5017604b802d805a00f2005c2b900030174005807700ae00c404c80ef00da0da4000405d8016017407780810ffe0be40f2802d1f7e02dc01e400b816600c404c80e7001600b417b80e1012601b42eb830d0001024e05980e7001600b417b80e103de03bc3da81b90062026404980d9104e02442f840d981b20172049c05d01b202da005c7ff00ba02cc1518861055221f43da8031013203bc01e80b71ebe219c09a81b510fe0bdc00580d910e9002e08a83050a0616dc0dc8385092a024c036800b05b60ac470a40e780ba1ed401880ef0372026417c887f082e209c06c806d0046037206cc1e51f7d02ce018809901de21b404b85bb111602cc06c882701ce0b0c0c4818d012621d47df8ea71f32460c0e681ef10ce21840c182450059039e05980ef005a020417c87fe81b302cc077803110da222c33785f701322adc54c81ef00ee0844077802d01020bec3ff40b3812e00f202ec05701b21ed4059805d0062039c0778b2f1ebe27fc3ff8867036a21fa073c0b301d200c443e80e710da03bc4138497016e1ed436f86310c963fdc4308b2f1d6645b2074c0571f05039e3da83110166017206cc0c1001a04b43da40b38a62003c3da812d07be030202ec86d1b8e02cc155805c816700c407787791466036443a405d90fa0fcc6e380ef006221b444586671dce025c059812900ba21848ba86f91f5e209a02ec0ef009200c404b809910da222c33686cd0cde1a342fb866b0c96199c2dd830103721c647fb872501d2125c04881b704562adc54c81050322118c239805d01ce071a074c1cd006203bc41390831f7e25c443a40b390da00c404b80ef0372003c869829101f217d43368f19059e143c4dc886d006203bc299904110fe03a405988670ffe459473c40f990da003c148809701de06e404c86730dfe209c8c1887481eb0efc09e819d081103a6077886d012e08e2071c2030599028e43e80a30fcd031611680c480c700c4031828d00bd038601182108173084c05c40279f82027200cc0270031036619682c480e7265c1764003800601ca003c003000d035e001825a80b7000c02d40d38006045a068c003025d032e0018256818f000c1b240bf8006435205cc003048d0286001823e813f000c11d409d800610e204bc003012d026e00182228133000c10c40958006027a045c00320e1021e001811c80f3000c06c406980061f22031c0031121017e00187e480a3000c065404b8006026a018c00310f500a600187c0803b000c02540118006214a002c03d000a008c00e8449006200a45df8e9d07a22edc0088bb107b60d345be8ac7049a0e42014c37d000200c4032800507a200a402b81e507b60d2c0284029800a0f441be800100620194011801d089200a402f81e507b60d2c64c8d550652308a014c0651ae214740f283db193e00a4614405f80620014011801d002201e41ed82d480630f64002401d800a0f446b68bbb01f6015c1ed8c2d00f22c8a002c0230062019400283df003900c60f2803107be0f5c045400597720de4000834b176200142248057158e019404383d50a460c0c5db4031803a015c0118031000a2b1c5be8329171d00c600e805700be0f540118ac716fa2ee45c78bb706f200c4750405f8046018a00ec05700ee0df41bf8001164230ac1a58d731a9e112400e80791a6235ac0f283d500c60ca402f406580ae01940008099007a12c429886b3012a000c2aa87ea80cb026400180a10a4614c4011803d00ae0194031808b07ae15543f5848900d227fc17c82bb02922df2032c003069614c4011803d00ae0f441ed85550fd60274244806905f2))) (q (q (ReplayFast.packedGroup 6 0xf7c1ed901d030a205c0058091201200143808bed03b9001600280a0801701b405a8be4800f07940118003001204441ef831b0412072c057800500360102002c3db01e241641a58285008a0edc40b809b1165000e0048005165e015c002805d000a00244ff8003000e03846c4831f06423d0447988d509fe064c0ca85910b2a21c416488b101ce457c00a804c800f0014004800100160044003855500920a9414680c500c5001e0028009001600441758003004627fc00088d500920a6c2aa80071d8a145c88281dc80170024001800b1ff6065c056400b800a0024175808713fe051c0028009010e27fc17580010412089c011803f03c1000e00480010006002c008801306d6273a009c0090016004400280488017000400287fd00123624011808700160dac0a0827b0115002e0048087005e000400287fd1b12008c4ff80c1044e2f1c131816c8007001429880090006004400280230002145c024829b0429001e00580b90181000e002820900120bac01189ff0002021c03c80850732001c032806d0005001600480010046001451382f913fa0bd445581c102ee164c2c8859501c230dc794801300d6111407280f7006a120c04d40138012001417a8023038204ec513859501cd003e0f28012800b00240f282a9001e004c00482f7000a023c04d8a411d86074c12c40139516065c018884b0049000e06e822706d20204001400f80120aa40078013000a038415181e501a208040ff8017095a026a00bc08f1ed6026a009c00f00120bac00282a905460342005c00b020608b400c400f80120aa415181e50046015c000802f018e024405380d9001e01b4113913d00dd003e0f280db00120aa41518209016e02ec054805308460a0a006c0d501c1002e02f810300050026005800d0212002c002800d07be408441d828907ae0f6c0198043001e015c0f2800901c2004c08789e91cfe009c4cb8621016a0322009c0e103de3acc088805b01da01bc41682c9003900261ed804307ae41240448008801f002c00683db0086001401983df204220ec1eb83510696079400780e1012e1a844cb8013021e027a009d15910763acc02d82cb1b1a111c06980a6801f082400b400d8016001400680e1001e14c4000904100ba13e41ec80e9011a027401d80bf004605fa006c00b000a003c29883d520d23c14820805d07b2412402b80230412004c006835307fe117c0468093019e02aa009c06d01120212007c00b001e066c07081e50046015c0008005003e004c13283d9089e05fc02d802900aa0184079834b0e161bac24d401f8002015c011800f000a002c0cd81e52042007c0149115011201fa014c05b00aa01bc41680c30206012a00fc00b2042015c011800f000a03840f2834b003e44540bf841d132e028200fc00b0336016c02a80f3025a007a00bc08900f9003e005820903ca02cc04480048017434c0028089009e017400580e100a20164002804701cd002e027805d019a002c2c38209010a00042e582cf01fe008c02b800f05f2043c04c816b017a059c01c85a3091e167403d90a5024e037c03a83e7065a1b4c124801b012a0d5427284e704d61914321868d0cd60e2418a88ac801f002c2c38209000a172c7e1811101d601dc59982fd0a86035c1f685930419002e02780050182003c005808c801f005c070804f000a0004011802d00ce015c007804901861f9c5e380b100ba01dc3e290c30501005e0278209000a0004011800f0092030c3f380b100ba033400b8bd317aa0a0403b8029096602a45e0823700d209dc071404f800a022400281e50556032c20680d6808f022406b8067078612b200fc0f300c20154375801f1322013c2f386bf0e16011a01fc08500d9002601f8008805b00b4004407380e60022018c03100110116109804481d3405c00440e782860022066c0cd0011034e10980d281b70abc00440d18426034206cc3c1001103561098f68819f066400440cb82a60022035c21300d5005e00b8008818f053c00440bf842602fa05ed099001102ee1e48008816f44cc004409d8426027204dc213013502ce2548008815f09a400440ad9b520022055c3bb0011029e36180088133227400440919f7e0022047c2130159023610981388113084c04740878d520022042cea7001101fe112800880fb0884004407b894a002203cc1d9001101de0ed800880cf07f4004405983f60022028c21d0011013610982068093002c06040479972455c714403f8082029c05a403d83d6109406d402f9ebe0022012c3830011008614d808680370e841a9804d067202d200cc02100b2021409280888023030c048801105ee2a2c17c80e1036207bc02f83a9045a085c31985f7017a02043ce401180be030c116807d0079002e096800e8013002c420805100220bac3d38ec710aa000400c82a3105e0094545885709d6006c6738009046a213c24487250a7a104c09f401b8016210402882eb004a0c8c2c98a8b10ae000476380e103fe1e9c3fa803b1f7634648c2801a804b002c4208051004a0bbc1ec8886804b002c42081c10fea065402882eb1d8e21543d3800110ae2a04427803f1a310066005884100a21e9c175800101c207fc59789ed063e0c843fa88570326164401d82c91f762532005c00b0622023a005c00b0f4e004442a80d5004a1fd406790a70cde) (ReplayFast.packedGroup 2 0x44407883df00ca002c0b8809a8017000c1ed802300160104010803c8017000c1ef806502220d2c1db809a800f0014004808700ba01dc001811101e203b401189ff07be0f6c8458073102e00ac13e80a2800b000c00483df20b2001417b85c1001e221c0068578800b001c07081e50046000c08880f11d66)) (q (ReplayFast.packedGroup 1 0x24513859500060ef44fe82f5021e039c01b83db02fa020c74180a50246026c038400180ae000c004800105520422000c001000a001c00480110006) (ReplayFast.packedGroup 0 0x570002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27279 : (runProg 6 (evenMask 217) (s27279,get4 s27279 0) p27279).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H3 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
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
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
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
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1938 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2034 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2063 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2357 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2381 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2447 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
  have Z2522 := (m.upC 48 0 [56, 16] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
  have Z2534 := (m.upC 48 1 [52, 56] (by decide))
  have Z2540 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2546 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3110 := (m.upC 59 1 [57, 63, 27] (by decide))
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
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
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
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4061 := (m.poolC true [11, 22] [16] 0 0 (by decide))
  have Z4069 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4077 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5947 := (m.poolC false [53] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 53] [30] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6259 := (m.poolC false [18, 34] [46] 0 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6285 := (m.poolC false [18, 53] [30] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6304 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6372 := (m.poolC false [23, 36] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6380 := (m.poolC false [23, 40] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 40] [30] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 45] [30] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 20, 40] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 24, 45] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [23, 36, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [23, 40, 45] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [23, 40, 51] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [23, 40, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [23, 40, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [23, 45, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [24, 29, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [24, 36, 45] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [39, 40, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h38 h44 h48 h76 h82 h86 h88 h90 h98 h100 h102 h108 h112 h116 h118
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u98 (R u82 (R u65 Z71 65) 82) 98)
  have u15 := Z724
  have u79 := Z725
  have u18 := (R u82 Z864 82)
  have u22 := (R u86 Z1076 86)
  have u34 := (R u98 Z1712 98)
  have u36 := (R u100 Z1818 100)
  have u49 := Z2507
  have u113 := Z2508
  have u114 := (R u113 (R u98 (R u82 Z2577 82) 98) 113)
  have u63 := Z3230
  have u127 := Z3231
  have u81 := (R u113 (R u82 (R u65 Z847 65) 82) 113)
  have u84 := (R (R (R u82 (R (R Z914 u66 66) u81 81) 82) u90 90) u114 114)
  have u20 := (R u84 Z970 84)
  have u97 := (R u113 (R u98 (R u65 Z1695 65) 98) 113)
  have u106 := (R (R (R u98 (R (R Z1763 u66 66) u97 97) 98) u102 102) u114 114)
  have u42 := (R u106 Z2136 106)
  have good : Claims4 f s27279 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z5112 u90 90),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1058 86),(R (R Z6394 u88 88) u118 118),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2319,(R Z7035 u116 116),Z2319,Z2319⟩,⟨Z3417,Z7698,Z3417,Z3417⟩⟩,⟨⟨(R u38 Z262 38),(R Z5585 u90 90),(R u38 Z262 38),(R u38 Z262 38)⟩,⟨Z1387,Z6628,Z1387,Z1387⟩,⟨(R Z2750 u118 118),Z7162,(R Z2750 u118 118),(R Z2750 u118 118)⟩,Z3674⟩,⟨⟨Z465,Z5978,Z465,Z465⟩,⟨(R u63 (R u15 Z1563 15) 63),Z6781,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u63 Z3024 63),(R Z7471 u116 116),(R u63 Z3024 63),(R u63 Z3024 63)⟩,Z3886⟩,⟨⟨Z723,Z6147,Z723,Z723⟩,⟨(R u38 (R Z1945 u34 34) 38),Z6890,(R u38 (R Z1945 u34 34) 38),(R u38 (R Z1945 u34 34) 38)⟩,⟨(R u63 Z3232 63),Z7569,(R u63 Z3232 63),(R u63 Z3232 63)⟩,(R (R Z4890 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5191,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1177 u88 88),Z6452,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u106 Z2393 106),(R Z7084 u88 88),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨Z3506,(R Z7728 u118 118),Z3506,Z3506⟩⟩,⟨⟨(R u79 Z341 79),(R (R Z5694 u48 48) u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1420 u20 20),(R Z6667 u118 118),(R Z1420 u20 20),(R Z1420 u20 20)⟩,⟨(R u127 Z2841 127),(R Z7316 u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3732⟩,⟨⟨(R u79 Z555 79),(R Z6019 u116 116),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R Z1654 u88 88),(R Z6802 u88 88),(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u44 Z3087 44),(R (R Z7498 u88 88) u116 116),(R u44 Z3087 44),(R u44 Z3087 44)⟩,(R Z4736 u76 76)⟩,⟨⟨(R u79 Z749 79),Z6242,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2030,Z6937,Z2030,Z2030⟩,⟨(R u127 Z3256 127),Z7605,(R u127 Z3256 127),(R u127 Z3256 127)⟩,(R (R Z4952 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z5460 u48 48) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1274,Z6504,Z1274,Z1274⟩,⟨(R u113 Z2530 113),Z7106,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3564,(R Z7801 u118 118),Z3564,Z3564⟩⟩,⟨⟨Z379,Z5752,Z379,Z379⟩,⟨Z1490,Z6713,Z1490,Z1490⟩,⟨(R (R Z2906 u116 116) u118 118),(R Z7368 u118 118),(R (R Z2906 u116 116) u118 118),(R (R Z2906 u116 116) u118 118)⟩,Z3810⟩,⟨⟨(R u79 Z648 79),Z6060,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨(R u100 Z1800 100),Z6822,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u63 Z3140 63),(R Z7518 u88 88),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4765⟩,⟨⟨(R u79 Z787 79),(R Z6283 u116 116),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u106 Z2112 106),Z6959,(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨(R u127 Z3294 127),(R Z7632 u118 118),(R u127 Z3294 127),(R u127 Z3294 127)⟩,(R Z4988 u76 76)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R (R (R Z5517 u48 48) u90 90) u112 112),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1304,(R Z6590 u116 116),Z1304,Z1304⟩,⟨(R Z2645 u116 116),(R Z7126 u118 118),(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3598,(R Z7838 u118 118),Z3598,Z3598⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z5865 u48 48) u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1516,Z6739,Z1516,Z1516⟩,⟨(R u113 Z2956 113),(R (R Z7409 u88 88) u118 118),(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3860⟩,⟨⟨Z696,Z6108,Z696,Z696⟩,⟨Z1917,(R Z6860 u116 116),Z1917,Z1917⟩,⟨Z3198,(R Z7546 u88 88),Z3198,Z3198⟩,(R Z4823 u90 90)⟩,⟨⟨Z960,Z6348,Z960,Z960⟩,⟨(R (R u106 Z2185 106) u108 108),(R Z7006 u116 116),(R (R u106 Z2185 106) u108 108),(R (R u106 Z2185 106) u108 108)⟩,⟨Z3353,(R Z7665 u118 118),Z3353,Z3353⟩,(R Z5045 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5134 u48 48) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u86 (R u82 Z1107 82) 86),(R Z6399 u88 88),(R u86 (R u82 Z1107 82) 86),(R u86 (R u82 Z1107 82) 86)⟩,⟨Z2343,Z7059,Z2343,Z2343⟩,⟨Z3451,Z7708,Z3451,Z3451⟩⟩,⟨⟨(R u86 Z287 86),Z5606,(R u86 Z287 86),(R u86 Z287 86)⟩,⟨Z1394,Z6639,Z1394,Z1394⟩,⟨(R u38 Z2767 38),(R (R Z7170 u116 116) u118 118),(R u38 Z2767 38),(R u38 Z2767 38)⟩,Z3682⟩,⟨⟨(R Z483 u42 42),Z5994,(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z6786,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u127 Z3045 127),(R Z7477 u118 118),(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4061 u76 76)⟩,⟨⟨(R u15 Z732 15),(R Z6158 u116 116),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z1998,(R Z6898 u116 116),Z1998,Z1998⟩,⟨(R u63 Z3238 63),Z7579,(R u63 Z3238 63),(R u63 Z3238 63)⟩,(R (R Z4898 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5428 u90 90),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1190,Z6464,Z1190,Z1190⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z7089 u88 88),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3522,(R Z7732 u118 118),Z3522,Z3522⟩⟩,⟨⟨Z349,(R (R Z5704 u48 48) u112 112),Z349,Z349⟩,⟨(R u84 Z1438 84),(R Z6690 u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u127 Z2850 127),Z7323,(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3763⟩,⟨⟨(R u44 Z574 44),(R Z6024 u118 118),(R u44 Z574 44),(R u44 Z574 44)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z6807,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z3110,(R Z7503 u88 88),Z3110,Z3110⟩,(R Z4740 u76 76)⟩,⟨⟨(R u79 Z753 79),Z6250,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u38 Z2046 38),(R Z6944 u118 118),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R u127 Z3260 127),Z7611,(R u127 Z3260 127),(R u127 Z3260 127)⟩,(R Z4963 u76 76)⟩⟩,⟨⟨⟨Z152,(R (R Z5495 u48 48) u112 112),Z152,Z152⟩,⟨(R (R Z1283 u81 81) u90 90),Z6520,(R (R Z1283 u81 81) u90 90),(R (R Z1283 u81 81) u90 90)⟩,⟨(R u49 Z2542 49),Z7111,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3574,(R (R Z7815 u116 116) u118 118),Z3574,Z3574⟩⟩,⟨⟨Z390,(R (R Z5828 u48 48) u112 112),Z390,Z390⟩,⟨Z1496,Z6719,Z1496,Z1496⟩,⟨(R (R Z2910 u88 88) u116 116),(R Z7380 u116 116),(R (R Z2910 u88 88) u116 116),(R (R Z2910 u88 88) u116 116)⟩,Z3823⟩,⟨⟨(R u79 Z659 79),Z6075,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R Z1817 u97 97),(R Z6827 u118 118),(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u127 Z3154 127),(R Z7531 u88 88),(R u127 Z3154 127),(R u127 Z3154 127)⟩,Z4800⟩,⟨⟨(R u49 (R u1 Z830 1) 49),(R Z6287 u118 118),(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u106 Z2119 106),Z6973,(R u106 Z2119 106),(R u106 Z2119 106)⟩,⟨(R Z3316 u112 112),Z7639,(R Z3316 u112 112),(R Z3316 u112 112)⟩,(R Z4999 u76 76)⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z5529 u90 90),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1311,(R Z6596 u118 118),Z1311,Z1311⟩,⟨(R (R Z2671 u20 20) u36 36),(R Z7143 u118 118),(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3615,(R Z7850 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R u1 Z426 1),(R (R Z5870 u48 48) u112 112),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1526 u22 22),(R Z6745 u116 116),(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2972,Z7422,Z2972,Z2972⟩,Z3868⟩,⟨⟨Z708,Z6119,Z708,Z708⟩,⟨(R (R Z1922 u97 97) u102 102),(R Z6867 u118 118),(R (R Z1922 u97 97) u102 102),(R (R Z1922 u97 97) u102 102)⟩,⟨Z3203,(R Z7551 u88 88),Z3203,Z3203⟩,Z4835⟩,⟨⟨(R u84 Z1004 84),(R Z6360 u88 88),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R Z2236 u108 108),(R Z7014 u118 118),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3372,(R Z7670 u116 116),Z3372,Z3372⟩,(R (R (R Z5053 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5146,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z6408,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨Z2348,(R Z7068 u88 88),Z2348,Z2348⟩,⟨Z3458,Z7714,Z3458,Z3458⟩⟩,⟨⟨(R u15 Z308 15),(R (R Z5647 u48 48) u112 112),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨Z1400,(R Z6644 u116 116),Z1400,Z1400⟩,⟨(R u63 Z2808 63),Z7298,(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3699⟩,⟨⟨(R (R (R Z506 u66 66) u76 76) u90 90),Z6000,(R (R (R Z506 u66 66) u76 76) u90 90),(R (R (R Z506 u66 66) u76 76) u90 90)⟩,⟨Z1606,Z6792,Z1606,Z1606⟩,⟨(R u127 Z3056 127),(R Z7488 u118 118),(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R Z4077 u76 76)⟩,⟨⟨(R u15 Z741 15),(R Z6164 u118 118),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2006,Z6919,Z2006,Z2006⟩,⟨(R u127 Z3248 127),Z7587,(R u127 Z3248 127),(R u127 Z3248 127)⟩,Z4902⟩⟩,⟨⟨⟨(R u1 Z104 1),Z5440,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R (R Z1205 u20 20) u22 22),Z6478,(R (R Z1205 u20 20) u22 22),(R (R Z1205 u20 20) u22 22)⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z7094 u88 88),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3539,(R Z7784 u116 116),Z3539,Z3539⟩⟩,⟨⟨Z365,Z5740,Z365,Z365⟩,⟨Z1454,Z6699,Z1454,Z1454⟩,⟨Z2871,Z7344,Z2871,Z2871⟩,Z3773⟩,⟨⟨(R u44 Z585 44),Z6030,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨(R Z1787 u36 36),Z6812,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7508 u88 88),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩,(R Z4749 u76 76)⟩,⟨⟨Z758,Z6260,Z758,Z758⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z6950 u88 88),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨(R u63 Z3265 63),Z7617,(R u63 Z3265 63),(R u63 Z3265 63)⟩,(R (R Z4967 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z5502,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z1289,Z6572,Z1289,Z1289⟩,⟨(R u49 Z2597 49),(R Z7116 u118 118),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3581,(R Z7821 u118 118),Z3581,Z3581⟩⟩,⟨⟨(R Z400 u88 88),Z5837,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1501,Z6725,Z1501,Z1501⟩,⟨(R u49 Z2921 49),(R Z7393 u118 118),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3831⟩,⟨⟨Z682,(R Z6090 u116 116),Z682,Z682⟩,⟨(R u100 (R u98 Z1857 98) 100),Z6832,(R u100 (R u98 Z1857 98) 100),(R u100 (R u98 Z1857 98) 100)⟩,⟨(R u127 Z3165 127),(R (R Z7536 u88 88) u116 116),(R u127 Z3165 127),(R u127 Z3165 127)⟩,Z4808⟩,⟨⟨(R Z939 u20 20),(R Z6296 u88 88),(R Z939 u20 20),(R Z939 u20 20)⟩,⟨(R u106 (R u98 Z2167 98) 106),Z6978,(R u106 (R u98 Z2167 98) 106),(R u106 (R u98 Z2167 98) 106)⟩,⟨Z3320,Z7653,Z3320,Z3320⟩,(R Z5010 u76 76)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5540 u90 90),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1362,Z6602,Z1362,Z1362⟩,⟨(R u49 Z2706 49),(R Z7149 u116 116),(R u49 Z2706 49),(R u49 Z2706 49)⟩,Z3619⟩,⟨⟨(R u65 Z441 65),Z5956,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u86 Z1534 86),Z6768,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨Z2987,(R Z7441 u116 116),Z2987,Z2987⟩,Z3877⟩,⟨⟨Z715,Z6128,Z715,Z715⟩,⟨(R u38 Z1928 38),(R Z6879 u118 118),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z3216,(R Z7556 u88 88),Z3216,Z3216⟩,Z4846⟩,⟨⟨(R Z1044 u22 22),(R Z6372 u88 88),(R Z1044 u22 22),(R Z1044 u22 22)⟩,⟨Z2241,(R Z7020 u118 118),Z2241,Z2241⟩,⟨Z3392,(R Z7676 u118 118),Z3392,Z3392⟩,Z5091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5187 u48 48) u112 112),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1154,(R Z6438 u116 116),Z1154,Z1154⟩,⟨(R u38 Z2368 38),(R Z7080 u118 118),(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3498,Z7719,Z3498,Z3498⟩⟩,⟨⟨(R u79 Z331 79),(R (R Z5659 u48 48) u112 112),(R u79 Z331 79),(R u79 Z331 79)⟩,⟨Z1407,Z6660,Z1407,Z1407⟩,⟨(R u63 Z2826 63),(R Z7311 u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3725⟩,⟨⟨(R u15 Z524 15),Z6008,(R u15 Z524 15),(R u15 Z524 15)⟩,⟨Z1631,(R Z6797 u88 88),Z1631,Z1631⟩,⟨(R u127 Z3063 127),(R Z7493 u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R (R Z4407 u48 48) u90 90) u112 112)⟩,⟨⟨(R u79 Z745 79),Z6234,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2025,Z6928,Z2025,Z2025⟩,⟨(R u127 Z3252 127),Z7601,(R u127 Z3252 127),(R u127 Z3252 127)⟩,(R Z4915 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5451,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1238,(R Z6488 u118 118),Z1238,Z1238⟩,⟨(R u49 Z2516 49),Z7100,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨Z3551,(R Z7795 u116 116),Z3551,Z3551⟩⟩,⟨⟨Z375,(R (R Z5748 u48 48) u112 112),Z375,Z375⟩,⟨Z1471,(R Z6706 u116 116),Z1471,Z1471⟩,⟨Z2882,(R Z7351 u118 118),Z2882,Z2882⟩,Z3795⟩,⟨⟨(R u15 Z634 15),Z6044,(R u15 Z634 15),(R u15 Z634 15)⟩,⟨(R u100 Z1796 100),Z6817,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u63 Z3125 63),(R Z7513 u88 88),(R u63 Z3125 63),(R u63 Z3125 63)⟩,Z4755⟩,⟨⟨(R u15 Z763 15),Z6272,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R Z2107 u42 42),(R Z6955 u88 88),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u63 Z3271 63),(R Z7627 u116 116),(R u63 Z3271 63),(R u63 Z3271 63)⟩,(R (R Z4977 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z5506,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨Z1295,Z6580,Z1295,Z1295⟩,⟨(R u113 Z2633 113),Z7121,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3589,(R (R Z7830 u116 116) u118 118),Z3589,Z3589⟩⟩,⟨⟨(R Z404 u88 88),(R (R Z5858 u48 48) u112 112),(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1507,Z6730,Z1507,Z1507⟩,⟨(R u113 Z2943 113),(R Z7400 u88 88),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3847⟩,⟨⟨Z691,Z6098,Z691,Z691⟩,⟨(R u38 Z1875 38),(R Z6837 u118 118),(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨Z3194,(R Z7540 u88 88),Z3194,Z3194⟩,Z4812⟩,⟨⟨(R u84 Z949 84),Z6336,(R u84 Z949 84),(R u84 Z949 84)⟩,⟨(R u106 (R u98 Z2179 98) 106),Z6985,(R u106 (R u98 Z2179 98) 106),(R u106 (R u98 Z2179 98) 106)⟩,⟨Z3327,Z7659,Z3327,Z3327⟩,(R Z5033 u76 76)⟩⟩,⟨⟨⟨Z249,(R (R (R Z5577 u48 48) u90 90) u112 112),Z249,Z249⟩,⟨Z1370,Z6616,Z1370,Z1370⟩,⟨(R u113 Z2739 113),(R Z7155 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,Z3647⟩,⟨⟨(R u65 Z450 65),Z5968,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1542,(R Z6777 u118 118),Z1542,Z1542⟩,⟨(R u106 Z2994 106),Z7462,(R u106 Z2994 106),(R u106 Z2994 106)⟩,Z3881⟩,⟨⟨Z719,Z6140,Z719,Z719⟩,⟨(R u38 Z1938 38),Z6885,(R u38 Z1938 38),(R u38 Z1938 38)⟩,⟨(R Z3225 u118 118),(R (R (R Z7564 u88 88) u116 116) u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩,Z4857⟩,⟨⟨(R u86 Z1051 86),(R Z6380 u88 88),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R u44 (R (R Z2266 u36 36) u42 42) 44),(R Z7025 u118 118),(R u44 (R (R Z2266 u36 36) u42 42) 44),(R u44 (R (R Z2266 u36 36) u42 42) 44)⟩,⟨Z3399,Z7684,Z3399,Z3399⟩,Z5100⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z5114 u90 90),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1063,(R (R Z6395 u88 88) u118 118),Z1063,Z1063⟩,⟨Z2326,(R Z7036 u118 118),Z2326,Z2326⟩,⟨Z3418,Z7701,Z3418,Z3418⟩⟩,⟨⟨(R Z268 u22 22),(R (R Z5594 u48 48) u112 112),(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1390,Z6631,Z1390,Z1390⟩,⟨Z2755,(R Z7167 u116 116),Z2755,Z2755⟩,Z3675⟩,⟨⟨Z471,Z5982,Z471,Z471⟩,⟨(R u63 (R u15 Z1569 15) 63),Z6782,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u63 Z3025 63),(R Z7472 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩,Z3979⟩,⟨⟨(R u15 Z726 15),Z6148,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R u38 (R Z1946 u34 34) 38),Z6892,(R u38 (R Z1946 u34 34) 38),(R u38 (R Z1946 u34 34) 38)⟩,⟨(R u63 Z3233 63),Z7571,(R u63 Z3233 63),(R u63 Z3233 63)⟩,Z4891⟩⟩,⟨⟨⟨Z88,(R Z5418 u90 90),Z88,Z88⟩,⟨(R Z1179 u88 88),Z6458,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R (R Z2398 u102 102) u112 112),(R Z7086 u88 88),(R (R Z2398 u102 102) u112 112),(R (R Z2398 u102 102) u112 112)⟩,⟨Z3517,Z7729,Z3517,Z3517⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z5698 u48 48) u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R u84 Z1425 84),(R Z6668 u118 118),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u127 Z2846 127),(R (R Z7317 u88 88) u116 116),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3735⟩,⟨⟨(R u79 Z556 79),(R Z6020 u116 116),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R Z1656 u88 88),(R (R Z6803 u88 88) u116 116),(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R u44 Z3091 44),(R (R Z7499 u88 88) u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩,(R (R Z4737 u76 76) u90 90)⟩,⟨⟨(R u79 Z750 79),Z6244,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u38 Z2033 38),Z6939,(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u127 Z3257 127),Z7606,(R u127 Z3257 127),(R u127 Z3257 127)⟩,(R Z4953 u76 76)⟩⟩,⟨⟨⟨Z139,Z5462,Z139,Z139⟩,⟨Z1277,Z6507,Z1277,Z1277⟩,⟨(R u113 Z2531 113),Z7107,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3566,Z7802,Z3566,Z3566⟩⟩,⟨⟨Z380,(R (R Z5824 u48 48) u112 112),Z380,Z380⟩,⟨Z1491,Z6715,Z1491,Z1491⟩,⟨(R (R (R Z2907 u88 88) u116 116) u118 118),Z7369,(R (R (R Z2907 u88 88) u116 116) u118 118),(R (R (R Z2907 u88 88) u116 116) u118 118)⟩,Z3811⟩,⟨⟨(R u79 Z656 79),Z6067,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨(R u100 Z1801 100),Z6823,(R u100 Z1801 100),(R u100 Z1801 100)⟩,⟨(R u127 Z3151 127),(R (R Z7519 u88 88) u116 116),(R u127 Z3151 127),(R u127 Z3151 127)⟩,Z4766⟩,⟨⟨(R u79 Z792 79),(R Z6284 u116 116),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R u106 Z2113 106),(R Z6968 u116 116),(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨(R u127 Z3295 127),Z7634,(R u127 Z3295 127),(R u127 Z3295 127)⟩,(R Z4989 u76 76)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5518 u90 90),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1307,(R Z6591 u116 116),Z1307,Z1307⟩,⟨Z2658,Z7127,Z2658,Z2658⟩,⟨Z3604,(R (R Z7840 u116 116) u118 118),Z3604,Z3604⟩⟩,⟨⟨(R u1 Z414 1),Z5867,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1519,Z6741,Z1519,Z1519⟩,⟨(R u113 Z2958 113),(R Z7410 u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3861⟩,⟨⟨Z697,Z6112,Z697,Z697⟩,⟨(R (R Z1918 u97 97) u102 102),(R Z6861 u118 118),(R (R Z1918 u97 97) u102 102),(R (R Z1918 u97 97) u102 102)⟩,⟨Z3199,(R Z7548 u88 88),Z3199,Z3199⟩,(R Z4825 u90 90)⟩,⟨⟨(R Z969 u81 81),(R Z6352 u88 88),(R Z969 u81 81),(R Z969 u81 81)⟩,⟨Z2189,(R Z7007 u118 118),Z2189,Z2189⟩,⟨Z3355,Z7666,Z3355,Z3355⟩,(R (R (R Z5047 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z5135,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u86 (R u82 Z1108 82) 86),(R Z6400 u88 88),(R u86 (R u82 Z1108 82) 86),(R u86 (R u82 Z1108 82) 86)⟩,⟨Z2344,(R Z7065 u116 116),Z2344,Z2344⟩,⟨Z3452,(R Z7709 u116 116),Z3452,Z3452⟩⟩,⟨⟨(R (R Z295 u66 66) u102 102),(R (R Z5628 u48 48) u112 112),(R (R Z295 u66 66) u102 102),(R (R Z295 u66 66) u102 102)⟩,⟨Z1395,Z6640,Z1395,Z1395⟩,⟨(R u38 Z2770 38),(R Z7171 u116 116),(R u38 Z2770 38),(R u38 Z2770 38)⟩,Z3683⟩,⟨⟨(R Z484 u42 42),Z5995,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z6787,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u127 Z3049 127),(R Z7483 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4069 u76 76)⟩,⟨⟨(R u15 Z734 15),(R Z6159 u116 116),(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2001,(R Z6899 u118 118),Z2001,Z2001⟩,⟨(R u63 Z3239 63),Z7581,(R u63 Z3239 63),(R u63 Z3239 63)⟩,(R (R Z4899 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z5430 u90 90),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1191,Z6466,Z1191,Z1191⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z7091 u88 88),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3524,(R Z7773 u116 116),Z3524,Z3524⟩⟩,⟨⟨Z353,Z5706,Z353,Z353⟩,⟨(R (R Z1443 u76 76) u90 90),(R Z6692 u116 116),(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R u127 Z2852 127),Z7325,(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩,⟨⟨Z579,Z6026,Z579,Z579⟩,⟨(R u49 (R u1 Z1679 1) 49),Z6809,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7504 u88 88),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩,(R Z4743 u76 76)⟩,⟨⟨(R u79 Z754 79),Z6252,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u100 Z2062 100),(R Z6946 u88 88),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R u127 Z3261 127),Z7612,(R u127 Z3261 127),(R u127 Z3261 127)⟩,(R Z4964 u76 76)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z5496,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R (R Z1285 u81 81) u90 90),(R Z6528 u118 118),(R (R Z1285 u81 81) u90 90),(R (R Z1285 u81 81) u90 90)⟩,⟨(R u49 Z2543 49),Z7112,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3575,(R Z7816 u116 116),Z3575,Z3575⟩⟩,⟨⟨Z392,(R (R Z5832 u48 48) u112 112),Z392,Z392⟩,⟨Z1497,Z6720,Z1497,Z1497⟩,⟨(R (R (R Z2911 u88 88) u116 116) u118 118),(R Z7381 u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118),(R (R (R Z2911 u88 88) u116 116) u118 118)⟩,Z3826⟩,⟨⟨(R u79 Z660 79),Z6076,(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u100 (R u98 Z1845 98) 100),Z6828,(R u100 (R u98 Z1845 98) 100),(R u100 (R u98 Z1845 98) 100)⟩,⟨(R u127 Z3162 127),(R Z7532 u88 88),(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4801⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z6288 u118 118),(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2125,Z6974,Z2125,Z2125⟩,⟨Z3317,(R Z7640 u116 116),Z3317,Z3317⟩,(R Z5001 u76 76)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z5531 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1314 u18 18),Z6598,(R Z1314 u18 18),(R Z1314 u18 18)⟩,⟨(R (R Z2672 u20 20) u36 36),Z7144,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3616,(R Z7851 u118 118),Z3616,Z3616⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z5871 u48 48) u112 112),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u86 Z1528 86),(R Z6746 u118 118),(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨Z2978,(R Z7431 u116 116),Z2978,Z2978⟩,Z3873⟩,⟨⟨Z709,Z6120,Z709,Z709⟩,⟨(R Z1923 u97 97),(R Z6871 u116 116),(R Z1923 u97 97),(R Z1923 u97 97)⟩,⟨Z3210,(R Z7553 u88 88),Z3210,Z3210⟩,Z4836⟩,⟨⟨(R u84 (R u82 Z1010 82) 84),(R Z6366 u88 88),(R u84 (R u82 Z1010 82) 84),(R u84 (R u82 Z1010 82) 84)⟩,⟨(R Z2237 u108 108),Z7016,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3373,(R Z7671 u118 118),Z3373,Z3373⟩,(R Z5054 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5168 u48 48) u112 112),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1129,Z6416,Z1129,Z1129⟩,⟨(R u38 Z2356 38),Z7071,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨Z3460,(R Z7715 u116 116),Z3460,Z3460⟩⟩,⟨⟨(R u15 Z309 15),(R (R Z5648 u48 48) u112 112),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1401,(R Z6647 u118 118),Z1401,Z1401⟩,⟨(R u63 Z2811 63),(R Z7305 u118 118),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3703⟩,⟨⟨Z512,Z6003,Z512,Z512⟩,⟨Z1617,(R Z6793 u88 88),Z1617,Z1617⟩,⟨(R u127 Z3057 127),(R Z7489 u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4097 u76 76)⟩,⟨⟨(R u79 Z742 79),Z6166,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2007,Z6923,Z2007,Z2007⟩,⟨(R u127 Z3249 127),Z7597,(R u127 Z3249 127),(R u127 Z3249 127)⟩,(R Z4906 u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5441,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z1208 u20 20) u22 22),Z6480,(R (R Z1208 u20 20) u22 22),(R (R Z1208 u20 20) u22 22)⟩,⟨(R u49 Z2509 49),Z7095,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3542,(R Z7785 u118 118),Z3542,Z3542⟩⟩,⟨⟨Z366,(R (R Z5743 u48 48) u112 112),Z366,Z366⟩,⟨Z1468,Z6700,Z1468,Z1468⟩,⟨Z2872,Z7346,Z2872,Z2872⟩,Z3774⟩,⟨⟨Z586,Z6032,Z586,Z586⟩,⟨(R Z1788 u36 36),Z6814,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R (R Z3122 u108 108) u116 116),(R (R Z7509 u88 88) u116 116),(R (R Z3122 u108 108) u116 116),(R (R Z3122 u108 108) u116 116)⟩,(R Z4750 u76 76)⟩,⟨⟨(R u15 Z759 15),Z6264,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨Z2083,(R Z6951 u88 88),Z2083,Z2083⟩,⟨(R u63 Z3266 63),Z7619,(R u63 Z3266 63),(R u63 Z3266 63)⟩,(R (R Z4968 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),(R (R Z5503 u48 48) u112 112),(R (R Z167 u20 20) u36 36),(R (R Z167 u20 20) u36 36)⟩,⟨Z1291,Z6575,Z1291,Z1291⟩,⟨(R u49 Z2598 49),Z7117,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3585,(R Z7827 u116 116),Z3585,Z3585⟩⟩,⟨⟨Z401,(R (R Z5853 u48 48) u112 112),Z401,Z401⟩,⟨Z1503,Z6727,Z1503,Z1503⟩,⟨(R u49 Z2930 49),(R (R Z7395 u116 116) u118 118),(R u49 Z2930 49),(R u49 Z2930 49)⟩,Z3832⟩,⟨⟨Z688,(R Z6091 u116 116),Z688,Z688⟩,⟨(R (R (R u100 Z1869 100) u108 108) u116 116),Z6833,(R (R (R u100 Z1869 100) u108 108) u116 116),(R (R (R u100 Z1869 100) u108 108) u116 116)⟩,⟨(R u127 Z3166 127),(R (R Z7537 u88 88) u118 118),(R u127 Z3166 127),(R u127 Z3166 127)⟩,(R (R Z4809 u48 48) u112 112)⟩,⟨⟨(R Z940 u20 20),Z6298,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z2169 106),(R Z6979 u116 116),(R u106 Z2169 106),(R u106 Z2169 106)⟩,⟨Z3324,Z7656,Z3324,Z3324⟩,(R Z5011 u76 76)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5541 u90 90),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1364,Z6604,Z1364,Z1364⟩,⟨(R u49 Z2707 49),(R Z7150 u118 118),(R u49 Z2707 49),(R u49 Z2707 49)⟩,Z3620⟩,⟨⟨(R u65 Z446 65),Z5958,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u86 Z1535 86),Z6771,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R Z2989 u42 42),(R Z7442 u118 118),(R Z2989 u42 42),(R Z2989 u42 42)⟩,Z3878⟩,⟨⟨Z716,Z6134,Z716,Z716⟩,⟨(R u38 Z1932 38),(R (R Z6881 u116 116) u118 118),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z3219,(R (R Z7561 u88 88) u116 116),Z3219,Z3219⟩,Z4853⟩,⟨⟨(R Z1045 u22 22),(R Z6374 u88 88),(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨(R u44 Z2252 44),Z7021,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3394,Z7677,Z3394,Z3394⟩,Z5097⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R Z5188 u48 48) u112 112),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97)⟩,⟨Z1167,(R Z6442 u118 118),Z1167,Z1167⟩,⟨(R u106 Z2380 106),Z7081,(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨Z3500,(R Z7720 u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u79 Z334 79),Z5660,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨Z1410,(R Z6662 u116 116),Z1410,Z1410⟩,⟨(R u127 Z2834 127),(R Z7312 u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3726⟩,⟨⟨(R u15 Z531 15),Z6014,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨Z1644,(R Z6798 u88 88),Z1644,Z1644⟩,⟨Z3071,(R Z7494 u88 88),Z3071,Z3071⟩,(R (R Z4709 u48 48) u112 112)⟩,⟨⟨(R u79 Z746 79),Z6236,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2027,(R Z6929 u116 116),Z2027,Z2027⟩,⟨(R u127 Z3253 127),(R Z7602 u116 116),(R u127 Z3253 127),(R u127 Z3253 127)⟩,(R Z4916 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5452,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1259,Z6490,Z1259,Z1259⟩,⟨(R u49 Z2517 49),Z7101,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨Z3553,(R Z7796 u118 118),Z3553,Z3553⟩⟩,⟨⟨Z376,(R (R Z5749 u48 48) u112 112),Z376,Z376⟩,⟨Z1478,(R Z6707 u116 116),Z1478,Z1478⟩,⟨Z2883,Z7364,Z2883,Z2883⟩,Z3797⟩,⟨⟨(R u79 Z645 79),(R Z6048 u88 88),(R u79 Z645 79),(R u79 Z645 79)⟩,⟨(R u100 Z1797 100),Z6818,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u63 Z3126 63),(R Z7514 u88 88),(R u63 Z3126 63),(R u63 Z3126 63)⟩,Z4756⟩,⟨⟨(R u15 Z764 15),Z6278,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R Z2108 u42 42),(R (R Z6956 u88 88) u116 116),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u63 Z3273 63),(R Z7628 u118 118),(R u63 Z3273 63),(R u63 Z3273 63)⟩,(R (R Z4978 u76 76) u90 90)⟩⟩,⟨⟨⟨Z194,Z5507,Z194,Z194⟩,⟨Z1298,Z6586,Z1298,Z1298⟩,⟨(R u113 Z2634 113),Z7122,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3591,(R Z7831 u116 116),Z3591,Z3591⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z5859 u48 48) u112 112),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1510,(R Z6734 u88 88),Z1510,Z1510⟩,⟨(R u113 Z2946 113),(R Z7402 u88 88),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3848⟩,⟨⟨Z692,Z6100,Z692,Z692⟩,⟨Z1911,Z6838,Z1911,Z1911⟩,⟨Z3195,(R Z7542 u88 88),Z3195,Z3195⟩,(R Z4813 u90 90)⟩,⟨⟨(R u84 Z950 84),(R Z6338 u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u106 (R u98 Z2180 98) 106),Z6988,(R u106 (R u98 Z2180 98) 106),(R u106 (R u98 Z2180 98) 106)⟩,⟨Z3328,Z7660,Z3328,Z3328⟩,(R Z5034 u76 76)⟩⟩,⟨⟨⟨(R u38 Z251 38),(R (R (R Z5581 u48 48) u90 90) u112 112),(R u38 Z251 38),(R u38 Z251 38)⟩,⟨Z1371,(R Z6618 u116 116),Z1371,Z1371⟩,⟨(R u113 Z2743 113),(R Z7156 u118 118),(R u113 Z2743 113),(R u113 Z2743 113)⟩,Z3649⟩,⟨⟨(R u65 Z452 65),Z5972,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u86 Z1546 86),Z6778,(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u106 Z2997 106),(R Z7466 u118 118),(R u106 Z2997 106),(R u106 Z2997 106)⟩,Z3882⟩,⟨⟨Z720,Z6142,Z720,Z720⟩,⟨(R u38 Z1939 38),Z6886,(R u38 Z1939 38),(R u38 Z1939 38)⟩,⟨(R Z3227 u118 118),(R (R Z7565 u88 88) u116 116),(R Z3227 u118 118),(R Z3227 u118 118)⟩,Z4858⟩,⟨⟨(R u86 Z1052 86),(R Z6386 u88 88),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48),(R Z7031 u116 116),(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2268 u36 36) u42 42) 44) u48 48)⟩,⟨Z3412,(R (R Z7685 u116 116) u118 118),Z3412,Z3412⟩,Z5101⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5123 u48 48) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1069,(R (R Z6396 u88 88) u118 118),Z1069,Z1069⟩,⟨Z2341,(R Z7054 u88 88),Z2341,Z2341⟩,⟨Z3420,(R Z7702 u116 116),Z3420,Z3420⟩⟩,⟨⟨(R u86 Z276 86),(R (R Z5604 u48 48) u112 112),(R u86 Z276 86),(R u86 Z276 86)⟩,⟨Z1392,Z6632,Z1392,Z1392⟩,⟨(R u38 Z2761 38),(R Z7168 u118 118),(R u38 Z2761 38),(R u38 Z2761 38)⟩,Z3679⟩,⟨⟨(R Z481 u42 42),Z5987,(R Z481 u42 42),(R Z481 u42 42)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z6784,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u63 Z3031 63),Z7473,(R u63 Z3031 63),(R u63 Z3031 63)⟩,Z3991⟩,⟨⟨(R u15 Z728 15),Z6154,(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,⟨(R u63 Z3234 63),(R Z7575 u116 116),(R u63 Z3234 63),(R u63 Z3234 63)⟩,Z4893⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5420 u90 90),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1180 u88 88),Z6459,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2401,(R Z7087 u88 88),Z2401,Z2401⟩,⟨Z3519,(R (R Z7730 u116 116) u118 118),Z3519,Z3519⟩⟩,⟨⟨(R u79 Z344 79),(R (R Z5702 u48 48) u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1427,Z6670,Z1427,Z1427⟩,⟨(R u127 Z2847 127),(R (R Z7318 u88 88) u118 118),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3739⟩,⟨⟨(R u79 Z557 79),(R Z6021 u118 118),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R Z1657 u88 88),(R (R Z6804 u88 88) u118 118),(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨Z3093,(R Z7500 u88 88),Z3093,Z3093⟩,(R Z4738 u76 76)⟩,⟨⟨(R u79 Z751 79),Z6246,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨(R u38 Z2034 38),Z6942,(R u38 Z2034 38),(R u38 Z2034 38)⟩,⟨(R u127 Z3258 127),Z7608,(R u127 Z3258 127),(R u127 Z3258 127)⟩,(R Z4955 u76 76)⟩⟩,⟨⟨⟨Z141,Z5463,Z141,Z141⟩,⟨Z1280,Z6512,Z1280,Z1280⟩,⟨(R u113 Z2534 113),Z7109,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3569,(R Z7805 u116 116),Z3569,Z3569⟩⟩,⟨⟨Z383,Z5825,Z383,Z383⟩,⟨Z1494,Z6716,Z1494,Z1494⟩,⟨(R (R (R Z2908 u88 88) u116 116) u118 118),(R Z7375 u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118),(R (R (R Z2908 u88 88) u116 116) u118 118)⟩,Z3813⟩,⟨⟨(R u79 Z657 79),Z6068,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1810,Z6825,Z1810,Z1810⟩,⟨(R u127 Z3152 127),(R (R Z7520 u88 88) u118 118),(R u127 Z3152 127),(R u127 Z3152 127)⟩,Z4767⟩,⟨⟨(R (R Z810 u76 76) u112 112),(R Z6285 u118 118),(R (R Z810 u76 76) u112 112),(R (R Z810 u76 76) u112 112)⟩,⟨(R u106 Z2115 106),Z6970,(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨(R u127 Z3297 127),Z7636,(R u127 Z3297 127),(R u127 Z3297 127)⟩,(R Z4991 u76 76)⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z5519 u90 90),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1309 u18 18),(R Z6592 u116 116),(R Z1309 u18 18),(R Z1309 u18 18)⟩,⟨(R Z2668 u36 36),Z7137,(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3613,(R Z7841 u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z415 1),Z5868,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R Z1521 u22 22),Z6742,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2961,Z7414,Z2961,Z2961⟩,Z3863⟩,⟨⟨Z702,(R Z6114 u88 88),Z702,Z702⟩,⟨(R (R Z1919 u97 97) u102 102),Z6865,(R (R Z1919 u97 97) u102 102),(R (R Z1919 u97 97) u102 102)⟩,⟨Z3200,(R (R Z7549 u88 88) u116 116),Z3200,Z3200⟩,Z4827⟩,⟨⟨(R u84 (R u82 Z998 82) 84),(R Z6354 u88 88),(R u84 (R u82 Z998 82) 84),(R u84 (R u82 Z998 82) 84)⟩,⟨(R u44 Z2191 44),Z7012,(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨Z3357,Z7667,Z3357,Z3357⟩,(R (R (R Z5051 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z5144 u48 48) u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u86 Z1110 86),Z6402,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2345,(R Z7066 u118 118),Z2345,Z2345⟩,⟨Z3454,(R Z7710 u118 118),Z3454,Z3454⟩⟩,⟨⟨(R u15 Z302 15),(R (R Z5639 u48 48) u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨Z1397,(R Z6642 u116 116),Z1397,Z1397⟩,⟨(R Z2775 u22 22),(R Z7172 u118 118),(R Z2775 u22 22),(R Z2775 u22 22)⟩,Z3686⟩,⟨⟨(R Z485 u42 42),Z5996,(R Z485 u42 42),(R Z485 u42 42)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z6790 u116 116),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u127 Z3050 127),(R Z7484 u118 118),(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R Z4071 u76 76)⟩,⟨⟨(R u15 Z735 15),(R Z6160 u116 116),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2002,Z6900,Z2002,Z2002⟩,⟨(R u63 Z3242 63),Z7584,(R u63 Z3242 63),(R u63 Z3242 63)⟩,(R (R Z4900 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5432,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1192,Z6467,Z1192,Z1192⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R Z7092 u88 88) u116 116),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨Z3525,Z7778,Z3525,Z3525⟩⟩,⟨⟨Z356,(R (R Z5728 u48 48) u112 112),Z356,Z356⟩,⟨Z1447,(R Z6695 u118 118),Z1447,Z1447⟩,⟨Z2855,(R Z7329 u116 116),Z2855,Z2855⟩,Z3767⟩,⟨⟨(R u44 Z580 44),Z6027,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨Z1765,Z6810,Z1765,Z1765⟩,⟨(R Z3119 u116 116),(R Z7505 u88 88),(R Z3119 u116 116),(R Z3119 u116 116)⟩,(R (R (R Z4747 u48 48) u76 76) u112 112)⟩,⟨⟨(R u79 Z755 79),Z6258,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨(R u100 Z2063 100),(R Z6947 u88 88),(R u100 Z2063 100),(R u100 Z2063 100)⟩,⟨(R u127 Z3263 127),Z7614,(R u127 Z3263 127),(R u127 Z3263 127)⟩,(R Z4965 u76 76)⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z5498,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1286 u81 81) u90 90),Z6532,(R (R Z1286 u81 81) u90 90),(R (R Z1286 u81 81) u90 90)⟩,⟨(R u49 Z2546 49),Z7114,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3578,Z7819,Z3578,Z3578⟩⟩,⟨⟨Z394,(R (R Z5833 u48 48) u112 112),Z394,Z394⟩,⟨Z1499,Z6722,Z1499,Z1499⟩,⟨Z2912,(R Z7385 u116 116),Z2912,Z2912⟩,Z3829⟩,⟨⟨Z671,Z6080,Z671,Z671⟩,⟨(R u100 (R u98 Z1848 98) 100),Z6830,(R u100 (R u98 Z1848 98) 100),(R u100 (R u98 Z1848 98) 100)⟩,⟨(R u127 Z3163 127),(R Z7533 u88 88),(R u127 Z3163 127),(R u127 Z3163 127)⟩,Z4802⟩,⟨⟨Z917,Z6290,Z917,Z917⟩,⟨Z2128,Z6975,Z2128,Z2128⟩,⟨Z3318,(R Z7641 u118 118),Z3318,Z3318⟩,(R (R (R Z5008 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z5538 u48 48) u90 90) u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1341,Z6599,Z1341,Z1341⟩,⟨(R (R Z2673 u20 20) u36 36),Z7145,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3617,(R (R Z7852 u116 116) u118 118),Z3617,Z3617⟩⟩,⟨⟨(R u65 Z437 65),Z5872,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1529,Z6747,Z1529,Z1529⟩,⟨Z2983,Z7437,Z2983,Z2983⟩,Z3874⟩,⟨⟨Z712,Z6122,Z712,Z712⟩,⟨(R u38 Z1926 38),(R Z6872 u118 118),(R u38 Z1926 38),(R u38 Z1926 38)⟩,⟨Z3213,(R (R Z7554 u88 88) u116 116),Z3213,Z3213⟩,Z4838⟩,⟨⟨(R (R (R u84 Z1021 84) u88 88) u116 116),(R Z6368 u88 88),(R (R (R u84 Z1021 84) u88 88) u116 116),(R (R (R u84 Z1021 84) u88 88) u116 116)⟩,⟨(R Z2238 u108 108),Z7018,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3375,Z7672,Z3375,Z3375⟩,(R Z5056 u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5179 u48 48) u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1130,Z6435,Z1130,Z1130⟩,⟨(R u38 Z2357 38),Z7076,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨Z3463,(R Z7716 u118 118),Z3463,Z3463⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z5649 u48 48) u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1404,(R Z6648 u118 118),Z1404,Z1404⟩,⟨(R u63 Z2814 63),(R Z7307 u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3704⟩,⟨⟨(R u15 Z518 15),Z6006,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨Z1629,(R Z6794 u88 88),Z1629,Z1629⟩,⟨(R u127 Z3061 127),(R Z7490 u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R (R Z4353 u48 48) u112 112)⟩,⟨⟨(R u79 Z743 79),Z6167,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2015,Z6925,Z2015,Z2015⟩,⟨(R u127 Z3250 127),Z7598,(R u127 Z3250 127),(R u127 Z3250 127)⟩,(R (R Z4907 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5443,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1235,(R Z6482 u116 116),Z1235,Z1235⟩,⟨(R u49 Z2511 49),Z7096,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨Z3546,(R Z7791 u116 116),Z3546,Z3546⟩⟩,⟨⟨Z369,Z5746,Z369,Z369⟩,⟨Z1469,(R (R Z6703 u116 116) u118 118),Z1469,Z1469⟩,⟨Z2875,Z7349,Z2875,Z2875⟩,Z3793⟩,⟨⟨(R u15 Z621 15),Z6038,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R Z1789 u36 36),(R Z6815 u116 116),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7510 u88 88) u118 118),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩,Z4753⟩,⟨⟨(R u15 Z760 15),Z6266,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z2104 u42 42),(R Z6952 u88 88),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u63 Z3268 63),(R Z7620 u116 116),(R u63 Z3268 63),(R u63 Z3268 63)⟩,(R (R (R (R Z4975 u48 48) u76 76) u90 90) u112 112)⟩⟩,⟨⟨⟨(R u84 Z173 84),(R (R Z5504 u48 48) u112 112),(R u84 Z173 84),(R u84 Z173 84)⟩,⟨Z1292,Z6578,Z1292,Z1292⟩,⟨(R u49 Z2610 49),Z7119,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3586,(R Z7828 u118 118),Z3586,Z3586⟩⟩,⟨⟨(R Z402 u88 88),Z5855,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1504,(R Z6728 u116 116),Z1504,Z1504⟩,⟨(R u49 Z2932 49),(R Z7397 u118 118),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3842⟩,⟨⟨Z689,(R Z6092 u116 116),Z689,Z689⟩,⟨Z1871,Z6835,Z1871,Z1871⟩,⟨Z3175,(R Z7538 u88 88),Z3175,Z3175⟩,Z4810⟩,⟨⟨(R Z941 u20 20),Z6304,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u106 (R u98 Z2170 98) 106),(R Z6980 u118 118),(R u106 (R u98 Z2170 98) 106),(R u106 (R u98 Z2170 98) 106)⟩,⟨Z3325,(R Z7657 u116 116),Z3325,Z3325⟩,(R Z5030 u76 76)⟩⟩,⟨⟨⟨Z244,(R (R (R Z5562 u48 48) u90 90) u112 112),Z244,Z244⟩,⟨Z1366,Z6606,Z1366,Z1366⟩,⟨(R u49 Z2719 49),Z7151,(R u49 Z2719 49),(R u49 Z2719 49)⟩,Z3642⟩,⟨⟨(R u65 Z447 65),Z5959,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u86 Z1540 86),Z6773,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R Z2990 u42 42),(R Z7458 u116 116),(R Z2990 u42 42),(R Z2990 u42 42)⟩,Z3879⟩,⟨⟨Z717,Z6135,Z717,Z717⟩,⟨(R u38 Z1933 38),(R Z6882 u116 116),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨Z3222,(R (R Z7562 u88 88) u118 118),Z3222,Z3222⟩,(R (R Z4855 u48 48) u112 112)⟩,⟨⟨(R Z1046 u22 22),(R Z6376 u88 88),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48),Z7023,(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2263 u36 36) u42 42) 44) u48 48)⟩,⟨Z3395,(R Z7682 u116 116),Z3395,Z3395⟩,(R (R Z5098 u48 48) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5189 u48 48) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1168,(R Z6444 u118 118),Z1168,Z1168⟩,⟨(R u106 Z2381 106),(R Z7082 u88 88),(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨Z3501,(R Z7721 u118 118),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z335 79),Z5661,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨Z1413,(R Z6663 u116 116),Z1413,Z1413⟩,⟨(R u127 Z2837 127),(R Z7313 u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3729⟩,⟨⟨(R u79 Z550 79),Z6016,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1645,(R Z6799 u88 88),Z1645,Z1645⟩,⟨(R u44 Z3085 44),(R Z7495 u88 88),(R u44 Z3085 44),(R u44 Z3085 44)⟩,(R (R Z4711 u48 48) u112 112)⟩,⟨⟨(R u79 Z747 79),(R Z6238 u88 88),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2028,(R Z6930 u118 118),Z2028,Z2028⟩,⟨(R u127 Z3254 127),(R Z7603 u118 118),(R u127 Z3254 127),(R u127 Z3254 127)⟩,(R (R (R Z4917 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z5453,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1260,Z6492,Z1260,Z1260⟩,⟨(R u49 Z2522 49),Z7103,(R u49 Z2522 49),(R u49 Z2522 49)⟩,⟨Z3557,Z7799,Z3557,Z3557⟩⟩,⟨⟨Z377,Z5750,Z377,Z377⟩,⟨Z1479,(R Z6711 u118 118),Z1479,Z1479⟩,⟨Z2884,Z7366,Z2884,Z2884⟩,Z3799⟩,⟨⟨(R u79 Z646 79),Z6052,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨(R u100 Z1798 100),Z6820,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u63 Z3127 63),(R Z7515 u88 88),(R u63 Z3127 63),(R u63 Z3127 63)⟩,Z4757⟩,⟨⟨(R u15 Z766 15),Z6280,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2109,(R (R Z6957 u88 88) u118 118),Z2109,Z2109⟩,⟨(R u127 Z3291 127),Z7629,(R u127 Z3291 127),(R u127 Z3291 127)⟩,(R Z4980 u76 76)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z5508,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1300,Z6587,Z1300,Z1300⟩,⟨(R u113 Z2635 113),Z7124,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3593,(R Z7832 u118 118),Z3593,Z3593⟩⟩,⟨⟨Z406,(R (R Z5863 u48 48) u112 112),Z406,Z406⟩,⟨Z1512,Z6736,Z1512,Z1512⟩,⟨(R u113 Z2947 113),(R Z7405 u88 88),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3849⟩,⟨⟨Z694,Z6106,Z694,Z694⟩,⟨Z1912,(R Z6853 u116 116),Z1912,Z1912⟩,⟨Z3196,(R (R Z7544 u88 88) u118 118),Z3196,Z3196⟩,(R Z4815 u90 90)⟩,⟨⟨(R u84 Z951 84),(R Z6342 u118 118),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨(R u106 Z2181 106),(R Z6989 u116 116),(R u106 Z2181 106),(R u106 Z2181 106)⟩,⟨Z3351,Z7663,Z3351,Z3351⟩,(R Z5042 u76 76)⟩⟩,⟨⟨⟨(R u38 Z256 38),(R (R (R Z5582 u48 48) u90 90) u112 112),(R u38 Z256 38),(R u38 Z256 38)⟩,⟨Z1381,(R Z6620 u116 116),Z1381,Z1381⟩,⟨(R u113 Z2744 113),Z7157,(R u113 Z2744 113),(R u113 Z2744 113)⟩,Z3651⟩,⟨⟨Z455,(R Z5974 u88 88),Z455,Z455⟩,⟨(R Z1549 u90 90),(R Z6779 u88 88),(R Z1549 u90 90),(R Z1549 u90 90)⟩,⟨(R u106 Z3003 106),Z7467,(R u106 Z3003 106),(R u106 Z3003 106)⟩,Z3883⟩,⟨⟨Z721,Z6143,Z721,Z721⟩,⟨(R u38 Z1940 38),(R Z6887 u88 88),(R u38 Z1940 38),(R u38 Z1940 38)⟩,⟨(R Z3228 u118 118),(R (R Z7566 u88 88) u118 118),(R Z3228 u118 118),(R Z3228 u118 118)⟩,Z4877⟩,⟨⟨(R u86 Z1053 86),(R Z6388 u88 88),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2295,(R Z7032 u118 118),Z2295,Z2295⟩,⟨Z3413,(R Z7686 u116 116),Z3413,Z3413⟩,(R Z5104 u90 90)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5124,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z1075 u81 81),(R Z6398 u88 88),(R Z1075 u81 81),(R Z1075 u81 81)⟩,⟨Z2342,Z7057,Z2342,Z2342⟩,⟨Z3434,(R Z7703 u118 118),Z3434,Z3434⟩⟩,⟨⟨(R u86 Z281 86),Z5605,(R u86 Z281 86),(R u86 Z281 86)⟩,⟨Z1393,Z6638,Z1393,Z1393⟩,⟨(R u38 Z2765 38),Z7169,(R u38 Z2765 38),(R u38 Z2765 38)⟩,Z3680⟩,⟨⟨(R Z482 u42 42),Z5988,(R Z482 u42 42),(R Z482 u42 42)⟩,⟨(R u63 (R u15 Z1573 15) 63),Z6785,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u63 Z3037 63),(R Z7476 u116 116),(R u63 Z3037 63),(R u63 Z3037 63)⟩,Z4039⟩,⟨⟨(R u15 Z731 15),Z6156,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1978,Z6895,Z1978,Z1978⟩,⟨(R u63 Z3237 63),Z7577,(R u63 Z3237 63),(R u63 Z3237 63)⟩,(R (R Z4894 u48 48) u112 112)⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R (R Z5427 u48 48) u90 90) u112 112),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1181,Z6460,Z1181,Z1181⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z7088 u88 88),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3521,(R Z7731 u116 116),Z3521,Z3521⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z5703 u48 48) u112 112),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u84 Z1429 84),Z6671,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u127 Z2849 127),(R Z7319 u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3756⟩,⟨⟨(R Z562 u76 76),(R Z6023 u118 118),(R Z562 u76 76),(R Z562 u76 76)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z6805 u88 88),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z3101,(R Z7501 u88 88),Z3101,Z3101⟩,(R Z4739 u76 76)⟩,⟨⟨(R u79 Z752 79),Z6248,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2040,(R Z6943 u116 116),Z2040,Z2040⟩,⟨(R u127 Z3259 127),(R Z7609 u116 116),(R u127 Z3259 127),(R u127 Z3259 127)⟩,(R (R (R Z4962 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z146,(R (R Z5484 u48 48) u112 112),Z146,Z146⟩,⟨(R (R Z1282 u81 81) u90 90),Z6519,(R (R Z1282 u81 81) u90 90),(R (R Z1282 u81 81) u90 90)⟩,⟨(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),Z7110,(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114),(R (R u113 (R (R Z2540 u81 81) u97 97) 113) u114 114)⟩,⟨Z3572,(R Z7812 u116 116),Z3572,Z3572⟩⟩,⟨⟨Z386,Z5826,Z386,Z386⟩,⟨Z1495,(R Z6717 u88 88),Z1495,Z1495⟩,⟨(R (R Z2909 u88 88) u118 118),Z7379,(R (R Z2909 u88 88) u118 118),(R (R Z2909 u88 88) u118 118)⟩,Z3817⟩,⟨⟨(R u79 Z658 79),Z6072,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨Z1811,(R Z6826 u116 116),Z1811,Z1811⟩,⟨(R u127 Z3153 127),(R Z7521 u88 88),(R u127 Z3153 127),(R u127 Z3153 127)⟩,(R Z4799 u90 90)⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z6286 u118 118),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u106 Z2116 106),Z6971,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u127 Z3299 127),Z7637,(R u127 Z3299 127),(R u127 Z3299 127)⟩,(R (R (R Z4998 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R (R Z5528 u48 48) u90 90) u112 112),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1310 u18 18),(R Z6595 u118 118),(R Z1310 u18 18),(R Z1310 u18 18)⟩,⟨(R (R Z2670 u20 20) u36 36),(R Z7142 u116 116),(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3614,(R (R Z7849 u116 116) u118 118),Z3614,Z3614⟩⟩,⟨⟨(R u1 Z423 1),(R (R Z5869 u48 48) u112 112),(R u1 Z423 1),(R u1 Z423 1)⟩,⟨(R Z1525 u22 22),Z6744,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2965,Z7416,Z2965,Z2965⟩,Z3866⟩,⟨⟨Z703,Z6118,Z703,Z703⟩,⟨(R (R Z1920 u97 97) u102 102),(R Z6866 u116 116),(R (R Z1920 u97 97) u102 102),(R (R Z1920 u97 97) u102 102)⟩,⟨Z3201,(R (R Z7550 u88 88) u118 118),Z3201,Z3201⟩,(R (R Z4834 u48 48) u112 112)⟩,⟨⟨(R u84 (R u82 Z999 82) 84),(R Z6358 u88 88),(R u84 (R u82 Z999 82) 84),(R u84 (R u82 Z999 82) 84)⟩,⟨Z2230,(R Z7013 u116 116),Z2230,Z2230⟩,⟨Z3359,Z7669,Z3359,Z3359⟩,(R (R (R Z5052 u48 48) u76 76) u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z5145,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u86 (R u82 Z1119 82) 86),Z6404,(R u86 (R u82 Z1119 82) 86),(R u86 (R u82 Z1119 82) 86)⟩,⟨Z2347,Z7067,Z2347,Z2347⟩,⟨Z3456,Z7712,Z3456,Z3456⟩⟩,⟨⟨(R u15 Z305 15),(R (R Z5643 u48 48) u112 112),(R u15 Z305 15),(R u15 Z305 15)⟩,⟨Z1398,(R Z6643 u116 116),Z1398,Z1398⟩,⟨Z2806,(R Z7293 u88 88),Z2806,Z2806⟩,Z3697⟩,⟨⟨(R u106 Z492 106),Z5998,(R u106 Z492 106),(R u106 Z492 106)⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z6791 u118 118),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u127 Z3051 127),(R (R Z7486 u116 116) u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R Z4075 u76 76)⟩,⟨⟨(R u15 Z737 15),(R Z6163 u118 118),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2004,(R Z6918 u88 88),Z2004,Z2004⟩,⟨(R u63 Z3247 63),(R Z7586 u118 118),(R u63 Z3247 63),(R u63 Z3247 63)⟩,Z4901⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z5439 u48 48) u112 112),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1202,Z6472,Z1202,Z1202⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R Z7093 u88 88) u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3536,(R Z7779 u116 116),Z3536,Z3536⟩⟩,⟨⟨Z359,(R (R Z5739 u48 48) u112 112),Z359,Z359⟩,⟨Z1452,(R Z6696 u118 118),Z1452,Z1452⟩,⟨Z2859,Z7331,Z2859,Z2859⟩,Z3771⟩,⟨⟨(R u44 Z581 44),Z6028,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨(R Z1786 u36 36),Z6811,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R Z3120 u108 108),(R Z7506 u88 88),(R Z3120 u108 108),(R Z3120 u108 108)⟩,(R Z4748 u76 76)⟩,⟨⟨(R u79 Z757 79),Z6259,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨(R u100 Z2075 100),(R Z6948 u88 88),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨Z3264,(R Z7615 u116 116),Z3264,Z3264⟩,(R (R Z4966 u76 76) u90 90)⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),(R (R Z5499 u48 48) u112 112),(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨(R Z1287 u81 81),Z6570,(R Z1287 u81 81),(R Z1287 u81 81)⟩,⟨Z2594,(R Z7115 u116 116),Z2594,Z2594⟩,⟨Z3579,(R Z7820 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z397,(R (R Z5834 u48 48) u112 112),Z397,Z397⟩,⟨Z1500,Z6724,Z1500,Z1500⟩,⟨(R u49 Z2920 49),(R Z7386 u118 118),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3830⟩,⟨⟨Z676,Z6088,Z676,Z676⟩,⟨(R u100 Z1851 100),Z6831,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R u127 Z3164 127),(R Z7535 u88 88),(R u127 Z3164 127),(R u127 Z3164 127)⟩,Z4807⟩,⟨⟨Z937,Z6292,Z937,Z937⟩,⟨(R Z2135 u97 97),Z6976,(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3319,Z7642,Z3319,Z3319⟩,(R Z5009 u76 76)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z5539 u90 90),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1343,Z6600,Z1343,Z1343⟩,⟨Z2700,Z7146,Z2700,Z2700⟩,Z3618⟩,⟨⟨(R u65 Z440 65),(R Z5947 u118 118),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1530,(R Z6765 u88 88),Z1530,Z1530⟩,⟨(R Z2986 u42 42),Z7440,(R Z2986 u42 42),(R Z2986 u42 42)⟩,Z3875⟩,⟨⟨Z714,Z6123,Z714,Z714⟩,⟨(R u38 Z1927 38),(R Z6878 u116 116),(R u38 Z1927 38),(R u38 Z1927 38)⟩,⟨Z3215,(R (R Z7555 u88 88) u118 118),Z3215,Z3215⟩,(R (R Z4845 u48 48) u112 112)⟩,⟨⟨Z1023,(R Z6370 u88 88),Z1023,Z1023⟩,⟨(R Z2240 u108 108),(R Z7019 u116 116),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3376,(R Z7675 u116 116),Z3376,Z3376⟩,(R Z5088 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5183 u48 48) u112 112),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1153,Z6436,Z1153,Z1153⟩,⟨Z2358,(R Z7079 u116 116),Z2358,Z2358⟩,⟨Z3465,Z7717,Z3465,Z3465⟩⟩,⟨⟨(R u79 Z328 79),Z5650,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1406,Z6651,Z1406,Z1406⟩,⟨(R u63 Z2815 63),(R Z7309 u88 88),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3706⟩,⟨⟨(R u15 Z519 15),Z6007,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨Z1630,(R Z6795 u88 88),Z1630,Z1630⟩,⟨(R u127 Z3062 127),(R Z7492 u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4355 u48 48) u112 112)⟩,⟨⟨(R u79 Z744 79),Z6168,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2024,Z6926,Z2024,Z2024⟩,⟨(R u127 Z3251 127),Z7599,(R u127 Z3251 127),(R u127 Z3251 127)⟩,(R Z4910 u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5450 u48 48) u112 112),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1236,(R Z6483 u116 116),Z1236,Z1236⟩,⟨(R u49 Z2515 49),Z7098,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3547,(R (R Z7794 u116 116) u118 118),Z3547,Z3547⟩⟩,⟨⟨Z372,(R (R Z5747 u48 48) u112 112),Z372,Z372⟩,⟨Z1470,(R (R Z6704 u116 116) u118 118),Z1470,Z1470⟩,⟨Z2878,(R Z7350 u116 116),Z2878,Z2878⟩,Z3794⟩,⟨⟨(R u15 Z622 15),Z6040,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1791,(R Z6816 u118 118),Z1791,Z1791⟩,⟨Z3124,(R Z7511 u88 88),Z3124,Z3124⟩,(R Z4754 u90 90)⟩,⟨⟨(R u15 Z761 15),Z6268,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z2105 u42 42),(R Z6953 u88 88),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u63 Z3269 63),Z7622,(R u63 Z3269 63),(R u63 Z3269 63)⟩,(R (R Z4976 u76 76) u90 90)⟩⟩,⟨⟨⟨(R u100 (R u84 Z177 84) 100),(R (R Z5505 u48 48) u112 112),(R u100 (R u84 Z177 84) 100),(R u100 (R u84 Z177 84) 100)⟩,⟨Z1294,Z6579,Z1294,Z1294⟩,⟨(R u113 Z2632 113),Z7120,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3587,Z7829,Z3587,Z3587⟩⟩,⟨⟨(R Z403 u88 88),(R (R Z5857 u48 48) u112 112),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1506,(R Z6729 u118 118),Z1506,Z1506⟩,⟨(R u113 Z2940 113),(R Z7399 u88 88),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3843⟩,⟨⟨Z690,(R Z6096 u118 118),Z690,Z690⟩,⟨(R u38 Z1873 38),(R Z6836 u116 116),(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨Z3177,(R Z7539 u88 88),Z3177,Z3177⟩,Z4811⟩,⟨⟨(R u84 Z948 84),Z6308,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u106 (R u98 Z2171 98) 106),Z6981,(R u106 (R u98 Z2171 98) 106),(R u106 (R u98 Z2171 98) 106)⟩,⟨Z3326,(R Z7658 u118 118),Z3326,Z3326⟩,(R (R (R Z5032 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨Z247,(R (R (R Z5573 u48 48) u90 90) u112 112),Z247,Z247⟩,⟨Z1369,Z6608,Z1369,Z1369⟩,⟨(R u113 Z2738 113),Z7154,(R u113 Z2738 113),(R u113 Z2738 113)⟩,Z3644⟩,⟨⟨(R u65 Z449 65),Z5966,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u86 Z1541 86),(R Z6776 u116 116),(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨Z2992,Z7460,Z2992,Z2992⟩,Z3880⟩,⟨⟨Z718,Z6136,Z718,Z718⟩,⟨(R u38 Z1934 38),(R Z6883 u118 118),(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z3224 u118 118),(R Z7563 u88 88),(R Z3224 u118 118),(R Z3224 u118 118)⟩,Z4856⟩,⟨⟨(R Z1048 u22 22),(R Z6378 u88 88),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48),(R Z7024 u116 116),(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48),(R (R u44 (R (R Z2264 u36 36) u42 42) 44) u48 48)⟩,⟨Z3397,(R Z7683 u118 118),Z3397,Z3397⟩,Z5099⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z5190,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1176 u88 88),Z6446,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2384,(R Z7083 u88 88),Z2384,Z2384⟩,⟨Z3505,(R Z7727 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u79 Z340 79),(R (R Z5683 u48 48) u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1418 u20 20),(R Z6664 u116 116),(R Z1418 u20 20),(R Z1418 u20 20)⟩,⟨(R u127 Z2840 127),(R Z7314 u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3730⟩,⟨⟨(R u79 Z551 79),(R Z6018 u116 116),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R Z1653 u88 88),(R Z6800 u88 88),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z3086,(R Z7497 u88 88),Z3086,Z3086⟩,(R Z4733 u76 76)⟩,⟨⟨(R u79 Z748 79),(R Z6240 u88 88),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2029,Z6933,Z2029,Z2029⟩,⟨(R u127 Z3255 127),Z7604,(R u127 Z3255 127),(R u127 Z3255 127)⟩,(R Z4919 u76 76)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5458,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1273,Z6500,Z1273,Z1273⟩,⟨(R u49 Z2524 49),(R Z7104 u116 116),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3563,(R Z7800 u116 116),Z3563,Z3563⟩⟩,⟨⟨Z378,Z5751,Z378,Z378⟩,⟨Z1480,(R Z6712 u118 118),Z1480,Z1480⟩,⟨Z2885,(R Z7367 u116 116),Z2885,Z2885⟩,Z3800⟩,⟨⟨(R u79 Z647 79),Z6056,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨(R u100 Z1799 100),Z6821,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u63 Z3128 63),(R Z7516 u88 88),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R (R Z4764 u48 48) u112 112)⟩,⟨⟨(R u79 Z786 79),(R Z6282 u116 116),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u106 Z2110 106),(R Z6958 u88 88),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3292 127),(R Z7631 u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩,(R (R (R Z4987 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z5510 u90 90),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1301,Z6588,Z1301,Z1301⟩,⟨(R u113 Z2636 113),(R Z7125 u116 116),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3595,(R Z7837 u116 116),Z3595,Z3595⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z5864 u48 48) u112 112),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1513,Z6737,Z1513,Z1513⟩,⟨(R u113 Z2953 113),(R Z7407 u88 88),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3854⟩,⟨⟨Z695,Z6107,Z695,Z695⟩,⟨Z1913,(R Z6854 u118 118),Z1913,Z1913⟩,⟨Z3197,(R Z7545 u88 88),Z3197,Z3197⟩,(R (R (R Z4822 u48 48) u90 90) u112 112)⟩,⟨⟨(R u84 Z952 84),(R Z6344 u118 118),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u106 (R u98 Z2182 98) 106),(R Z6990 u118 118),(R u106 (R u98 Z2182 98) 106),(R u106 (R u98 Z2182 98) 106)⟩,⟨Z3352,(R Z7664 u116 116),Z3352,Z3352⟩,(R (R (R Z5043 u48 48) u76 76) u112 112)⟩⟩,⟨⟨⟨(R u38 Z260 38),(R (R (R Z5583 u48 48) u90 90) u112 112),(R u38 Z260 38),(R u38 Z260 38)⟩,⟨Z1382,(R Z6624 u118 118),Z1382,Z1382⟩,⟨(R u113 Z2745 113),(R Z7160 u116 116),(R u113 Z2745 113),(R u113 Z2745 113)⟩,Z3671⟩,⟨⟨Z459,(R Z5976 u88 88),Z459,Z459⟩,⟨Z1553,Z6780,Z1553,Z1553⟩,⟨(R (R Z3013 u90 90) u114 114),Z7470,(R (R Z3013 u90 90) u114 114),(R (R Z3013 u90 90) u114 114)⟩,Z3885⟩,⟨⟨Z722,Z6146,Z722,Z722⟩,⟨(R u38 Z1944 38),Z6889,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R Z3229 u118 118),Z7567,(R Z3229 u118 118),(R Z3229 u118 118)⟩,(R (R Z4879 u48 48) u112 112)⟩,⟨⟨(R u86 Z1057 86),(R (R Z6390 u88 88) u116 116),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨Z2300,(R (R Z7034 u116 116) u118 118),Z2300,Z2300⟩,⟨Z3415,(R Z7687 u118 118),Z3415,Z3415⟩,(R (R (R Z5111 u48 48) u90 90) u112 112)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27279 ok27279)
