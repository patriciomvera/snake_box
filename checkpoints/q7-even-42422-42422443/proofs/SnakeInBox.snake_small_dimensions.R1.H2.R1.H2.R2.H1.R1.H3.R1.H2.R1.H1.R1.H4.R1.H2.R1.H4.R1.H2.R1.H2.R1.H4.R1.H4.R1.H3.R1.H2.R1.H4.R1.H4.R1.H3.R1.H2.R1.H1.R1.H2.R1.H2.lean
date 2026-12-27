import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1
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
private def s35023 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178821) (lf 1062963871201722388) (lf 57349)) (node (lf 4362346513) (lf 136347495284752) (lf 4362346513) (lf 4362346513)) (node (lf 8634058124478159274122) (lf 138546787221568) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 68727597867123) (lf 115462680338514) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1188959098322862084) (lf 3178861) (lf 7231952437086679138354) (lf 1188959098322862084)) (node (lf 1378133375436873746) (lf 837768497206870044) (lf 1378133375436873746) (lf 1378133375436873746)) (node (lf 103367511432038939215151126) (lf 860280996443275272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 136905641238713) (lf 765686709349597192) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5570256915) (lf 138551552344080) (lf 114361558040632) (lf 5570256915)) (node (lf 16711622837) (lf 1116992771199516718) (lf 16711622837) (lf 16711622837)) (node (lf 13060808272824844976194) (lf 891817739512496148) (lf 13060808272824844976194) (lf 13060808272824844976194)) (node (lf 2056431) (lf 9003074032256896827400) (lf 2056431) (lf 2056431))) (node (node (lf 14698127515) (lf 107214598144054) (lf 1062957271447437380) (lf 14698127515)) (node (lf 1459221259950268482) (lf 123157382692940) (lf 1459221259950268482) (lf 1459221259950268482)) (node (lf 7449960523) (lf 114362028589112) (lf 7449960523) (lf 7449960523)) (node (lf 3375389) (lf 9003056020057410568204) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335431) (lf 3342667) (lf 8707691956389057855526) (lf 1335431)) (node (lf 56628003266567) (lf 1116992771199516688) (lf 56628003266567) (lf 56628003266567)) (node (lf 114912858300559) (lf 136352864600140) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712114357) (lf 1062964968028889170) (lf 16712114357) (lf 16712114357))) (node (node (lf 13624270987) (lf 3408249) (lf 891810588660383794) (lf 13624270987)) (node (lf 8929061900174174208146) (lf 9297978754052024352796) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 67626072694811) (lf 945860934235734024) (lf 67626072694811) (lf 67626072694811)) (node (lf 16980599027) (lf 7305739390291907379208) (lf 16980599027) (lf 16980599027))) (node (node (lf 1243008891726479364) (lf 1008913529384468508) (lf 7748515319844572790844) (lf 1243008891726479364)) (node (lf 103916399648923) (lf 13422395438) (lf 103916399648923) (lf 103916399648923)) (node (lf 7315726437) (lf 1098959680724262932) (lf 7315726437) (lf 7315726437)) (node (lf 1056833) (lf 7231889365801174908940) (lf 1056833) (lf 1056833))) (node (node (lf 10478020867438799962124) (lf 138549404860480) (lf 1098992671844630602) (lf 10478020867438799962124)) (node (lf 98531217821735768159698950) (lf 927841584031465526) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 8389501035) (lf 1044940129527726140) (lf 8389501035) (lf 8389501035)) (node (lf 3326245) (lf 765693306419363860) (lf 3326245) (lf 3326245)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 945870282097836070) (lf 4630683653)) (node (lf 1908873) (lf 13422395408) (lf 1908873) (lf 1908873)) (node (lf 15034097864) (lf 1135020364117164108) (lf 15034097864) (lf 15034097864)) (node (lf 16712130791) (lf 6567671468958578475016) (lf 16712130791) (lf 16712130791))) (node (node (lf 9887797112474236461060) (lf 3408255) (lf 1062947375842787378) (lf 9887797112474236461060)) (node (lf 1098981675319574676) (lf 963880281889751068) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 16980336797) (lf 666609717040283660) (lf 16980336797) (lf 16980336797)) (node (lf 14020102025499227619436) (lf 7305793433487435923464) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 5838921751) (lf 113262784528430) (lf 1044949475376562236) (lf 5838921751)) (node (lf 12685107381) (lf 1135024762163740718) (lf 12685107381) (lf 12685107381)) (node (lf 1099008067021611204) (lf 122606687289382) (lf 1099008067021611204) (lf 1099008067021611204)) (node (lf 3350935) (lf 7748479264659274694668) (lf 3350935) (lf 3350935))) (node (node (lf 6936696433977169445004) (lf 981897981551394894) (lf 1099008065410072684) (lf 6936696433977169445004)) (node (lf 128106595147973) (lf 9298276005921082507318) (lf 128106595147973) (lf 128106595147973)) (node (lf 7449927727) (lf 107758515585092) (lf 7449927727) (lf 7449927727)) (node (lf 3457327) (lf 936849887495389204) (lf 3457327) (lf 3457327)))) (node (node (node (lf 2617434119) (lf 3408225) (lf 846770194340085802) (lf 2617434119)) (node (lf 15906349227) (lf 1117015860944044048) (lf 15906349227) (lf 15906349227)) (node (lf 14161584277) (lf 9298167937122211463254) (lf 14161584277) (lf 14161584277)) (node (lf 70926621122617) (lf 7453151213295266594824) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 113259295359110) (lf 102265520603152) (lf 7748515317645549535288) (lf 113259295359110)) (node (lf 135801968418983) (lf 9298122869240100470812) (lf 135801968418983) (lf 135801968418983)) (node (lf 1585320401457315872) (lf 1062954524816015372) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 9445872513900345131196) (lf 8707773004689676255240) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 5973155861) (lf 13423247427) (lf 936859786321412164) (lf 5973155861)) (node (lf 70922862567481) (lf 1135009372759359546) (lf 70922862567481) (lf 70922862567481)) (node (lf 15503777959) (lf 891817741525762098) (lf 15503777959) (lf 15503777959)) (node (lf 3408145) (lf 936859782563315724) (lf 3408145) (lf 3408145))) (node (node (lf 1564827) (lf 837755296490422288) (lf 1564827) (lf 1564827)) (node (lf 58829174317131) (lf 8265069188806141919290) (lf 58829174317131) (lf 58829174317131)) (node (lf 7852679251) (lf 122608834773062) (lf 7852679251) (lf 7852679251)) (node (lf 3359035) (lf 936856484565254164) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 155655) (lf 3293509) (lf 1062930883168370708) (lf 155655)) (node (lf 15033704604) (lf 12080119824) (lf 15033704604) (lf 15033704604)) (node (lf 59928551661581) (lf 981902372551442496) (lf 59928551661581) (lf 59928551661581)) (node (lf 1675405039932162148) (lf 14966980696) (lf 1675405039932162148) (lf 1675405039932162148))) (node (node (lf 1138699) (lf 3375473) (lf 936852088531943474) (lf 1138699)) (node (lf 102816619602099) (lf 927840489754443804) (lf 102816619602099) (lf 102816619602099)) (node (lf 135804116066455) (lf 1004403881100640264) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153058410315284664) (lf 6936777487219280986120) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10403094675) (lf 878301993364799516) (lf 945857082723811384) (lf 10403094675)) (node (lf 33539064487963) (lf 927843783054671918) (lf 33539064487963) (lf 33539064487963)) (node (lf 1876163) (lf 114359142178836) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 6936642381429482881036) (lf 2023615) (lf 2023615))) (node (node (lf 14698111115) (lf 102265520652346) (lf 9003074065242245660740) (lf 14698111115)) (node (lf 11953940561512599404548) (lf 1008923976355545174) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 7181262891) (lf 101160975851576) (lf 7181262891) (lf 7181262891)) (node (lf 3522845) (lf 6936723450620822208532) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1335443) (lf 3490125) (lf 846767995316830246) (lf 1335443)) (node (lf 12282290311) (lf 102259682131984) (lf 12282290311) (lf 12282290311)) (node (lf 113813078204559) (lf 1117010368754810966) (lf 113813078204559) (lf 113813078204559)) (node (lf 16443547829) (lf 127550328922200) (lf 16443547829) (lf 16443547829))) (node (node (lf 7453250302387237781643) (lf 3539321) (lf 7748542335944778924082) (lf 7453250302387237781643)) (node (lf 134702591025331) (lf 7896044218846057807900) (lf 134702591025331) (lf 134702591025331)) (node (lf 12765696389844702937114) (lf 105012487979016) (lf 12765696389844702937114) (lf 12765696389844702937114)) (node (lf 16846315707) (lf 828737104132898824) (lf 16846315707) (lf 16846315707))) (node (node (lf 99516339626117) (lf 1135014318951071772) (lf 9002893916859104002108) (lf 99516339626117)) (node (lf 9224227824150620029098) (lf 138551887888430) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 7852630117) (lf 860288695038050342) (lf 7852630117) (lf 7852630117)) (node (lf 17249018081) (lf 9002812825677532119052) (lf 17249018081) (lf 17249018081))) (node (node (lf 103914386186389) (lf 136352865214584) (lf 1062960569982320714) (lf 103914386186389)) (node (lf 127008023060679) (lf 1135007169977516086) (lf 127008023060679) (lf 127008023060679)) (node (lf 7315693645) (lf 1004411581708681284) (lf 7315693645) (lf 7315693645)) (node (lf 3260711) (lf 7231925398996240449556) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221568645) (lf 3539287) (lf 1044926379995103270) (lf 13221568645)) (node (lf 32438747488267) (lf 136352864600080) (lf 32438747488267) (lf 32438747488267)) (node (lf 12470404365078690807826) (lf 1008926169741606988) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 16577880247) (lf 936825697433911304) (lf 16577880247) (lf 16577880247))) (node (node (lf 1171471) (lf 3539327) (lf 7231970454783723536440) (lf 1171471)) (node (lf 65424767508531) (lf 1135017067730141212) (lf 65424767508531) (lf 65424767508531)) (node (lf 2072733) (lf 882810539720867852) (lf 2072733) (lf 2072733)) (node (lf 139105067245805) (lf 882780299661443080) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14429642887) (lf 123156241842222) (lf 1044938474623008828) (lf 14429642887)) (node (lf 16980091067) (lf 837769598329110582) (lf 16980091067) (lf 16980091067)) (node (lf 7047274535) (lf 1098983323579875366) (lf 7047274535) (lf 7047274535)) (node (lf 3408135) (lf 9002857861673805905932) (lf 3408135) (lf 3408135))) (node (node (lf 221207) (lf 981902379597906006) (lf 1099005860212703320) (lf 221207)) (node (lf 128106595147913) (lf 963872580610555962) (lf 128106595147913) (lf 128106595147913)) (node (lf 131407344877774) (lf 1062957271447273535) (lf 131407344877774) (lf 131407344877774)) (node (lf 3195187) (lf 8707691946493453205524) (lf 3195187) (lf 3195187)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 882798991359115306) (lf 10134560903)) (node (lf 1941645) (lf 819740897712652316) (lf 1941645) (lf 1941645)) (node (lf 2007189) (lf 9298276025712291807322) (lf 2007189) (lf 2007189)) (node (lf 70926621024345) (lf 8559955857719852957704) (lf 70926621024345) (lf 70926621024345))) (node (node (lf 1224988445433233416) (lf 13423108112) (lf 9002893914660080746552) (lf 1224988445433233416)) (node (lf 9076653869361651925142) (lf 100067638165550) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 17248821457) (lf 860278798225293332) (lf 17248821457) (lf 17248821457)) (node (lf 1007735) (lf 1044949471886901256) (lf 1007735) (lf 1007735))) (node (node (lf 10330573028833030750228) (lf 13087703116) (lf 8707773037675025088580) (lf 10330573028833030750228)) (node (lf 11806492703664705601568) (lf 117659824472128) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 8121032805) (lf 1098976173398417458) (lf 8121032805) (lf 8121032805)) (node (lf 3522833) (lf 9002920912068589207564) (lf 3522833) (lf 3522833))) (node (node (lf 1826967) (lf 963856087935844368) (lf 1826967) (lf 1826967)) (node (lf 99739700883462732043010058) (lf 9298167921729048674362) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8255332403) (lf 1098987173548294214) (lf 8255332403) (lf 8255332403)) (node (lf 3506491) (lf 8707745989688981749780) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 9518817189505810874372) (lf 3227975) (lf 9003074038853966594068) (lf 9518817189505810874372)) (node (lf 2392068) (lf 117659824472080) (lf 2392068) (lf 2392068)) (node (lf 1495254455082844172) (lf 1008926169741606976) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 136905641320629) (lf 129757339058284) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5033287691) (lf 3506545) (lf 936856486578520114) (lf 5033287691)) (node (lf 133603213615283) (lf 1116991674104348700) (lf 133603213615283) (lf 133603213615283)) (node (lf 1108007568553853078) (lf 882780300131205128) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 2056315) (lf 936846588155150344) (lf 2056315) (lf 2056315))) (node (node (lf 14161207443) (lf 109964250284060) (lf 1044936275599753272) (lf 14161207443)) (node (lf 32439015923739) (lf 13422297134) (lf 32439015923739) (lf 32439015923739)) (node (lf 1892515) (lf 1004418175557320724) (lf 1892515) (lf 1892515)) (node (lf 8658067577) (lf 666609716570521612) (lf 8658067577) (lf 8658067577))) (node (node (lf 15944730714125) (lf 1008908582051905594) (lf 8560235114981610897478) (lf 15944730714125)) (node (lf 1026930679425286276) (lf 1135030263480287328) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 15906726059) (lf 1044940129259290680) (lf 15906726059) (lf 15906726059)) (node (lf 3473695) (lf 936839991890591764) (lf 3473695) (lf 3473695)))) (node (node (node (lf 872488965) (lf 3490127) (lf 882796792335859750) (lf 872488965)) (node (lf 1515687) (lf 1135009369000722448) (lf 1515687) (lf 1515687)) (node (lf 8781650092566125265038) (lf 1135026966287581274) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8121147495) (lf 134153237332056) (lf 8121147495) (lf 8121147495))) (node (node (lf 42333143932939) (lf 3391869) (lf 945870282903142450) (lf 42333143932939)) (node (lf 103916265447573) (lf 85767007764508) (lf 103916265447573) (lf 103916265447573)) (node (lf 14698504347) (lf 1044909887320743944) (lf 14698504347) (lf 14698504347)) (node (lf 9298289549712696230074) (lf 7231970428395444469768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 810733704834072708) (lf 107214597963822) (lf 9002902924058358759484) (lf 810733704834072708)) (node (lf 1548349) (lf 123151745384494) (lf 1548349) (lf 1548349)) (node (lf 958565) (lf 882810541465698342) (lf 958565) (lf 958565)) (node (lf 3219847) (lf 936849886958518284) (lf 3219847) (lf 3219847))) (node (node (lf 88521223348365) (lf 117660831105100) (lf 9003074068540780544074) (lf 88521223348365)) (node (lf 118211393151111) (lf 1135017069474971702) (lf 118211393151111) (lf 118211393151111)) (node (lf 16980484325) (lf 114362363404356) (lf 16980484325) (lf 16980484325)) (node (lf 3195179) (lf 7748434233061047418900) (lf 3195179) (lf 3195179)))) (node (node (node (lf 882786900221427845) (lf 3293529) (lf 9002812842170206535722) (lf 882786900221427845)) (node (lf 1342130966965346314) (lf 136347495530512) (lf 1342130966965346314) (lf 1342130966965346314)) (node (lf 16309215443) (lf 1135043453861691468) (lf 16309215443) (lf 16309215443)) (node (lf 9150697582724241866934) (lf 9002641686692668473352) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 5301739535) (lf 89620666875920) (lf 7748479288848530505784) (lf 5301739535)) (node (lf 30239992635415) (lf 1116978477548535836) (lf 30239992635415) (lf 30239992635415)) (node (lf 778327) (lf 114362028228620) (lf 778327) (lf 778327)) (node (lf 141304224719085) (lf 7453376393276635529224) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 3825393685) (lf 138549404860462) (lf 9003056046445689634876) (lf 3825393685)) (node (lf 1135011022429913244) (lf 1008906384169500726) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 16040927463) (lf 882798991828877354) (lf 16040927463) (lf 16040927463)) (node (lf 3293449) (lf 7748515293456293724172) (lf 3293449) (lf 3293449))) (node (node (lf 86441664369572614215221262) (lf 1008926176385433690) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 128107132035209) (lf 109963645648954) (lf 128107132035209) (lf 128107132035209)) (node (lf 1657395038999380072) (lf 1098986069003329604) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3326259) (lf 7453331363877431509012) (lf 3326259) (lf 3326259)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 891806190613872682) (lf 13355835527)) (node (lf 61026049810471) (lf 85767007617052) (lf 61026049810471) (lf 61026049810471)) (node (lf 48934106587207) (lf 12818571352) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643491687329514818043960) (lf 747672310840082440) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 1204243) (lf 117658683621392) (lf 8707755016679445807160) (lf 1204243)) (node (lf 4362543159) (lf 12080218158) (lf 4362543159) (lf 4362543159)) (node (lf 876645) (lf 1004400583371014164) (lf 876645) (lf 876645)) (node (lf 974959) (lf 8560235080896750436360) (lf 974959) (lf 974959))) (node (node (lf 3959660571) (lf 123157382692931) (lf 1044949475913433156) (lf 3959660571)) (node (lf 581699) (lf 138550545711168) (lf 581699) (lf 581699)) (node (lf 16712016101) (lf 846777891391242296) (lf 16712016101) (lf 16712016101)) (node (lf 3277077) (lf 1062963870664851468) (lf 3277077) (lf 3277077))) (node (node (lf 1318945) (lf 12079972368) (lf 1318945) (lf 1318945)) (node (lf 129207314800843) (lf 123158724870208) (lf 129207314800843) (lf 129207314800843)) (node (lf 16443662547) (lf 122609506795594) (lf 16443662547) (lf 16443662547)) (node (lf 3350935) (lf 9002902902068126203924) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335429) (lf 3162443) (lf 9002812839971183280166) (lf 1335429)) (node (lf 19596607492) (lf 138550545711120) (lf 19596607492) (lf 19596607492)) (node (lf 12322920488879339945998) (lf 1135043453861691456) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16980582645) (lf 115461539430482) (lf 16980582645) (lf 16980582645))) (node (node (lf 10403029131) (lf 3309941) (lf 8707746006181656166450) (lf 10403029131)) (node (lf 133603213598867) (lf 900819991501651996) (lf 133603213598867) (lf 133603213598867)) (node (lf 8120901719) (lf 1004411577682149384) (lf 8120901719) (lf 8120901719)) (node (lf 8389615675) (lf 8707664918298619166728) (lf 8389615675) (lf 8389615675))) (node (node (lf 7748434236364146507923) (lf 927848736091652124) (lf 9003074058645175894072) (lf 7748434236364146507923)) (node (lf 94905178124558541550665754) (lf 119852807749678) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990851) (lf 1044940126843371540) (lf 1990851) (lf 1990851)) (node (lf 1056889) (lf 6789149493632830849036) (lf 1056889) (lf 1056889))) (node (node (lf 33537319477261) (lf 13086851136) (lf 9003056051943247773766) (lf 33537319477261)) (node (lf 12027736550504854511682) (lf 9150422830154240180278) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16846250155) (lf 882810542942093372) (lf 16846250155) (lf 16846250155)) (node (lf 3195173) (lf 9002758786880050085908) (lf 3195173) (lf 3195173)))) (node (node (node (lf 1409392645) (lf 3227987) (lf 891803991590617126) (lf 1409392645)) (node (lf 15637880999) (lf 119852807749648) (lf 15637880999) (lf 15637880999)) (node (lf 123159329751240) (lf 963883575726948428) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986798679) (lf 1099005865245966440) (lf 7986798679) (lf 7986798679))) (node (node (lf 9887580933094851559428) (lf 3506557) (lf 945853784188928050) (lf 9887580933094851559428)) (node (lf 846777897163571348) (lf 1008892084880932892) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 16980386011) (lf 1098983321566609416) (lf 16980386011) (lf 16980386011)) (node (lf 68727732019261) (lf 7748479262460251439112) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 450583) (lf 13086752814) (lf 8560199080687033729084) (lf 450583)) (node (lf 68723839311901) (lf 1117005965339246638) (lf 68723839311901) (lf 68723839311901)) (node (lf 15638241477) (lf 1004411579695415334) (lf 15638241477) (lf 15638241477)) (node (lf 3285391) (lf 7231970430594467725324) (lf 3285391) (lf 3285391))) (node (node (lf 103914386137229) (lf 136347495530563) (lf 129756331606104) (lf 103914386137229)) (node (lf 8486430125394151096454) (lf 9150512902146787754038) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 909415) (lf 945863680263340100) (lf 909415) (lf 909415)) (node (lf 3326251) (lf 6936804515414115024916) (lf 3326251) (lf 3326251)))) (node (node (node (lf 2617319431) (lf 3490139) (lf 828755795830571050) (lf 2617319431)) (node (lf 1053944578863022218) (lf 1135020364117164048) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728709) (lf 9298140911126400680014) (lf 1728709) (lf 1728709)) (node (lf 66528440393785) (lf 6789068426640514777096) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 5301723143) (lf 12080930832) (lf 9002857885863061717048) (lf 5301723143)) (node (lf 93696104730989123407757334) (lf 8265069172313467502620) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1827031) (lf 105012756414476) (lf 1827031) (lf 1827031)) (node (lf 16980549869) (lf 936859782294880264) (lf 16980549869) (lf 16980549869))) (node (node (lf 2214764553) (lf 102266662314042) (lf 891820484265033796) (lf 2214764553)) (node (lf 516151) (lf 109963646500922) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 882803388063408178) (lf 16040911047) (lf 16040911047)) (node (lf 3244301) (lf 9002893890470824935436) (lf 3244301) (lf 3244301))) (node (node (lf 1564833) (lf 1135030264486920288) (lf 1564833) (lf 1564833)) (node (lf 1044949476249747592) (lf 981886979388571706) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 202318730330216) (lf 122609506762822) (lf 202318730330216) (lf 202318730330216)) (node (lf 3473719) (lf 8560136008302017871892) (lf 3473719) (lf 3473719)))) (node (node (node (lf 7305658333200028598407) (lf 3178857) (lf 1044928579018358826) (lf 7305658333200028598407)) (node (lf 1466419) (lf 1008892084880785436) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 666607518017028104) (lf 48934106488855) (lf 48934106488855)) (node (lf 136905775554745) (lf 7231889363602151653384) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 5570207763) (lf 123158389325840) (lf 8560199078488010473528) (lf 5570207763)) (node (lf 1405189058732695606) (lf 138550545711150) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 843843) (lf 860290892853379092) (lf 843843) (lf 843843)) (node (lf 2105583) (lf 1062924286098604040) (lf 2105583) (lf 2105583))) (node (node (lf 85232590957988797898440714) (lf 138551552802940) (lf 8560235113882099269700) (lf 85232590957988797898440714)) (node (lf 1630403) (lf 138551888347260) (lf 1630403) (lf 1630403)) (node (lf 1925227) (lf 1004410481391730744) (lf 1925227) (lf 1925227)) (node (lf 3408153) (lf 1044912086343942156) (lf 3408153) (lf 3408153))) (node (node (lf 6509830173) (lf 13422149648) (lf 6509830173) (lf 6509830173)) (node (lf 1053962173398212802) (lf 117653516156992) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 16846315731) (lf 1044946171204460618) (lf 16846315731) (lf 16846315731)) (node (lf 3473729) (lf 9002920916466635718676) (lf 3473729) (lf 3473729)))))) (node (node (node (node (node (lf 90117) (lf 3195205) (lf 1098992668220751892) (lf 90117)) (node (lf 6509830161) (lf 138546786975760) (lf 6509830161) (lf 6509830161)) (node (lf 59928551710789) (lf 963883575726948416) (lf 59928551710789) (lf 59928551710789)) (node (lf 13724936103172250681444) (lf 122609641062482) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13490004103) (lf 3244397) (lf 828760193877082162) (lf 13490004103)) (node (lf 1378164162030911539) (lf 98966516006940) (lf 1378164162030911539) (lf 1378164162030911539)) (node (lf 103367511432038939215052822) (lf 860285394489851912) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 141303956185273) (lf 8707628889501600137224) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 5570453523) (lf 89620667023388) (lf 1044949475108126776) (lf 5570453523)) (node (lf 136351858475188) (lf 102258876825646) (lf 136351858475188) (lf 136351858475188)) (node (lf 1892581) (lf 891794096455729172) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 6124985642184786214924) (lf 2056383) (lf 2056383))) (node (node (lf 12550627475) (lf 1008913531129298998) (lf 1098986069003272260) (lf 12550627475)) (node (lf 1459208065340948484) (lf 136351522422860) (lf 1459208065340948484) (lf 1459208065340948484)) (node (lf 7449960491) (lf 114361558097976) (lf 7449960491) (lf 7449960491)) (node (lf 3391773) (lf 9003074034455920082956) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1204363) (lf 3375437) (lf 9002839861568947552294) (lf 1204363)) (node (lf 56628540137479) (lf 1135007169977434128) (lf 56628540137479) (lf 56628540137479)) (node (lf 131405666967751) (lf 138551887888460) (lf 131405666967751) (lf 131405666967751)) (node (lf 16980549861) (lf 1098993765584617535) (lf 16980549861) (lf 16980549861))) (node (node (lf 11476885643) (lf 3424633) (lf 8560181060790966075442) (lf 11476885643)) (node (lf 8929061901273685835922) (lf 837755296893321244) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 12765696389844703002698) (lf 945830694914506760) (lf 12765696389844703002698) (lf 12765696389844703002698)) (node (lf 16980599019) (lf 7453313342881852227592) (lf 16980599019) (lf 16980599019))) (node (node (lf 99516339626131) (lf 1116999920441557020) (lf 882808886963765308) (lf 99516339626131)) (node (lf 102816351084699) (lf 117661166649390) (lf 102816351084699) (lf 102816351084699)) (node (lf 7852597349) (lf 1099000914557960212) (lf 7852597349) (lf 7852597349)) (node (lf 8657838145) (lf 765688908372852748) (lf 8657838145) (lf 8657838145))) (node (node (lf 10478020865789331144716) (lf 138551552344128) (lf 8560235117180634153034) (lf 10478020865789331144716)) (node (lf 118211393167559) (lf 981884780365217846) (lf 118211393167559) (lf 118211393167559)) (node (lf 7315742797) (lf 1098983325056270396) (lf 7315742797) (lf 7315742797)) (node (lf 3162407) (lf 8560054943508725055508) (lf 3162407) (lf 3162407)))) (node (node (node (lf 565253) (lf 3424599) (lf 114360350081062) (lf 565253)) (node (lf 15637880969) (lf 117661166649360) (lf 15637880969) (lf 15637880969)) (node (lf 1728595) (lf 1008923970718318668) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 6789032397843495747592) (lf 16712130775) (lf 16712130775))) (node (node (lf 10537246859) (lf 3441023) (lf 1098976173398622258) (lf 10537246859)) (node (lf 1098981675520925844) (lf 981894680399265820) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 2072801) (lf 860278797688422412) (lf 2072801) (lf 2072801)) (node (lf 114852675792889672658419772) (lf 7453367386077380771848) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 12282159251) (lf 117660831105070) (lf 1062963873886076988) (lf 12282159251)) (node (lf 103916399665309) (lf 1117015860944044078) (lf 103916399665309) (lf 103916399665309)) (node (lf 1892455) (lf 1044940128051331110) (lf 1892455) (lf 1892455)) (node (lf 3416479) (lf 846753701665669132) (lf 3416479) (lf 3416479))) (node (node (lf 270363) (lf 1008919579315667022) (lf 1044950569250914386) (lf 270363)) (node (lf 110514274869385) (lf 109963645550650) (lf 110514274869385) (lf 110514274869385)) (node (lf 7449731119) (lf 122608700555332) (lf 7449731119) (lf 7449731119)) (node (lf 3506479) (lf 7748461254658811691028) (lf 3506479) (lf 3506479)))) (node (node (node (lf 4765048839) (lf 3440993) (lf 7305793452179133595690) (lf 4765048839)) (node (lf 15906201741) (lf 1135030259721961488) (lf 15906201741) (lf 15906201741)) (node (lf 16443400341) (lf 9298276023513268551766) (lf 16443400341) (lf 16443400341)) (node (lf 66528306077785) (lf 936830095480487944) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 9346855575561) (lf 10939269136) (lf 882806687940509752) (lf 9346855575561)) (node (lf 135801968418967) (lf 8265123215508996046876) (lf 135801968418967) (lf 135801968418967)) (node (lf 12987084341976450662432) (lf 1062926485121916940) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056887) (lf 9002920909869565952008) (lf 1056887) (lf 1056887))) (node (node (lf 3825475593) (lf 13423370420) (lf 7748542345840383574084) (lf 3825475593)) (node (lf 11806208975238779568160) (lf 13423247424) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 9076870068535266164902) (lf 1004418177570586674) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3440913) (lf 7748542315054057996300) (lf 3440913) (lf 3440913))) (node (node (lf 1826971) (lf 85766202163216) (lf 1826971) (lf 1826971)) (node (lf 50032947060747) (lf 9298086856935755857978) (lf 50032947060747) (lf 50032947060747)) (node (lf 7852679219) (lf 1044943978019749958) (lf 7852679219) (lf 7852679219)) (node (lf 3391803) (lf 7748515297854340235284) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 548871) (lf 3342661) (lf 1098959680724205588) (lf 548871)) (node (lf 1368227) (lf 13423247376) (lf 1368227) (lf 1368227)) (node (lf 1495254455082893380) (lf 1008923970718318656) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 1675407238955417700) (lf 127557309030504) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 1812045835) (lf 3441009) (lf 846774592386596914) (lf 1812045835)) (node (lf 100617462112403) (lf 963869286773473308) (lf 100617462112403) (lf 100617462112403)) (node (lf 1108007568553951430) (lf 860290892048072712) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1121531563521933496) (lf 7231925392399170682888) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12013707411) (lf 89620667170844) (lf 8560235107285029503032) (lf 12013707411)) (node (lf 67624059232307) (lf 1008908577555300398) (lf 67624059232307) (lf 67624059232307)) (node (lf 1876131) (lf 122609506353172) (lf 1876131) (lf 1876131)) (node (lf 1958079) (lf 7231790286609372577804) (lf 1958079) (lf 1958079))) (node (node (lf 14698373275) (lf 102265520750650) (lf 8707773038774536716358) (lf 14698373275)) (node (lf 15369576645) (lf 1135024765922148438) (lf 15369576645) (lf 15369576645)) (node (lf 16040960235) (lf 105015709204536) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 7231871355800711905300) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1597587) (lf 3359055) (lf 7305793449980110340134) (lf 1597587)) (node (lf 15503646887) (lf 963872580610506768) (lf 15503646887) (lf 15503646887)) (node (lf 8781650092566125297862) (lf 1135024767264325718) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298276040563618513076) (lf 129749620555839) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1155085) (lf 3187075) (lf 909824987169898546) (lf 1155085)) (node (lf 103915996995733) (lf 8264979100320919928860) (lf 103915996995733) (lf 103915996995733)) (node (lf 14698569931) (lf 74773166751752) (lf 14698569931) (lf 14698569931)) (node (lf 16846250203) (lf 8560117987306438590472) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537312389) (lf 12080930862) (lf 7453376421863937851452) (lf 10537312389)) (node (lf 9224227824150620029082) (lf 113254932774958) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 7315693637) (lf 1004403883113906214) (lf 7315693637) (lf 7315693637)) (node (lf 141304157634784) (lf 6936804511016068513804) (lf 141304157634784) (lf 141304157634784))) (node (node (lf 10537361557) (lf 138551887888451) (lf 1098989367538155594) (lf 10537361557)) (node (lf 118210990497927) (lf 109963377213494) (lf 118210990497927) (lf 118210990497927)) (node (lf 8389501005) (lf 909834889686761540) (lf 8389501005) (lf 8389501005)) (node (lf 3309863) (lf 7305712375291212873748) (lf 3309863) (lf 3309863)))) (node (node (node (lf 10000375941) (lf 3178841) (lf 1062940778773020710) (lf 10000375941)) (node (lf 58827831894059) (lf 138551887888400) (lf 58827831894059) (lf 58827831894059)) (node (lf 12470512451469747699730) (lf 1135026961187029068) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 16577781975) (lf 7748263089678137262088) (lf 16577781975) (lf 16577781975))) (node (node (lf 1140973579) (lf 10939293712) (lf 7305757431078695960632) (lf 1140973579)) (node (lf 31339772698647) (lf 927827290380402716) (lf 31339772698647) (lf 31339772698647)) (node (lf 138553499271324) (lf 882782499154460684) (lf 138553499271324) (lf 138553499271324)) (node (lf 16980599029) (lf 8560172030501967134728) (lf 16980599029) (lf 16980599029))) (node (node (lf 14429905047) (lf 123158389325870) (lf 1062952873400926268) (lf 14429905047)) (node (lf 12685058205) (lf 100067638247478) (lf 12685058205) (lf 12685058205)) (node (lf 7449927751) (lf 1098969576328912934) (lf 7449927751) (lf 7449927751)) (node (lf 3424519) (lf 7305793435686459179020) (lf 3424519) (lf 3424519))) (node (node (lf 221199) (lf 1008923977362178134) (lf 1099008059235991640) (lf 221199)) (node (lf 128107132035269) (lf 1008908577555349562) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449976937) (lf 1062957277017636932) (lf 7449976937) (lf 7449976937)) (node (lf 3227955) (lf 9002839851673342902292) (lf 3227955) (lf 3227955)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 8560172049193664806954) (lf 11208302727)) (node (lf 15906349197) (lf 837755296490569756) (lf 15906349197) (lf 15906349197)) (node (lf 16443285653) (lf 9298276029010826690656) (lf 16443285653) (lf 16443285653)) (node (lf 66527500640313) (lf 8707529810309797806088) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 1224996691971784716) (lf 13086851088) (lf 936857586492817464) (lf 1224996691971784716)) (node (lf 9076653869361651826838) (lf 102266661453870) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101206689) (lf 747678908379611156) (lf 15101206689) (lf 15101206689)) (node (lf 1007727) (lf 1062963870396416008) (lf 1007727) (lf 1007727))) (node (node (lf 10330573028833030750216) (lf 117659825102934) (lf 9002920942854914785348) (lf 10330573028833030750216)) (node (lf 11806492703664705568800) (lf 119858847760448) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 1621361843598311524) (lf 1098983324385181746) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391763) (lf 945870280353005580) (lf 3391763) (lf 3391763))) (node (node (lf 1564815) (lf 1008892084880637968) (lf 1564815) (lf 1564815)) (node (lf 99740291179273090748661770) (lf 9298276008120105762874) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7718199347) (lf 1098987168514957382) (lf 7718199347) (lf 7718199347)) (node (lf 3522875) (lf 9002893894868871446548) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 1106053) (lf 3260743) (lf 7231889380094826070054) (lf 1106053)) (node (lf 2392164) (lf 119858847760400) (lf 2392164) (lf 2392164)) (node (lf 1695823) (lf 1117012562409111616) (lf 1695823) (lf 1695823)) (node (lf 16980549875) (lf 134154378797172) (lf 16980549875) (lf 16980549875))) (node (node (lf 2885902347) (lf 3539313) (lf 7748515314347014651954) (lf 2885902347)) (node (lf 102816619585683) (lf 1135006072613863452) (lf 102816619585683) (lf 102816619585683)) (node (lf 9076798001593970114710) (lf 1004410478170505224) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8389615731) (lf 7748434226463977652232) (lf 8389615731) (lf 8389615731))) (node (node (lf 12013756563) (lf 89620667269148) (lf 1062950674377670712) (lf 12013756563)) (node (lf 67623924949035) (lf 5100797998) (lf 67623924949035) (lf 67623924949035)) (node (lf 1990891) (lf 105013293285396) (lf 1990891) (lf 1990891)) (node (lf 1056893) (lf 8559955859918876213260) (lf 1056893) (lf 1056893))) (node (node (lf 33537051025429) (lf 1008913531397734458) (lf 1044943972181147718) (lf 33537051025429)) (node (lf 1630279) (lf 1135043457619820664) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 1062954527768805432) (lf 16040943819) (lf 16040943819)) (node (lf 3490079) (lf 747678907909849108) (lf 3490079) (lf 3490079)))) (node (node (node (lf 1409359877) (lf 3539279) (lf 8560172046994641551398) (lf 1409359877)) (node (lf 1368201) (lf 13422297104) (lf 1368201) (lf 1368201)) (node (lf 8781650092016033906830) (lf 1117015866312949856) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8121147479) (lf 134148203995224) (lf 8121147479) (lf 8121147479))) (node (node (lf 15944059559941) (lf 3416479) (lf 114361155387442) (lf 15944059559941)) (node (lf 134702859493557) (lf 927827290380304412) (lf 134702859493557) (lf 134702859493557)) (node (lf 16846119067) (lf 1062954524547579912) (lf 16846119067) (lf 16846119067)) (node (lf 2072701) (lf 7305757404690416893960) (lf 2072701) (lf 2072701))) (node (node (lf 1237015) (lf 102265520603182) (lf 936859785784541244) (lf 1237015)) (node (lf 35738222026781) (lf 136347495530542) (lf 35738222026781) (lf 35738222026781)) (node (lf 827461) (lf 882796792805621798) (lf 827461) (lf 827461)) (node (lf 3227907) (lf 828739303156154380) (lf 3227907) (lf 3227907))) (node (node (lf 103914654638229) (lf 119859854393420) (lf 115462680281170) (lf 103914654638229)) (node (lf 127007486173319) (lf 963870381587398710) (lf 127007486173319) (lf 127007486173319)) (node (lf 138554371817700) (lf 122609506746436) (lf 138554371817700) (lf 138554371817700)) (node (lf 3244331) (lf 801722103438393364) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1105927) (lf 3359067) (lf 7231952432688632627242) (lf 1105927)) (node (lf 12550758539) (lf 138546787221520) (lf 12550758539) (lf 12550758539)) (node (lf 14430134419) (lf 8043744299713359953998) (lf 14430134419) (lf 14430134419)) (node (lf 2039929) (lf 6124985639985762959368) (lf 2039929) (lf 2039929))) (node (node (lf 3154239499) (lf 107212852920336) (lf 846777890921480248) (lf 3154239499)) (node (lf 65424633258023) (lf 1134992876326453276) (lf 65424633258023) (lf 65424633258023)) (node (lf 778319) (lf 945860934504169484) (lf 778319) (lf 778319)) (node (lf 17249050869) (lf 891787498916200456) (lf 17249050869) (lf 17249050869))) (node (node (lf 5972877333) (lf 138551552344110) (lf 7453376426261984362564) (lf 5972877333)) (node (lf 1564735) (lf 1116992775226589238) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 114360618573866) (lf 16577798375) (lf 16577798375)) (node (lf 3326217) (lf 882782498684698636) (lf 3326217) (lf 3326217))) (node (node (lf 1319067) (lf 1117012567442522202) (lf 1319067) (lf 1319067)) (node (lf 1044949476249747652) (lf 1008916280176803898) (lf 1044949476249747652) (lf 1044949476249747652)) (node (lf 202317522370664) (lf 1099000917779185732) (lf 202317522370664) (lf 202317522370664)) (node (lf 3359031) (lf 936852086518677524) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11208417415) (lf 3260771) (lf 909820589123387434) (lf 11208417415)) (node (lf 11142328850567594852390) (lf 927827290380156956) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 65426915254355) (lf 860264503768612872) (lf 65426915254355) (lf 65426915254355)) (node (lf 113643749955258445145505848) (lf 8560036922513145774088) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 1543675923) (lf 117660831105040) (lf 9002902921859335503928) (lf 1543675923)) (node (lf 66524816023607) (lf 119858847760430) (lf 66524816023607) (lf 66524816023607)) (node (lf 942181) (lf 860288693830090772) (lf 942181) (lf 942181)) (node (lf 115457138689183988937637950) (lf 8707809033486695284744) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 6107144219) (lf 123158390014048) (lf 1062963874422947908) (lf 6107144219)) (node (lf 614467) (lf 13423247436) (lf 614467) (lf 614467)) (node (lf 15638241481) (lf 882806686598291512) (lf 15638241481) (lf 15638241481)) (node (lf 3293461) (lf 1098992667683880972) (lf 3293461) (lf 3293461))) (node (node (lf 270365) (lf 100059182383120) (lf 270365) (lf 270365)) (node (lf 120410416439435) (lf 136352864600128) (lf 120410416439435) (lf 120410416439435)) (node (lf 16443662515) (lf 945866978798223434) (lf 16443662515) (lf 16443662515)) (node (lf 3375425) (lf 909808494495481876) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1597573) (lf 3195211) (lf 6936804525309719674918) (lf 1597573)) (node (lf 1368103) (lf 100059853537296) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339913230) (lf 117661166649420) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 139104933028021) (lf 115455096979538) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 11476770955) (lf 3342709) (lf 9002893911361545863218) (lf 11476770955)) (node (lf 6863008549520194945170) (lf 819740899189112860) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 8120967257) (lf 909801897895477256) (lf 8120967257) (lf 8120967257)) (node (lf 8255332443) (lf 9002812823478508863496) (lf 8255332443) (lf 8255332443))) (node (node (lf 1220629) (lf 963877533110681628) (lf 7305793462074738245692) (lf 1220629)) (node (lf 94905178124558541550600218) (lf 123151745286190) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1990819) (lf 1044916484390510612) (lf 1990819) (lf 1990819)) (node (lf 8658034785) (lf 6936723446222775697420) (lf 8658034785) (lf 8658034785))) (node (node (lf 33537050976269) (lf 123156241842240) (lf 114362766000202) (lf 33537050976269)) (node (lf 12027664488512300269574) (lf 9297996782744185028662) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772246187) (lf 882808887433527356) (lf 15772246187) (lf 15772246187)) (node (lf 3227941) (lf 6789167512429386874900) (lf 3227941) (lf 3227941)))) (node (node (node (lf 106501) (lf 3277139) (lf 9002902911963730853926) (lf 106501)) (node (lf 15637733513) (lf 123151745286160) (lf 15637733513) (lf 15637733513)) (node (lf 14027440328) (lf 981897974504865868) (lf 14027440328) (lf 14027440328)) (node (lf 7986798647) (lf 1099005860212703327) (lf 7986798647) (lf 7986798647))) (node (node (lf 9887797105876965343236) (lf 3539325) (lf 8560235103986494619698) (lf 9887797105876965343236)) (node (lf 1098981675520925874) (lf 1116978477548437532) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 15101288605) (lf 1098953083654496264) (lf 15101288605) (lf 15101288605)) (node (lf 70926889558125) (lf 846751502642413576) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 712727) (lf 13423370286) (lf 8707773033276978577468) (lf 712727)) (node (lf 1423172670715281436) (lf 1135020364117164078) (lf 1423172670715281436) (lf 1423172670715281436)) (node (lf 16443613413) (lf 945860936248999974) (lf 16443613413) (lf 16443613413)) (node (lf 3293443) (lf 7305757406889440149516) (lf 3293443) (lf 3293443))) (node (node (lf 10537312397) (lf 136352529055820) (lf 134154378182744) (lf 10537312397)) (node (lf 8486466154191170060422) (lf 8265123229802647207990) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 909391) (lf 1004418178778546244) (lf 909391) (lf 909391)) (node (lf 3359023) (lf 7231952420594004721684) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4764803079) (lf 3539291) (lf 8560118005998136262698) (lf 4764803079)) (node (lf 1548459) (lf 1008923970718318608) (lf 1548459) (lf 1548459)) (node (lf 2007251) (lf 9150593980134220103758) (lf 2007251) (lf 2007251)) (node (lf 66528440295513) (lf 6936642379230459625480) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 5301985295) (lf 13087703056) (lf 7305793459875714990136) (lf 5301985295)) (node (lf 101717107957927) (lf 9150512887853136592924) (lf 101717107957927) (lf 101717107957927)) (node (lf 1827023) (lf 76972190007308) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 7748542312855034740744) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 3825475605) (lf 102266661527610) (lf 8560181070686570725444) (lf 3825475605)) (node (lf 516143) (lf 102266661601338) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 882810542271004722) (lf 16040911015) (lf 16040911015)) (node (lf 3293453) (lf 7453376395475658784780) (lf 3293453) (lf 3293453))) (node (node (lf 1826977) (lf 1135043458626453624) (lf 1826977) (lf 1826977)) (node (lf 1044949476249731208) (lf 1008908577555447866) (lf 1044949476249731208) (lf 1044949476249731208)) (node (lf 1990771) (lf 945864779774967878) (lf 1990771) (lf 1990771)) (node (lf 3506487) (lf 8707709960891962720276) (lf 3506487) (lf 3506487)))) (node (node (node (lf 1122313) (lf 3211625) (lf 1062942977796276266) (lf 1122313)) (node (lf 32439284424723) (lf 1116978477548290076) (lf 32439284424723) (lf 32439284424723)) (node (lf 65426915254295) (lf 1004384089891045384) (lf 65426915254295) (lf 65426915254295)) (node (lf 136905775456441) (lf 7305676339897124077576) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 3422740499) (lf 136350381572112) (lf 8707773031077955321912) (lf 3422740499)) (node (lf 12416639157) (lf 100059853537326) (lf 12416639157) (lf 12416639157)) (node (lf 942187) (lf 882810540257738772) (lf 942187) (lf 942187)) (node (lf 2105567) (lf 1098953083654438920) (lf 2105567) (lf 2105567))) (node (node (lf 10537361555) (lf 107214598045750) (lf 8707809066472044118084) (lf 10537361555)) (node (lf 1663171) (lf 113261777895500) (lf 1663171) (lf 1663171)) (node (lf 8255283307) (lf 891813887665029176) (lf 8255283307) (lf 8255283307)) (node (lf 3424537) (lf 1062926485121859596) (lf 3424537) (lf 3424537))) (node (node (lf 270353) (lf 5100650512) (lf 270353) (lf 270353)) (node (lf 981897982089117834) (lf 119852807848000) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 16846315699) (lf 1062960575552520266) (lf 16846315699) (lf 16846315699)) (node (lf 3506497) (lf 945870280889876500) (lf 3506497) (lf 3506497)))))) (node (node (node (node (node (lf 155653) (lf 3227973) (lf 8560235087493820203028) (lf 155653)) (node (lf 6510092321) (lf 100067638165520) (lf 6510092321) (lf 6510092321)) (node (lf 42336231399437) (lf 1117005965339246656) (lf 42336231399437) (lf 42336231399437)) (node (lf 13724936103172250681444) (lf 13960208472) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 13490004101) (lf 3342701) (lf 9002839868166017318962) (lf 13490004101)) (node (lf 1378164161762451474) (lf 109963243651100) (lf 1378164161762451474) (lf 1378164161762451474)) (node (lf 135804116164807) (lf 860288693024784392) (lf 135804116164807) (lf 135804116164807)) (node (lf 1153058410315284712) (lf 9002776794681489833992) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 82814444134824463330082835) (lf 98966986522652) (lf 1062963873617641528) (lf 82814444134824463330082835)) (node (lf 1531963) (lf 109963645501486) (lf 1531963) (lf 1531963)) (node (lf 1925349) (lf 909808494965243924) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 6567707499954620760076) (lf 2023663) (lf 2023663))) (node (node (lf 14698111123) (lf 1116999922186387510) (lf 8707908145663846449220) (lf 14698111123)) (node (lf 11953940561512599404548) (lf 138550545711180) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 8255266891) (lf 945860937456959544) (lf 8255266891) (lf 8255266891)) (node (lf 3473693) (lf 6567788569145960087572) (lf 3473693) (lf 3473693)))) (node (node (node (lf 1335435) (lf 3391821) (lf 7231970444888118886438) (lf 1335435)) (node (lf 1324114368627269638) (lf 102258876825616) (lf 1324114368627269638) (lf 1324114368627269638)) (node (lf 114912858267791) (lf 981897981886939214) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664461493) (lf 1098993765584724050) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 13624369291) (lf 3449251) (lf 9002902918560800620594) (lf 13624369291)) (node (lf 103916265447603) (lf 900822190524940316) (lf 103916265447603) (lf 103916265447603)) (node (lf 12765570287405265141786) (lf 1004418174752014344) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 16980598971) (lf 936849886690082824) (lf 16980598971) (lf 16980598971))) (node (node (lf 10537312403) (lf 1134996726765027356) (lf 8560172059089269456956) (lf 10537312403)) (node (lf 138001260109995) (lf 123158724870190) (lf 138001260109995) (lf 138001260109995)) (node (lf 7047258181) (lf 860280998456541222) (lf 7047258181) (lf 7047258181)) (node (lf 17249050873) (lf 7231925394598193938444) (lf 17249050873) (lf 17249050873))) (node (node (lf 10478020867438799912972) (lf 117661167542358) (lf 8707809069770579001418) (lf 10478020867438799912972)) (node (lf 127007486189767) (lf 1008906378532094006) (lf 127007486189767) (lf 127007486189767)) (node (lf 68726792478797) (lf 891820491177246788) (lf 68726792478797) (lf 68726792478797)) (node (lf 3211559) (lf 8707628896098669903892) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9463472261) (lf 3473751) (lf 1062963872409681958) (lf 9463472261)) (node (lf 127555698213000) (lf 119860189937680) (lf 127555698213000) (lf 127555698213000)) (node (lf 63227757748243) (lf 1117010363385823308) (lf 63227757748243) (lf 63227757748243)) (node (lf 16712130743) (lf 7231754255613330292744) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537246853) (lf 3473791) (lf 9003056040948131495986) (lf 10537246853)) (node (lf 1499191) (lf 1008916278163537948) (lf 1499191) (lf 1499191)) (node (lf 1843357) (lf 860280996711710732) (lf 1843357) (lf 1843357)) (node (lf 14020102025499227619388) (lf 936856483759947784) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 14429642899) (lf 119857706909742) (lf 1098992670905106492) (lf 14429642899)) (node (lf 139100906021045) (lf 1135030259721961518) (lf 139100906021045) (lf 139100906021045)) (node (lf 7986815079) (lf 1044926379995160614) (lf 7986815079) (lf 7986815079)) (node (lf 3482023) (lf 8560136003903971360780) (lf 3482023) (lf 3482023))) (node (node (lf 270351) (lf 1117005970372755534) (lf 1098993765584666706) (lf 270351)) (node (lf 128107132035271) (lf 102259682181178) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040943823) (lf 1044942878508122180) (lf 16040943823) (lf 16040943823)) (node (lf 3522863) (lf 828743701202665492) (lf 3522863) (lf 3522863)))) (node (node (node (lf 79187223900077411688054791) (lf 3473761) (lf 7453367404769078444074) (lf 79187223900077411688054791)) (node (lf 1548429) (lf 1135043453861691408) (lf 1548429) (lf 1548429)) (node (lf 2007237) (lf 9150593986731289870426) (lf 2007237) (lf 2007237)) (node (lf 66528306077753) (lf 7748299118475156291592) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 18143082815497) (lf 4496818192) (lf 8560172056890246201400) (lf 18143082815497)) (node (lf 7010591510958326464662) (lf 9298167905236374257692) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1585337444088922144) (lf 1098983321835044876) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 1056879) (lf 945870280084570120) (lf 1056879) (lf 1056879))) (node (node (lf 5972959241) (lf 12080930892) (lf 909834882774548548) (lf 5972959241)) (node (lf 11806492703664705601592) (lf 12080218176) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1908841) (lf 97862440968242) (lf 1908841) (lf 1908841)) (node (lf 3457297) (lf 909804096448970764) (lf 3457297) (lf 3457297))) (node (node (lf 1237135) (lf 109961631989776) (lf 1237135) (lf 1237135)) (node (lf 58829979639883) (lf 9150566947541339553850) (lf 58829979639883) (lf 58829979639883)) (node (lf 7986896947) (lf 1044943972181205062) (lf 7986896947) (lf 7986896947)) (node (lf 3440955) (lf 882786896731209748) (lf 3440955) (lf 3440955))))) (node (node (node (node (lf 155659) (lf 3162439) (lf 8707908119275567382548) (lf 155659)) (node (lf 1400995) (lf 12080218128) (lf 1400995) (lf 1400995)) (node (lf 1495237412451287052) (lf 1117010363385823296) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1675407239156768868) (lf 127558315802728) (lf 1675407239156768868) (lf 1675407239156768868))) (node (node (lf 2885787659) (lf 3457393) (lf 7305793456577180106802) (lf 2885787659)) (node (lf 133602945179827) (lf 981883685282988060) (lf 133602945179827) (lf 133602945179827)) (node (lf 999917328870719638) (lf 882780298319224840) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 1153058410315186360) (lf 7305712368694143107080) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14161191059) (lf 85766403784732) (lf 8707809059874974351416) (lf 14161191059)) (node (lf 33539064422427) (lf 1116994970222805038) (lf 33539064422427) (lf 33539064422427)) (node (lf 1925351) (lf 945860935041040404) (lf 1925351) (lf 1925351)) (node (lf 9445859000902036996286) (lf 7453151215494289850380) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8043618171440365453450) (lf 963877535123947578) (lf 114362497564742) (lf 8043618171440365453450)) (node (lf 13490495621) (lf 1117012566435889242) (lf 13490495621) (lf 13490495621)) (node (lf 16846266603) (lf 101161445818424) (lf 16846266603) (lf 16846266603)) (node (lf 3408159) (lf 7305658332095684329492) (lf 3408159) (lf 3408159)))) (node (node (node (lf 7158066364012550996100) (lf 3408207) (lf 936856485773213734) (lf 7158066364012550996100)) (node (lf 15503515783) (lf 1008908577555300368) (lf 15503515783) (lf 15503515783)) (node (lf 8191291231262545068174) (lf 1008926176720978010) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 2023543) (lf 129755190755416) (lf 2023543) (lf 2023543))) (node (node (lf 15944059559947) (lf 3219847) (lf 8560199075189475590194) (lf 15944059559947)) (node (lf 134702859460787) (lf 9150422815860589019164) (lf 134702859460787) (lf 134702859460787)) (node (lf 14698569883) (lf 122604674023432) (lf 14698569883) (lf 14698569883)) (node (lf 16846250171) (lf 8707691939896383438856) (lf 16846250171) (lf 16846250171))) (node (node (lf 12147990677) (lf 13087703086) (lf 7748524327043827548220) (lf 12147990677)) (node (lf 9224227824150619963546) (lf 117653516156974) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 893029) (lf 860290894061338662) (lf 893029) (lf 893029)) (node (lf 3162371) (lf 7231952416195958210572) (lf 3162371) (lf 3162371))) (node (node (lf 10537361549) (lf 113262784528460) (lf 8707908148962381332554) (lf 10537361549)) (node (lf 127007083520135) (lf 1008916279908368438) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429788191944845590604) (lf 909834883244310596) (lf 13429788191944845590604) (lf 13429788191944845590604)) (node (lf 3326247) (lf 7453286327881157722132) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3211609) (lf 1098969576328855590) (lf 13221601413)) (node (lf 1342104577880973322) (lf 117653516156944) (lf 1342104577880973322) (lf 1342104577880973322)) (node (lf 12470512453668770955282) (lf 1117015860944044108) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 16577781943) (lf 630578720528236552) (lf 16577781943) (lf 16577781943))) (node (node (lf 1140973575) (lf 10939293742) (lf 7453331383668640809016) (lf 1140973575)) (node (lf 65424767508519) (lf 963856087936237596) (lf 65424767508519) (lf 65424767508519)) (node (lf 794719) (lf 891817738975625228) (lf 794719) (lf 794719)) (node (lf 139105067245757) (lf 8707745983091911983112) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 963870385950048390) (lf 136350381572142) (lf 1098981670956761148) (lf 963870385950048390)) (node (lf 16980091061) (lf 109963378065462) (lf 16980091061) (lf 16980091061)) (node (lf 7986798631) (lf 1099000915765919782) (lf 7986798631) (lf 7986798631)) (node (lf 3457287) (lf 7453367388276404027404) (lf 3457287) (lf 3457287))) (node (node (lf 188431) (lf 1117010368419266646) (lf 9003074085033454960744) (lf 188431)) (node (lf 114912455598217) (lf 1116994970222854202) (lf 114912455598217) (lf 114912455598217)) (node (lf 8657936489) (lf 1062957271447494724) (lf 8657936489) (lf 8657936489)) (node (lf 3277107) (lf 7231970434992514236436) (lf 3277107) (lf 3277107)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 8707746001783609655338) (lf 13355786375)) (node (lf 129754989936780) (lf 85766202310684) (lf 129754989936780) (lf 129754989936780)) (node (lf 134154513055892) (lf 105014501302310) (lf 134154513055892) (lf 134154513055892)) (node (lf 113643749955258445950943288) (lf 9002677715489687502856) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 1224996691971784712) (lf 113260637044752) (lf 7748524324844804292664) (lf 1224996691971784712)) (node (lf 9076653868811560468630) (lf 12080119854) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1153045214564843680) (lf 801722101760671764) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 1007711) (lf 1098992667415445512) (lf 1007711) (lf 1007711))) (node (node (lf 1269787) (lf 117660831875158) (lf 945870284111102020) (lf 1269787)) (node (lf 1597507) (lf 123157382692928) (lf 1597507) (lf 1597507)) (node (lf 16712016103) (lf 1098976173398679602) (lf 16712016103) (lf 16712016103)) (node (lf 3178773) (lf 114358605250572) (lf 3178773) (lf 3178773))) (node (node (lf 1826959) (lf 1116978477548142608) (lf 1826959) (lf 1826959)) (node (lf 99740291233316286277107722) (lf 13422395456) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 16577896691) (lf 1099000917913403462) (lf 16577896691) (lf 16577896691)) (node (lf 3178813) (lf 891794095985967124) (lf 3178813) (lf 3178813))))) (node (node (node (node (lf 1138821) (lf 3293511) (lf 7231925408891845099558) (lf 1138821)) (node (lf 19596607492) (lf 123157382692880) (lf 19596607492) (lf 19596607492)) (node (lf 61028197556295) (lf 1117015860944044096) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104664576181) (lf 134154378182751) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 5033517067) (lf 3178869) (lf 882803389405626418) (lf 5033517067)) (node (lf 133603213631667) (lf 6863008536317934354460) (lf 133603213631667) (lf 133603213631667)) (node (lf 66526963769431) (lf 891817738707189768) (lf 66526963769431) (lf 66526963769431)) (node (lf 8389615723) (lf 801715506368626696) (lf 8389615723) (lf 8389615723))) (node (node (lf 14161240211) (lf 85767007789084) (lf 1098979471933505592) (lf 14161240211)) (node (lf 67623924949019) (lf 113254932676654) (lf 67623924949019) (lf 67623924949019)) (node (lf 1925315) (lf 81370236518420) (lf 1925315) (lf 1925315)) (node (lf 8658067553) (lf 8707529812508821061644) (lf 8658067553) (lf 8658067553))) (node (node (lf 33537051025421) (lf 10939367488) (lf 1062958370959065158) (lf 33537051025421)) (node (lf 47834057990151) (lf 837769590544482358) (lf 47834057990151) (lf 47834057990151)) (node (lf 16040943787) (lf 1062950674377728056) (lf 16040943787) (lf 16040943787)) (node (lf 3522847) (lf 8560036929110215540756) (lf 3522847) (lf 3522847)))) (node (node (node (lf 73733) (lf 3162451) (lf 8707745999584586399782) (lf 73733)) (node (lf 1908903) (lf 5100797968) (lf 1908903) (lf 1908903)) (node (lf 123709085573321) (lf 1135030264822464608) (lf 123709085573321) (lf 123709085573321)) (node (lf 8121147447) (lf 1062977068226936936) (lf 8121147447) (lf 8121147447))) (node (node (lf 42332338626565) (lf 3441021) (lf 1044949474705473586) (lf 42332338626565)) (node (lf 134702591025301) (lf 963856087936139292) (lf 134702591025301) (lf 134702591025301)) (node (lf 9224371956382669815962) (lf 1062924286098661384) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 68727732084845) (lf 7453331357280361742344) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 188435) (lf 10939269166) (lf 7748542341442337062972) (lf 188435)) (node (lf 68723839311931) (lf 138546787221550) (lf 68723839311931) (lf 68723839311931)) (node (lf 15906709733) (lf 1004410480183771174) (lf 15906709733) (lf 15906709733)) (node (lf 3252619) (lf 8707691942095406694412) (lf 3252619) (lf 3252619))) (node (node (lf 10805813389) (lf 123156241842252) (lf 1044950576230367314) (lf 10805813389)) (node (lf 8486466157489772093634) (lf 1116992771199696950) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 1957999) (lf 945863679390810175) (lf 1957999) (lf 1957999)) (node (lf 3260715) (lf 8560090972305744085012) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1006706695) (lf 3391835) (lf 7453313361573549899818) (lf 1006706695)) (node (lf 15772115115) (lf 963883575726948368) (lf 15772115115) (lf 15772115115)) (node (lf 14698569875) (lf 9150548944137946316878) (lf 14698569875) (lf 14698569875)) (node (lf 66528440393833) (lf 6272559592575707807752) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 5301723147) (lf 10939121680) (lf 8560136028093227171896) (lf 5301723147)) (node (lf 65424633159703) (lf 7896134290838605381660) (lf 65424633159703) (lf 65424633159703)) (node (lf 1843423) (lf 945832893937762316) (lf 1843423) (lf 1843423)) (node (lf 141304224719037) (lf 8707754990291166740488) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 3825393673) (lf 100067639058486) (lf 936857587298123844) (lf 3825393673)) (node (lf 532543) (lf 1135007173736103990) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 105014769680426) (lf 15638257863) (lf 15638257863)) (node (lf 3178765) (lf 8560172032700990390284) (lf 3178765) (lf 3178765))) (node (node (lf 1319063) (lf 1135026965952036954) (lf 1319063) (lf 1319063)) (node (lf 936859236700815496) (lf 1135017069743407162) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 202318730346604) (lf 909835982755938374) (lf 202318730346604) (lf 202318730346604)) (node (lf 3408183) (lf 7748479269057321205780) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13355901063) (lf 3309923) (lf 114360618516522) (lf 13355901063)) (node (lf 11142328850567594852366) (lf 963856087935991836) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 48934106587159) (lf 666607515869544456) (lf 48934106587159) (lf 48934106587159)) (node (lf 113643749955257345633878072) (lf 9002758780282980319240) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1812111379) (lf 119859854393360) (lf 936859785516105784) (lf 1812111379)) (node (lf 8120639543) (lf 123157382692910) (lf 8120639543) (lf 8120639543)) (node (lf 876647) (lf 828743701672427540) (lf 876647) (lf 876647)) (node (lf 2105595) (lf 9002956938666584981512) (lf 2105595) (lf 2105595))) (node (node (lf 3959644179) (lf 136351522422851) (lf 1098992671441977412) (lf 3959644179)) (node (lf 680003) (lf 117661167419478) (lf 680003) (lf 680003)) (node (lf 16712016073) (lf 882810542673657912) (lf 16712016073) (lf 16712016073)) (node (lf 3326229) (lf 8560235083095773691916) (lf 3326229) (lf 3326229))) (node (node (lf 2214830097) (lf 102258474074128) (lf 2214830097) (lf 2214830097)) (node (lf 129206509461643) (lf 138551887888448) (lf 129206509461643) (lf 129206509461643)) (node (lf 16577880275) (lf 111057050468426) (lf 16577880275) (lf 16577880275)) (node (lf 3408193) (lf 8560199058696801173524) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1138823) (lf 3244363) (lf 7231952430489609371686) (lf 1138823)) (node (lf 30239724199943) (lf 109963377033232) (lf 30239724199943) (lf 30239724199943)) (node (lf 114912858300615) (lf 119860189937740) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712114405) (lf 1044950575089516626) (lf 16712114405) (lf 16712114405))) (node (node (lf 13624254603) (lf 3252619) (lf 936857586090164274) (lf 13624254603)) (node (lf 8929061901273753084066) (lf 8264961085922410414108) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 1549304248956297302) (lf 114362028195848) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 8255332411) (lf 6936804508817045258248) (lf 8255332411) (lf 8255332411))) (node (node (lf 1946329107) (lf 981891931620196380) (lf 7453367414664683094076) (lf 1946329107)) (node (lf 94905178124557991190806554) (lf 136347495432238) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 8929278100447367282850) (lf 1062930883168428052) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 936839991353720844) (lf 8658034753) (lf 8658034753))) (node (node (lf 10477894764999764770828) (lf 123158389325888) (lf 1044949476316086346) (lf 10477894764999764770828)) (node (lf 12027736546106338197510) (lf 109963377115190) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9224444023324234301610) (lf 891816085010505788) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3260709) (lf 7231889370199221420052) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630618117) (lf 3293523) (lf 909818390100131878) (lf 4630618117)) (node (lf 1515657) (lf 136347495432208) (lf 1515657) (lf 1515657)) (node (lf 15034097870) (lf 1008919572671742028) (lf 15034097870) (lf 15034097870)) (node (lf 7986667575) (lf 1099008059235991647) (lf 7986667575) (lf 7986667575))) (node (node (lf 9887797112474236461066) (lf 3359103) (lf 9002956961756329164850) (lf 9887797112474236461066)) (node (lf 9002857885867424759956) (lf 1134992876326354972) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 2072795) (lf 1099000913752653832) (lf 2072795) (lf 2072795)) (node (lf 70926889558077) (lf 8560136001704948105224) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 3691175955) (lf 10939367470) (lf 9002920938456868274236) (lf 3691175955)) (node (lf 1423205656265465914) (lf 1008923970718318638) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 15906676933) (lf 945847187588923430) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 7453331359479384997900) (lf 3318163) (lf 3318163))) (node (node (lf 12684861589) (lf 138549404860492) (lf 1062977069367787624) (lf 12684861589)) (node (lf 8486466157489704943750) (lf 9298140897932261146678) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 909359) (lf 107758045659199) (lf 909359) (lf 909359)) (node (lf 3408175) (lf 7305739396888977145876) (lf 3408175) (lf 3408175)))) (node (node (node (lf 2617368583) (lf 3318163) (lf 8707691958588081111082) (lf 2617368583)) (node (lf 1400973) (lf 1117010363385823248) (lf 1400973) (lf 1400973)) (node (lf 1728661) (lf 8265123247394833252438) (lf 1728661) (lf 1728661)) (node (lf 66528440295481) (lf 7231790284410349322248) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 13892706443) (lf 100066497314832) (lf 7453367412465659838520) (lf 13892706443)) (node (lf 135802102669491) (lf 9298086840443081441308) (lf 135802102669491) (lf 135802102669491)) (node (lf 1843297) (lf 1044940126306500620) (lf 1843297) (lf 1843297)) (node (lf 16980549821) (lf 909801897425715208) (lf 16980549821) (lf 16980549821))) (node (node (lf 3825377289) (lf 12080930880) (lf 8707755023276515573828) (lf 3825377289)) (node (lf 1564859) (lf 1008908583192756282) (lf 1564859) (lf 1564859)) (node (lf 16577781959) (lf 882803389875388466) (lf 16577781959) (lf 16577781959)) (node (lf 3326221) (lf 891789697939456012) (lf 3326221) (lf 3326221))) (node (node (lf 1269911) (lf 85764994203664) (lf 1269911) (lf 1269911)) (node (lf 1663051) (lf 1116994970222952506) (lf 1663051) (lf 1663051)) (node (lf 7986913395) (lf 108864469663814) (lf 7986913395) (lf 7986913395)) (node (lf 3522871) (lf 7305793440084505690132) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1140924423) (lf 3260777) (lf 1098971775352111146) (lf 1140924423)) (node (lf 63225878470707) (lf 1134992876326207516) (lf 63225878470707) (lf 63225878470707)) (node (lf 103367511432038939215151174) (lf 860278797419986952) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 141303956283625) (lf 7453250292487068925960) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 5570224147) (lf 138549404860432) (lf 9002920936257845018680) (lf 5570224147)) (node (lf 136901614297269) (lf 109963377033262) (lf 136901614297269) (lf 136901614297269)) (node (lf 876611) (lf 882786897200971796) (lf 876611) (lf 876611)) (node (lf 2105535) (lf 8707908112678497615880) (lf 2105535) (lf 2105535))) (node (node (lf 10537361547) (lf 109964250497078) (lf 9002956971651933814852) (lf 10537361547)) (node (lf 1728707) (lf 117659824472140) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1004411580903374904) (lf 7315742795) (lf 7315742795)) (node (lf 3490073) (lf 1098955282677694476) (lf 3490073) (lf 3490073))) (node (node (lf 532513) (lf 119852807602192) (lf 532513) (lf 532513)) (node (lf 1053955576127045770) (lf 123151745384512) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16309182643) (lf 1062960569982378058) (lf 16309182643) (lf 16309182643)) (node (lf 3522881) (lf 114359142121492) (lf 3522881) (lf 3522881)))))) (node (node (node (node (node (lf 90119) (lf 3260741) (lf 1044916484390453268) (lf 90119)) (node (lf 15100813469) (lf 102266661453840) (lf 15100813469) (lf 15100813469)) (node (lf 59928551710733) (lf 1135020364117164096) (lf 59928551710733) (lf 59928551710733)) (node (lf 1675407239156768882) (lf 13959422040) (lf 1675407239156768882) (lf 1675407239156768882))) (node (node (lf 109960357789828) (lf 3285391) (lf 7231970451485188653106) (lf 109960357789828)) (node (lf 1378164162030886930) (lf 98966516105244) (lf 1378164162030886930) (lf 1378164162030886930)) (node (lf 118211661586583) (lf 828737104602660872) (lf 118211661586583) (lf 118211661586583)) (node (lf 9445854497302812360888) (lf 6789203534629336137736) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 10134659219) (lf 107214464581660) (lf 1098992670636671032) (lf 10134659219)) (node (lf 33539064487979) (lf 102259682132014) (lf 33539064487979) (lf 33539064487979)) (node (lf 1990885) (lf 114362028294164) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 6789068428839538032652) (lf 2023647) (lf 2023647))) (node (node (lf 12550627467) (lf 1135014320695902262) (lf 9003056050843736145988) (lf 12550627467)) (node (lf 1459221259480481796) (lf 1135020367875637326) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255266859) (lf 945857083193573432) (lf 8255266859) (lf 8255266859)) (node (lf 3490077) (lf 6789149498030877360148) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1597579) (lf 3457357) (lf 936852087726637094) (lf 1597579)) (node (lf 1324114369164140550) (lf 109963645501456) (lf 1324114369164140550) (lf 1324114369164140550)) (node (lf 131405532717255) (lf 1008923977697722454) (lf 131405532717255) (lf 131405532717255)) (node (lf 16980549813) (lf 127556167467096) (lf 16980549813) (lf 16980549813))) (node (node (lf 13624500363) (lf 3506553) (lf 936859785113452594) (lf 13624500363)) (node (lf 101716973740181) (lf 837755297698627612) (lf 101716973740181) (lf 101716973740181)) (node (lf 12765696389844703002650) (lf 74772696784904) (lf 12765696389844703002650) (lf 12765696389844703002650)) (node (lf 16846315739) (lf 7748461248061741924360) (lf 16846315739) (lf 16846315739))) (node (node (lf 12147925139) (lf 1134992876326379548) (lf 8707746011679214305340) (lf 12147925139)) (node (lf 7010609527555859234970) (lf 136352864600110) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 860261) (lf 860285396503117862) (lf 860261) (lf 860261)) (node (lf 17249050849) (lf 801717705391882252) (lf 17249050849) (lf 17249050849))) (node (node (lf 86322065875085) (lf 123158725681248) (lf 1044946171204403274) (lf 86322065875085)) (node (lf 113812943986823) (lf 1116992771199598646) (lf 113812943986823) (lf 113812943986823)) (node (lf 8389501029) (lf 891820484734795844) (lf 8389501029) (lf 8389501029)) (node (lf 3227943) (lf 9002776801278559600660) (lf 3227943) (lf 3227943)))) (node (node (node (lf 10000343173) (lf 3490135) (lf 1098992669428711462) (lf 10000343173)) (node (lf 1400875) (lf 123158724870160) (lf 1400875) (lf 1400875)) (node (lf 12470512453668972421186) (lf 1135024762163740748) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 16577880279) (lf 7453115184498247565320) (lf 16577880279) (lf 16577880279))) (node (node (lf 85771370446980) (lf 3506559) (lf 9003074055346641010738) (lf 85771370446980)) (node (lf 31339772796967) (lf 1117002669220626460) (lf 31339772796967) (lf 31339772796967)) (node (lf 16980385949) (lf 860285394758287372) (lf 16980385949) (lf 16980385949)) (node (lf 14020102025499227553852) (lf 7748515291257270468616) (lf 14020102025499227553852) (lf 14020102025499227553852))) (node (node (lf 12282159239) (lf 119859854393390) (lf 9002956967253887303740) (lf 12282159239)) (node (lf 12685107357) (lf 1135043453861691438) (lf 12685107357) (lf 12685107357)) (node (lf 7047274567) (lf 1062954526560845862) (lf 7047274567) (lf 7047274567)) (node (lf 3383707) (lf 8707709956493916209164) (lf 3383707) (lf 3383707))) (node (node (lf 778273) (lf 1135020368882270286) (lf 1062977062656868440) (lf 778273)) (node (lf 114912455614601) (lf 927843783054721082) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911055) (lf 1044942872669577284) (lf 16040911055) (lf 16040911055)) (node (lf 3162419) (lf 8560117993903508357140) (lf 3162419) (lf 3162419)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 936856486041649194) (lf 9597689991)) (node (lf 1941693) (lf 98966515859484) (lf 1941693) (lf 1941693)) (node (lf 1613973) (lf 9298167939321234718810) (lf 1613973) (lf 1613973)) (node (lf 66528305946681) (lf 666607517547266056) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 10035172900632860393480) (lf 13086752784) (lf 8707746009480191049784) (lf 10035172900632860393480)) (node (lf 9076653869361651925158) (lf 9298275991627431346204) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 12987084341976450662432) (lf 1098955282677751820) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 1056863) (lf 114358336815112) (lf 1056863) (lf 1056863))) (node (node (lf 5973155849) (lf 12080218179) (lf 8560199085085080240196) (lf 5973155849)) (node (lf 96718788228421268288241696) (lf 113261777895488) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 8121032807) (lf 105015306551346) (lf 8121032807) (lf 8121032807)) (node (lf 3490065) (lf 8560199054298754662412) (lf 3490065) (lf 3490065))) (node (node (lf 1564823) (lf 85767007469584) (lf 1564823) (lf 1564823)) (node (lf 99740291233317385855918146) (lf 9150593969139103825978) (lf 99740291233317385855918146) (lf 99740291233317385855918146)) (node (lf 8255332435) (lf 1062958370959122502) (lf 8255332435) (lf 8255332435)) (node (lf 3473723) (lf 8560172037099036901396) (lf 3473723) (lf 3473723))))) (node (node (node (node (lf 548883) (lf 3211591) (lf 9003056024455457079316) (lf 548883)) (node (lf 1466531) (lf 113261777895440) (lf 1466531) (lf 1466531)) (node (lf 1495254455082893324) (lf 1135024762163740736) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 16712114419) (lf 129756331606111) (lf 16712114419) (lf 16712114419))) (node (node (lf 5033271307) (lf 3482023) (lf 7453367409167124955186) (lf 5033271307)) (node (lf 102816485367955) (lf 1008905283047260188) (lf 102816485367955) (lf 102816485367955)) (node (lf 1108007568553951382) (lf 882810539452432392) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 1153058410180968632) (lf 7453286321284087955464) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12013723795) (lf 107212853215260) (lf 9002956965054864048184) (lf 12013723795)) (node (lf 67624059232299) (lf 1135009369000722478) (lf 67624059232299) (lf 67624059232299)) (node (lf 1990887) (lf 945837291984273428) (lf 1990887) (lf 1990887)) (node (lf 2105473) (lf 936830095748923404) (lf 2105473) (lf 2105473))) (node (node (lf 1286173) (lf 981891933633462330) (lf 945864779305205830) (lf 1286173)) (node (lf 15369543813) (lf 1117015864970772576) (lf 15369543813) (lf 15369543813)) (node (lf 15906726091) (lf 122607895248952) (lf 15906726091) (lf 15906726091)) (node (lf 3440927) (lf 7453232284685629177876) (lf 3440927) (lf 3440927)))) (node (node (node (lf 1089541) (lf 3457359) (lf 7748515307749944885286) (lf 1089541)) (node (lf 1035927981061849222) (lf 1116994970222805008) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8781650092566125297806) (lf 1117012567778066522) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8121147507) (lf 129749620613208) (lf 8121147507) (lf 8121147507))) (node (node (lf 42332338626571) (lf 3375485) (lf 9002920932959310135346) (lf 42332338626571)) (node (lf 134702322573461) (lf 109961632284700) (lf 134702322573461) (lf 134702322573461)) (node (lf 16846119115) (lf 1044940126038065160) (lf 16846119115) (lf 16846119115)) (node (lf 16846119099) (lf 9002839845076273135624) (lf 16846119099) (lf 16846119099))) (node (node (lf 12147925125) (lf 100066497314862) (lf 891816086218522684) (lf 12147925125)) (node (lf 9224227823600260169882) (lf 119852807847982) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852564549) (lf 846767995786592294) (lf 7852564549) (lf 7852564549)) (node (lf 3187075) (lf 7453313345080875483148) (lf 3187075) (lf 3187075))) (node (node (lf 12684861595) (lf 117658683621452) (lf 9003056054142271029322) (lf 12684861595)) (node (lf 127008023109831) (lf 1117002670965456950) (lf 127008023109831) (lf 127008023109831)) (node (lf 16980484331) (lf 114362363183167) (lf 16980484331) (lf 16980484331)) (node (lf 3162411) (lf 936846588960456724) (lf 3162411) (lf 3162411)))) (node (node (node (lf 13221666949) (lf 3277145) (lf 7231925411090868355114) (lf 13221666949)) (node (lf 1342130966160039946) (lf 123151745384464) (lf 1342130966160039946) (lf 1342130966160039946)) (node (lf 14698602707) (lf 1135030259721961548) (lf 14698602707) (lf 14698602707)) (node (lf 16577650871) (lf 8707493781512778776584) (lf 16577650871) (lf 16577650871))) (node (node (lf 3154255887) (lf 10939367491) (lf 936852088934596664) (lf 3154255887)) (node (lf 65424767508503) (lf 1008892084881031196) (lf 65424767508503) (lf 65424767508503)) (node (lf 778331) (lf 909832137485139980) (lf 778331) (lf 778331)) (node (lf 16980599021) (lf 9002893888271801679880) (lf 16980599021) (lf 16980599021))) (node (node (lf 1543675913) (lf 136352529055790) (lf 8707908141265799938108) (lf 1543675913)) (node (lf 16980091037) (lf 981884786405228598) (lf 16980091037) (lf 16980091037)) (node (lf 6912794663) (lf 882810541734133802) (lf 6912794663) (lf 6912794663)) (node (lf 3211529) (lf 936856484028383244) (lf 3211529) (lf 3211529))) (node (node (lf 778255) (lf 1135024766928781398) (lf 778255) (lf 778255)) (node (lf 128106595131529) (lf 1135009369000771642) (lf 128106595131529) (lf 128106595131529)) (node (lf 1657395038999380072) (lf 1098986074036666436) (lf 1657395038999380072) (lf 1657395038999380072)) (node (lf 3309875) (lf 7305757411287486660628) (lf 3309875) (lf 3309875)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 9002893906963499352106) (lf 11208351879)) (node (lf 25841409253391) (lf 109961632137244) (lf 25841409253391) (lf 25841409253391)) (node (lf 1761367) (lf 107764958093380) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 7231871349203642138632) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 1224996691971768328) (lf 113262784528400) (lf 891813887195267128) (lf 1224996691971768328)) (node (lf 1515577) (lf 13423247406) (lf 1515577) (lf 1515577)) (node (lf 843877) (lf 801722103908155412) (lf 843877) (lf 843877)) (node (lf 1007679) (lf 945830694444744712) (lf 1007679) (lf 1007679))) (node (node (lf 1946378259) (lf 119859855130714) (lf 114362363347012) (lf 1946378259)) (node (lf 565315) (lf 136351522422848) (lf 565315) (lf 565315)) (node (lf 15638257865) (lf 860290895269298232) (lf 15638257865) (lf 15638257865)) (node (lf 3195157) (lf 1044949472155336716) (lf 3195157) (lf 3195157))) (node (node (lf 8191210140627507527822) (lf 1134992876326060048) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 99740291233317385788735498) (lf 117661166649408) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16846332147) (lf 114362766057546) (lf 16846332147) (lf 16846332147)) (node (lf 3277117) (lf 8560181044298291658772) (lf 3277117) (lf 3277117))))) (node (node (node (node (lf 1204357) (lf 3342663) (lf 801731999043043366) (lf 1204357)) (node (lf 19596607492) (lf 136351522422800) (lf 19596607492) (lf 19596607492)) (node (lf 43435743043599) (lf 1135030259721961536) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443662517) (lf 134155385569396) (lf 16443662517) (lf 16443662517))) (node (node (lf 9597722763) (lf 3277173) (lf 8560172053591711318066) (lf 9597722763)) (node (lf 133602945163411) (lf 819740898383806492) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510288983) (lf 891787499385962504) (lf 6510288983) (lf 6510288983)) (node (lf 8389615707) (lf 8560090965708674318344) (lf 8389615707) (lf 8389615707))) (node (node (lf 14161436819) (lf 107212853313564) (lf 8707908139066776682552) (lf 14161436819)) (node (lf 67623924883483) (lf 117653516058670) (lf 67623924883483) (lf 67623924883483)) (node (lf 1925283) (lf 122605479329812) (lf 1925283) (lf 1925283)) (node (lf 8658067521) (lf 9002677717688710758412) (lf 8658067521) (lf 8658067521))) (node (node (lf 18143888187405) (lf 5100822592) (lf 1098987168514900038) (lf 18143888187405)) (node (lf 56630687883271) (lf 837769591349788726) (lf 56630687883271) (lf 56630687883271)) (node (lf 16846250187) (lf 1098983324787834936) (lf 16846250187) (lf 16846250187)) (node (lf 3178789) (lf 8707610881700160389140) (lf 3178789) (lf 3178789)))) (node (node (node (lf 4630585349) (lf 3195219) (lf 9002893904764476096550) (lf 4630585349)) (node (lf 12416508041) (lf 117653516058640) (lf 12416508041) (lf 12416508041)) (node (lf 123159329751240) (lf 1135043458961997944) (lf 123159329751240) (lf 123159329751240)) (node (lf 7986896951) (lf 1062977062656868447) (lf 7986896951) (lf 7986896951))) (node (node (lf 42333143965709) (lf 3473789) (lf 1098992670234017842) (lf 42333143965709)) (node (lf 134702859460757) (lf 981870486714056732) (lf 134702859460757) (lf 134702859460757)) (node (lf 1843419) (lf 1098953083654234120) (lf 1843419) (lf 1843419)) (node (lf 68727732084797) (lf 936852085713371144) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 188423) (lf 4496818222) (lf 909830484728037436) (lf 188423)) (node (lf 68723570860061) (lf 1008919572671741998) (lf 68723570860061) (lf 68723570860061)) (node (lf 16443580645) (lf 891817740720455718) (lf 16443580645) (lf 16443580645)) (node (lf 3260675) (lf 9002839847275296391180) (lf 3260675) (lf 3260675))) (node (node (lf 12684894365) (lf 123158389325900) (lf 127557308317784) (lf 12684894365)) (node (lf 7896134315035445444742) (lf 1135007169977614390) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 909419) (lf 945863686705791044) (lf 909419) (lf 909419)) (node (lf 3309867) (lf 9002812830075578630164) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1543577607) (lf 3473755) (lf 936849888971784234) (lf 1543577607)) (node (lf 15771984011) (lf 1008919572671741968) (lf 15771984011) (lf 15771984011)) (node (lf 8929206034056095482002) (lf 8265123242996786741326) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 66528440393817) (lf 6567707497755597504520) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 3154239495) (lf 13086605328) (lf 8707709980683172020280) (lf 3154239495)) (node (lf 93696104730989123407855638) (lf 8043708243428550230044) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1827035) (lf 76971720040460) (lf 1827035) (lf 1827035)) (node (lf 17249050861) (lf 9002902895471056437256) (lf 17249050861) (lf 17249050861))) (node (node (lf 5972877321) (lf 100067638272054) (lf 7748524331441874059332) (lf 5972877321)) (node (lf 516155) (lf 102266661503034) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 846774592856358962) (lf 15638257831) (lf 15638257831)) (node (lf 3195149) (lf 8707745985290935238668) (lf 3195149) (lf 3195149))) (node (node (lf 1319055) (lf 1117015865977405536) (lf 1319055) (lf 1319055)) (node (lf 1044945627757707400) (lf 963872580610654266) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 202318730346600) (lf 114362497622086) (lf 202318730346600) (lf 202318730346600)) (node (lf 3424567) (lf 846758099712180244) (lf 3424567) (lf 3424567)))) (node (node (node (lf 13356032135) (lf 3342691) (lf 945849386142416938) (lf 13356032135)) (node (lf 11142328850567594819598) (lf 981870486713909276) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 65426915254343) (lf 860268901815189512) (lf 65426915254343) (lf 65426915254343)) (node (lf 136905775554793) (lf 6789167505832317108232) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 3422724115) (lf 123156241842192) (lf 909828285704781880) (lf 3422724115)) (node (lf 8120705081) (lf 136351522422830) (lf 8120705081) (lf 8120705081)) (node (lf 942183) (lf 1004403881905946644) (lf 942183) (lf 942183)) (node (lf 2105591) (lf 1044909887320686600) (lf 2105591) (lf 2105591))) (node (node (lf 6107389979) (lf 138550546030716) (lf 945863679793578052) (lf 6107389979)) (node (lf 1614019) (lf 123158725558368) (lf 1614019) (lf 1614019)) (node (lf 1117020816129425608) (lf 882806688410271800) (lf 1117020816129425608) (lf 1117020816129425608)) (node (lf 3375385) (lf 8707809035685718540300) (lf 3375385) (lf 3375385))) (node (node (lf 4362346525) (lf 4295344144) (lf 4362346525) (lf 4362346525)) (node (lf 129207314768011) (lf 113254932774976) (lf 129207314768011) (lf 129207314768011)) (node (lf 16577880243) (lf 1044946177043005514) (lf 16577880243) (lf 16577880243)) (node (lf 3440961) (lf 8707773011286746021908) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1204359) (lf 3293515) (lf 828753596807315494) (lf 1204359)) (node (lf 56628540203047) (lf 100060658843664) (lf 56628540203047) (lf 56628540203047)) (node (lf 131405666967755) (lf 123158724870220) (lf 131405666967755) (lf 131405666967755)) (node (lf 136905641205941) (lf 1044950569250971730) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 11476787339) (lf 3375481) (lf 7748524321546269409330) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 9150404801462079504412) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1794139) (lf 114358336872456) (lf 1794139) (lf 1794139)) (node (lf 8255135803) (lf 7231952413996934955016) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946329093) (lf 1008895937198424092) (lf 936856487249608764) (lf 1946329093)) (node (lf 103916399648939) (lf 138546787123246) (lf 103916399648939) (lf 103916399648939)) (node (lf 1876069) (lf 1098983322371915796) (lf 1876069) (lf 1876069)) (node (lf 1056865) (lf 747674509863337996) (lf 1056865) (lf 1056865))) (node (node (lf 10478020867438799962132) (lf 136352529055808) (lf 1062963874825601098) (lf 10478020867438799962132)) (node (lf 12027736550504384708614) (lf 100060658925622) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1941613) (lf 105015977639996) (lf 1941613) (lf 1941613)) (node (lf 3309861) (lf 936842190913880084) (lf 3309861) (lf 3309861)))) (node (node (node (lf 172037) (lf 3342675) (lf 9002920926362240368678) (lf 172037)) (node (lf 1908921) (lf 138546787123216) (lf 1908921) (lf 1908921)) (node (lf 123159329751240) (lf 1117005965339246668) (lf 123159329751240) (lf 123159329751240)) (node (lf 16712130803) (lf 5460866824533992112136) (lf 16712130803) (lf 16712130803))) (node (node (lf 9887797112474035109892) (lf 3383707) (lf 1044932977064869938) (lf 9887797112474035109892)) (node (lf 1098979476296319124) (lf 109961632383004) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 1794205) (lf 860268902083624972) (lf 1794205) (lf 1794205)) (node (lf 68727329366077) (lf 9002857859474782650376) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 5838659591) (lf 13086851118) (lf 114361826476092) (lf 5838659591)) (node (lf 1423205656064114716) (lf 1117010363385823278) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 16443547845) (lf 105014501244966) (lf 16443547845) (lf 16443547845)) (node (lf 3326211) (lf 936852085981806604) (lf 3326211) (lf 3326211))) (node (node (lf 12684861581) (lf 138551552344140) (lf 1099005866386817128) (lf 12684861581)) (node (lf 114912455614661) (lf 9150593966940080570422) (lf 114912455614661) (lf 114912455614661)) (node (lf 7449960527) (lf 107764958036036) (lf 7449960527) (lf 7449960527)) (node (lf 3440943) (lf 7453313349478921994260) (lf 3440943) (lf 3440943)))) (node (node (node (lf 4764852231) (lf 3375457) (lf 7231970447087142141994) (lf 4764852231)) (node (lf 1941675) (lf 1008926169741606928) (lf 1941675) (lf 1941675)) (node (lf 16443400389) (lf 9150566962934502342742) (lf 16443400389) (lf 16443400389)) (node (lf 70926621122665) (lf 7305577260705321746440) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 13892706439) (lf 107214597963792) (lf 936856486981173304) (lf 13892706439)) (node (lf 100617327796375) (lf 8265105201110486532124) (lf 100617327796375) (lf 100617327796375)) (node (lf 1585337444088922200) (lf 1044912086343999500) (lf 1585337444088922200) (lf 1585337444088922200)) (node (lf 16980484285) (lf 8560199052099731406856) (lf 16980484285) (lf 16980484285))) (node (node (lf 5972860937) (lf 12080144448) (lf 9002902928456405270596) (lf 5972860937)) (node (lf 1564855) (lf 1116994974249844794) (lf 1564855) (lf 1564855)) (node (lf 16577781927) (lf 1004410480989077554) (lf 16577781927) (lf 16577781927)) (node (lf 3375377) (lf 8707754992490189996044) (lf 3375377) (lf 3375377))) (node (node (lf 1269903) (lf 98966515712016) (lf 1269903) (lf 1269903)) (node (lf 50033081294923) (lf 1135009369000869946) (lf 50033081294923) (lf 50033081294923)) (node (lf 8255348851) (lf 108858027212870) (lf 8255348851) (lf 8255348851)) (node (lf 3277113) (lf 7453367392674450538516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 1140924421) (lf 3342697) (lf 6936804531906789441586) (lf 1140924421)) (node (lf 63225878437907) (lf 819754098697355292) (lf 63225878437907) (lf 63225878437907)) (node (lf 103366625961301253300994070) (lf 1004393985495842824) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 141303956283577) (lf 7748398197666958622728) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 3422773267) (lf 138546787147792) (lf 945870283305795640) (lf 3422773267)) (node (lf 16711622839) (lf 1008906378532012078) (lf 16711622839) (lf 16711622839)) (node (lf 942147) (lf 1004410478975811604) (lf 942147) (lf 942147)) (node (lf 2056439) (lf 9003056017858387312648) (lf 2056439) (lf 2056439))) (node (node (lf 12550643867) (lf 100066497495094) (lf 1044942872669519940) (lf 12550643867)) (node (lf 1613893) (lf 119858847760460) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 909828286174543928) (lf 7315742763) (lf 7315742763)) (node (lf 3244315) (lf 8707908114877520871436) (lf 3244315) (lf 3244315))) (node (node (lf 794657) (lf 123151745138704) (lf 794657) (lf 794657)) (node (lf 1053962173196812426) (lf 136347495530560) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2007157) (lf 1098989367538212938) (lf 2007157) (lf 2007157)) (node (lf 3547567) (lf 1044949472692207636) (lf 3547567) (lf 3547567)))))))
set_option maxRecDepth 524288 in
private def p35023 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1d0e047857d06e636246c686bf08b2119c8848fc50bc203e491592210e8605cc226468f83023aa48718035090e43dc1b9851f24ae0604754803524811a2e34786f70d15121e24385090a0a20341ba910909560ffa406c48703023aa428f85090a0a0ff410a87970e5e203441d523184c61e6a3bbc841117e1dda41dd24b22011e8e02581bb018d121e0c08ea90a3e02747998031090e438c1b7838703023aa404e8f330062147c927448783023aa404e8f330062029c82c801d2492445428f85090a0614f4889857f042a1e5c397886d2202116488483750bc214042a390ef077e48f20c0d249222a142c28485070a06362c0c0801d0046022441d84f709f617842f19109210648c4871925921ee029c04e90591e6600ec92087970e5e1e8c3d7825104660c1480f82a3058a089c03190ef07860eec243848505d549660c092310ef2438a918d249222a20ec2f091090302008c2848507246243dc04e84ab1e66115c01e846f2202492488a85e1221212ac27f84f70a3e142428283f9082610748778387073249469048800a46320ec27f851f2462100c88992510432495e3cf873d10120e1a918d249222a20ec2f091090a3e0e04404873d0f3e11747e28041246d20ee41d911324a2147c10c879f0e7a2024918525584d23cca918c83b222614f4871836f24a248c21c0c36f070147f635f85ac9077167c0c092490aca15043bc90f7107608cc80f483b83020274799803b014e41642bf85650b3e49242a0801d0a3e14242818549042a1e5c397886d0a020dc487783c3077210748804181a492445428f850b0a1214140c091fd21c614f40249113005a49547e2803f24ae08cc80f854924821e5c3ce872f0e7221b441d83730afa140241dc83b21ed495e2f085e32212045c841483b90760ffa92ad1fd08ce438a922c03b043147f68fe879f0e7a202492251fd808649021c4c36f071106060c0803b1e66494488991fd04ca434a928c53d0086438a8fed25120b2060403690ef0a8e01ac80f8053003e15fc0019249222a147c285850704261e5c39787a30f5e1f1c113825123fa0b1418282a3210549460c0851f0086438c29e911324a2084a0c0c181248120161c285ad100a098e44e88828303007c029806d21de4954871853d22261e5c397886d0f5e1e8c035901f0a8e0dc40099249222a147c28585090a0e14146c58227058a098c82c857f0a02178c84182a3053e0c14128808d012a3ccc87b80c707fe06041a586af065949563cf873d10120dc4918426380da43bc2a387970e5e014c3cf873d101220341b8851f24a2444c29e826321c63ccc1ce83850826101490b90f6a4a31414285806d21de151c035901f0f2e1cbc3d1805304b2089c162879d0e72225c92491150aca147c2cf854124a2494c12d90d2a4a71afc3055251803e445428585070bc2178c8849083063e0a7c23082c2a49314fc87180430a3e492410a524f90121cf4926c79f0429492e209841d21de151c02d839ca4931e7c39e88090a7e491e871924580860dbc918c51f070d20ee41d9230a4871ce444b860aa483147c10c523f8c9e052c1744819903222ac400523d883a0ee23bcc77908ce3f123bcc53d222615f41b9853f222a147c0448d891b1a00fc3bc8f330136416491b87970f3a1cbc39c872d0f5e1dc444b825108b248ac88481710bc203e430586bf0e8548ee209843a8ef314f4889857d011248823a3c81911561e5a3a1c121002207cc09b81a10f021e0c3a387430f161de40e8805502d548e607c8120a46f14c410c52358c9e052c247523383f20744271878b117e217a918c49f09564424917c3750bc203e4226522d81da22c44598760a457116488480f924530864913c1210f3a48964438770a447074442a88b30f194886296803b06e6101c232911504321e5c397881910da0fac209910108b210ec1e583bf2212444487785e10a8e140233ec81911561d5233bc6770cfa1c3290fc04d0721487609d863302d619cc90dc77d10d2229a90cc359027218d416c86730fa622fc44f44ed89aa13b290bc37b0b36029c1fe52158d5a0ca2083c109020e07ba909c2f30ad548162b592050f4547761bb83bf083a0e4428283fca3a7069c0d880c303de041c10580c7005a069c0d891d28f5b083c15791dc885f136c21747418e821eb2908c7ab102b217440a520f8de6175c45e920d917e2222905c8ab10314826397880ca3fb00148fe5207901a48164558878904f223c413520391561eba832c57f0afa4192900c739107547fe2a3839c90f715ac398c73110f547d629c91f4a3fb0c1c2f182868f9b1ce43e6480f8e62203a3d2c7a5115a1f2240fc3eb103e1eda8fdc5ad110320644558880a3f31c4c2eb51f7915a1e928fac37707960e4240fc73d103d47ce45587a28f971f2c8f8c89d0f6547be2a4856aa3db03bc8f5c86523d3223c3b251e7828a052401651e5828e050c01651e3819e03b28f0c7e1117e22ba1b4c35506d11d162de871f099e033c10184e510be21943a3874510a61d9444684a901d6101c2ea51df854e042c14f51dd821617cc14f51db989a125c622418182fa06041ff50fba3b643ec20490dca3b7101c20290e6a23b102488e51d98dfa1bd4129832ca3af1bf437a817f0655475603791d380e607ba1c1c36f0705474601a803f007638fa8e7c20506cd) (ReplayFast.packedGroup 6 0x1d723a9c7f10ea51f463f887d08e77217439d485190ba21423adc85d0eb520f642e883c8e7f223c39f488d911e2232417c88f105d1f0644787c08e9722943a54843914a210a082c8b30209221e45988b090ab22cc42a4825916620923f1c8b30fc521b645f886c8e9322fc3a44853917e214a420c8bf108120ae45f882a8fc322fc3f047d3917e1f4a43bc887112d213e443884e8fdf221c3f747df910e1f7a0bcc89d02f1207644e881c8eb322743ac484d915a21323c8c8ab0f211cb6455872c906b22ac41a46f3918a1bca43ac8c90de521ce46086f290e3231c379486f91861bca436c8bd0de5140643985008f2b21c4280479390de14023c8c86d0a011e3e43b85008f1721d428041d18f2607423bfc79103a11dae3ca81d08e9b1e3c0e847498f1607420bcc77f02f104163b5810480cb1d24032474b8e96019239fc74d00c9004639f80108e771cec00847378e6e0042399c73300211cb63968010a58714a410c431d86ae0c7218cc35706310c6e1ab831a894f133c253447d89a211f2240c4d1090111fe268847e89071344241441b89a6106a1f4c37307d10fb61b983ec87cf0dcc1f3444d86ea113226fc4cd09bd138626684e089c70814271529b86ba4a6a948c20d25214a3e1ae928ea583080c93547798e461de293ac58924e949561bd9254a4b717f492d488386f6220a95fc52d24891dc61ab87709ec30dec7b0473986e21ce23a7c3770e9d487e1bb921ea42b0d7490a443389b610ca1c8c377072110061bd840087f70dec1fd43f986f60fe28efc20f23bd10b626d842c8857136c215443189b610c2173c35f05cd0bae1af82ea85db0d7c176432f86ba0cba194c35d06510c9e1ae8326845f082c117429b841e0a6a14fc20f053d115e1be845687770de41dd449389b2124a248c4d90921123e26c848e85cb0d7c17242e986be0ba2151c20f05450a76107829c8543083c1504259841a09621dec37907790ee61bc83b8876b0de41da43b786f20eda1fec37b07f90ffe1bd83fe89171364245448d89b2123225ac4d709694a961bc92a4a46b136491a4743841e1d0a91fc35f247d4af602691f4a57714dc31552b982d24ade431877b914a1dea3c6c78d03a14ad60208386a56704849398386a563143c315484790d2211a3ebc8a50fad4abe02092ad8c124aae1c3880911314aa63b98898a54f01ac03b83d6a54b01dc2b083bca547083c35286a105450e1e1b7838689c7133439184e2a3b3061c8ec52a183ee0ccc94fc171033d4a760fc886b033e1e263ff8788a5270814949529b8d4a0ca2273c4cd09cd3e4e7c9902903363c7a451c8a511453da620184091ed14a661be837708d94a5e0be80c303814a561eb83db083a0ef2949c4cd0e46138c4068368a5230dec2cd851c86570d7419547b98afe0234280824f10ee157e3f887b88ab7157c2ad870ca51f1a94195528d97fe2b441998bdc8ea321743a8520d8bae1eee90687baa517033c13b52898a9a17941698501044e1d0443b432d86ba0cb2943c35d0d4a0cb2942c08d04994a0e0468250a5030f6c1eb8423077949fe24c8497186549f693e816702be3c1a93ecf3302ba3c427cdc525070d207e0468407103d39de73b8f9b02be41625a9d27d16960bdc5a9527d85e20bd45b7527b8dfe1bd434652798e261b1240fc3730b12207c93a5277807a0e1293ac09504a1202642e88088ee721743b9527390161dd63f88774a4e3143428786b08f67141428386b08ecb080c38f84cd0b7a0d6c067830510be219445f888f0f161eec45e8765111a49bc13b80eb01da17542eb82470a92016404680310afe148412887b70f66217444e873b10e21e9c0088501044e04f431b81d10de605b4348832ca4df16f41ad80cf04e949b638b8366a4d7133438f84e4a3a7030c8e9806f00590e162958384a4d314a4933c035043147f629491fca4cb14b42bf808d248a093c931d2030f2d49868cf87250e191a0e0b3815f1f7519ee33d86830e19497e04a824e8f8f22ac3e3525d8a6214b48c4525b822e115a16bc35905ad1de61aa8778a4b300dc1c24297805a479414b82e8a4af45bc2048f6ca4ab02741fd524b8fe6492645f87baa48f1334272819d248321843c1c8b30f0548f638f84cd0b76106c2eb920d1055467e35186a10a393dc62c985c89ec302741fe4d8d9ec245cc6c691609ec33d8420284031ee13d868cf84091ec13b667628eeb08063b62915c1cb01d548860b984a89b1b101c2018f4e910702741ff48679d8a3bac2048e4890771334102877909ca20363fd87af90d2219a3bcc20506d51dc634f817706311d3e02783908e8717f408b829e8e7b03dc09042178a4e085a39cc54f00c60e7a39ac2150d1f02043cc88ad0e9d060628f8181222214e4871804304321e7c39e88090d1d1cbe02280c68d1f06048888539248d121e2029254830306047548035090e43dc924851f0a16141c347853d222615f410a87970f361e7439787350e721ebc44187710e8616b42038f3304ba099482c90d3012a0944183830521061de40c781bb1f8a0b0c91c82a1022e44223bcc1811d5200d424390f70d1e14f4889851f042a1e6c39a88830afa1d0c2d684071e6601343bc80c68e87060475480350a3e1a3c29e9113042a1e7439c87710f2e1cbc41a872d090e43dc92491150d7e434c3a182651e65)) (q (ReplayFast.packedGroup 6 0x4f7e1ae835f053a176c2f986091a914f761ae835f01e203dc14d8d26a7b714c42f193d98c124f5e44d93d58f4208629e9c5bd0ba94ece24c93b2a7a30d5c34c886ca79f2d8c19a8b58a79b1f4c3f952fb8e42080497d53cb8ffa21d21c0c043249e0e0299dc5fb26754f2634c86c6a78f00fc10853c5816e07d40d053c38b2216ca99fc0db267d14069008500a78310247f253bf8e4a186434453bd8e521a2296fd2df06d54eee0b893b98d320c629dbc349250d4ed631e814105b14ece09d863309011f963eb87e4a7631e843c753af84f217fc16053ad8a660e1a97ac33725e9318e24d849718c54eae8f2802d05160ba29d4c63505ea19b29d3c2f5274b04e431a82d8a7474e8c88b866723994e8e331866b223149fe93f8c26a743052c249539f8d2e4a2a9cec497093630a29cdc6330cdd4e6624d91da8223045408881eea72f11542655395a3523dec2029180a727113c2455391825a070295bc71b03fe126c95b538f82fe0d0c0e0531d8e2e1a5c98e538d86ba05fc0f7538b82fe0cb29b4c14126d14e2618d93878fc61fd218ed26f0f7a0c729c2c20124de1c8492487f306d54e0e0fa8713016e2e3a50bc86d142d48ae0fa87670f0e48aa9bfc0b726fd4e06068937f83ea4c949bed1eb01d54dee0a0863d03a21f6c16b4a91952203aa9bcc53b0c554dde02c8226a6eb1a5c363535fa6be067a9b9c047010d4dc60a182e4a6df042c14d536d829612423eec7dd10e94dae06880cf16714a2e38a928aa6d318f416b5367803e04c29b2c76b10654d8e03d80eca5974b2c0764be58d321a5c5f253618f1206829afc7870fd11ef63f187bca5eb05c434c92f503414d7618d84a90fe21fa29adc7310f254d660f282ea8eaf203c3ab535784a201649aac73b0f6d4d4e356825506594cf61ae933ca6a3011c92f802ca69f0cb406d824726714d363bd87f706d54d2e3f881730d2e074423a84a6a693210c431532ba65610629a3c85510c14c861b481a126271e1c3fd530f81a203aa5c9d30f070d2e3e2d5932c971b1a7c4474b838bee19425b7c137026a0a143e6873695ef05c457b4b5f82f605f40164af7866e4c82548d1e90efd20b642a882c8ecb1d942628a90942f22242ea476596de2e4c5c78a1715222bdc3b28b8292eb03ac8f4886525811d96989897509824b045c6876516be1d160bb869f0e894d163ae8884a65309641364b6f971e285c57b8b6f04064c4c4ba92c125ba1d9499453438c8e1c329a0c3df267f170c20c533d8d520cac99dc5f70e194ce62e18274a66f15ac3988798a66b1fec3d784e6a6671ab41965329866a2d7a548d3291522130c5c953318e5a4cbe3cb82189523285c5488b83016e07d438985ab15ee4cb606785bd24654bc619c92f0a6574b2c0755329942e2a445c18b8f016e07d4960886523d203ac0678af6a64f033c07553258e2a1392981c33926054c8e123926ea6431a6418d531f8e2e4c761b4931b8d8e4c6644387f4a627285c989834f16de080419892e117062e4c2d587f9111a1c4c2ea85bd15ed4c5e10292dca62b081419892dca5a74b4c2ea52b789ce4adc0b55313942e2a440fa833116de4b8c3fd87670f0e2e0c05b922aa623072c97d530f8f42202a986d2490ebd4c2e34f83df09514c268f282eaa60f036c20d53058f2e084a981c1f725b94c0635784b4a5b716ec96d52ff819e4bea97ec04b018d4bee1b492df01d54be62de92e325ef4b542ea52e98b561c4c0b9869707be1b1c97484a8a5eb1b1c3c4c78911754a2e94584e4a45748ac0d052f3827605aa978c71706d14bbe2dd8418a5db15841dd52eb8d2e12a2974c7f111714b9e2969231a57e1b9691885ac8bb31c1424845d38bb21b942e952e583f21392971c1f725c31c841b452df8ece1fea96ec72306d2203427252db81a2106296cd1e901d94b5e44685d6a483068492084e4a5ab1ff444952d3a59a139a968c77d0ff54b3e27292cd8f5e2242965c82b0ebd4b262e18276a44303b491085d6a58f47a43c252c5a402201a94ac697094d4a2e363888710c149de960926da3d603b292fc06700d207ba92cc73b0f1547b68f692c0a48f0744438523381d61754910c7691125487629792aca433117491a51ff874612428f1c697111d474e06880eca39f1c5427347eb8fd621aa7cdc1170bfa0a82464c6c50a521b1a3b2c35d0ec9231e02591d2918b0dec94a429786be0a5a461c4cd246520161b78804918307e49234735806a1cd245fc499243922f617a9218916714c4929483b86aa20ea458c40924ed22b601b8f9a91570d6c94548a586aa49b21c2c36f070922761b79258912f162492f488f899e4882434c37123fd217601f92368e7b010439e436b86aa0daa13ac35b04e90fbe1b983ee90b308048f144e5899a13921ccc37107310e7e1b8839e85b30d6416c427786b609da1f5c37307d509ce1ad82728fff0d548e7436786aa0d9a1b2c35506c90d8e1aa836288970dd4225439b86e20e6a1cec37107390e861b883a0888f0dd4223444986ea1122252c4cf094912a626784a88833134c20c44a3899e128a3b5c7ff0ed51ff63ff87fc8fd71ffc3f547dd8ffe1f723e2c7ff0f891da63ff876883a321a40e8478790d21e1a414c869105120c643488308fe321a442c476790d21d9a3bec8690ef900463f880108f431fc43d0475d8fe2) (ReplayFast.packedGroup 6 0x359a640ccb9196632546578c81190615fc1b885470bc61e449824c7386ba0964a038c73197232cc64a8caf1902320c2bf83710a8e198c2f1935b0ad531cea03870903ce1244639942f0dfa1c243428c2908e2358470e84612733057c68c4de98afe1e426b0c5470ad621fc642c7a1284d31ce6f18d611bd200d42f186630c124f8410b4bb384e65084a128bb30e9e0e44024941b18ed2ece139942d0e12501c0f394250922508463986fd03b232143298bb3079a13b48edd4192732310a642c709280e079c24886fd03b2321411b83cd0d1a13b48ed4c85846232125d9cc7328425094a168c8505de1c24139940703ce124424c8bf903fa2eca642ccaf0dfa0d7c384868d190a19ac650542d846a09caa12d42104e608cc654542184e650842338d13046205746c54ca199422ed2a10c46702be5082a0cc46f0932476a686c50d07f9328617882f517fd2ece1af870904e6501c0f3849117662fe438e93a709361f4c62187f3098613141b38c4706722b32639c27318e60e4411994250796119ca0c8d0d18ee32bc6548ca108ca32e2650c5470a46198c2b5887910fa20d443b94171906504c650847101f2178422554178a46505a686cc73072208cca1283cb08ce016c232942d1a32344c68f85470a46198c2b5887924120e7c23884591a1950b60af8e271c62151ca16852310fe15aca17c2311a9150b601987a1042d50ae9008812a853151c99bc527266e085aa0cc273280e32541399407283134060af8d00a84f00d410b5425a80e08d41ec483b8e4620eaa11c4990936296a52eca5d092e2982a10c167046233caa0dc16104623212662c4d301b60742639d40706ba0d7c0098015002e00bc0278049009a0e34117850d0a1e150c2ab82a318e6331464a94199a02057c6ee4cc5998a34646838c770a4e016c10a8797241248ec1ce4cc586ba0d7c1518cc5195e320c29382110f3a21dc2328cb91952505e2f18c6c998b0dc41ae835f0546016c2328cc502be359a662c0f7198a085c10c8ccd8a6238e2662c7970f3e1cb43b980b1024131ce1ae825919ba33346398cc500b60ff410b84130f2e48244344ccf88e20e62663c5eb0f21331666e8cbf199a331c6678c73198a0dc407b805b012a085ca0ac73b0f3d501e1af94058ac201dc1174d499a92501471886651c4d501633586671c7135266c58d910cc6365a6a3c53907961d3a6a1c0871a6300740634ce9a626067a139c27319d2119c9fa8d309a7f1e7c40493ac9a7700d429993f09a5b023c694c79f1a4f1d6c05f4d25883a485a63ec52727e525862a383988efb12ac44142c98b7a21ba139d415278e1e5c3e3879d10ee00fc3cf87730242506413982c91a9109ce13981f712c2501c305860906721c5c17b8d2d06ce34a43fb82a50fae349c9d38284859300fca0a8961278e1e7c3b981210f2e1f1c1398d3f02c234a415982a91a5a349c19982c884e731f46a1852704e600fc10c879f1012505c232877d1a9131b633186088efb501c63e8d430a4e09cc01f82190f3a21dc30486631a7d0b2614385eb08b634ea139cc7d1a86149c4b08ce905920bbc15882b5054e34b46a48d2704261e743f7941b0cc61df418382731a491df61ae835f172a0cec9d3813903e61f6c3be816884e7258467482c9056a352463e8d432836197c32a82a71a4e0ac46968c6d0e061bf41a9824704be351c37094050d7e2c7c1858272a837258463e8d430a4e084c3ce887719d20b2415a941b1a91507e3ce88770c090b266948c7d1a860b243358d3ea83b0bd457d42c9a83a0b24a108b1ca83b0d74a108bcc85932584a0e82af1a4e34a463e8d430a4e084c3ce87df05f20b2415b8d2d06160c1ca0f542198fa4faaa0fcd2518fa350c636835304be351c2e68272a83b31f46a18d290dfa1c246a486870cca2c74122807b147a16f406788ab03f61f0c3b380eca837501c30454198a62352429984651a61505e1c38d30a80f178ca038d26a82b03e407b8d3b1a4e504e1ae835f2823045c2fe82a2a81f163c2d9540d879e502e0248390a8130994161540786ba0d7c2ed85e10546045c69d54059a8e34b4381835d0dfa352437086bf179d500e1089401a7ba02ea63ec24118f94ffe001800504a21f2c1434c7d98fa08fc69481671a7d09ce2de82730f8a21d29fec5f305392d861998b60a7f7023405f53e9860e4f7e2bf9282a7bb1d643cd4d37885e0ef24b0d3e9047e350c29389611a62010c5c9821692c325846a1852727d20d7c9ee8ce9007e085c3cc87310606194c2b58d3f0a8e057c69b83c318f92a065418a81066a2a4a9eecd430dfa1c242358d491a7e1a14661c6630ec925866a1835d27f631f401a82170f3e1dcc4b0853d0e9e487c6748cc327ba04840cd818f1a5a1b7c1a84961a7f631f46a18d47006a085c3ce88770a4e2dcc4b086530b5618346a4861916f1258601a82170f2e149c9ef8d270eca0d741af85670b4625845a68b5904fa1e429fdc23d27d14fe63298302a7ef151c02d839ea7eb14cc9f9c04327e32e4c10c53ad80864eb29f7c55507754fb62f5810308954fa6694835f16a64fb42ba93e8a7db0d7c6948b5327d71bf4384868ca7d30d7c9f3cb4d05e22d8a9f2c6fd0e121a229efc35d06be0a749b785f319d2352401f853104321e7443b93df0ca60c0c5a98d28a7c718249f0c8770f39))) (q (q (ReplayFast.packedGroup 6 0x54c0b08eaf28f20ffc2cd8e85011a4f7c932872d01ae07443b587e910b653245c6844ca8f3127c25b947908923a6c24b82a516ed0986024874b1dc6013c73680f9196e32ec1c7802f003200541bb83750b1e0ffc24f94a1240620d4226844909f613cc2ed94b50a3a3afc1308e85011a4a0c127872d01ae530c09f8eff042e1e7c3b98121032e06440e887e929915286024874b1dc6013c73680f9071e00bc3b6858f0242066c75f86df0b651d2e024804f1cda03e465c8cbd071a0e3c0178013298e3c043a58efb1dfe52843b68121033652faa50c08f01f20dd441a872d2986532c27994a0a99703e465c8cbd296a52fe75f86df02c219ec757474b81f2149ca5a8ebf011e32dc65d837504c2085c74287970f3e1624901872d0ee64a0c44b812101ae065c0c8813703a21d343f494c90f2252fc2a3874aa993179c2f583188cf716cc286858d0b1619eca2954a1889611bc23894a0a98f01241c6802f298a1e5c90594ad1dd953162968214a987155c2aa8e7500c63b5a926c75b249953062aa83b8a97f1624901872d0f22088444b5227a44e4afaa5ed239089a20d43b654bb8776397a3e7c83d0f9d52e6331849ca96f066c91c54b5833648a2a59c5ab0c0552c62cd83fea95f13ec1f754ada4760faaa55c08f080e02eaa54c3750202022c39643eb811e15f41f554a78a8e016c1ce4899a4a6066c44c8773247152962a49376a947151c2b554a187763b5aa4ed49d0731527e434949da85611221f5c40707d5526e16d829ea93315fc10a92632505525e2048388a92b1bfc37b86250dc14e8632793a0a9271414281841d0772524600e83fca91f0ed41de806d07b547ee047857d080e47ec1f5548d807600d4722548b84a6061c193548982060a1ca3e8218a7ff4ffc279821329031e5c90187c729014ffe14193ff0f9a521e3ce8210a90b00fc18380f704a21ed490187cd0f2e0a1c2798218a90747dc3cc548185060a0427d800d04a151fe19b860aa85b14cc0218218a3df4fd4a268cc923de099466451ef9ab609cc67d947f058e35d49e38d5b19f60d7c3cb879d0f3220d443b873123de0b046e783030a62178ca1651ef81ee09cc22d8db71b7e17ac225815f0932323c121930523de3712a3fc0f7007e09a46e5826504ba14b46cc8d4f04320c1c3cb87c7050151f63e38796a8f707dc9905479820617ac2265477801a0a1a454c7fd11511fb63e387eca8eb1c7433788a928e71ff41b554718e3a0daaa37c35d06be2e545cd8339152951b61ae835f16922d2c1998a7ea8d72a6c5cf8333172d51a6396876ca8cf0f142bb5465a3e60892a26c279289a14cc2988cdd1b9e0aa415794639aea33ec0b08dbea89b4fcca2654618f422172a2fc34b0585517628785070aed350e0228d42a8b722cc9f092c2a8b34b142255457847e33caa2ac4d10895514e29a8576a8a30d741af85f305520a72a26d44d1992514467d40918bc203e41ba827306a61e5c3cf879d106a1dcc43b844b089a48e4304860b093218cc09d869702e607cc3888673117e229c02c87f103a21cb404884a8a8a309a46e5945104ca3662a28c03f282636dc1ae835f04321e7c3ce877310ee494c6e785f30546005c0119239031e031aa27c57f0b5a0cdc93a52538bc2494aa26c35d06be1eb4a0d936f0bb60aac9f98cc904261e7443b8d991b9e09a44598dcaa89716ac91954498cca1822a23c017003e021aa22c0170046031aa21c5e11165510643f943f8f42084aa1ed3d5110950ee335856aa87314b49335437860e4ffaa1ac7b70eb64feaa19c03f006a31da5d9c3071a9d09ce1398235176550c65ce82f517e550be2898258a85b194c3044c81811a023c6a78c811b551e2e40a878aa84b48244008386a487490c4094cb381621cb25d9cbb319664c1629385331b8932ce5d98cb327e637126fbc7d70e99369628685b2996732cc9f982731766369498282189b4b1e643988273280e2ecc6d285471bee15aa9adc2c328360aea6fbcdf704e532ce1398bb326b632cc9f98bb31b9e14ec3138273280e2ecc6d285470b3e0d7c10987970f3e1e6490187510e6215ac38c85b30a1a163c2c8822f1b56353c029806b112e323c2de803527fa0202a10c1030e594c1601a9304a8370d741af941982160a8a90dc13b2736486c0b453fda7a61eec4554f618b1e3d829add3f3280e36946e293050a8e0d7c01a82190f321cc42b5924f8ca62d4c1818d749c6b144c3154df78cca08c46ba4de38b4a1e426c8c5a30f2133761ae835f1b9e4ff46ad4cb39966371471a8043046632bc6c88cdd0812378a6c8c0431b2237dc2018de3a49e22726c8d4071bc6016c021835f1b2208540098797045e48249ad4d91813a08c46c8815d018e06ec68c535b8a1a150c7b0841307394cae04680ba996732cc9f993058466323a659d40719664fcc6d24dfb8a1a08ba641c0370f3e202444e84090806320a659c54700b600d465982150f2e1e649048731073e15ac24c8dbe996700d41b8924f1159320e02d87970f3e48243a88869010207ec06885cb265532061ae8c738b36029c12c4bb397660e2c13994071766147c29c853f0a7a0d7c281822f00d60d74282801d04b2141c00f82a31902014c6398e271bba0d7412c8d55006a38c42a383711906085c3cb92090f2221a42c4857f08260ff46fd4c838bc6) (ReplayFast.packedGroup 6 0xe4a5b4cc586b633129a0c0db26814c2e0bb930aa64f080499352dd84064b72a7ec14729f95236021948ca7770cdc9dd52f183ee4bc2a8ac1f9264922c61b788b0915b0dbc45647ff8e461ffaa89c52511390e062998380aa2302342bf824eaa1f14bc1c3550d89560ffa9b6c64f26d9542e2a885530e19503629c940caa1314e490f55078c6a0b5aa82c075076d540e2c585350a3954062ac83b8a9ff01c40f754fd84520baaa7dd33b054153e60fe8168a9ef171428e4975819e25d2a7ac0d10b76106aa79c0a509620ffaa78c7250d0953be310868aa97700fca5d54eb8bc60a12a5ac83508954abe23893eca55b0aa414f46ef894e1bbc3a452638be618aa914c03f245137b6420889e800300041c345018a02112a6bec85d24c6225a6a6c8150f3d350601f94b49a7300fc10c4d35808a026c0634d2b88ca0f5a63fc5470a92350463f85490a8e53ac6a68ded255a198c27784f71af931fe2a3854929d63534695815f18fe4abc69c8d34a55f198c27784f7255d53ae69585470a9253bca75815f18fe34e6a3c82371a7153be69a84ef27e534ae6958ded09de4fcc956c4671a6934ae2a485471a5605846a04c7f89b2136c64c92a518fd35f602192ac9a57136426d8d7d254a34aa955c60b00864aaa3a9c753102d53b626a84d91713126c5c454eb88d637b2a74c2db0539344629e921e99e334445c68cf0a3db080c8f64de98a4237a2a73c29f065d53962f08608a9c7008c09854e180b21cd2a6fc18f0d66132aa6ec33104d9536e08581308ebb1d741c454d988d237b2112c54900b20892a6bc525070d4d9627b860889c70814391836b101a138a6f6d2d71a1537869b284189b5313d42b54d3589b2136c2a485471a6a4a946d44d4189b2136c6a092a51bc1353626c84db1a9a4a946f64c5f82160a8262acc5f18aa0f7c62254d5a59a1752a69c527248953461839274a99f17cc08582af054153363d0942c8ebb202c3ae80bea997011404354c7a41220d4225844909ee0f7c1cc54c380860e0aa5fc0630a9e0e72a5dc5e1255248e2a50c3cd08711cde9008736a8f3136426d806d07860edaa1dc4050711508e1e6940aa7e311a437053ef814e166c20053398be60a8220ac417082a491a990c3bf07214c6606a80d90e594c4626c84d717194aa6954860aa5db0ba4175828d04561472706ce0d25af135426d843ca4b7036c99c484d909a200a92cc0f90bc24962768c7210b76080475acca706d53ace38f92c11cfb4b342eb4e7b8eb21cca65bc72106c9329e96b87f898eb4c643624c6d80860e1a5e8c0410a4a4fc25c4c49917112e361be925a94bb163c1fc48bf816e07d4389833926224c8245ac6af03160cb241ec4ef070d1dc603b92ec84c30d1494742398a4a50ea09fd42314b902c62918c6c80bf02c4130813f00be14c42f0838d0092005495f87970f3e1e7441a8877089a182424f874b07fe4afc3cb920b0ee23b7202fc02f027e09842988239296a1784024837510ba1e5c3cf879d106a1dcc43b844d089648e43058609099e04ec0cb81910e221a5c3a586330d8e22d445c88430fe2120c254808f0e76017c65381d08e9720f424c844a8e7f018c1124239827e098429885e1071a0124027802f002608643cb879d106a21dc225860908de399c23886631cbe4fbc734413f84c21784298802f009e012407c82190f3a21dc304813f1cb2199c733413f81f2012402785e10a6200bc10c879d10ee18247338663047e39a2058c2610bc20e341c78049009e00bc00983750af2143439f80b101f231dc63d8e610a6248dc3cb879d24161e4443b8e670c16182435986630cce39a472c82391ca6153c72f83b908260fac33d8e6a8163098439f85e1071a0124027802f002602c47308531011e4cbc286857906ea20d43c8872d089611bc1cb94ba8163098429880b10af21784017837510ba1e5c3cf879d0f8e20d43c8877310ee0a1422592390c16182417a813f032e1c442a388be81635184298804901621cfc2bc85e1071a00bc1ba883f11361e3c22586090ca604fc2a3839710ba14343cb872d011e3b84a298ede827f0e34009850d08de0eec02484991da502c629485790bc20dd43a58791171a00bc29488990e7e14342f0838d0092004c1ba8835089a112c23783bb027e02c439683971d6639ec7688e8d063e101c5e84771a95a3b9a058c08f1d1e3ad473e9227063e02c45e8413f899e482c1ab87710d3e05dc3f487f1027e1cb404784a8827f04fc1cb8ed1244e0fac0cb80d903a12e360178529113215e42f083750e96019603287908e971e5c42e4065811a480c941824f06ea20d4396844d089604fc06b8221072e1dc43f180648e7f1d2c13c802f009e01242cd858f0af217841ba85310e7e086407c81010f2e1e7463c8c751cd63954901879110ee22cc93292830c1618242e086990e2218c443987e306311d2e024804f0e7e040c07c8e568e7f14c4009802f00920e342f0858f0b3608643ce88770c12182c388857906ea1e5c3c888350a1a113422584cf08de1a5c1dd874b0e7e39ec2388e808e7f18e404692650e5a0d6c2e0813f01ae08841cb873f0de51d2e7418ed5011a0e5c3964261809200bc1308f010a5a4cbc41a9203009200bc0278e6d01f20984780852d296a3afc3a58ee3196e32ec1c6801506ea489c0cb81911df6)) (q (ReplayFast.packedGroup 6 0x174696a85d0ac6b4b84b19d2d52c1d58c616182db058158be29391ccac5b149c2968533230958ae2a49336ac5317842f18e92ac4f178c30556258bc2182ab0dc3332c35588e24d8c20ac43186ca784f7180b214b439a4427884e3dc2b0fcfe502ba438aa01c08d2805587601f8e5c8c4b18942a04bbf83fa2efa653c721194e4b8ab0dc17128f52e8617a8ba0ac330d141964a9f85ee2a7ab0bc1fd2b470bdcb094bbf83fe568a338c71d0ce20daa4cfc2f7177d25ee4bd899eac2b260c4e189b71326274431a8854ac271c841b54c0b8932302ab08c49124fd25ee17b897aac1f1c842ea52cda59a174ab06c12d05854b4e38f92d2ac17126c5f845d18e421742b04c15f1f71581e30d8686ac0b186c34456038e421744b00d2d525c14bb617d958325d957fe24d8ac4abfb0de41bb83d697d30de41bb83d495572fa419a833915552fa65f4833315c957ee08b846c97d71a5c0b984a68f131e243634a9f85e22a7a3f5d5150fd62bda5dfc2f1177d2b9e1788b9888ab061422a4aad95ce0cd419c8aac95cf2b9c1998beaaacb559416155f985e22f02afbc53b24c557d620290f4a1f7156487d4a3f93c228faaf9c593083e0fe2920c203248146ae7be84072355490605b92408ce322a433855f180c6089a512c11b02d127864f089e3066e289286bd0c921ae100c8664c178e3a305a4f0c33506722782af7c1fd03e6278aaf6d1030cc6441aaf5d1012bd346ec33291b6abcf162c2d955e586820cb2af1c20509cd57862d8851ca58f221c36040e7a58e039aaefc76505ee2822aeec2f315d1576e504876505e62812acbc11b057d55961a09564aa8f0a24acb832aa0bb551c2765055a0aa414c201905caaa7018caa94a2194420bdc17a8a1a944328f41788a20abb3286419c89deabaf0ec403c55d5840e13b2ae9cb130b562c7aabfc7052afe53da59fc497167d574624d84991679573e00c8025018d57361d380789a63004c69855ad9dce56b488055cb8696048c0e04c178e22305a4cfc99f05e22612ae4c3410512522aae3c615051a0aeaae2c2530151570e021803f1fc9570655c8bcb066e305a553c335154d2f8e1998be2ab7f3d0c89b840522452a9619a8aa4ab7b10147f4445588aa12d2addc5ab251556e62f9829e8e671c74399468f806a1a3c10855b7810256d602d8059207156cea7e93aaab63132cad7c45909695636268958cab5b05747fe55aba6da49faacfc5032b3d56a6010801d002608a48f28078ab4f16ac97a539d85ee30ca93fd39d24fd0a5ea7e82968dc755e437155a58a9240e2ad1c1f3157156562f99594a5034a042ac83d6ab4314d42a8559f8a0a1722aceca6706722be2acdc099012e07ba070c013002a0382461c4950282230aaccc28904c2565e0ee82e8ab2b4f04236414b82964f04176559382660bb2ac8c17303a1230e0b988c2a91f211c3fd497b85ea25ea985d48f07a52156269930b0d3e21523f6c7ed067d563e9e887f2aa7754ec3a6558d8c664f42ac5c3010c424ef2ac4c04b0261561e0bf83432b0b0a2419555838416083c1735581a7a21a6419b88af0d89215642a8872a6bf4eec19b817126bd15462a88576aaff0e8c22854f78b8e53da89dc29106553d1e89d8f47224d4ea618086112779228645093a8aafb444c87184091e651e963d28286aaf7123c2458149077155e61be837909154f06107837d0bfa147202ac0550101030617980c08dc7479c2484675a0124f0478846718cea1b8c338445188a2122aabbc0e103dd55d60fc89e2905b4c2c4169340a57307fc09c92b8aae71a5c0b986c50f131e240cf557181f248a273dce7b017d55be011801f01c14ae695c84e0aadb052c176556b816e3dcaab4c1410901559e37c87050d094a7694e84e48ea7016c9fb87530101559615182be9edf3dbc3328f72885b01b42165563aa561cfa3eec3590c7a1f749da47778eee05aaab0c2fb0585557e0ee82ecaabb04e4a83555b8c66120a450c8871141137e38f84deaab3126c5f950fb87461722797d0fb1e6a3cb42018f2eaaaf1ad443655558bbe1e42aa9c54f074155462018384aa9f03e4225554d806a509c02d868eaa97052c1755465a8ca1e5aaa4c0350076393a39fc54f0e7d551e0ea8490aa8b0754276554383ee550619c88a4aa7f471c7bc840922fd54f642a87f4a49b00ec926932a817b00ec92680bc863f05cc9b09374834b0c7c15f41a38346070c0d2553b8fae541aa9ccbed05ee3082a9bc049010d54d60c5832ea79b1c740fe93cc8e6707f41b388a90ce505e60bc8732aa674ba450955318c6a04e4923552f8e3607fca96c49b09cd2276201889caa571eac40a8738aa53101c20c52f389324bca3ffc2050ffd548600a9520a79b4e9c9e68366aa4f4ae4273469b8d360fb2a92c10b053d4cd608381308fff1c8c99a87feaa4719948e540c18c6a19ca05ec0c1000602f21e4c3c900da530279ecf3d08063ce27a3c4051e8d548600e8086a36346248d884051f05547e03683b8aa3b178c07b8286aa3703dca755519913e19ba463c20b118d52262f59488a44f00ec913521b8932486a9bdc4d126f50a5e28c8296900b14ac40254498a46512244cc5291131320e2958c82a7fb16f49fe52f98e424be297fc20125fd540e2a8950292eb080c4ba543b807a50eaa8bc525256908e62a48238a96f) (q (ReplayFast.packedGroup 6 0x480c3cb92be84ff33741858cc9007609fa185c25d04ca2eca13fccdd06ba09fc1838d4f18e6097c12e8dab1b9633242be84070a5a4afc64092310f3e0cdc693427f84fe0d7c1a9827318de33741858d751b32096c13282671a9e33246e5831319024afc932879704e2255c169821d0e5a257c11f8dc50b9a4f2cb49495784ca3324640827306be255ca0a869d847a323a13fc35f06a609cc6378cdd061635d4927800f04f609fc574869d1b32096c13282671a9e33246e5824b0a5a4afc3cb87910a9208fc6e2469d99ba040c6db835f04f62d2c38186fd06620c1c19a8d4f16aa097c23186e086170b1c1088ae916961e5c8f987c7140a080406785bd0e421a74142800902ea03ec11381d10ed615343fd8875061659ca34ec0cf040213dc34e85e5044e1bcc436887500c25c92927ccdd04e631bc1a9835f19f647bc07b8c81249e35d416393c715d22d2c4ab87970e5a1f1c030805d140a0a1410085bd0e421a742f2886d0de621d4b92c7f30f821dacb39830d04e9493e139835f060608fc329962b1b8933761ae835f1ab63374a26829d0076176c92785f8ae4703c41ae835f28220a6c1558db701f233ea5cccdcf0d0e19945cc57218bca491a5d9cbb31b310f2620e83c8ae3f00e40cd80bead8b0cdc5e2541b86ba0d7c14d82af2836373c2ed96c4ae3b0d741af82a705355c6e2f18dceae3310741fe5717858e356ab8ad5e10dc15c4e2bf85acae231524163856b10f247cc3e3822700120a12b87c08d0e595c3626c84db07825bf2b85c47127ed5c2629893d72c495c1e2f0844cae0b14f4a0753d9a11a4f648494185830a04626b0c5271ac15196a328214901b59fc4069612ae07033c54857018c86122ab7fc61d0c1e1472b7ec55507695bb60c496eca6c34d8436256fb8da25bdab7cc23d07b52e8e17b82f5174510a62158429085d5bde29d85b2adeb062c357832aade722ec3fe8368ade331d41b356d986f614ecb6c51ff8df21bdc8ff56ef88ce343ab76c18500590fde22784512726123437f864b03ba479c28e83f709695bae32185768853077c21484b4add3123424581e50e0a10c298dd31b06cd5b9e0ef84b4a603062c98046a78d4e1aac28e56e5a8560e6ab60c52f2d815b8e26784cd18595b862d58dccadbf154c323851cadbb2584b5694b8adb75ac4b5e56b7a84e5adc70d56d98b1e1472b6bc44f18755aa601e96a910320e22b6ac03b246d5b4e26984cf012a16241f74c5789a6133c26884cd18ba0e8c62b56d1813a5b3e02680c6ad9b48244b08ddead97116466a56c98f2e20d422c96bd1c415b1e35f94baad6f5adc3cb48518f3e2144a5c8dc0ad8b199c2fc56c38f424afaa5cc4d1099a52e2426c387109a1272b54c4d3099e5aa2962d2c5070d5b061c392c52d795afe0229698ad7b178426784d1088d5aeeb529461a8c220fab5bc5e1099e1344b5b56b98bc2133c26892bf0f2e5ade41a8446ad6b090c6bb4385899e13442f08385258a111ab59d2012d495ac641a884aad5f116471256ad909e204ab55c4d3099e15f41f3496189a613444b056a9811e0fa2b53c04107064b14b52c4cf09a203e422456a3821a00b2b50d20927ed5a7e02d839aad3b090471d569b83765a6604e80c6ad2f09a471e5695a406024c12881750e595a4e0fe8368ad2317ac142568f8afa0fb2b38c41d077e5a2a642cc85102d036e06d9670a9030b1ca408210aa7703d407980f72a755a361af86450e1952c605394b0ad1701dcb4551d5a3aa08bab45c5610771558e3258490a7b311c4ab145f98a624f622fac5f90bea1c32b44c6470e1a17e424952c98a7a0e428f0c7110d322bdc8f086c48bdb17bc2f6870c9b1f036c9644d8b9b1e362c0f756878c8218fc28e56858b7a22aaaf0c5af2bc15a0e2dd85d4a5bf080496f52218402034439085bb244119ce31984990ce547fe1d191ff03ca10c296fd2df01d9556e09d84992ab55a061d183d8a5a34b44b09567f8e3e080c273477985ee1de2b3ec5c306b6133c3fb87fb0fe6210c662886d094212026a4cd490ec959ee1a1938aacf315743865677aa1615dab3ac2012c6959ce10083688f7716f42ea87bb04ed59c62e1933f2cbe09dab37d2df01d559b62aa8576acd716ec97b56698be60a8ab33c3b5077601c421756658b2e0fe2b31c61929e1598692d933f2cbf20c43e1565d8e5213b297bc72125ee0d92a0ac059282a08422e7c3df0b761c4c2d586970b9e22443f888310952596e0e58418acaf03e407b9092ab8314f42d94c0786f2595a5e3cab3178e0cdc6034aab95565702a5dc5312975226601c8898ac87094cb214c178e36305ab0cc6a52c3157be0fd95eeaabb0bd4aae44518c8e1142983c5c3260d57f601b950eaa97193caa5534b899e4d2a6f0c4d31bc11d2e07c874a8cf714d433d4b6f82722dba940d5fd250154062119500acb31b7c36c82c2acaf156428e5655a20a3cc420490deaca7164c1fc414b829648d2b28c0a30646044c0c6564f8702448ab26cf6d233610148b7564b87464db2b24c2132c8f4f84306564582d64b441b15643830e5792b20c719243553560fb963289bf1c7ca6a84deac7f0ccc5ed45d18ba2584ab1ec49717f158ee9678c0b98163052967c71f259e1752b19d6332c2551ceb07872103fa51cc449563985124a6ab1bc12f00a117262ac84230b91) (ReplayFast.packedGroup 6 0x1e7404885f90ee621dc32a955d024251fc3eb833905922c0a27cd3f500ca119427c8e310016359ca098e1927ea01942338d130bc21acc6aac531007e4f5c30544f98016359ca098e1906ea4fd4032827318e2079c0f581d903c213e46aa8d8b28a20a9c7188d130bc21afc298803f1c5a08643cb80910a921e442bc95c09aab0cc49fa806505de119466cc467058513e69fa806503ce0d740f581d903c20d7c5d48b9b066613e46c5846506be2ea437e87090d120bdc5e044f98016359ca098e1928a20a9c71894bb1a25002e005827927ea01942308467058111869fa846500c9002e13981d903c2079c0f5800b0562362c16382b71c6214c49fa806504261e5c3e394eb0206118470c400b84ca336468980f7007e0cc49fa806518e209cc1a9835f069a0d2c6df8049195208443cb920323e6099c716825b1aaa023493293df282a09c427c800b058e4dda6dfc2671c5a096c6aa826519b24afc3cb91f324060d2c1a6833104f24fd40328c7104e60d4c1af808d24ca4f7c1388dbf1c4e15240058e0505de0b1c15f95f11bba14fc9904dbfa7ea019429c8391079638126dbc5350b650c2e18593e89b571f1c2f180f70f221cb411194ea9b33012cb4d4d7588120e026adc4d92685353e99d82a29a4f1c4ca254cfb8a0e16ca190c3210545337607c8d4109e652f2077c0472d4503a607481c501dd33261ac81390ed5323e0ee832a99031c5c0b9947a98df034497d4b9987be2e625d9c0d1259653d25ccc4e5268e12a25afc33325c605c49c448c38e36230a5a4c6a922752ba696692c0952b186c3454a238c8a1a32503c5bd0e3e39f4b3f469d8d3a3dca502c999132a00b24adc2f70ec9249e0fe934c921b040cb4848ff820651f4b4848e58a4e084a452d59f2bcd1a768ba8409238117967bf86651f0514562c783fe86c315b42b8851c85031bfc195427f9e6257d486f424d8a22142c2bb42218a66149c872421f807608649ee80b8843b46e48cd84071ed9066628b850b0b65056e28a85090b6504f628685050aed03ee14582e4801f2d7c0e0400b807608443cf875b0f2e480ca888311062609bc007800b04f60b4c168821d0e7603ec49385ab017d03ee2bf80fb027a07d40e8871310e104f6ac0871711c903ee296824c801715fc296803b04221e7c3ad815b001648c405b8a228017002c05b8a1b03ee229438b8c74801700ec108879724065444137857f0a5a1f1c8f987a1249a07d438980fb044e002c03097210f1d03ee27b854d050a21c407d81d0801f00ec1088797240654441378313062215fc296879f0eb6178c00787910442087c2a4854d0e7603ec07b813d02b702fc2d58aa0827b04f435d93d110e21e040e892a103ea286a09ecca71751003e01d82110f36098c3cb92032a2209bc18983110afe14b43cf875b0f8e003ca7582d305a204f40ad8199049b48c405b88fe83331aec9e888710f02074495081f511c9056e49380b9121a1aec9e882010fe6229209ec13d02b616ac493415b832e02dc0e888e50e4221c209ed71327f61aec0cb924680cb0d7c1a9827318de09fc09e8d9904b60994133834b069a353c6648dcb19024afc3ce887702b6373c03281991aea08fc6e294171b7d06662bf92bf0f2e480c128879d0fbe1e7c3ad87c724ca09bc138852d00760662032c15b1b9e04f46cc82651992099c6e592bf0f2e14b412d8d4f0afe00ec640827306ba0d7c6ad94112e4636dc1ba85e1282a01920ccc57f06220c4c2f182c7050a003c00480fb251206640f980b904022a5a0adc13d1b32096c6a782671b9615fc1328cc9190209fc95f8797240609443ce87df0f8e09cc932826f04e200ec1a68c6f06a60d7c15682b70566356c67d8d7506220c4c07b82c7050a13fc2f2872d00c2056c0ccc1d10ff621c40cc92e11751066638b871105f104f613f827306ba04f46a78c7304be09746d58dcb199215f4203852d257e320401d92310f3e1acc35f875b1b9e5c7c05f8cfb031e0cdc15a82af28de5c5c6ba413d86ba04f41838d5b0332373ca2894cf28c5066609e83071ab6513401d835f06ba50446db827f246e1e7c3b994b719f60a9c0858d75283636fa09ec27f06ba0d7c09e8d5b282251346db803b03320a9c1088cfb0f3e1dcca5b419986be0d7409e8d5b282236dc1ba944d007632041398c6f06a635d410887970f3e1e74901875b0fde0934128827104de13d42c38281043a0b34165873b295203c415185f31b9e1a740cc81d110e20d8435e833c8d3b0cfc05c833b0d7a08049234281a89a00ec13f82731aea08443cb91f306ba1bf41af870926ee323c1208dc505020abc5cc428181560cc41ae81d903c20d7c67d81c103362a5209ec273027a0a046ba82c7042613c49ff4281827a084401a869c827b09cc3cb87c7050204f46ba4281858e52040028280827b1e5c09e87c7240609fc941825123de003415a971b050d04f63cb87c7240609fc13984fb0b06161c2bf82870506003409e80f701fe0b4c1268cfb04de0ad46e78dcb04d233243ce87ef04fe31bc1ae83530602256c19d833d179a066435e953092b71c8443881fd03a109fe1398c6f06ba0d4c1af8cdd04fe2bac5a48b5712b60b1c16982d1043a35d411f823d260a323c5038213006a080406796130b7a4e1439087970ff61fcc0e8886d0b0e5a524abd3df0617))))) (q (q (q (ReplayFast.packedGroup 6 0x54122afd52101b51116204818521260dd402c8031011a14846ac8d5d211a4f649fb875304de205c90480e50abe1d04008887927be52940ba8d492945036e0c284092122101c84780db07f612dc21c40db881206148488407211e03f406d90151102413c0468549082610748468063088a12aca86851308ba3ea401c8dc50f2e116c42e909a9b8b0dc4904872d074203c42378456888b061420480db202a4244203908f083a42340318371082603f4440904f011a1524849803b257e1e5c904872d1bd211141d048819b3e166ca79888081b706142048407211e42446aa908d043603f41198e8b257e1e7c40a854706e214842048185080e423c018805b294e4fdc20980db242e0fec82784ab011a1ee484984450e7536fe9b684569b3f165c25783fe9aab1074b454ced8b3652c4a7984af110331cc12d832a81fb10240c2909701fa3ea41208e8b02be42523c6c0a108420fea07ec409030a03f484b454b895e599207ec185081203f41208e8a81fb10240c2845d08d2426c8488407211e152c07e908d083a15541da96eb2af503f6204818508ba11a484d90930bc2425420481851ab203f22a5c409030a424c2f090951ab24244203908f292603f4846418588ce06142a5878d110233b423284591f663edc7d885e101f91e362338fb5281a395a2a5c881030a119c290846508b23edc7d985011f610416082878c81fb11c402d803b080e4afc3cb879f241220d4a548751073e0e6c22580810a9603f40b280e31bc11406238854706e2198c2f0850100120e7c409880f10ee1e4c2d086029103061420388811b3e0efc6aa4d9f830a367a440c8811aaa0e3c6cfc4671f5d35562338faa9103119c7d6438fa92610741c88013002a34341dc4185880e061400a838f110235541c88539214642d4a4990ac9aab355485a83c1213935561e583bf214522061c788811aaa0f341df8e051d193556440838f213a0f0c6e28e909103101c0c28015071e220401c83910a7e35546cf9493216e373c8594d9f9b7e373c8504d55807237748554cb38bc217e2440c8810722116484f90b1292642a2440c459213e0efc85845018bc214a42388663089620d444a94b2871f0e3c22c8371030a005442e87970f3a20d443b88811aaa03e42f08cb30a020e5c2254d55a16247d485d48818a520dc42a388810a0314a42f08de32c490e3e22c8465030a101c85b90af1ad2430c85e80a701f211c40af90511d365034a1190c50a3e151c1c792bf0ad61e5c2e685cb0cb6480c904883527be0e6442a8448871f151c203887924064824a88873901b60e620c2c459071e14046aa838f1b3e061402d84651966430a0c2c185080e367c6e58df7071d372e282850d1b7e0efc1c88013077210748554dbf88ca42926cfc15f071d359e20e83b88a0337141c7c1850a0a15e423284590a023a4485990b1216e5034a0583c306ea03e429485e1216a0e3c84e4501830a141422c84650af2101ca118e931d1e3a6c74a837501f2017c29485e1072247741e58e8d1d2e0e3e23885470a0106162038185071e36fca118d6708b23a4a6b3c38f08b235560af90b887fb0f2c220438f81f2061420384651b960e3c6b3942307960efc74d8e951d1e3a5c74685e107fa151c23884131aaa112a6b3ce91214e42cc85b940d07860ffc1fe90b5213a127c209854708e23554b83438f9b8a372c23280f9080e386402d838f0bc2359c8558d9f07fe0ff42a3849f08260e74a1597069acf03e42388d67089650ac9fb4e199b960efc702c15f2141372e23281850722017c6e28465030a0e4402f8dcb080e37dc8579719214937de2038cb300b2057c80b90ab2ce242826e5c0f9080e016c659838f80b642bc86183ff07fa11c424f84132dca11220c2c377080e142c29f8539071e0e2c0c2802d00a637dc85790b7218a372c1ff83fd292642f424f8413214a430c07c8471293d37de1bb838f0a1606140168053080e37dc6df885d0f2e482422c838b0a7242a485d83fd2926104c434909e9bef0ddc1c7850b030a00b40298cb381f20dd401c885d244e32cc3cb4185871614e429f851f0a0600e42038459030a42ac85490ad1bbb42bc6e7c5e10cc617e20c2c01f01e2046c1ff83fd093e061420981450776373c85e90c3218a42942a38471293935566aa88369b9f21743cb879d106a21dcb8390bb110342e433188809b9754348574dc582be42ca6dfd0a72a1a42c26cfd0b3079642fa6b3c3cb077e42b4851950d07fa0ffc02d90bb0826127c07c84712dca11326aac80f073122062d5860c8b5b03440fb835509a6584c76887fb2b221fe444687fb10621d9c39082012d0616ec0688521083203ac2be80ad0b5a2204b474d49827237dcaae4d1383ea02dc9964ca98b7a48349374c7186664b8a44dc2f12c651af60b88337034113e60fc926b268e129a005c00b27ea01940f381eb03b207841af87091c0a13e411f83cb1b16110423293bd16a513e600593f500ca1bf41af870909f211941818d4889f311943424353a7ea119c0324091a87e226a005c00b1ace504c70c81e703d607640f084611c6217840488d9f05560a946898d8b0a6200fc10c879d02ba21dc65494490482389a048c46127ea019427c83310016359ca098e191c621784638835d06a6119c68980f9058614c401f8d55246e0bbc35e86b70f3e) (ReplayFast.packedGroup 6 0x1f543f187db10621fc43eb835903ca1c140ee86ff06f20dec219837d096a237c484871127760b244e0934f131d0b262678697059124264e3934113a9237e4a98941128e0f7c8f148db86f20df47d893a1130a126c4c184c50986237c4848981130e4e0c498478986f60df49508589131a4c044e4458983ee05cc0cf45198d2e1c5c3624509811e1624128402b86ee0dec28490a3037a00ac1558519215e3ca484d84050701146685181bd0a3200ac15888db0662046c48d878905560ddc1be93f51e4a424c496c03b1965241e44a800529691e260f9837706f6126c4e584b7098626c44e489cf02e61a5c38887892ae6167c3338f2e91b7428c0de802b05620aac9fa8fb106f20df49d0837712f64202015c02b003604c228cc3310a3200ac1bd837d21760aac48382a1260225bc496817309a2046c1bb837906fa236c0fa897d033e1e04377874908ea47be9fa9156925b0d6c49646ef90a6134423884790ddd42ee9fa837706f20df484984712119428e284929892f34e1c9dd450986621464015850906f60df42ff86dd08d242ec315897921460a84980896f0d2e47bc17788e723eb1c5c0fe96f0a3df3ec44b691ef08e24fd41bb837921b605847ee51ef86fa0ddc9fa90e102c23f8a851d0a323dd42ee15982ad23dd428e28c850906ee0df4159862b1f621a044b690a308e2424c63e90baa1471a041bb8379211a31f485151ef86ee4fd47d48161210147761bb837d122e26cc4df846d03ee05cc978811b19d1466e0f1870ca277191417347c9858e24343e491f713311f2e0818307050e1f2c93a50b590320faa854c17f064d068e299943a81cf068c0fa80e69ecb00ec04793309e9b14b42be93b1043125f64be892c991f4fd47f24b61804e006c063499d9e9a2d824b1d39512c645942038f5292fb033c46d468fa7ea1a3a4b1c40312c51a3e1bb837922b21a3c4738241047a08cc8bf90e32062151c29382130f2e1e648f98731242626624b1c4091ec91a3e9fa868e92770a2417382e50dfe323a347c3771d920de48ac805b06fa45dc6de8dc112c6267434790e305f60c0411f823112fa26a4473917f206200d409c86350e3a07f4aa6821706d61e5c3fb920923e620d43bd88a310d24fdc11294f90cde0344b3e953b2e0d1a3e47382ef06ee3b241bc915900b62674347893b02ba3f9417882f712fa26a46b0864522fe281c11a89a705ce0abc9de4963933a258a76ec4691fc92276295889c9b1f16f449f4be98dfe1bd434449a38e4a58124cec8e706f20ddc1eb85751dba25ec162899d05ee26ea4cec37906ee0f5c5f48edd0aca08d44ce8435134656d43478721006a08443cb91f305ee253c4e285bd0bae22444448831249253d44cc8d8e9dbb0de41bb83d7046a08fc390837b1d52407c87190f721de56d401b854f070214cc202840328ca5384100932c93470ddc1bd8ec91dba100c2028ef904d239324cec99d0e42239a4cec37906ee0f5c2b2899d11f2268c473857513ae252c2de85d711261ff4ad149a38402239a4cec71f133a578c473499d8e3e2fa41bc837707ae159443291e9111a175c2e985b50b7a16ec1bb837906f610f4219893f11ae03242d485ab040603ac8fd840922c926662a795f092731a1c487c6ff0dc1239e47390b51339239e473893912ea239c85489a30992266405b890ea17302dc07550b5a152130c4d150b3819e42c610180eaa15342a42d58998a157080c9be84e4a15342a4855899ca15b16f496750ab927216f485088e6a15342a4262890e88f721c4239847b2446129a854c99912724e0c47350a7a3d2219427250a184064b3a84fc7190e3e275a84ec1731991413e05b86bc9f63190cabc4faf85120aea7d6c33727913eae1028335273d3e0e2d592ce834b06941614f4d86722a025b0cb6115013a5e36b86cf0e193a4e30f868a9d23061cae24e8f83f24a72746c03b00863d322c5c58b0b1a1c3273ed59b2aed052e1d4864f029538d62828e349c63100c87a4e2d8e525752713c1451bc5386638286f90d19356606e8d589c0b548c8e34df7828a123a6f1c643091d377625584ca9b9f12ac2364dcb88aa132a0c9c19301ea04826e2c30728ee09426acc3f5085d220636c96f68eef126409d87772ab521fe05b8a8289f305cc27c47538bc65c422afc64f2ad91116a1a93de830b1ab419740dbad8621fc0c28409088a3a2c84a80db212e08fc2af40db8812061484a844501b64244203908f0aca0f5c692841d209e1d4c1778245254e10dc9524753a57e1e5c901951127be47cc2968185081211147458d591aba420411890150a924ddca70827104de15ac09c950701ca173432d8d490fae0c5c437455f82ce4202222c0db0812061484883c707a2425484690970a8e2204290856b0cd608f484044378ac208c491f822e81b710240c2909101b603f6275844081b706142048407211e036c05080a5003a42440328d5f03de03f4846841d2a021d4c1dc84890a1a0fe4257870d09d210da07ec1850812371480a855f1d16101c84780db014a02840328d5f03de04cc84a80a7209e03f46ac83931b96198c84d845b212611c42224dcb86e20164018857f0a42528c0b2887924064824b4a9511294e09bc1388de09b8b0614204909501fa157c7458407211e42446aa908d046242043358d6091035b0c43f4753883a)) (q (ReplayFast.packedGroup 6 0xac4df88eb1b1e1c4c25b89b30d2e036426884c5122e07d40b9934b08f50366067893e80570ddc1bc837d01b200ac0828407032a3d4206cc37906fa03641c184051eee11c47af419588e23d2a082c37706f20dec1be819480571024201802a81b30ddc1bc837d22f611c48ae40d586b624fa015c37906f60df47ad84711ec500460828fb1002203543ea802a81ab035406c4261934e126c4d440d991b607cc1bc95790e0a0dec1be848d03ca10cc0ee86ff096a0d647d889bb136626b44df84cf02e61c4434b88eb1b1e0344a9840d589863ec4015c9b7093626ea008c379020a55e4382837b06fa12340f2843303ba1bfc25a88db06b204cc7d893a100560db41bb80d5213e0c7c0c781f3099603644eb89d3138a4b941ef885f1d1a214c00840d986f60df425a82790936270c2dd961504c225ca06ac10501aa130cabc837906fa1234382837b03ca10cc0ee86ff096a236c1ac862d098a247448c892911a6133c1ef87130b761a5c068887110624bba06ac4c3020a00acabc837906fa12340ee837b0dfe12d409988db01b203544ea88f52706251a06cc3792af21c141bd837d091a079421989c711de4e0c4a040d583e60d641bb837b07be3a340b984cf06da004442b885b105e1dac99f80d111ad00460b9888f094a1bac08193ed1bc220fc06a80d900210c7e1bc837d091a0c7c24d892112e607540ee834b27210c7e1bc95790e0a0dec1be848d03ca10cc0ee86ff096a3ec44eb892313a627143ec83df10be20ac99f894e820b041420b8473139a0c7c24d89ca863f273c388833106ee0dec1be84c5096e246c4d889c90d2e05cc47981f5016e0c7c9b0859f0bfe199c2368f2f056225b2239c10506ee0df44b6862108da0ac434585751349105e198837706fa1b7426484c3097a11b448d89cb1392046c0fc8173253a1c8c4734105820a239a164c4052279041620b891b0592273438e8105139e0e5619c81f70e3a126c17b89cb2a8612dc3fd87f5136227243c387f1110e05cc0d091e3080e4dd2082c4171236130c4e5810513610b2620b891b0056239c16489cf0986272c4d8872302090b2613c896d06720ddc1be862108da0aec08d82ef0f124c4caa1402b859200ac1ca891b082f13144e583ed093627321f6c3ed12d90fa624b89b6872b00ac1ca83e90932125c20ac9d712e60fb6096862125310fa624b892087070de41bd837d07050e561bc837b06fa131426184b7122e247449484991246244446f843502b624642d583df07074694238918a805700ac24c802b05920e0c4e5871b1362272c0fc818f06f60df408289cf09964c044c6935f066e4eec34c8394820b23cc25e89c902e602dc460811b2532189c4b6402b859204140158383898626c44e78943270623ca015c02b020a130c4738339137e0e0c05b89008057041401587db0dde23e420289bb07d218844b443e9896e130c473818f23b90416164837b06fa11d408289cb139207e498084bd131a273c34c93bb0e2a0cdc9af83958fc2046c45792990bfe1b12082c4750056252c082838386ee0df41c1847127ea3d421c1c37706f24fd47a5410586ee0de41bd837d08e604149fa8195a2c611c48a9410583360ddc1bc810508e2065423493f51fb90656238837706f20654496915e832b023c01e84050706200490583ed09e24fca082c37706f20df42c0846923de066c0ca81f909a211dc23c81050e2a4fd4047837706fa36d48be803b0d6e48dc2fc879709f6482c20a83ee820b0ddc1be810522fa00ec2989647246d041604784d106da0df401e840507062004403920b10ee0fb41f484f109f60e5420b86030e5a388c082458183360ddc1be93f51fc511ce0fc837906fa1f6c04788f9007a10141c18801100e482c41a887707da5a3c27884fb0b021614239928b0c06451c4dd8619137d11ce0fc84d108e211cc2268d9d01f204040cf8fcf0f0211a443691310e2a180a47cc37706f20df447c494b86ee0de41bd837d13a24c0425e8993136e276419b87db0dde101447cd12108e2446a23ac2c90056254c4eb89cb11ce25bc0fb894b06b605cc390836908ea033c47c497b92960d6c09d81f311f2033c3a489b70ebe42e24b7c94b06720ccc4ec89930c321c9435289b70dc2167c3908d1311f1254e164802b03f2239c24b89cd1286254c19c8333139e263430c87250d4a1b842cf90ac92a74b7447946ef86f20df479d84711e8111d6267837906fa1fec3f981d10dde11d4896493199d259ca484c0b712e9237e1bb83790aea0f4a3edc37906f60df4895847122690b261bc837d27423ec44bd82c91f620de41be848d03ca0decabc8705086627140ee86ff096a274c316813311b60b5c3ed883113764d044a747d983fe132499289da8593126c01582c92af218b41bc837d27423ec424681d512f604cc46d82d70fb607941bd87050866077437f84b513a2270c3ec892103e605cc662894a8fb34e444b942c9aaf218b41bc837d27423ec4246897b0266236c16b87d706b207941bd87050866077437f84b509860b24262891d123224a426786970e2216ec43747d5898a245a164d57906f20df4246862d27423ec44bd813311b60b5c3ed81dd06f61bfc25a81e50e0a0b241bc837b086626cc4d681f302e6331449f42c9aaf20de41be848d0c5a4e847d8897b0266236c16b87d90f82) (q (ReplayFast.packedGroup 6 0x70c94d85bf03f2162413687a98b3e42b40d04589868e083c10681c3253606842df8367815625d42c441f9840a07e448543478f5223dc3d4899b123e26d4107820d03864a6c4c883470342082c05b95cf1e3609c41b38c708f531ea4107820d03864a6c98b898902e2242a3d4d3171216265438f924111c51b1e2de9634868f0d1c363899b123e068447b926f249631c2363c3470342083436388e31216033c0fa871f24de1f0c9248767111203ac3dc93d28d8f068410682050a2e234406785bd24de1f0c9248767111203ac3dc960e8a2f0ccc98b4347841e08340e1929b03422644470926f0f861ebc96041c3868e070c47e89a1034216f439082ef04021ea21a3c34703fa0d1c38b81c305de0dac3f981a10a2e1b1c2de82ef0f511b1e0d0820f041623742de855f102a1f9447888e12b1a23ea28bc3470e2e070c177836b0a2e1fdc3fd823f047a068436387a90272331447688d9060223ec0b488e90932126c47888d311ed1ea61b3836a8d8f16f40d04517834216f41a381c3047a1fcc92481cb034209d40498277041e08340b6832706ce232c470833502ea0c444668e888a1700d499b43678ff222343fd876703420834b0787b9264d0d1e2858517041a238c1a388d50b6609b21a3c1fb11c5070e3db895d068e070c3db81a1041e082c106871706ce23644b582012ce613442de87fb0fe649243d4816d11e60c9c17386c712b11ea60d088d9019e0d6c107820b11ce1ea40e843478f6e25da0e1c7b712ee083c3db820b0abe23ac477834703861c5c1b383690fe623ce924820f041a05b419381a106b623644aa895924de16f434c831110da22ac166907e91df083c105897706ce355c6978d71058e25521a3c7b712ee23ac107820b0abe1edc1b3834703ee4bc43fd87f32492239e0d0835b041e23644aa80cf0b7a074413b82d1059641fa1a3c7b711d60d9c38b820f0416157c0d088d912aa2414b3985bd068e1fcc47393d112b123ae3db895c91cf1fcc92487fb06b6033c10088ab11bf0b540e848db8e2e59cc97888d091af0e0486448d58e2606840558b8f13291ede10782b9025a1eda469c4352d01233601a941486cf0d9c1a3833912091f96107820b0fc922ee01e93fa915f17aca1b9488902b083c105820d06520c9c37f955e8f9b167c13647b98b3e02ac13647b78a16145c10685b32b9e09b23d4c13305c91b1e31693d08d871594122466f86260b4416992468c77034496f45bf923e0ccc4c8458991c6238419988d0882b16ecb1943778402584a1b3c95d12ee0cd44ac401b8402006a16cc6330829088e34c931e8343083c1bb81a10446240c1a7866f1255088e0d0822312660ddc49a8721041e07dc4958333069a0b0415d811b05de09f640a83668447083c1068349253506864958951126a1b0c481833903ee0ddc10787a92a821fec3c381a10582046c11189330b7e16244a24223a54224d20d0c9510d86240c3d48377068224cc3e681a105f624ba0d0c93503ee55043f987e115ee4eec34c81710fea221c3fd87870fee1f5c19c8721119a09ec13e8139115e047c0d086c711920234a8887b90f6e18ec39d822305b122be49a81f72a8220563fd878725411f3649a81f72a821fec3c3820f057e046c95047a9926a083c10582ef05ee0bc440a894c8d87254449a834712660cd446a84c525ba25221bbc9350f9a25441bb8339066a240c1a3893286ef1f3449589510bfe24d4390837712060d1c1a589330f521a6436188bb0ffa32dc10782ef025a0ae240ad13b125d0dde3e689510bfe24d41bb8945102a14621bbc9350f9a25442ff87210b7e24cc34c8376902b22ec3fe92f08fcb0bfc89d4347841e08341a390a88f9b189c49547a98b5624f2377d55d0fca4eea337c12d058116fe0c586ee87c3083c106834525350a0e0f993bb0fd24d7c3d78161239d05a631a81390ef61f5c45181692aba19bc08d93ae82c7178c2a7852f006e0dbc02c82c713321eac3d491f7102a1d4440487cd0f2652fc040838929d60a0c2df83e101a2058c0aa81751bc1216e2dd868e90ab19cc6f6955a8fb7027497e47d98a92149c2b547d584b60cba3e5d6291d3617ac77a4789866e2dc2377c20f041a1abc19746b783363372347c7211d69180e0fe92d129f10046008868e8b0b0904a7744798b7a11e22c0c7252c0d13c642c930d115512962ba94ee892704b41b6447b8c8a562a23cc21b04ed11de32282ea88eb18d4179866e88e746c47b4916b080e3d6220ac3570e32105220bc1fd2c2510562dd885487db1c1424943e982ee2e621cad20729450e0e0ff952686fb20d444a962486f7148c921886886f3080c936437798ea4bc21b6c34105120ae20cac8310fe20f7cb2d92ea82b70cdc94f402b83a60cb2013d2c710c1006e2dd9634802306540158497032a00ac0ad8011004e006c24c8415018d056e262815a863f0ce4640419582b613141bc837d091a55e438281e5032a0de41bd8261886610f20cac19506f20ddc1e9824107a906567d882608057239c01583ed02b72d84008402b939a126c4e584c3098a00ac4e740d98bd61f2a06ad6b1089500ae48d8395139900460ca801101aa00ac26484bd13a224840b984d112f500ae00880d902b600aa0cac4970021041639085d681b303541f4801081ab0044261815b00560354261801102b6) (ReplayFast.packedGroup 6 0x136e0ed81a7266913660ed896f0771135e00680050175135607a8191024107a624d8c0c83b74fd40ed86fb09b21c1c26b84db03d21a04a3c84d50f4a2974a0684591c1a1a1470b8dd91be23824701866308e231523d2c68109aa076ca3c81e90df61364383940d1c1a1a143d28e171bb238444678e030cc6148c23885011889233e22c86808f4b1a0470484d583b6135426d94a0843f066c10f4775a57e00eca00468189aa136c21e8db28497153c3c841e988ca135426c8dc3049649fc3d284d909aa11940f48dc308d233fc01f845b1b76383463f852711b608645c4879709320aa441a93ed1abd092e23281e908d233fc340824a83d326942328d7909aa13640f4927f08d233fc3d28e0d18fe1dd23d2c465119e076a0f4c62108ca076c37d870729da1d9434688cf03d11dd633588da8497383463f865311b5076e0ed93f5192611940ed8cad0eea32f20edc1db02ce076c17793f51b86119c46f41ed8bc2092a0edc1db25ae38220f1c23f07b1076e0ed81ed03c61dd6298846708b231ec652803f0bc203e43ba844b08e23264b86895c8eeb135426b883f106a1dd444a923929be58920f6ccbd08ca078e9fa8c9283b7078c0ed87a503da26b40af88dd056a261246ecd2308ca23724d6c4d509b2240a4c2c46713091e960ed81e303da135426c89030f4a076a4aece0d18fe198c99b47a58f4a00d429882190f3a21dc4ae860891bb4fd467f47a58bc617843d2815f09b2135c67847a588ba0a9c6b141ed8ca607b4340803511ba26149fa87a50bf123761e5846702be342a0f6c6fb0e0e1a140af94d883c7076c0f184d503da0c045bb41ed89b220ec24b8bee83d3135426c8b75092e2dda0f1c4d509b249fa0edc9ad11ba078c0f681e903b6362a4d6ccf708ce4fd46bc48df82ce237a4d4c5e11bd12576331895c934f198c3ec49a588ca370a4d0c01326cd265602394da9317480c9ef4985a7ea374a4c0c2c7121925fe2aa83bc92ef11c4489942b27d9237e0f681e903b6078c46f4965808e04c23eac7d506a123864708c34915f0c1c457495d847e3832492c52700b225f2489c4710e71242eb618816920b00ec2fc48fd8a62589a47dc2130f3a1e6c43b826311c7182c27d91fc9197232c56448e1892e30aa46fcd8b195a057468b48dd82be058464448db807e4cda46cc95b16c9234609d8382919f0f446d947a58bc2178c6dd93111abd12a60b983df081a208c415885308321bac254463d8c7a4da43aa84830bd61e9439f48cb954a2aba3aac63d2ad1157e30f86110a3909ee2f185290d7e15fc305889524061f1c6e2424b8a664aaa124c2a3053e0ab445a41a185460a7c15288b4805316f4b0140218386008401488fd069a23620cfc797298900a601081c3033e0d2c1a68029124a26544de419f8042070c4bb834f12ba24144ca89648053070c1a689a08043070c19881a1041e008446588d90e26238c1a5834111a2236c47081f70fee1fec3f987f50d3205c43eb87870fc2221c5af83190492092c7d685ab0b4e49e4b0d819f0bfe046c01c82bf26560c0417d875511f623746d593a68043068406781c30662083c0148021004a082c00c890b12ca233c1a583410b7a1c4c4898a05131607d4971869902e22d7c12487fb0fe61ff43b392490fc222ac9dd88df09a226bc42c88cd0abe09ec4bf48df8d3206841ad820f04164f440e888df1309242e3598981034216f40e18331270616acb3a890a9303070c1a5898091bf237c43a499b8e2616ac9e949958e42070c19881a1016e4bfa4c9c75527f52646321868892fb509c3cb897d0f311e2e1b8878a931f1a5c8fa498d8e5210bc4c4c1d709d9261e0fa904e930b18b4ac9897e9307033c4a84981834216f40e1833112ee25744b285ab2ce925f68f98731044e0b149fc856a92f704e409d894a92e702dc18f496f80ea53fa4b6c0b7245525ae0c586af068256124b4c86b0ffa1de24acc0df005925560e6816a868b0d140088255292a14724a9c0c50186245a4a8c20324ed0246298809128911e2e3c5839c929f03e422641958b7606524a6c7050df21a1a4a5d52b133125262ac9678928f484439f401180225782077c01101dd0d860088360928b0044b7f494380225c52353c0110d4d0fde00883f692830044b6f493f80225bb2007c011001d24f60089686926b0044984493380224bb2497c0112afd24b600895a892570044ad94929802253da491c0112a05248600893aa923f00449a848c78022231a48ec01124c1246e008919e923300448f249178022479a016c01100591476008851c922316ec2d587130d2e065445c86c092072e243b24901802219dc2cc96fe91f300fc9ed48f7841e082c17e913a91eb07f4b2248f383c2466a40ac507102923c63898b8e91df08041b541058b7a041221bc077086d23b620296a8901b081440642978a360a5a190c113064103ee0a180fa91d70d14b1c48e98b8a35621c7c3bf071d239e085971c91ab0d64a9848158a1e56523f2c03b28051cce17b8732852f192414b47dd89a21f723dcc35926f505ee0bd95ca8f6f037cae647a98c7e4ea22dfc2f12799030638e80c083f3426406d8f248387070c26481f88b130c0415d436789360d1ea9782f502d2218a0fcc1c3098616241a3820f041a070c94d899b03f206843d4836704d916261a3820f041a)))) (q (q (ReplayFast.packedGroup 6 0x164c1ff522391021b6471a46878e4a1a1a2cbc6192ded164e2c98596a42738d4b7b467f821657ea2ccc5990b2a19fa6d2c35f0c8a162a2ecc5031b49158e2ec8562a34b46cc8dd91a529763ff2649c5b119254836375931ea40f1c9464951fba8e62fca686c41d1a1a547a8f7c3c704c136ce6d98d4e9abf0d7c6af51e7a7ea43948f2c66321d1473ea1691cf04213a762d88e9ca3c31c6468951dd971a11b2191c32323ab50bc15151cf807600fc78551b18dfe1bd4342519fa33e31ca8d5d4b12dea31ca8d2cffd1eda066c89f519fadea4fba54eca9d113629e205ec5270179466e19c8bc29d3b1c9474e4b97972e0ccc54d518b885e4c2a8aec38122dd24d665e8934a2a72464172515198a22ffc19c8ad099f7144c67d4a4d94a212645265147a7ea45fa89ec46d0582045c0d08456a2770a24194513583aa0702468c49711a1226e0fe889a801f070c007473d80821cf226ac03909a93d36296971288eb1c7423a42498be6092240ac51310291aa63548f4c8d57171435551318be64ab2896c3cd0dd144ae0428083223b0084016455b8436156a498c1f512613d961b98f649a930d646a4489b8b7a226a280c5230a01052e0a5936c8d6f00fc35b48c386b2230a85dc33723c12486ac1892091b7152446d4a71966a29c419b8b06a173495c8dc4e319c62441214cc18305310c8615f8321058542b65c88b6d06722a3a851c2e92b06246284fcbc3066e2fd2827d3f521bd12b626584ad08d93ec68d591ca9eef117425a4935ab0624d27b7caed16ae2dac4168b669ed330dc17b8bf49a5f4fd4871499f933e34ba7b1cb6d05e22d425d6cbad05e22fc214cc1c305320cb27adc11303dd3d3614883289e97008c0c394e68fff313494687ff17fd3d060c18326896712cc4794f3f8e2e4c6a79ed1372296100c891427d958a30cc5f88bd30e3a09f279dd1491d765534897429984aa0a6419544b38966132a3c4c78916ad3c6e6398b492521393e48b848e97ab0ccc5ea4e479e36391c2018e4e9e3710242028ee09e2b2f14558833718013c365428b6306722de2013c715004e13926a7cd4f0df53ad649e96629d3b24f46c786c90df5029605283fa8253048c094802c9d2f0e047584e8da2863cfc204911e86cb1c741b2455b84e6156a744c3731e9939f60ee80a91231388e1968183139a0ca2358c189030e1ac2176c35f123200b40f7811305d9385e23283d29bb30b049c782a291eb04e447a49af803a0ef22b1c9af2ac614720a2c1451bb104463258562820f041c088846c9c230ab49314e0d9702138c5b24e098eca126c5c04e039c063cf2702c53f0721380e203911c9be3154c3284c5b8c8605325f3cc6518b62f9c4168b42975f50c417882f7175d3286b058c149387270c6504cf782c2059c72a4cdd99ee33726f6c2b3060537a624486fa9bb3114c2464dd3aba22d0a366c5370d9a2692197c32f0d52348a6e1c09d086536ee38286f90d1136d635486ad06c136ce38481e7092136ae093802c8f9f1f3c9f64d9da1be19948ba4d8f927a1a126c5c70903ce58440054d798d5e54d26b8c641045d32b600e8cac92bb156c4ae4d6382be3ab26afccbd0df5356e17e855f0d0d35669fa8f4e9aaf1634354851c9a9f356c325851c98eb31d460c45638752158a697cba505ea3052694cb9d274a2fca691c6ad0a39345e23794589a1731c473581611df133fe9d18e0499ef49f471f81611c99337693e8e429387270c66e4cf1ab7a3fda674cf0b1e2a100c7864cdd85ea2e7a1dcc9490771331695c8b9c997b1934324851c8b2f165c37d4cb790ee512233fc6790cfe1bea656c023029932969fa8f5298ab3154622c167188932066408ca522a2199c8a44ca58cca19ac8a64b0185e22c0264cd2a90241324e49e868699133dbc7984c81a1b2435433190d28ea71994291875298ff485c6c64581971e1bfc2c04c7b86e20dcc8954c7585ea2ea2638c16702ba402262ace5b02c23aea622c15d1fad303674e960921a52ee6740815d1f412ed610d827311be0b842c5851c9733116475c4b8f8c362d8639286e096bf1bfc37a868693b706d40d681ee8e0f0a3c01646e98a7a502a14cc2990a39129e49e870688fb042c01641c990c6217c421885308fa11fc37481c9094d10b6033842c82874ce414e814313b51006353840095ef02a40164aa59a520842502cc0505e22ee24edc47705d6154c2bb49d988ce11647e149d7922e12324eac5e127c5274eb56849c93a3213c24e49cf928a1a024e6c8df053d10062cb840093970dc40318f649393061c0c1802c938f02941ff49c58a6a503a4e1c2f105ee2ed24b4d0df02c23f824a0c9692a5d1b8e4a086e28d570fc435596e70865270620e92a4937f01cc03781ee937b14bc95a473d8e7a49cca8749bb814607ba495c2fb125525be296821283b7076c4b7494983b62522480c1db120126de0ed8e7c8b17076c2c549b383b63a5a4d8c1db1a9d26be0ed9688935b076ca7d49a583b659da4c2c1db2b3517d60ed85f48bdb076c2f6495d83b6475248fc1db2d1924760ed950a8cf7076c33d48df83b64cea46ec1db271904460ed8110919f076c48f48c783b64cf23d2c1db24bd156e0ed855a8e1b076c463470783b6247233bc1db0ced041e0ed81068df7076c38641ef83b607ba13ec1f7066609f2340c93d0d11) (ReplayFast.packedGroup 6 0x12b20d5c3a3083a108c0e1845d135a06ac095812515ed26b639584cb116a26b4481928892b320ec24d92a882f705ec6ec40dd81ba25622e4c58b0b921bea2b1c23f04ce070c2d785b11d6a158a5d2d3e10c0d158e36c856291cf4fd48b745638986158a2fac1c306ba1aa4a0093908ac72e9447382fb0bea099c12f826905de132436786d70ac609f69d494351ab2066c13e45638b5e16c40e1835d0d524a6c9db8011054e07744a48563227909f6662827d107632825d2c23f0bea5be2473c5f5047a522440ac2ef292517d62d7823d04ce070c2fa823f098620549c648df925210ea40ad41b088117d6261823d04ce070c12f82690dae08fc220843d07ae506c211841d002217d440a88e711bd17d635993f500ca17d45d2947d224244a475880312e112e968be948d2e122a748494ab98cc6181a54ed48d0a6208649f088fc952f33c44d84a3996264b4c5fe4a1b89c650bc57a48c397da2afc97c8b208fff2efc46189e30ffe4fbc38c880d06ce2e7a4f1cbbf13c6138c270886310ca1f5c8f490b1016e2aecaae8a9693c72efc4f180eb016e2a7455c49e38ec647a43eb87f92c262e94aae8c14918728b42718a1b147a28dc51c88c313c528b651d8a2d13d552762ad8010a9272ddc41d8b62a8972bbc505944b16c552462de92f69e934fcc24741c98e3e138c2738b6903922daa164c2c91e91522611f83daa90307ecb2048cd811a2332a3fc55313652f765ee8ad1066e3142944d3f5251151f69fa8f38a23750d49fa911aa8f74fd403254798152245aa3bc5d9281e1a9aa37c531283e08628fdcb270b7a47ea662c27d09c633128bed17d22d6426c06c906ea8c7198cb155289a51249f2a2cc43d15ef0e9c212841d15ed51461b7837522d9512e100942e969b2bbc5b1889b16992d465b68b5111362bd2608c5bd16252f2e6088bcb174a305458d84cf02ee1a7ca25544d8a6614c42939186a897033c2de88d4a89302dc4f0543797ea2ca444d8bb0a86b4fd488f5431870244a2088c70102212a762718a9c945b138c1998a2c97ab2f545fa52d5a5aa584aa15c6f728554b469688b6ca85f16f4b19541b87b6506c1eb542b8dfe1c146a7541b874a10f2a0cc35b2e05505605b80e8a5ab4b542e94fd19e1210147e85403a2ca41a42848f52a42348444cc5401929200429cbc58f29e54b1e9638456a237419c848916101b245b2256d397095a00b406e81eea10f448c812911b210e25dc89053ff8cf2493a9f9c6ff0e0a1c246a749c78b1e271a192c0a7064a09628d6c405081246b29f7cbfd2c7e2b3a89dc6ad22751a9e35384b4a4e712f4a584c6ba4e6007400f8c6aa6371d945b682f316a1231e463936726354fa648d86e089b3076c0f784d901ba00b204fc1db03de027c01649bb813e26ea98dc8c7263526b608589aca7bb190c34653d985ea2e521dbc3b5076e1434a4849af91d226ba9ebca5105ee28d206fc42f25d6037c1dd53cf98020bc45db53c997ea0bc45d8514382924f22899d11f2266100c8a14dc392b62d8a04bc0971b854ae695c8a3aa79b3a7c2018ea2a793037caeb4947928e52fa9d8d5d914114e769ce8bf0a7570bdc5244a9f953e2a5c17a8abaa7532abc5628941158d4e960f28e7c814302840f74c4d97fa0bdc62653a18eca0bdc5b641a7824a069c0ed802ca73f0e0486f539597fe126c5fe4707ac861c1c1945391ac860ca4147832d005a07740ef8078a71f5114ac4538d8c26188c28e4df7854650446fb5389930a031a2dfcbab17da16fc6105387acaa4954718537d93c2294a9bdc2552bc94d9e12a851ca6c30aeca0c82c2a6a3048c386534fa7ea46029a6ca7916160ccc58d4f1b84b63c6a718ce3121bd4d2e555849b24ef2ab493b4485889e12149215347880e43d29a1cea502be3f0299fc4b707fd4c86b459320a67b4fd48644901841a240299dd70f0f2d4cd61c090e4a6630e04871532d923a1472990d54b076a54142ae82eaa63f0574764531ba666147298bd623183d4c4e37d89490ca126fe00e818d137d4c4665e82e6a6171494295911698d706340ed49d1900e198c4e8460d98d6126463046078c1a13cc30353098d063a7a6d5c12f1b554c161c6802ca52b4c944a8885f0396214c94a5301a54a0f5a969c5bd25a54bfe67882a09943556465052ed9702254450652eb925210aa96bc9b10546141caf352d196ba0cd45c85277a4ee2f3419b8c1898474564a5f903095c3308c5f68339157d2aa65548ae1066a2ad25efcbdf18020ccc5695273a4e60eea6bccd7904b65bd2965d3cf16f14b1e354818c929711c44a552b994c60cd451652b397fa2f6c19a8c4ea5633b4495052ad8b1636da955c03b2c554aa66028b1d182620b45e652a197f212645ff51cd8a62473294fd209297d4a7661f849918712f8e5e38aad17c6126456a4be386722f8a94cc5bd0b7629ca945cb65150e0ce45c24e9d8b5e3a72706cb7d1702125c7065289a12a45dc8b280d920d149f6adf964ea4ef2ab455d5273a4e22522936d6f70e56162a89ac6290a3906de0ee9134835f06dc0d781eea4c31c2437e8684a4bf140c9584f5b80824aca678c10f1eb50446088891a94471ca45114945951a2a4c54485cf150d16662cc894499d333a4678840708123f7a92bca15092e2842927c58b0b2d490e2c983f8a4832ddc2718b62a463)) (q (ReplayFast.packedGroup 6 0x84015853d0dae363c01584670b5e099c134853d0b3e0724088823105de0c0c0a5845909bd044611e823f03920f640158467046216bc1338269004214f42cf82ef05f60b040888c0721f617f426fc6b3234a132446641118dae16bc010802b0a7a137c08881e728263d2226fc59f05de2e0c4d984c9119a002a0e4c6cf0dae00ac2d7853d0b3e072401083031abe16d42648bbf276d072601583bf087a119c11f8231047a16bc12f826704d2008429e859f05de0bec16082790bea1c142da85c712524f04354848b09922efc46681c909be278c3ff8a2d1e75278e53c94d516351ffe06789e28beb09e401583bf0d9e1b5c2d780210a7a167c1778db3071a132425e85f50412233400589b1152e03c4064878d0ffd23365df8b3f0b7a51ccb1d47ff8ffe31ec8148f431d7623348304b4f96d62d3c44d8af2931b10d44c652e995062d9c9748b6aa7ff2dc4b358b86a7c3372c4d653d5a27e4504331914484c3098422053b7a59e42729d4c0dd125210ba94eca4d2542006c94e42eda66648540e981df030e0b7403c82eca6a3122c24686f72a8926fe00f821b04e612dc27589bea44b00fc01d8f0e9ff73fec0909225290d3fee80197091ff54a661df936c95b727b455d801b15b526b601083bf135a10f2515d29928e62aea130c3bf04c127a624c89e9146e0ccc51553018eca12645be40e7816e039a831c03b27a9225e90191f3112e418c39f9012a553037421848939126454214dc35d05354a6e49f86a682f70d2c0bd4b838aba2e0a947c5e32513507c1094dd38a4e3502508ca671506226c53f48d1942a234450841ab874e057c0d54b0986662c220d3c1b1034d2cfe6e995d1167d49f63b2849b1429498667d8df12559493e38c8ca8a3c31b2436889a4a33732f414a955f251d283e4ef8a19141e54cc506517d8dd64b3a1b3c1ff06cd44f682694a51df5446e88d909c822304446a7511ba5a62bc284fc7190ba942763b28af5151e2e048f08a14a12727e451992f913c93f8e5bd8a0d00362d92164c2c9225139f69fa9122975313a42c585b2895b12b41ed4b9b9f524fb47f14aa197362ea41998aa0998b198c3024c118342132a602c0c3018a00b25eac21b04e64d425accb5916c60ccc542499d8ee248d4a02497da5664b3c41d8c10928b077c0eb81c0916f57dc3a1846c8ac7158c1ed46798a4e25f22e4c6631dd9158e2e483d6805708fc0154127816e299419c8a3c805719e40938563047a097c13388b707b6131478688cb00560aa490a88808057049c45b84c5047a0f6c33c85631196097c13389452cba46c401548cb91962f5473e919a928b158c33c823d116e0f6c09384c51e1a097c13382690b3e0bec4ce8944960b28cc19c89e4933b0c141ed859f05de47ec6ac899d0b1e53cc19382a70356066c54ccaaf14de226c54c494595c2232c6ac9449286d22de33c81270ac622dc39484c5128a18849ff835d04f9251609388b70cf2158c133825f06021ca434286452ace46c493084c51c4609f245bc23d116e099c12f8563024e19e490982a9098a167cb7b921505de49dc38c8cc50baa16f417d8dd9086a50dc73e8b04916f049c2cf825f047a158c33c894504d2131425b82ef04620bec45b8a5d212645445e0cbc1180a16eca398b1d147a4e0c55d4c05980a0ce456d4bc19782306444d8b46a12726741828dd90e3233142ea48938e32424c84f84d30b7651cc2ea8b13156228d45fd8b9f1126033c0fa909ca13f2fdc19c8acaa127300459a889b176d22de2cf8413086a2b84a1b91fb1cfa26741ee940f083a147c45b85d3112220a49fa840a916f1c64a4693f5042a102c3cb88271052482445b88911846175433186eb0d8139f61828337119526764ce948d289a4fd410a916720d63d543cb92030a112676a46944d27ea08543cb92032806198c4ce4dd98b7616f45e3929906722cea662c891112620c43fe8417198a427c4654cc5886a0f5c5e38a3f072653d24a2c679024e158c11e825f04d2167c1778765289610d426284b704fa4a2c9d88a5d060a5234a2693f5042a1e5c9019403133a198c4a280b71ea926768378f590a1245aa33cc23f024e3314394899d0cf251ec9274cc5847e158c11e8267038609a42ec8cfb133a4de415a96d924fa2a069fa8a399d62057c7e6499d847a099c134878904624fd4891948d27ea4094a3191288f134fd489244ad886a4c02093c23d024e08fc25683db05fe0c042cf8b4c895b110411f823d07ae049c17f83010b3e0bbc21e83a316a220ec5048b6915da080c24b92d2874f4fd4762427d933a1e2454041279472158c2ec8cfb095a099c0e1825f024e0aa4b6c845b2235049e6628a390ac612b4093825f04ce09a41778cfb0b3e09f4096817b03e237645888bf119420e9a6ecc83b285e2c9213ec4cb116a09f2662c2fb1473049c40a49ad81ba10ca259c3af26d912b62208127824e109611e9488874f16f426f41aba7ea3f82093c563047e08f412f826704d210f40d582fb024d0726b198a38824f33ec2ec872b03860f5c1d18651024e014489e845b055249b40f081e702322bda093c423024e04bc09684b315ed06ae2b18cfb047e08f412f826704d2167c9bc843d03860bbc1eb8393084a10741d383a306060d7c0d5805108da39f422184ad097e003c0f88903143607245b644ad8412) (q (ReplayFast.packedGroup 6 0x26840a584c319f61764233845d03460f5c1ed8435077a48d4a9284370489068e164845d08ce26840a584c319f617640108db7124627142c6859103461bdc27483d50e1648d41de842f046a4d62385d52516a60ca413e90ce8347130c4e2802119f6248c164845d08ce26849c7814b0bb2167c0d182c5246a08d438584ed07aa075c69b470b886a0f1438588d925164a74998470b8d52105620a95de834736dc2c8858d138a11742338cfb2a4a2d4c194827d1ade41fc86890d9219a432479592610bc6040c68b81a2824f049c51583a7944202dc54f42c985921bdc0a584c319f617642cf802109d2119c1ed83d51b6e27142c883a729fa12b41de88e91b5512b611a954a874f1be49b091d9116a4ccc97e81df085e50d4256915104fe59340b383a6895b12b4328c9c3112512b613f964d14422a7c333956a8593052c23382c9048a0f5c256921928090b26233814b0576042c2618cfb26b617642cf80210ae636dc9568923138a163432881d303ae13ac463842f25ae193c7bb8269059249dca1a42c98aca0b2413f933111ae2f8c95889e88ca3130c4e2802119f6248c0a5935b255a15cc23382bb0bb2167c2768435078a117409784b70ca20b141448bb50c9e0b8c9c486a9059249dc56d83e928fa39f4377c0b725391aa69fa90e321b640744a590e085930b2416c929d1cf90b6617b8f1485930b240f5c17b1bb21c6417b8bc705b203440f546519b6e163467d935b26c24984b2189d6859339f433382c88beb522c2e4c27d19021d9216ccaa3156e2acc16c8ab4882b1d9438c84151a26137e17b8aec882b0bdc54143f78e320914644821b016e4ff453342eda1f6122a0f8c3a90915052e08884c5029505ee51f89e114620ccc4f7414b8056052c29e81110b3e07c4394817b0b6636941808b4c82f700ac29e80210b5e05ea0f8c1f10296167c177944a83e30bec088814b09860bbc2cf81f105d90fa64f68a0125f228f2176d1fb286e230c84987111532344c45f8b1083e3167c57091fb286e1c445828a990672344c58841eb83ea02dc919414b829600ac29e85b32bce5c140f5811104be099c2cf82ef05da1ca46d2898d03e209f49ff8fe3142212dc5a78a0f12e64ba2176c02b03d60c0c176845924690bb612f81eb060609a4010802b02965c14133811104620e349d2823d047e14f42338459096e0bb41f4845519f616ccaf3802105de09f49d8928b03e24854149870f27521d941fb841b03fa105220dca8327062bb220ac36b06721fec546819515110fde24c8b8a87d311541d2c3e91ff90bb629e85b30042167c17783bf086a0bb413e93ff1fc64ba40fe8f3f0dd64bda17ecb970fee1f5caae42dd973e2ac460086ef178907ae18082fb05ba08f4088814b047e234c015802104be119c1c6853d0b661634133823103d61c1c1d5939083d70e3429e859f05de0bf40f58455077e051217ec02124ee3764af79473213e0bf45e3889101a21d9c41880eb083610641c983f7112602dc1ef8ab685bb00ac1c6853d029616cc2c6811104be099c134802105ba1c1c18085b3242a4ccc0ee8cfb2276477c45a8b8d06ba17642cf82ef047e08c411e865123a21edc5d4845511260e945e083e9082a057c07c8ee487d346cc07c83e8874b3e447ff83a52c550b7618082670d520b040a5823f047a0bec67d85d90222099c134802b0a7a0bbc151865101e212dc16e84551752002c67c815f191511567e9913f02be3ada16ec5d919f619442cf9277082a10d45d482dd001510561d283e902be172477443e99eda374c8db43a59ffa400c3318ffe85fb28fc4f0841514b10b7693b88931bb227a424c9473181e2ad49c18b1683d70b0467d82fb0545052e2618111805604440a5826704be205429e812d09920b041c885b319f6005c2c6938b05460bf439582dc834307ac385842e829704440a5881482f708fc75a414b860200ac0a582670d520b0412f872b2e0a57042658cfb0b1a0b7422a81a082970c0413482670056044422086b30d5211648d286d70b5e008429e859f05de137c5df8ca127e63d240f389b30b6a58ca088c25f04ce09a4015853d0b3e0444b82814b074a05ecaf385b30b1a0fa49c586a9128a06dc22c84bf085e378c17785f48d53119c01545f59c1a0bbc17f8b5110763dba1f4c02b022205ec1d2814b0ca6097c133853d0b66163467d970508ce372c26588b504fa0a847e9908911f245120bdc14b00560444b82826704d214f41e583bf087a579c8d8843308ce05ea1d2c301029505f61d285c7085502a60be80a883e316341ae921505ba388a0bdc1df128a56c20a5c111005608fcae0858d19f614f4af384672e0a097c133826905de05ec1c6814b128a4e2c25f8261085e1d9438c93d525a220ec5b88b6514122d5c5b58b6704061a641f4414b8e56132c0a593e11af2072613e93d50ec905ee088802b047e57042c68cfb0a7a579c233872b2e0a097c13382690b3e0bbc16081c90296063c4a2967b04c2489421782dd02f60a8ca0884bf03e203c41188ffb0bea4f548a0962b204d17d64be895917ce4ae438c8bcb066a58cc58585c317c10b761af82dd0b15052e265814b2b5e0b7447941c988ce0b04ae0858d19f614f4af397050016162c16e814b031e2514b3d826125ae3ff48dd91b701e2148c914414b9b963042088c23f0b5e) (ReplayFast.packedGroup 6 0x8422d84692536132c4a281b723de378c8c542238e7a18842ba927b1c3209141eb9405123e1c3c51186450ac24a9c10d93eb00423a7439e826904be0f6c21e83d7074614eca078cfb0b3e008422d846900a20ba494d84cb031e17d415080f108d2088c3b047779fa23f32111c22324ae4ff45798af915da3eac5754761991e48a429391468e7b01e4386c5750d151c2e30986c90da25272377c5af0dae324a111ca1503f62e445b68b5d25a2088a2e4c8f70ddd136e2e48a0487c3078426d43238d7e0f8214cc2992bd1028e05183228c970f1c68641f18c9607c2192c59b064918f639493dc88fb1ab49bd420f841e11f20a0c1410c7919be1ab866e828717cc0a1416985ea05a236acbaf1a511b3636a86cc8ddf19146ad44db83a6136a1f0c52911f50d161f083448d63070c4a1465b85e223d2328c2ef19fd16e62db85b90f21193e2b7851c82474ea42178123128917d66ab938a8b930bdc5d0459196022c722c5c1dd03ca51e2103c03b154904ae00a94e2824b04ac092802c801f081c00742e9a74a0ba22b1c48903dd14560b081671cc5137e03d83f7843609120c3d3f51e5902864e380a10a2901e60a5807881cf45644cc903080f3061c073812d00f1061e16180e78296039a0bfc21b04e61c32073c079098a1d9426f818702360fdc67d80790b3e008460b80e718be05fc91f8b5110762bb42c88a0882ff2e24468856303fa080c5b640e784be1d9467d85d9215205fca9280e708ba48d45c4818089bf0fdc03c859f098a162a10fc4df0ec9061e03c84c50eca0fdc2cf821f0a7a14d42c581868ac7286c57692d316d9087e03c8269128a097c1fb859f0b66503caf3858d2716158c130858b1f823cc4867910720ae43d49688531011a35f410f85918b7a42822b1c07907ee579ca078269128a17640c7859f0e561d942c5904f23de158a2c5c7652742577c1018ae92142199437585bd004e2be22b1c021209e10f41f98433048a0e8ca028bb51712420c7e291150e7a438a25ac6f727e510561018a0887ef132403c43f3887a0fa61e2843285db57acaf682998cce19ac8df4111840655d2073ccfb0e56579c4638c5e80f3039c08882ed00f2167c1348299177e42741f4911b09c63ccc43f8a0887d31d94704890324fa592caa5843d046608d41fb42ed80f2039c2cf8765213a2efc5a9883b15da126c96941ed9b3a45c203cc0e702220b0c23380e703da1cac134825f022233ec9ad82c30576042c01082ed041204bc03c8083046644ac265845d127e51dc1f486ff05c6028425a43e985d64e9425783f32b3e1bea03cc2bb051204bc67d935b0e5617641f482450ae636dc956940f0b1a0b8c01084cb08ba3ddc94d81df00f20f14a1a934b11cd0fa60978cfb0216008411a92a705c20fa46d5858b0d62158a1f4c02107ae51641ed42ed81ce07b412f811119f60b0c15d810b054622d4265422d846a4a9c11741ed81ce044416184670b6216bc07381110586008412f8269025e07b41af95c7197a24cc00893a5097a26cc2e38a5c83db039c08882c3025e09a412f85b10b5e0aec085811b0b3e008495183e903da50449e092870e0e07740ef8083075a08b403c41ed84121acc2cf80210dae07b44668f4927e607740f281e705da4a1c54b41eda22a438c0f6910887d300844cf89c314422a7c1d3871f15d247b46ac88c10aca01ec21e816d15ee0f5a16cccbd12650a4e1c0911e83930b6493b4187a3ce06020c1c35f07b604243278ba881cf052c07382c3098600840c1818704be09a414980850466552c20a83e9079a5c14ae093a505d61bdc27681d32666072220ac5f526e244aa1f4c4b723b90a4e261814b01ce0b0c0c3818304be17641228229052648fc3b281091902570490a827c8527060c0c3814b048a08a426180e705860d7c01082e107d214f4ae08ba90b16072414991d926090fa61af859f07b62ea414c818107a74fd49844299882a23620c3c241098636dc2c889c50306052c07382c3004209a411a818705ce0b9437b81d5274a13b41e58050830f552c6db85910ae6008414c8293116a4ccc8ee81df030e0e341e0892d00590a660108cfb04fa0a847cd811328ee47741e584548307052c07382c309862d4c14c824104be060c2fa8765225632047a0827c830733ec14f829d030622dc99995c08533052c1618cfb0bb20a64122825f280a08bc1ec83d7003e570414f9215137d0a660a582c319f617642b98db70b1a16440d1921504fa30320d1c29f05320a72084c3d707b610d41de40e781ce068c0a584c3132a2594084825f04820c9c2e440e788ce068c041808500f6046c0a584c30b3e008415d810b1b56117425b824104d208cc07382c5051248d40938c8128fa39f4a1a81eb886a0fa43778ada824f01ec0bd92770e3257bc09383d3072607ac16c8a7126624cd49508d830eee16f4477865b188e563c5eb41eb91ce356424c80b71551049e21a83c70d5207ac16c40e7829612dc15d84c319f617642cf80210546590c37f8d5701ce152c21a9435024e270c998933522a231f48f241278592440c883818118fa198c79692ab2039039e0108e910192079406e848f024e320473e83e915b6039c94e41278ca20b240c093f51e5a43948748663024d0b265108a9f074e03a40fa87610f0606740b98ba318260ce463441a38592)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x268494f9018956f35b46b483bf0796429455490c49567426c559802b21092ace55990c504823a6c0b390c295672a943cc87310f3e20244d09019115a3a6c11e90850472430a552caa51e5200ec1084aa591ca431495e942d213526864d082331d35268611a90c51ada35a45528aa9214a10dc3b8827f1342431a554d4270f2e482401a852706e2151c02d954d1ac2529c9fb80e501c61c642dd8633093204ec240889110e25a0c2bd80db0f221a4c9734481908e0744a548480954b08c411a90c51e5209a486390b704ba41442bf8265284e1e5c90480351ada35a484282bb154a42941b8805b2a9a529cb4a81fb01a205545484aa5846a10dc3b892a5086a430c3458902934310dc9528413134242da3dec7bd11551a1e322868693431dc44e083bf215e426c85a889c87c303e422c90bc83632684033801307c206c43d24759811a47c43ac826327be02fc19b97128f6b1ed43f7833e95473214a534a9d84ba16721edc3d7083a0f6a4a9c1c312a606da54cc12d2cb129c67318e491dda22647754a6183861c942b6857127d10fa61f4842e94bb03ac858858a949b07f41b54a3f982a29849c28b4294772d4c6c0490f8dee243a518c6d30d9617b49964a2d8e3a19b24c6c4d30b762632502c03b1a5a49124a7c5bb14090f9607c80330a8e482441a85b90f22529c4a783e5263210624d4c5bb0b7a2ce2171c2e3152d26261ba89a88df31be44c44a2b923e316a50dc3df25b517266da85c8839b21940e692d88943178c07b8c9882f307f424c863305ee51d20b5c2f70e3218cc24c85bd019e07ec1ad813b09a2585c9c287f70ff61fcc3bd884303a221b40b593b301261284080831700fa01fc0bc4a118e4218ea507c7130b565a0a4c4c435074647fc4c48430940b03440fd82f72c2e27beb1987fb0ece20c4a9480ea8df310d41d186f90e0a41724f4c6bf1539278e1e294c0939b15fc12847d5857e1f523aec03d0eb925e64bc92f0938f580408249bf8a624a220cfd1f3033d20b66018b17179220b460449958aaa0f146b3492d925a56948c9498d81a223521b3c71b06cd25f61128ec8809f013c964419d83ea02dc0ce4973abfe2b1a4acc38d00a1252e983965f24b5250e35f97088ab3505c76744278ab2109a22bcac709322b02083c46d020e12fc4ed891708ad24fe4b182dd02be33a2496c5470a9e412247dc549044d23d672080db1d3123ce12b826c91a71be438086e091a31a9439386e0919b25241dd42dd9c8e0b72377c6d90ddd230e3528b60916f14cc92e48af841601dc0164753a13246248c290350ea6439a449cac525262aba43fce7924ea3b0a40ac6212ac91ffe07b8d40896312c405247b7a35a101c8b347778dee1bfc9f8476f9c063d1a3b0c57f115d1cf641d8bf48e170864a6291cc8d5303dc91345f58b96555a2c5c1fd03f628ea2b7ca3509c6293a253c1fb28311056407876e877b40342048f12874b3e5c2048f0285fb04b497e42dd9d9a3b0c2038e448593008c2298e4e85370a6c4e642938dbe01e213fc267010908b634c869717b1088e38886c0839310545b64119805a116c08c41ab85da1d920c3c3a5227d043e2d784a681f7162c2464085810a039e01584650295021604280fb07860f3412080e729de385c03c40e781ce488c03c40fb810a03ec252846500f103ee01080e700f2484c2d7938d0e1615bc12240e7810a119438640a9846a08cc1ed4085877a1cf43138085048208d42b2873d2dee16341de82230a76503c67d85d904d2097c2cf802108d2116c15c80510152039c4e19331267a03ec45a87070bea4e4403a87b7112503ee4e18279030e13145ee8a7126fa16f40fd85d105b9039e2b28021058a552c49d80fb01ce4cc499e81870d524a8452684c507260f1455687211da24ea442a8c3881cf4f5c073964f05264a7421a91da81cf072457484c5189902a6134808504821cf4111846900a20ef415c845b046a5bdc2c6853b281e579c67d85d904be167c01080a901ce17d49c883c504fe0e9c6ac40e78546043c0d583d30aca2884574899f098a039c1d3848d078a35620d5cc8f03074fd498f90e281530b14aa5893b0152060c073827f078a1aa2073c0e702c21dda0c1c4c5128a0fcc0d540e7a4ee05ec17b849919ba02dc55a40a9991e59349fa93c7078a520c07340858e7a5bdc2c683bd044614eca0795e719f61764134825f0b3e00840c182330106021438380a883d719ac091c54905d102a60428083004211a422d82b9253609e409180a913864cc499e9335030e13145ee937d0cd20b7417e88ee830f4e54093c83b256502a6162954b01f644ac05484cb024e593c94e843511d1048e15c8085045a07ac15180f102464cf40c3822127ea35047dd412380f6048c26283a728fa05841644123944201ec0108dcb133e2514574895123de19ac091936a83d708b4162954b01f644ac05484cb024e51f43c4943503d619ac99e40a9928a02a2116cc8f2b7e4fd4652819b22ee03e43b041838bb2091411683d7280e4a9c2ec853b08d2060c15c82e124d90ef639e922304471cf4310822285d3149ca20856a8447088c0428083046615d49f580211c323a7493d873d0a7609a412f85d92dee33eca0784770346485417484c50c7a263413e83bd08b64fd484342e99c320ba223bd3a508ed0ba629d940f0bb2) (ReplayFast.packedGroup 6 0x1e52088c205022105060a093b48a370c443374115822a4b1a06fc92901bd050e29b8142841b146c8cd41a78096069a04fc20d013d193e0e188c68b8f070c383455d86ba388a288c531251d139e2918cc489ab4844a5f418b83161abcaf2442b8c8a24aa20cc7290d1a288c6b8436d85f60db21d7c0d102e60f7c0ce87811056214c20c86eb111d07360e692b683af15cc32741a18e321c4c61b4029840200a20bec27f16e6039c54c8bed14821c842cf817d2ce61fe444693d3164105f6590825f0b3e0c744758bab11362fb207ac0f528d21352064c5c7085e075c21583af02fa0684064965d06020bbc5bb8b75092e4902064c17d0b8e10ac1c983af085e03240eb81a105de14442ae89b316461c8c526820309c6139c9a48b508e471c64619872317e52d46aad8bf2949b30cc5f8955b291e2932591c2ef1492291caad871b10921ff45268a329367171c21781d7019210ac1c9817d09da1c3c39389b3149228cc521d55b291e105a4d9c50d0a0616cc4d9820106d61fdc3fd88430ece290c10e80ab01d5290eaad8c2093672fd45f685ab237115766148b23148607ec2ae8c2712822fba2aec4ed0e4e2fbc2de8b512c65144693f84ed0986131438784b708ae14445918c1b14862d4468945118a2212645f9451189a20d540fe836b0fee1fcc421851102e604ec3a44511aab630ba0d0c1a10b8e10ac2aa856104890ece13382c283430ecc2e3842b0aba06844d943b38b8e10ac1d9817d299605f428185c7085610bc0eb823d281636342aa851100f60324b2e94ef25d92d6e390871318012d5e9b982c28a23171c215855d034214444d9c9b30bb11446288817d16ae140ca058d8d16e518ae261862a96af171c21583b302fa532a288c5c708560ecc217817d2996140ca058d8d0a1a079428882d9047a2d3e4e1939e969b49ec70c859c96031074a8f4af795ee2bce8058af3048239b40b38b0095e7347c5798e6d169a3c5c5a7807296a3306c2d58c2a969f2bcc73683cd20052d368018af31cda44b41e69011257e1e5c904920b169a3fc421d8413297e2d3a579d00f15e63f2c0b3900a95e708c4579473580b600d410a87351ac207ec3cb871924365a82042c267010a1ba25a7c2331f312ce6b61882095e73e648018b3915e63c5c9fa8feb077e0e3c6888ff920220dcc2be8f170a92016401a82170f2e47cc113879f0ea2149ca328d21010204e4253825d2d2a3e9a579cf99167200d410b87972416400c5799011169a35d47f54b4d877e0e3ca568ff89673152402c8035042e1e5c8f9822724123fc46b0839f2a9a0bd4a404af395e6402a582c41d1ec12c0611f8fca95ef4fd47f54af382ce052c7e54aeb880e3fca570c5352b4215dca3f85d880e7532c6a1806700d2276a037c21b04e634c4037807313b52b6e5a989c328be0e9a0a3c14705c92b0616486ff0e0a167425a4ab3a1a641fc80d90d112ee432a554cda301e609cc15d8d97058e51b20bbc17726b92a9e870845b21d128ae3898721067928a690294a4937726ec5b8834f150526ee1a6834b15791a8e29d91e08ac7158c37d42bd857a1d92350c03b26550b8e0f7832d05c61bea30dc9c9250d174688293471e61160638286ff0dee004c00b8a2a868f32b44dd431d863a17441998580863b0c7456082fb068d160618e8ac106024a341778bc514521a8c9f783618936203218ec31d06c209fc5f6431d95822a9c5ef862706622a9c5ef85d115820aec13c8361178a28d40b8861b16261604559831c8c372f145538bdf0d3e2aa22c0c0ab12ea16021b0c5d106660d822c0c4c317f90d865538bdf06c24a345e282f714520ddc3fd87af2582130c5ed4361954e2f7c560861b0662160435085d106660d8458349a38e420d54179863527960dda2e8caa717be2ac41988ac10ba22b6c2618ace8ba3186c18085810602070c2d885af127a268a2c0ca610b010d860fe8aa717be2b0430d83310386167c2d885af240e16f42b285d105e251acae3836095b74a3417b849b158f20344f34ac196ca2a1c1998b5a868f2a9c5ef84c328d61a849468719156207cc5b2833127de4e541a346a196ca2a9c5ef833103861a8c9f786a1171e167c2d885af127a58842b28ae914691a8e55384c317bd1a865538bdf0d421a8c5b2861b0662070c180836116bd2ade0558ab3848e09b2554c4bd17f52a9e5548aa715612aa619c96c4954b50ac2454771886e1dc24d0c03b28de13ec97349258a62499a3d9c5491249108e0199708862b0c5414340f381e642da1f0c06d0786021a079c3e1218e03cc84d80430a5a2e4c55240f3934242941c790af154a1e5c90180f31e52013412e905124ea0c1404a83e1218e15f41df921f241635ac220843b0826108c1f7849f098a130c27584e90f664e246f48c6a93432a943cb9209134103ce1f090c7154a1e5c905920901e63a6c1e694ad215e0e3c85289a19342406422c90c3122642f2079cab707c2431c5528797241652b485780f319da4142079cd691ada2a943cb920b156e00ec3cf875b07c2431c29694ad215e0e3c8528aa9218a351c7db91f31342406439f837100b2036c90193df27f64934b87826f04e22b040b881f501e637821f0caa50f2e2acc4d09019225a3a6c02c803504be41441348f29156e10ec02784131f6e2b04852838f215e0dcc1f0970e9583)) (q (ReplayFast.packedGroup 6 0x52c4ce82448c2322b47e6423988c23f6429382691e1200ec11e827f046608547dc8f890f321cc43748fcd04723f5a230c2411cb63f5c0b3823f1f710d7e310960c86bb070c322893b1f5e551c115861f0c22348a1a9ca7f16960ce45aa42bd92462532139c34911a107ae8918d752295079e2a48a2883c3002c026938883b30b1c26a408186e64612005c1eb08c209cc10d824508c207ac040947b03ce0d7437e835f0e121a3422c8465091e002c93f81d90986508ca23850705460d4c3c0846103d61c0c1ae81e1057e1f5413e8aa91b420af46b7478188c207ac9f5808128f6079c3848459098a123c93f800a8cf3199457b446188c219e239cc0352c5519e633c8739047a32e239cc35316a22bda33cc73903d61e0411e8caf006a085439c947b03d6119c22c8d190cf2002a3c0c23d0f01249e49394f88f0309cc2a487810016198c285478186a609cc63b88db0cc6002a39cc1eb0a4e333233cc66f1c390f3e298878083d708fc1e7852d03d651ec1a98679197e119469c845919ca002c3378cd28cf30d4c1e7947b0cf233cc23284591b2e002c1dd8d84879f08fc1e78d9303d6338433cd47b0dfa0d7c384846508ce1a2456d43cf847e0204a3d86fd0e12099c2cb95c1027a119434441eba8f614e490f808181021ce4a3d83cf193a0204005835302ce057ca2b40818e7207ac64e82731646152451d81eb0cf20d4ca1982e90e3208443cf87510f2e47cc1328059294a089404080cf16012d460af800a96032c04089867906a602ac39c8d0714ba057c0b4876283d71ce4139800b047a36040f58e0a94771ce437e835f0e122d4411e868d14752d46139821b048a0d4ca19827306be2c8c9fc962a96471ce470546798e723344591873916a208fc13980591c16152495586790016198c0af8e13056a341a5a8cb230e72002c0b38d8096471ce464e8cd10e7251ec1e78e0b001609cc11e8d810cd64aaa580c73903b12a662a489888e7351ec1df83cb079a002ca3d84670e724e646574739a86609cc2a48217266e1e5c90484990e72340464a41d98dfa07642764a4d8cc64aaa4d9c6670c0d1fb635f87ec91ef101c47b49518d3a3494239490789760fea3f6c3070fd91df625594b0820f06d404e84ab0efa1e3428981068fdb1fb4a8e48f78afa023c8fe93452e3d025618380951399238e75d8efb0d7e3be2463cf4f0336447a447c6bf0a52238a429d1a12382101c7b94761a4061f1c2f18dc484970dc412542778b7a09da357c34d04d9165e2d781c30b2e1abc57081c30b5e14d411f893d277d1abe38481e709861164247800b24fe052c9f245978b2e4e3435785550986362a357c5970d45140e3a782c2857b199415e444b88ca0dcc357850308ce112a281c3730ec20eec28147618ec20e3c22c91908ec311648da46afa37e0e3c8cc4503a36e0e3c8c9444b9ffe0e3c7f743df8a5a1d821b9c6af0806101c1b98f55072f14b41cb84671e250e5e7bc839708ca3e021cbc85d0cde11647ba43738d5e100c1b9806500963f9c022844a80cb1abc201837322e20e5c8c3850300ca01cc11983c722fe40cc8ad896f0f2e482448983de8e5b0ab499c45038d5e100c1b98397230e140c2348fe68a071abc201837308950f7e22d9178872f1abc2018373072e0f7c7f3844b9d96057c8bf43df9fce17fc1ef85e10bc645e484b844b1a6a1cbc835808910ba1e5c90189cd060a50447cd82fb2811112e08b802100ca06b40da81bf0f4a4a5c01643df90ba1e7443b88b304ca44921cbc6af08060dcc8b8806508ba45fc8bc85e1072e01cc1e3896f22b61e5c23894c700120f7a1cbc45d22f21784765803504ca516c892437386e646dc2328373237e14b423384591ffe1e048da4373872e0dcc232846715ee1194225815f1dfd112e2328e390f6d0dce1cb837308960f3422c83bb1c3a01ca225c45906e60e5c1dd815f1de10eee296878086e7119c68c8373077e487c2838459200a1edc73483bb08de48d493485e10f2e1e7441a887727da112c4598fb501e23f641518341053d0eee1df921f0a06346402683bb003a01c403a89db018d0dce296839708ce1abc2be83731fde1cb47348459200a178423888530f2e1e743c888770a9e3e5411b8fc70cce1822429c5e104ca3f64961890711651cb61cb84671fde1abc01a805b08b240142f0847107be1e5c9614397872e119c803439788ca47241cb870788b2470a1f1c2c5045d0e5e357870707c6178407c803f06e6217474487970a8620d4396844b00a611bc1cb9193077e0eea1efd209106a0e6c1ef84468f6f0f3403947459c4e48d414f46af8e8a3d9c2cf87b708ce3fd43a28f670b3e1edc29686af08ca469c8d787818cde21723a2c74527ea459a3a2c7810e89207e1e68795a6e6350c0d8c12d03611e063c0818f08ca11640df91af23465b1c89c4781a33a1e0476f872f079a54823c0c15f234d1d162338ff48e0f518491746af88b2468a337c79d10ee1e7c2f0874b29c9171e1a085c6885723dc21541778d3e05da30dc1c30c35162e1ba942083630d4c0d842c9802e0b221f0c3c7160107fe02483e0822707fc2c540a38226028a251d2c110be4924937897510ca223438f93d30e8a4f7c8f885a30b7a175c29088ab0a921ec48fb80cf12a252941ad84cd0f5e21c431b882b2682207c42984a306ea) (q (ReplayFast.packedGroup 6 0x163c29c8e372d92534a2c7c02b076a508c6e6452f80560ed46e684f5011e00ac1e484d3099e1344266852f0a3e14e471b8663093a212c427920b10fa36a41f7452f8056057c3a78d1c876b13d401583c90a5e00f4717858f11da38dc6fe88051bce0ed4b608e20900b00ac1e4858f1c6e1344266950f1002201c904884f171e127465a86670487090c6ca43b589a6133c2aa841d076a113c61244f5805613d44028dcd007a2eac6f38e2f00560f242c7950f1c6e20041e89209177d201601583c9077e0f2c6f38e372dba38ba27ac3c909ea0efc1e583cd100a116426984d1103e204c4288ba11bc9214626884cd0cc6258424e96db1bb5207e26884cd2402213cb5e849d0cc6387a402cddf1c5232ac642896089eb0f2429484d309a221441e883c509ea32446d3805b07361d76831881689eb21441e283c90a52133c2668ba9081223b427a89d31ba913d601e881f100248241e4852911da10245d4885107a2134c268839b07322e3c00384f519361d74402818f0d662ed421a8ddc90a30f2429484cf099a21446e38ba9081223b46fc89d389562ed421a8c4890a30f24428803d1756207c2c796cd100121461e484d1099a214464883c71b4e274c6e0485187922144a134bbf971e32d25dac4d3099e1344b6b8c3897572ea41e4852f11da00ac26984cf078a2ed471b8bab1bf12ed61e4852f11da00f401584d3099e163c7178df51757102420e84ab18752ea61e4803d2d8200ac710881f100248245d48ddb078a387c2c78e1a975325845c78e1f07a2328a5d0c39b00b632c24e9c66313a625825c9cd512da636b22c7c4d1099a163a546c15f1c35200e297950f243a200c27b887a93a312d49c94747a4a225822c7c9d12a1d00ae13f826907922e4c01581c1a7ea332a015c3c904d209fc5c9826700564fd46cd402b879209a413f8b93007614c4133825f2daa1e7c4048ba117522eac220802b058607043a3943b1afe058468241c189d6163ca7981c1151a4fd467e4a8d899e066c25b8a8c97575b543cf88090f2e482c2678d531b623424b6995fd0d6e37bc64f8e010b1e5484a864ba99c0e0f24134827f17265b543cf88091b8214c4a1d8267099e11040158d151bea373c26282c303362a325d0d6d50f2e20d4b5e93f508ba36e25c9c53d28160e443a78459005e2e4cb6a8797106a5af45cbcd0f1c36057c6514b939982336c66a9237160b14c433747479aa236b43a3923693231ca44c847378872152c27483b887930f249fa8dd087cf5a9407c873687932e841f38e3d009e2bdc1e48cbb02be38ca1e4cb9719ce38541f38e3d079237fc8968b931ba10f265d483e71c7a38548968dd107922c1471d8ce71a7e534a5d4d69d1bd60f9c71e8e15225a37445d1c961241220049d64ba187ce09fc71e4b9787ce5a5a3a3c7472da52e4e29988ec903f14aca4b43e7903e374469f83e6971f134c268969e9673100cb5543e7a8720f9a40fc3e7006a14b440f8ce7265e385495e8e3b09a6133c2689209241620d4a538deb071e37fc2be83ef001a1124b57481f87ce134c268881f1bd6016c95f879724120e6a40fce1509a60e3c40f8dfe87cf32ec1f38ce7167235d46e84b3987ce339c01d852d1c2a503471d8b391bfe0e3c6f58b890466352a5c4c54709a6134403182151a9a0e8259cc3e719ce2bce269881f96720faa1f3c3e71ba2385440f8af3007e14b410c8797106a5a94b5743e7808a3854010837f07ce37fc04e96bf0f46041c57b8e25285a1e5c41a96a487cf134c267857d08060f9ca66882096eb12dc5fd4b6184fe09541364adb87a2110246ec8dd15b52d7e9b0827c91ef3b6c77a8ef31cca392c47b8eb896bb0dcc8de4b51840259ba3dbc71325e91b9629686e504291c2e10b870a863305c418c400b80161eda083c00b020d0b8e00582e28ac7002c2b1434780160d1a351c00b0d4501ce005807295c3002c5704a31801628c2552c00b1549233600588cc8b33002c2cc410f8016043a050c00b01412c8e0059388834f002c0d34a9780162a5a584c00b1d39276e00589da813f002c04f44d980161362580c00b26251216005848495b7002c97f4aa980164b5a480c00b120128ee00592309453002c67841af801606ba2c9c00b0b252846005924293df002c6a746cd80161b321dcc00b07712576005895c83b7002c0ed4949801625224dbc00b136d26c600589b0934b002c4d24985801626122f6c00b0bd92476005891c8cf7002c33d48cf8016233a3d2c00b0f4919de00586768df7002c37d41ef801607ba4a6c27f04d9234610085bb01a227bc1bb4815802e04bc40a45158a2a56b2440d3f5224d1f56aae93af08e91e060fa81f714691c26262843c8e070f5c22c848a8da35c3c4c943b7883a0eda105c53b041617ccafb851d0d921b442ad46fdab3a2bb2346c0d1019e29cc5848bc68c3f2d945bd8a111419118600586d90a6e220413f95e70bb2163433b94528297052c2308fd88c2348eca53414b8296396c01a93f51f9a11947eb8af70cc61ce499b8f8909ee08c430f414ba7ea3f340a58fdb1fa60f34a11853f15ee18447e78fd70cc611647ea850108e23084b808c1a8c3f02447dc4611a7ea07fc7e64239a7ee1264a51414b88c23f6411c8e5b284e1e7c404827f0c223f4c7ec8e5b284e1e5c904843b0826529c7e7846508b2) (ReplayFast.packedGroup 6 0x13cca12839a83b7071c0578121037e00f426984d1106e48044078807107a0e620e7c0af0242002c260845b06fa071c6878e1b02be00ac6518e1f07a2206a057c00b09820dbc057845b09d20df420e854b12920f845cb84c1015e0dbc20e854b09d213ac25881db077209fc1be81c7037e073c68a8e2f08125a9a0e7c4c1015e0dbc20e854b09d213ac25881db077209fc1be81c7037e0fc468e8409096e073a1f8c4c1015e0dbc20e854b09d213ac25881db0772252413f83e1038e06fcb53815f081232d2090c00b08b60df40df81c7007a340c6ef83f11bb604846f243f186fa340c260881b07a20f9e0af8c9686df02bc25b81bf038e073c20284091bfa02bc13f84c51071073e05784c1037e134c2678c3b098a10d441c40af815e1b0425d81be815f002c057881f08b613442668c4309a630f41d186ab136a002c4e88629170102be0df80af016e071c20486c106fa130400584d1099a00840e78a5b088209fc1d1852f1a3a379c1f8802b1c6e14dc4e840af8d8213344f581bf038e13343608acf0812134c56c84d115be0df4260803d06de02bc220852f04fe0e8c2558d1d1c42379c1f3802b00b638dc1e88cb4839f134c26681ce8d831b0413f86e68d831b04373c4bf2dc51b061be81c7037e133c26684bf1892315c2048d1d1bce132462b84cd099e134462e800b0bfe1bb43738c6708b648d4b8086c100562eec4508c648a5f071c0df8405081209fc6fe44c1801613042348d088983002c260845b1c0113060df81c700165a9490088071162383c29d86d929861014a078dee8977133c2668c4915c602dc52f44af8a76503a227c41d00da1cda0e3c107103609fc6e681bf020e0df440d87ed0982071c22784af099e133425f84c90b56319a257c4cf099a12fc624444f837e0df43f68107103613040e384d3099e1be4263827f1b9a12ec61d85ab18b1071e67e84d3099e071c37c844f096e30ea227c4d3099e113c56b827f1b9a16ac25c8adc889f002c269819b016e366c36e827f2dc229620e3c4d3099a071c0e7cad9187a02dc52b41c7801617fc37684cf038e073c37384cd0746369c2578a4f18922b3c0cd8d9b0dba313c22786c5101648b2257c0210016133c266884b15c609fc6e6852f0b56107c1f884af15ca1b4c36e86fb13de5254547484b801613340cd80b71b361b7413f96e114c5130640d87ed037e134426684c110962b7c62180b714b5212e26984d1086a2b5461c80b714a9130640d81070fda134c26784d1098210d425d8c528983133c26884cd18ba13046218c6104fe5b8240dc81b037e207c41cc4cf096e2b0c60e80b71489207e40d81bf099a2b1460f80b7148d206e26784cd098a12fc6164819886a241a405cb8f02be204cb598e1a8fdb041c6d84747847a360a27ac45f1c010f262358da6847720145c78d33047632421c4c961171e32c21c2c463001506fe0df8cc106fb11a400541c18bd6040ca2a41bf820e332c020800b08b63354b529201100e535c66f846119c614ac1c341218a4a4b14b52410788ca002a015c7472a2d00362c6867680170e14005800d2d960e14005802b19825aec1e4400b801a1164015800d07124af400581071a36057c714410787925adc01583c92972212c41a96bd151a343a005c389001a041c0058ca2820f0e2400683c92d7a20d444a800b079217840068389257a32c40588caa8057119c006c00d03820f249fa8dc1005633f442e8797241601bc397815f192101be04e809b172500ae22e83c900564fd46e68db90bc25af441a889500de22cc6cd406f83824fd40378cfd079236e4b5e8839103a096c6a896d31b3236b2037c3c927ea36e4b5e8835112a17846e0802b1b9a14a4a7280b102be199c6e396b5192100369fa83c90056373429481c1099e06ec0df8cfd1b361afc0068db906fa48ba006d3f5079207040df8d9b037633f40158dcd031e00346a887ed1aba031406181c3035a06d41c48107022e36b401696d300de076c40d8d331b4e203c402400d8d7e134c267803f258652ec3cb879f0f3a36e4905877310ee1df409088b31b5a0034a574037806e010463c43bb883a2654258843909d6076a0e0c38503810ed659c88192aa10e261e493f51b620e2470096bd107e1e84233885d1a110e269fa84591b610e161da83c90056383c1dd8db1007a14a4204838910161e841c28e0110ba117468443bb870a11647004385870a36c47038467077634221c2c03d07090ed627a83b5103e102442884b7088121462678c1c903f207c22c8850903f214440f83c911da37ccb5e883f0f42119c42e8d0491db21441da83c911da0e3cb5c8ddb08ce20146878e1b1a7a057c0b08ca3046e361a476c81710261e8490096bd10ba5bba428c81f1b5a0ed427a83c92d7236e43be84ab1aa223b43cb920327be0c144288d5d28222e349b6841d087213a42424851879213d41da881f1b5a2144b5c8db911da1e7443b85ab11f923b642e845d19f9214642896b91b7121f6b61883e90a3133c2558c1c903f2bcc1da438588120e12402c4d309a2554a2c7c665134114be20384091b590ed60158e2f00560ed46e683c90a5e379c4028cb52dba38dc29c858e900b00ac1da8dcd0a5e379c1e484d309a2133402d839b1026213c24e866302be38dc6a38d1c8a5f00ac1da8dcd071e37f41e4852f196a)))) (q (q (ReplayFast.packedGroup 6 0x43f41c790f2842f4fd47dd8497042e3f241338fc50892119457b4217892e4fd47dd82171e0e11942488af6842f3f1c2908fc127ea3eec10b8e59284e12043cb846524160e5457b44979f824fd47dd92bd07961194783823513b22bdc7e28f870bc214c492287972412482c24b8fc9295a3efc1c789131f79125e57086531209113e1e3844e801b00343098cfa892b099c2cb44819f820f2c1df8fc71f7a3f142408734842f3f1ca11853f15ee00ec1e682170f2e482c1cad4ad1f7e3f1424a85650bfe1a2c331838f184211641e68e591f7a198c29183951f85125620384091f7e3eec7e08459071e3f0c2808fbc89233f1413284498bfe0b0c22444818cc635821cac3952e1511262ff8fc70d16330a1f8c2f727b10f965738bcc828f08a40a343618b220bdca0e403383220432000c36100022b341f28ab100662b3c24a8ac680672ac41f284c300662b4a1b0cab105ee0f92000cabf07ca279c0008acf15620bdc1b04001956207f41f2871d05ee0dac3fc888d0ff620c44f386f915960344237891507e216ecb4192ef1da253d45a8857d0ace15a41c993f7011e4db4408880f153620743c9869b0001111e6da927a88734c348e943f193ce1c8431d8aca87cb2b441f28301150d0f965688abf0aea53bc54340338e32194c01981fd05ee584c3fd87af2a5a2b3a019cabf03fa2b4417b96130ff620c43fb88430ef61c4c48a83f10ad210e456692f3093205e409d955b27661804493803324720f943b6443983fa584c3fd88310ece11bc37c8acb13ce53d406892db01d618ec047807f27ee1d5c05f43f183fa0bdcb0987f711461c4c3398acd0df22b2c76889e68527130c149844087cf1ff405743e18e3a2d421e4c6ff0c8623321dcc06708650ede21881e509210ed61db8995083a004c00f8149087212c427584d88743057407c911320b24cec95f439ba46a37da1c4c1611ac50e1e01a961c818b0314028438591fe25ba1bed0db154e4abc871436fa3d659fa0f4cc0b092e07a2000c001134509ae000848084870004253423b800217d211bc0012831083e000851a83b7000492341d18002285a0e7c0011a91071e000920e8383000466441bf800223520dcc00127a106c60008a9082ff0004437412b80021d32090c0010efd043600081d0820f00043a440ef80021daa06cc0010de502be000887480df00044394069800221c2020c00110d900f610790a2806f10f463f400b80d24dca002d2cb21523c32000d3f5000a002c6e0853f000a000401e8ddf1c0e01bc6e040058082001401b80af02c2321a057c037015e010411f8cb0815f00145e880ae8083036401e8041013a192c00281610e8d010606c806d007a011400280af008203bc6f783b51c1e09fc04340ef807a00ac06cc001006e325c0028161047a35ea057c0050002002c0578da71bae14fca1183e6815f041c6d8803d006e00ac648403782be0016000803d0016001401b8d0919fa340c29f806f877e487a01bc005007a00dc061803d013602740058463025611ac15782b71b7236b46a88d5d01b2366a01bc00b00de11ac0058463015e36e415782b51aba35dc01b803d0096040c2f581c1107e1f4414282c7288a22bc69940afa71e00f2037c037007a06e40e181a6806f00041e4800a800b001422d800a800b000401e837d1a12340c015837d18f2001468d8167047e33d2002c37d18f2343c002816719e900ae1e3806d2995001600584cf09a222b440091f3106a11240e080f119de44c416282db0009002629b855528cd000600080af001200ac1c49209100200dc65188ad1c3d00de1c2802b001200dc0578389241220041c385251c52346c0af8cb0805702bc000800b005601bc70f84631a3501be5d180088057002401580af275a2004904880504663512004c0091b82002c0008db902fe00240578dc712c2204440e803d00de00046dc80210e5e043467e81b101dd043600480011b7237040578dc712c200f4408881d00de04346998527007e2e22086c03d021a33f40b082371aed02be0058121015e17c40df8e0f033309fc006c00d0db6071c0e18922801b06642ec800c838f1a8c3648676837f002c05785f1007a071c0df826b0386248c006850d0aa61764b7d86c90df50036491853728a6003428e41bf824238bc05781bf196a0e1468e8161048506fe0908e2f037e02ba0e3c0af02420f4413f8e2f196a06fe1c2815f1a3902be0908001015d048612080090002002c0908db91b8205fe648846302be33f2090c52b0002002c1be8037070e20049048b8f08b6328a086c10d02fe4bf2057c03d04d23882004c009001614fc90f803c8013002c0008009079a13d2004c00b000211ac22f8b968003002c2218009000214fc703846b1a2a508c4058caa800300240008dc08013000401e8009106e203c40280af020e36c467e8d3302be32444b0804500d6371c1e88086815f20dc4078001001611ac4b0823b1b8d002600084d3099e1344b5281c10892111c00480f109ee176c1d0881710261d04427803d00161344266849d06fa33f46848cef0a7e4af468d94230cd631e467a91310552526c1628005a94a33aa000c4d3099e13440008449088e00141b7400189a6134441b9201101e201c1cc839b09de000201ec1cf015e04840df81c7007a134c26784d103b61124223836f8012) (ReplayFast.packedGroup 6 0xb2411681dd03e61c042f786ad0a3a18a414d80d504ba0c9a0f9c6fb06560cb42f995b90b2a44d20f8c02100ae11941d484c3098a13b437b86f508b611a424782c9246a07740f981f1084a08b419585f32b7218a49a9851c845b09f430b839b057107c6232842503e107ce22d9235066237b40f8c45b246a131423284c3096e1be413f8b4f270e0fc426d40d588b648d4262827f04e62d4c797405788b600841908629154a5c041e481dd26da11440a284c300ae38449a982a280af116c01083210c522a9424587050dfe11a423284c52e020f249b684c3096e1be413f80d5072a00040f98021154a122c38286ff26a213a40ee81330bfe1be413f846f00ae1674123838106fa595c0f8832f045a3d448bd916322ae0c6c817432fa13242348478f25202a0c6e29689ca845b00042f584cd27da0d6441f87d1050e0c141168c51187e29445ee8be501a20c6a116c1712176312c6208a530e321a7c4c641f183ba257202bc00103e60084552857903e21be413f846f07ba485c1fd832f01120e041be80571e423c947a994851e7205841598f2c80af17fc0cd8057045a449c159816121cd08b60cd92e70eea08b4389815f0d8a22e43b387f123a6478c61d4057a2ee36f48c0805720d1035622d846908ca12dc37c827f08de0fe492a83d101aa4fd47a981f922ee460443e93ec87a34fd41becf0b1fd221f45cd40d588de137413f935108ca11a40b080d507ae4fd40fc837d107e1e848e7437d8bfe08f41be40d582be0f4447a80f727ea473c763879f0bd61d2c06a43f988b600841908629154a122c38286ff08d211949a883c9028a09fc2ce83f907a2122c37f827f0e0a16740108257122e09744ac43f987ae095c895432188b6122c37f8465098a5c049b68451098612dc37c83211c6a0fe418c8b5304fe0c0c7978d350e5e3d2c13e835126790fc65108a9f074e31bc63a938306c10f2622d848c872b495454e432188b61194228970125760f5a18cc4c504e709cc17788d90aea18f2139c4c3251617fc25b8b65170a263c5bf41a596a60c0c10b41a3a4e22472017c1a507fa1ca41e58539047e0e4400c856d139e144c0d18235005d068e1e585390722006446f402f879606942b68273087606941fe8729079614e41c88013047e1a241e4874f0b022fa448f8019139e144c2628017002a0dfc2b295ef098613ac25b802f086607bc1ee929102da0634190855d06624f9c24a839509a64f1405b8785104e1032017c3cb0a720ff43a783910032069411f8729139e144c2618459098a502c95e80130d120f245f4891f0ca600bc210859d04b6095440a81a304fa0fc40a5815d156509ce1e58539034a15b41fe84c5005e0e4400c92bd0c32240433b86211b6a0d4413641a58796110418c8273047e0f2c29c813d072200543a7825908ca069218cc3cb087609cc11f85390aee15542a9945d0722005c3a783190966122c22f9564863308fc1e585390aee155c139802f257a09b435784c50aa6517409e856506321a44277431986820cc4a0583910032005c3a783190bfe0ab498884f517da136409d8ab519ba04ec05b8a3689eb57bc4e395ef06c20d8c3fb87fb11461e1c27a871d0ce219b422b86f1194d13d65998b47140229ec4c38b0c863357bc15f956504f224cc09984d909ea4b843f987f90fc222342e98319000216ac53e431986322c1c4fa88bf161d13d6af789c689b357bc2798bed06b657bc2de84f5147a28dc38c84d889eb2abc11bc0b7270608dc0b88bce89e72c744fb8b1f162629b45818719016e569a26cc633038d09ce1e5844109860f2c22082732bbe13149d88495892a2862139c3cb0a725174220862b079614e401792bd027a0e4400a84d906624ca422084c504e63c32277c4e91349136611f83cb0a72502c95e874f08821314af7856509a60e5405b8cdc89a72a0c533849d8402271a24aca0d141227c42d5949087e323dc02f8e3f1ca223e4720439596ca271c578402f847e0f2c24a8395079614e43a78217001a2bdc1c883f1005e005ca0595c1027a110432993bd0c8a205414f93db1f66059c72b4395893a134c1e5853907220fc4006801728161d3cae0867b027a194c22093bd0c8a205414f84d911f20e540b08efa89b33a1c0b08e9489a70f2c24a84d30a720f2c12f839100320fc4491800d005e570433d85d9027a163413384410ca64f6c28184c5277a1ca4322855d03462d7c845816720fd134e1e58539001a1d3c24e867b02ba0e5224ec3cb09290fc61e5849119f5035606a849c87cb0fc41f244d184ca08fc66c44cf84ca0b0202bc0f906ea15fc296808d0076086493292e70eea1e5c3cf879b019e1c4c901970f0eb61d649ef93fb0d32065c0c886c511721d9c086805701d913363e7890c863705c408687e9063513061ac835506ae2e52224c4730892258a25dcf0f1fc2102480044a788b2119425344b18a5a2812253d42309620e542948241042e06040ff84a6896309048968217221a445c23283950a46508c42e866f0301129e01f82190f3219bc39890ed2216120633194a28893198c1b993a2872b085c1ca83cd08910e562409119094e3abc22c910f072a01cc79b4395a846060495f87972412482c25894ad072912c648982332045129e88a849782be085a248c4c30881120610b86e908933abc0af9114872b)) (q (ReplayFast.packedGroup 6 0x435c82a93f521ba439c80e90db0a92018c4b78797240648248f98897012a49d41cf899904de0c343dc44018702235c82990e720ca0c74182825124061e5c47243fd847a38c49cf43f99a620fe4043c045010d0fe611e81ff0aca43ac2a383f908d60bb417443f98aca0fe2043c3cd010d0fee233821687f31194345940903550fc6816899922a90f760678a072cfe15941ee885e87db033c10087212ce6271c3f9856507bb492423c824487a716f43af87672492224413b85d704361b0a1e8c1fb079316f406788f101d61d9c44881050bae1c6460c43b985ee2ab21dac2470f990ea6136894d28a50e8657695dd0ec9028605094b104d90e56510836113862a7c484899e87130704435401980320054009812486fb195c0e3432f808600ec7a7432d860253ba195c27f08810b2610082c8864f183c4948676864349fc039431b84fe10ea18cd3f51d990b2638b96f30a31037648b802d01ba0ec41f68432857b517495d429b847a119c120846504d50a4eb74892f08a64aa2139c3a7138509ae161823799021a2c3b2422d93aa2172048c09109ee0ba2106c06d077107ce3359428836714c433393e3124906c609087c104e906a6ad68515268506060218cb280f316c42d7810f00f21b7c0e186d70db21a045d740798dbe1b5c36786d9030201e457081a903620914ae3855b0d6106c60d486df0db2060403c86d70d9e2d5cae394fd0c9a1ac20d4c6df0db2060403c8dc3021d060626486df03861b5c36786d90b3e1a1c48f8da5057a060429a82350b6a0834ae395ef16b258d45b141818aea1a1a087c181099209fc0be810f0dbe070c37786d904d2130c039897305da3cc405b8a488303043c36f81c30dde1b64149410f821e060436f86d900f106062ba810f8dae1b3c48e85350aee1b7c0e186d91b76043a039c1b103523aa40c0807321c6508c880407383660604039911304d23ccc20290f70986503a039c37f03523aa42cf8403220255f487b809d2d7e206403941b3804206a4754818122022b6ca118441087a4444871827f0a4a444c0d8957d0806011487b8421013a5afc6cc81ad036a276c0c782170f4a245c48c814d01e23d6a0d8c1a91d5244040c09423266106a60d881a9222206cca848d2e836706cc69741f188d2085a0d9c1a922220f2c88041b183e209fc88081a9222207c411a901f005e438ca1687970f3e480c904875b036243bc91d94be836300bc871826721a6070c12f90591e6606040d888bb0366063c87b8509060a0c720f8c1a9222207c4017910083e355f499841b38aaa15dc010841d132a109c21f96fd003a26442008676836315548718f33080a0ed487b41a99b1207cc88981a9220217342e58d2f077e43bc0d88f330062151c02d83710a42509caa68d610f2e038c072920927ee18cc09d826b114e01a49cd857b2aa906c60d491011a5e0efc877805b06e207cc8898d890156097482c8035284e55342bf879703f64824b4a94a727ee034409d81b0835344040f9911303e2407ca13879f101208dc0d490e31906227411641a983e6444c03d8181243e3ccc203846521ee44540d481b2846f07c40c09331243e3ccc52080e317da2c8413b924b082d08b68778d5521ed07ce88081f1203e060429381f304fe509c90f804f0f2e3ccc10b920904ce10ec22090d3082613140cd94a72ae243bc8849405150a117cb1841f3a1c607c480f827f284e4cc43cb9209090e43dc6aa861121dd07c62b284de83df18bc34986010e220104a8c41b3a22a119c22c8217084644220d4cea9071e43bc02d83710b3e00c435f90d304b6119c22c8217074244220c2c52d21cd060e1e98d2e81c34fd474f40a5835206cc0f7409f8aea288a02bc4c30df209fc26e846f00ae0eac1d48465013e194c26286210c3a183c321965d0042116c234851d091e0f1c4f1874503ba18f42cc81852c5a0d4413e8e7d029600fc4268a38813f116c05280e1013e119413f923508d2052c0d282b3042e270c1328ce8814b07c402b84b70df20292070c1f100ae12dc37c80e1014b599405296530f1a13a42b140e180ae07c41e3846504fe038411681f30306057c0b093cd071107ce02b81f108ca027c0f980d581aa0c0a0f9c3c7023607ca116c05703e20f1c08d809f08ca0c6411682b327ea28e4b27422d813e015c0f883c708ca046c132933d188a3a5a070c05703e20f1c232827f01c2046c139805703e20f1c232822d046d09ce06a89c2846f4cc49fa815f1d3d08b602b81f1078e0c6404f846503e70acc9fa818d9472448a070c11b127d027e26280d5013e0c0c04f82ef0662015c1d586f903e20f1c01084650752130c25b827f0c52185c15482b50a3a57bc07080ab288a08b400a825d242a05ec93b831d031a1c644db81331bb21a340f9422d81560cc459180c70266522c0bd9277063a3764346871903e7349c5a88b1f046e2af2070c33116c209b418e94b1127d027e04f80d588b648d204fc4c508d2116c198805703e20f1c1d586f900420ea426184b704fe13a406a86ff0e0a191c04f81df014a03844e4895903e609742ae41f38c520ae428e96510b3903861988a9701c1027e02b80d509121c1437f81f109d21be426181ef2ade0cc404f89b101c30ae413e409f83de0cb4070809e81ab07c4274833100ae1be401084650752130c25b8a11091e) (q (ReplayFast.packedGroup 6 0xf444e14075847e050a038c023064e0af415b8537047e093411a8387027a4c445d7859080a3008c193805106960af2028c24108ca008c132802107aa09fc01183270a6e0e1c006807100ea014408c4075814a01d4092411980421314011800d064e08fc0d784bf122e246408c89c31b1a0ffc3958486823301ccb2a91da80e3077c0f28071024a014408c41a7864e14dc0d383d5027a154425a83b6834f15541d18576834716ac574402383460904193823f00460af409681a8804711940d182410046070c006823f07aa069c0d441a3804a008c0e1800d064e08fc29b8241046a050430b81a303ae2ebc49a814700960a2646584de8347008c23281a32bde14dc11f83270386009411a8141048202ac2b2828922760e840bd927705ee0c741e484f28743003473e92fd15010a26af78a2106c207c61e489c2834709740114141a4c638d42a74025847e1194827402388ca11840128023048208fc0a0814380e603840af81f082830904193823f11b2270c11a893b098a11a418e84de804b09b40118d8d096e52c2011c02303860c9c11f85370aca00942bb827f046a09b40a092631c6a4c448d58b53074217448ed41418282363478d859b29e505068ed915c804b090419385550bb20f5493f90b922b9008e19382410386003429b80230a1a155492f96370dc5008e1208327047e14dc2b2857704fe0f541d1814104da0e4c1398c7f273d00362cb82410b520c9c0a184c3057a13142cb8023004a005429b85512552118411a813d001a08fc5d7931105120e1c23284b71196152ca9c4143864e050c395832702860af40128537046a15dc09e800d048208fc5d7931105120e1c15781a309be12fc46541438046009429b832728ba08d409e800d047e189c0a189a50d4a0a842a74143801a189c19386cd0a6e08d409e8025047e2d4c98891d9028516a623283d48b3349fc22d8aa4801b165c11f824108ca0f5400685988b2f0c9c11f85370aaa04842bb84610b520e8c2cb80730b5e476c11f85550b2e090407080250a6e16a4474851d00e6008c00a84c50c2e057c09882168b2f0c9c29b85550b5208fc01288e9046a14742f993110b2d16be718809d2ca916a6193801d12fe05042308121072608fc2b282730b33437c8828d7507023cc404e8e3084e7136c51085bb01a253d491e88331056267c3b488890bae1c3caea95ef04e603aa2cbc61716a5165667b8bb8864f1884193457182c205742b88e708b270d2c1364591847e1642193c24108d218640108575047e14dc0d4843b08820c9c2628db506a209f426f4519819e23bc5a885190fe50fa62e283e88b2303842c0c49700e515c674a8eef0f923b4a2b1c2af24c5155e51688a928e107667378ec103b23a2a2a7d31116a5120e2dd848287a328841d383d106c1152e89992551d1914ce762815d1fc113f62de84838e32175a070c46501c1017e02f84591d4d0616299818488ff15c474943c181ae04320f1c23d03c5079e8b8902d044a3b12090c539078259b2080c72514c224e205ac7210a960bc408087f92ce604ec1008355019e048418680b48203033c39091e90f82223442c827727a604142d481e6816b152c2ab810110821d8c05a41018a96210c05a87671122158a05ac3550402033c09d8557020e024c924827710560bc49938859016a059c03e848326ee1eac3d391f104a249d427e92db0e761354080847e890718e42a784828ad716ac3da89cc8ac70d5410080cf0276155c0838093249209dc39093d3020a16a44e6854910f61ec22abc7210ebe1fcc44493272ce64f4c4cd80b70f6a4f7a2a5c0cf0e4216f410083772c664e145a892df0d1e1fdc3f985a90fae492413b854903ce15ac9b48879041e262a2a2c65d0a8a4cda29fc27f15c114be08687e88a570f4c993452987a642ca292c7fb07da1d9c9b1451b83ea02dc1e44519a4922adc13a4515949630d424d8bf505ee2032281c15501d90c5607691e902410a56472942d278e3f9a07fc0ff06290966289829504b114060b8869903b513d67be8409230513c633590e889df472c277823d2232119c0b08af689df4fd48c444ed8a5a58ba26fcc55181913669b0829c872f0e5c7bf4343868624ec14495870456475c35685c8895b429ca0a4141847e12b2081d3690eaa040c0a044d3821e1b82266d2f12a7a478a259c8ab26ae09d2140c4c516d9051e1a0828906da57240a3804b13920a0449044b18a1a26ba24ac663137d123e12d82c2891347048d084331ee50e8603995db2636281c1d044878a2637c42c944798b7a3aca0f5c1eb1e85117e1788bbc88a74e8c3288072887f178c1254433880e12c21c3c6dd1c21010e021838681eb26b4220408b811603d2213c017158106ae34581aa8477173411d442584064a52211c53714611086210826504d2453a210cf4504ce3dfa20bc99b11e222240559249264609b2201d20d2c690d16acc88eb0c9a19241a244018b7a13c21fec4051dc50e7e2ff87130aca0e7c11d43f9898a00021cfc62d0d09026e28685930d4d025623282c2810f16ac3db402bad7e00aa032c375198d00ae12082690056021c397809b008a08f4b1690f9222e439482d8065285a00043cb879b2406098c132944f21a9021e698940d010e08f4881402b84660fe4397952104fe0ff4015809b011208f413295ef0802) (ReplayFast.packedGroup 6 0x4582001c57f0a5a1afc035920304a2000c04482190f3a1fbc19f818f25f901ae3cb896e805b015c296802c808b015c2968265005b3d3c1979498800f3f840038ec502be45ba003c23d1fc200fc02b857f0a5a437c10c879724064f7c12892751e9e001c0449161005a00248b8812b008a063cb5f40459fc200fc10c879d0fde1e5c8f9833b034e0bc447d902c805b00840228fe1007e08643cb87c723e645d40df951d22da42442fe8117005a01b403583f1058a55943a140578a5a0c1405c8f4f02a206cc02b80d7037e45b4a048f9a837f45d47f0885d0f3a21dc0ea90de81af06cc8ba805721be0544182852d1b5e042c0df936f28220a8c15594510bb6447c18786bf12de26fc06b8796837f054405c8f4f009606cc02b8305037e317c14b80c329b506fe8ba896f0f3a21dc155911f0d7e437c8ba89b322dd015e0a880b91e9e06fc08582a700ad06fe7f081b322ea054405c8305037e45b47cd9411054a55820dfc85d0f3a21dc7a79443025506ce0a883050a5a0024a6785f322e23f8401f81b321be0aa4a74829d205a0b1410a879723e652940df41b382a20c14a678fe102c245ba0d7c96922dd069e119853282a302e47a79091060e04ae132911e81af16e40d740b981ae45d423481b30afe023406b91750256437c95f87972406093c3cf875b00760c142968fe1034e02e4067815121221cb4078c0f1245105466d7831102a207ec0ae8314834f06cc06b91750256437c7f086dd060a063c1a882ad212207640d3909083b30b1c816823302ba3b120d3c385034d06ce05583b48257035c055859f048e09b48ba82310255069e22d916c82570acc0049171205a1ecc0df40d7860a035c7f0812b2122069c153936f058a0b6c816823d1d8a50e43cb91f3294a08fc8b841a78256424406b8fe100760c142968daf21be0864932879d10ee069c88f830f0d7e16f430381af8cb2198433281c6834f437c08582ab037a0a842ed896522de06cc762412b81ae3f84046803b060a15fc296830b0626178c10c9265223e1e5c3d087c7034e437c095945122da1e3c2c58981121a150c02983e32059069e0de852d04321e7443b8daf05620d448b786b309ce18142de871906f904ae06b845d1fc1035e9328247011a069c0d78197032221743ce88770f3e00ec6d7811d02a2035c2fc93db0c0e13fc9dc873b07821fa206bc1af0a5a15fc01d808d24ca06440cb80d7048e069c88f885d0f3a21dc2ff83051b5e04ac47e860b0b7a1c6484885df0bba3e6c1528d9d038d04ae9328151035e04740cb819110ba1e7c3ad87970f8e36bc35d86b50256033c2d586a082a305440a790df037f08f4762412b825604343eb87e9277653ac0df8271274d035e42e879d10ee1e5c41a87a10f3e36bca28916d0bc203e491794e50f1e1cecb1286970e2218c42e0813701ae076a0ead4e50a6609040f641af860a217412381a7223e00ec3cf8773247245b40d78f9b0d5242420d7c11b244e45bc07b8969054a42420d3c0ab0b3e53720c2c08d0ad611120a4c7ab26ed050e04693552a2105060fe8139144a1f5209ec0732a7e114c33284f4824b3c6481084092039025e29393650a1501d61f9844080e31e8c220843d078a025a02bc1bb2b1101465388ee4804b409c78e90451f22410444c9046801b2a0c1788a7e8013116c038823f0a6e0c9c028800d00ea00940e18009154a122c24686f70dfe1c140ee81d503ca052402b843d0d560fa41fa94b11b560b8c15c4071847e0c9c11a80512a96003403a827f004a00245a9845125760494245877700e104960288327047e08d4aa58b5308c601c2028c125064e01440f4813f027a04940068075079609041938009046a15940a0816102ce48849fa81d9055e39720a0c00d00ea0f2c13f8241064e002411a823f0aca03840c28ed100fe08649fa8797203a4a7c86d413d824a0c9c4818051824a090411f846900a2050c00684b7098611a403a8435027a049401281c3048214dc1938235047e050449d84df077249dc24c882d0639050e00684b7098601d421a813d2bde0c9c0a189c3153e136c1d38a2101a216ec69393f518ea12a422f414388d201c209ec4c5024a01d413f802504820c9c11f856503d21c8409f8b3f19522adc39080cf0a550496006824100ea0f2c11f8073024a05749fa8edc824b4fd476441198b7a251a03ac469047e0c9c29b8551027a00940e1800d048208d421182bd00ea24ec26f88cb014b131422040758a6e0c9c2a88025038604f4211823f00ea01cc2b28a2106c2281c4cf84c5153e146c4e14075814a0c9c5d78075098a0c9c29b85770aa600941208235047e0b9c26182bd0ac624ec14440a58482164411f824101c20c9c2b28165014a2fcc34785bd164d029611f800d048203840b28327001204f401281c30a6e17fc2b28499014a2fbc2318aa4814b155c378868e80eb0c9c29b813d004a070c00680090b3100962348465064e14dc1c3800d0482002411a823f08b60092038c2410b21014624b80e0804b060c2b893f5191e1a0c72e400d804a119400685370d960c9c36989a504820f541c9805111ce189c261890280a300841208327046a08fc2b2954b034e09ca006c24100420032011c10d0f8609da006c07500e2008c1938537070e003411a823f02820adc132895922a60c9c03a80510aca))))) (q (q (q (ReplayFast.packedGroup 6 0x13c003812905be021467d807901ce099c786826a80f3237413382691289013e073800702520214511822b009e01e467d404f84ce013c00880e71b8604ae99e84c51e1904a60738007010a0914374800701ce04a4aa584c5096e19fc4b291dc8253001c0738085144617cc36c9378821f039c0d5408581ce02fc29f406786f259fa005c0e7021d001e073812904fe001c34585650016044c5bb871f0b3e4b34272400b838a04a407380070d1614d4a07823504ce2fa412f8cfb04d204ac2c4812f076e0a7426c4007838a09a4042827f0882099c12f85d90252039c1d481ab05da04ac124800b0e02001a005c1c5025209fc220826701ce1764134825f075206ac09582ed0492011c00582330e560aec08580670e0a22941758aa90316590c2e38a3b08590926073859f0491019e0e280e704fe11042ec826904ce097c1d48129035604ac0428007a6e6039c176800700ce01b41c0843102260b6c61989a91f050926122821b14921c8c9fe8b26838b09fc0e24085865614f4073827f010a1d3c0d441298db20b1c13f84410a76097c00480e704d21764af385b3281e484c133858d08b611a40c382b9049204a40db848d24fd09262658dcb0852092499095aa858f119400480e71c3209fc1da927b0c42099c220825f053a4b2ca1a4129acce04a4a8f968b058d04a621788e9076204a44a243f59182072c85543f3801209121f8cb4908fa0cba1f4c679042d0f8e1ad80cf01dd04f609e866309e10f562de851881ab189c30c80d487a30dcc8e34293807e0c9a010c021052500b6010802c868700841a141478042051a04dc0210135037601080dc8793008422343c180423012094c0210251075e01081d68773008421343b7804211da16cc02105b103ee01080fa876b008458443b3804236aa06fc02101bd0e8601092ea870f00844eb437d8042157a008c02100210d96010893c86bb00844954351804224a21a4c021119d0cfe010891a8677008448c432f80421472193d43d1e990c56728831382be3df20eac35703a90b5e16b899085270e8c149430fa7ea3ac423293f51d623afc75d8467029621745828b98860f198c04b42e38cd6528a16dc515186d07360e6952e85af002431e42cba7ea000a0fbc1f7063e133419c84072639071607380788387070c13f80e70b3e16f49fe87bb14660714363889b2c6628749d5835d152a289c19a8a4a838709fc07381c30e421c4c38c8bf50dde2fca163c0e70489010609c8637008217a416b42af837600aa14bc29723f90a86162940485370b2c86a80e7229e0a8414d8d7522490a6e157829b02950a868a48f45058e36640a582e305960a82163c2db224a0b1c16d91250537452414d82e382be3af216dc2cb21aa039c8a7837307010b2e157814b02c24522163c46702950af60af814a846f0aec11b42af88ce1e22150c23d21a90a7645a938b09950a5ea1f888485131afcb244273a7ea023c78782731ee621747b68b051ed611647a7427388ca3d3a12cc72709a5093e05b930e849b0804067852506d106c61ad81b0845b033c05781db0f8a0b2c455417d8b3e344c0be42158a8e152481541eda85a0844472803b1ea9079e21b92a483bf14c411641d98a6213b209bc135026e1cea0eac171021906fe8be802683670d2446141afa7ce4cf20d3c5b10c49054618084a48257039c1d940d798c6183205fca230c8a00249de40bd8b56100a05cc5390aed023e233800280d715fc3b0402d84b24d9c150400380d600b4001906704ba001c6c6877d22da0cbc12d911f22e611a44a1917480d700b4001906704ba001c6c6877d22da52c424f825b1e9e447c35b8fe0805b001c8b9800320ce09747a792bf0f3e1d6c3cb883504b600b48b8806b22c252c48d5849f017202f426b808f25ce1df427d844d22d902e6001906704ba096c035916118e60c1405c802d22e2001c8b98f4f257e17342e580d7118e3f8488f879d0fde1e5c8f9833d0256437c28c823d017d04ae001906704ba3d3c0039173005a45c42c7846922e9035e00391730006419c12e8f4f257e1e743f7825b067e447a05fc23103cd02e6001906704b601ac8b091ab2962023c25f8000811f000c833825b223e001c8b986bf22ea1acc12e818f118e3f84157928a80d7001c8b9800320ce09747a792bf0f36098c3cf875b04b6447c2be808f23fa5c7c8ba84691fc1015e1b287f7114611d2016c2411d8a08fc86f816722dd001e001825f20cd000e0019173000e099c88f4007800645cc073800722ea00b4359805722e207b45d288e480af00b400380570d6645d41208ec5174a249202bc00322e6194c29f402d800645cc01682691e9d00b600391750a62000c8b980e721be36bc01d808d2daa1e5c3cf879d24061d6c43b87df005a4a0c93a928509f6160c2c3805703da181438981d10baa224444488292492102c05f932b067222ac16682f880af001c8ba96d50f2e480c016927522c2000c4e29172805b001c8ba800322e6039c86f8307212209fc016865303da01162ec9452805b0c14b6a879d0fbe21dc19880e719f6136416282f9066a181a003c00322e6001c7a7802d0db200248b888e50f2e480c28484af22c100b618283072122533c001917301ce06ba003c00304d245ca001c057000e011488f802d000645d4004917111ca1e5c90192751b32) (ReplayFast.packedGroup 6 0x205c03980ab008e0f1c86d80fd02ea116c870891301f505d603990e521d21a2c6618663091e164c4f68abb11a2000207ed0e50a8e01cc1cc83eb08de11c486e90e10956116c5c690e90d160afc661404780e600ec00590e7008e432412d90530876104c0ba890b01f905d605590e721ba3cbc1f5867d27f503f621d8413089e436ca5f80fb84664072023c0ab0016439c872833129a609b43cb9209241652b486e844f242e1df486d841321c2151c667400ba1ca001c134825f1e5a414c046827f04ce01cc86494d30f2e480c90481750016131407e800504be09a402382c32dee15e412883051195011e00280472a42511c9b9834900da53bc22e939701f6115a0bac2691e5a43940cd821704660c6c80e841326e61524029806d073a436a070c00300bf00bc02f824101c2119488340e1a20601cc331845921fe077c1fd405f805e119c253402fa7ea3a7c0178ead04fe4b24134805f1c8500be9fa8e9f01c2390c039802f1d5614b42328eaf0cc60994144830e81c300bc755852d1d4a4fd474f92bf0f2e1e64905873108ca3abc0ba80731d46198ca5694a3077e3a8202fc0e100bd00be75293f5005e3a7a0bad3f51d3e3a941c78ea1257e1e64398852d1d5e1204039416f87d63b0a077c017098603b600b83f9012630040778bff01da4a8458980ed17f204ec3c087110c6628d41ad80cf0b7a14045e2834102de076c0bf817302d22fec4b58b9e82df005c34b8b7481df2fb42ba832d012503b65f680ed002e48d4221936d07261be45fb80ef000228d425b84c317f630045f58857105e53d2076c017098a03b4261801681db00040768643002e562c04940ed802e2ffc5ba8b9f0c6a2d6c6008b130b7a0d6400b8697015e05bc0768bec82df28d4068878102e60702077c4c5002d03b637c8bf6802f2c4c51a8bfd0406265c1ad80cf002e05d43b4816f01da055c077417597fa28d443592c082df2ff451a8997002e2fb4b1e93950c8616f4067871f04061f143b4926f11562974076808d00b200c42ba9663180205bc42f88892a2a4f4c22281751cf505be5fe8a35132e005c5f6963d02de20aca7a8bf70746062a00bc5bd019e0d6c10184e100ce4b4c503801710be21ac03e807f249249bc455857f011a0664094d6950252264a0ccc1c1020e529409b87aa8253033c0944039829e00e4083416f872616f451a80cf06b62ff4101899702de062c270806725a6005c42f807d00fe492493788ab088a1b444bd8175020d062e51a8bfd272a58f4321970117da4e4c2218bfb0aea598c600842500f61c0a0b7c393146a033c5fe871f0406265c0b793952c7a190c9b69393173e2fec9728173071105be2de80cf06b6080c270806725a6005c42f807f015a492493788ab0afe25ec083812982e205bc25940939412062c5418093082603445b28129016e12dc5b6871f2155062e0498413097e04a2049c093031628245b681c915da16f45b289091f062dc44dd810081272d8c0cc87650e322d9c50481fb05ea06ac5b686f916d218cc576835b019e16f40e293d309fa15a42b381af01da01f4049819f0f7e1f0442180d92766556c2bd85e70f15024e067835b027618cc0fd84d5294a556c3d388451092210c8f887c107c605fc13a80930af60c5c12841af8ec606bc3af41c5911622240d7c843249206ba0d5c76503320bd45a982ef2a5e218c42f8843249206ac5b481afaab613540cfc19f141106ae504954b0436067eb428aec83332d8c3b2819f16da2bb4a97886523d2217c9248863108628240fd81cd00fa21ac5b381990e32257c06785bd216622ac0d581c1027200e41c141ab96ce2d2c26a955b2c962da20cfcb670eca2d8c0cc8a09086a001403991b9047a0c0c11f82311dce0b148db904300fe067ca524199893612645b686f916d1062e25b84c316ca28245b8841b16ca2dac5b8869714120a042518aec82532d945048b6b16ce286c41588890252283c5b8412994122dac5b28b67143620ac42f92c116da20cc3b484c702522a0a0a1d2c110c2221c3c1885f0fc221ac38a83571f5a4eec0b886bd0d321fac05686c50bc62dbc1f18107019a050a0bec34d0203040430c80e7121e2984a7841018c32071408041478e420f52097c5951ced04ae1a083f0825307d4127410f85ee290a04fc2ff013d026e17f83428117039c136408585f6051a03cc3c50775013e2778f00807300e4045403791a216b2014c007006d008e282809a803f0d6c16682cf0045005e1b790b08023099c15d8005800e013c2b2801f01ce09fc133825f000a2fa46dd80bf277a1ca42ae863f0c8200445b18aef14164b2c24e4005809e09fc00b82670eca097c2b2859f16c62bbc50580050051013e13f8267000e097c00b801f01ce08dc3458765000b2bbc50580050e3205f42638a84803f1b6400384c50a7616cc2c680172786099c194827d01ce09fc2ec801f009e0fcc37493e70255013e1178013072206ba00fc0e7000e33ec90981991445005e003804f002e0a7cadc85fb01ce17dc9de8b5301ce33ec1338258802f01e411a800700f2007c02780e7083209fc00b92c9003e37ec105867e80f3005c13f92c901ce511c1f9867e809f09fc00380e7010a288c027812900f213ac08740798be64de4105850d0021013e00380e7010a288c02785f309864de2027c0070986)) (q (ReplayFast.packedGroup 6 0x2bba018c03101264b7400c40318032080c0188af91f062bc2018c019040600c201ec03d023a3a3a01ed2c110c21e0c1018143023e056a018d26b10be492443585bd259e25d44c1926f00620614186815507c5006650a809304021c845c0801906d21fe4446803d1722266c57a403d81262854100872100320da43fd8b81007a0d3c4b68a8e807b00f40824019820a0cc400c803d82024e8200cc331170203ec85692d1020a0bbc00393a11ec605b41e4864518e24e2ca7e801904a600f2094c7bd2775041657a81bd142a024c1bb87f9111a1fcc92487fb0ece08041aa819f12e216f40678859270a041445593270062091c046857f0a9202ac04581c10252041c09c8137029104a64558059011a00c409441c1942a03ec05b834f151d06f650a809306ee1fe4446872127a62bd20d7c3812301067e0cf8af50b7a285404982010d1e15941bb87f324920fdc455416d812628540fd816b274205b48f487670ff22244970833102022e4457a899b170105b60498a1510b22bd205ac4c31432283404984c513be12dc0fb8a12801b130c0b6800d098a4ec2006c0930b7a080405a85ab270658cc04f84c5001902d604984c30ca6027c5aa82f111364e1446880b50df22e1a0b6c0930e42130c2de816d019e59ccb3a92fb0ff616ac05b840710622a4c96d8e2d086a2e1a0b6ca1903fa16ac36340b58b5602d45c5414d9a6251140a681e081b338fc73084071cd502ce13990011aea000a00fca21003e02cc08b8a2103f62ebc13f81af082e270a00fc1fb0b7a033c1ad801f174e036432e85d711221d9c281810c81b307ec03481db0ece140a00fc5bd019e0d6c00f822c8167132454f95ef16a616f451080cf06b605b40b883e52c32091c93787c324921f043b3888901b203ac2eb80b30a8906be1b08a2116a60d3408b834b153e4e0c4e1411798ea0bdcafc4091833e024408b83cd0531045e08b86670cd64fd48c34117a28e19949fa91828123067c13f8091022e451cae193372c561c2c27b82330f3a32dc826411781220f0c08b9007239200fc2fc85e10e0d045e119892d05d102460d78af7033e024408b83cd035e3ffa091c08d12ae4d7c1034117835e045c63e823302463e2a0d7c161033f01ec0b5d3f50055002e005930b256a085a0abd15b297e40ca02ac2771156015208cd3bb02b609e4acb40c18792590a01bc03700ce30d47b493c90c8a562c5bc4037806e019c61a84b71862292c5fa83770fe61fec3b3835503f62ca4067811902ae041c0b980c08233216452540c1898a2b2201bc03714962fd43908118806f2fd45948a4b00fa26ac39083770fee210c451819f186e03046158179021e04ec0b593b30ce6178401b837a8183067c61b8b79165216f452583770fe64924455821b0fee228c3eb8721019e0d6c03f81fb00ce30d425b81ab18622ec423a81392aba030449381070a4605cc25041ab85f6552a0cfcb79060201ca033cbf514961cf417793c900ce01ec0b383dd1651019e52584dd033e238403380cf1651067e525954b04361004594411983fa0dac3fb877b12aa4b7a06fc2f7093204ec0bc93b324b2180a06ac5bb023103260cf86cb0da61b6430c81ab08b6189c311861308ca132406480df065e0e84474899d16e6363439780d5048906ae29b89a4833f067c23282ca833f130c0cf843d083a1104004823d1a55067e26486dd033e1b64939826d2d7e0fca0cfc6d30d96156c0cf85ed0dba1b6431184c308ca13249488441087a08d41ed96bf04d9067e20f95f3097210f20ccc5470a42509c6c887968317033c0fd81ce82ff03949af417589925b3a08bd3f51fcd03f619f859d065d03ee2d58b9081e302746cf9699271612fc0da878d110628a44ed851306760a8a070c465058101860af8315079e392a02ed6d12b61011e7888aeb201100ee20e89c1246a1214274843c8057002c120802e8017017c01780e10016439c11090e5008e063c0158f2d007603c410b819b032e432412d90530afe017407d908101ee4afc3cb879f24161d6c07e90dd1e5e52ac1f580611eca018c5d940fd889e436c1b885470f22178c55340fb80be00bc070800b21ce011c0c7802b1e5a03c410b819b2192096c829857f00ba03ec941830521c2045ca0885fd01fa113c2558dbe81fb017c01780e10016439c023818f00563cb402e90e101e2085c0cd90c904b6414c2bf80fb25060c1495f879f0eb61e5c90591f328220b140cb803b21ba3cbca5583eb00c226645d940fba4061e5c42e8aa680bb017c017822101c2002c8738047031e00ac79680f1042e066c0c8819721ca03e402e4061811a1e5c3cf920324161d6ca8883eb0176170c21c88aa80bb0dd4864825b20a615fc01d8d730466491480e89570f2e15243c8970f29920174030852e81e3017c01780e1008e063c0158f2d01e2096c82980fb08ba438207dc00b21ce439407d8221248a1e5c4c4846921d103ee2a480fa81e3088400590e700563cb486492450f3a21dc234845d21d2494c870404780be00bc11080471e5a0abc0158217036a06b43d280f10781011e02f802f01c202ac005804702ea09b40de803b0156002c87280fd0002113c86d8547266e04f6234813c82eb01cc005822121ca03f422792170efa436c20990e10a8e11c43ae839881fb439c21990dc808f002c87396c31042) (q (ReplayFast.packedGroup 6 0xc4049809b25e222fc19c8173063e1fdc3fd87f312621dec3b380b505ee2c8404f92f323a601ba05ac0171665026e00b809b098a29ea04dc031098a0bdc3908a6f0002253c08280fa8127024c25b84c514ed024e01888bf012500c601884c513ba07dc4fd4093896e2cba033c03d1685018e05a8b44807b024c05a4017819a1374003803d0ca627e400b8a6f2606019c031861903662d6496e4017807a0334264801710760bc4006809b15f9044634c8118819b033401e8b20819b033401e89f8819b044445f80cd14f200341808136819b044445f82010b5600f406684c502460cb423d856514d20bc496a4123917e08042d586fd263a12dc53b4111807a00dc066c4c3164900f60a8800c806312dc4fe401d801a0d3400e4017816a00c400b8b1f007a29f4066833102460032066c017163e4b74501403d94060ccc96e4017802e00c408880cd126e29b419b803c823304642ff927882230444018869913c204c200bc0310d32005c4fb812f066a04c6add89fa802f080c0188699016a137406680172b760cc4576812386020d7a066c33525b902d609180cc806300c458680b5024604c458540b58062130c0498b0a806302d40188b0e816b2c1c0988b0b13ea003418080b514d604de1a5835e8263130c5878131098a29aa098c9f5160622fc5834031960627d42618031161503360658b46803b04040494015802a0074129861a8127003409b80cd02620d3424d809300e5033626482ef0262033431381370e3629b41a682c301de046c05b83f4826f2c74098c941099229ec006883b05de0d841a285171619048e0658941163d03360068a010196280c24d89f70992277406689f305f60d144fa83332525032e0658123025f08144fb412381962804935886b0ffa1de44fb40cb82462c7410184dd01962cfc5938b331f0620ec4d4964b06c1032e0918b1d0196203494982ef12b60d8419a84931619048e00689410196080c1a580930d6604b4a2f95d30bfe06fa066c2f309c5032e0658a7b128229b2065c0b5260603ba05ac715016a4dfc01a80cd019602dc9c083f504064c94430882510c6210c2d581a3214206fc208840f0dd616dc4de88011006482490588350c0221a41f7955b2a9e13e207dca750df229ca037cb2d0df22caa031cb2702fa00da01fc03f047e0f2c1208467035100fe004823f08ce00fc05c8467003609e400c8241007e018c017800d09a205f4a2f80372bde058466e825b04ce39ac72a85ab024500fe031823508ce090407d8efb1cce00fc00684d102fa393401b823f0032006c247826704f23a0477c85ab00dd03ee0318467047e006c13c80730032057401a826504ce096c57b8fa120123c4400680fb02fa04862d5803680c708d42338241024208fc00c801b04ce096c13c826523a200341a6803719ba04bc108879723e604c40398d0b0b56018c57b80fb1ccd04c605c802f175e05841628e531332397a05cc167092d018e11f807308ce0034a2f8241003209948e8801b04f2096c05c8543024208d4108879723e604c47408ed31df639c47268063044e01bc16283a6826308fc08ec15d00e501be29882190f3e1d6c3cb9203052649949ef93fb0d421ad435d835b0b7a25e49dd8191032e033c3f487e70fc604343e0806f026622ac31682eb05aa2e7207dc53104321e7c3ad879724060c9c3f293df02fe4fea06fc007148e2eb45f881471649035606781b0805b305c390871f1829004e1368013002a00b411740d18e6a0e048af40bd8bae174c2db8296815b02b400c40b5840612b2056d669004d027e071814f020d00f60b887130079024e58e836705f62bea03fc0d5037101f615d800c80733d7caa49428804f0ae4006401b857e003200cc2c3001b024c0068721016a009c07d801909860ddcb39895b05e2027c1a9400d804e02d40068765003600044a780bc80371fec3b3811d026e00344ad87650ff2223441887f710861fcc05a802701f608041aa88bf12ce04ec5bd861f01a2006c63794f5090601ec03f807d0b4e168405683930a8e159401c80df07b20f5c5be9299071a051409881a48277006407d800d016a1fec3b3811d117e256c3b287f711461fcc002872106aa10d437c8b7d260205e43198673047646e208ec0190986009c05a8a93023a2e1209bc00d0eca1fec3b380190986009c05a928b129e02f405b93270df902f64ad87650e4202d401380fb0032041409b400d8032130c01380fb017a4a2c00686fc817b1fec05a80270032130c05e8a9312da2e1205ec0b5004e080409d80bd000104ee00c87290ca61fd444387fb0fe21fcc39080b506aa22fc4b3813b16fe1a5c164937517d623241cf85e129ca329c2dc8894827712dc00c413795161be4544411d816e4c9c57c410584020dac3fb88a310861dec24c813b25e619cc08793b30c06016c03f8567073a105491c40fb8032130c01b80b50032131454288bf16e502d605a8018804f131400cc027003208140494027804e03ec4ef89f10b7a132450c8105003103ee0498019023a03ea08fc2532239047601380192606286498a8100820b3e0c50640278126006401380fb92821d92013c02701260064018c10106624b72013c0930032009c9818af912122e12013c027012620ec00c40278032080c17780310dd616f410f8af915e216ac01385ff0e1a) (ReplayFast.packedGroup 6 0x4eaf784c3002e004c93b802b0156021a015c4c302f6005c1368247249d004e005830f0056012c00996991e7a059c86b402b84da31cc0154071800e00247d78235002e0824049804b00ea020c4698071059501d6003801316465a640f2913300ea110421e857306a1024e0038faf002e09b4639802b0106243c46982eb03ca001c18e80751b19020e041934b0aea232a015c76f0027002c18788d702ce593a002c00508d201ba002c00b048a08ac037810b002e01ec049802b000a5624a6d8541002500ae00595ef09861a2c12282df00f63ebc01580ab010e0c3c73e8167267900ae7d7800b2bde130c34582450436025c2cf827f119600aa04bc2290a8209b416c82570765024e003854100160914115806f021601ec04995890026536a049c209000e1504005824505be08a4037807b05b20ecc4c288f28107002c0414087801649dc043817a810705ec1ee8aaa80f7020c155800c807700ec117406780f6019a048c2e106b9021e06780eb0e320f4a041c06f054a0032037d3f500de01ee341961e80df002c033c02f1cba0584764404982ba2bdc1f48096807b3fa48c288db2069002e006800b08ce0904024827f2c5a08f403d816b0106021c26182330016084c00b879723e600f416583c700de0ecc09693f5013a01b405a80810cd6019a037c23d010e130c03d804902d6005c01e800b025a01b404183b304fe0904234806f129a029c129876f089249da037c00b08ba11a411e8087098601ec024816b002e00f4096806d2bde4fd4120827f2c5a084c3ce87df04660cc41558341003e07e43a982c5070a01bc09e917880db03bc04f8b5b14a24544126404980164dcc0368795046608f4120807b03da1e5c90480490876104c0b593f501350126024800a810f021c233800a810f08f403d808702d60904003962d04261e5c904823327ea000c1e3843d0826026a043c00b088201269fa808e801708f4120800b0122119412082950f3e2024005827f2c5a02b4261807b02d608cc2c282cb078e024c63682950f2e47cc04380b50cd6012205ad159230240c42d58999058a045a049c09f012502b6120800b01221194165843d0826002c1e38241052a1e7c4048797241209fcb16807b02d608cc636809b8136308c3358156813f0bdc077409b80ce055a049c381010f019c0244063a2fe1f648184049a2fe05847f3400b80c6002c0248241288e5484a9b801729de502c702851f0a0a141c161945f042655941a095ef0f3a0d743ef8705010e10ec99f820c810f0b140248e0505860cc403d805f09860a640374069abde0e9c08b8a9f010e0f92015c1a10d8e4ff4519400b80c6131412094ef00f6002c1b68baf02d5002e6a1800b0586005c1208063052a53bca23879d0fbe130c03d80ad058a00ac034853b281e232c99e829b098601fc33595be80d3130c1368c7311961dba015c31d0055002e00b82330482018c14a879f101253bc3ce87df00f6099c1a0834b0662130c03481ab003e002a03fd5ef00dd01a619884c3096e01a4156800b2bde007c16282e505ce04cc316806f2bde0bdc51985bd0e320d6c0678037155e14045e1406f85f21c841b487fb0fe61fd43c387670fc2221c42c8a65145e04444f64069a3ba006a015c4c316b603bc01582f7049a2942015c07b0055007e08b83e514421c4c34c824d003d019e10a82e880c7018ca05851f04261e5c8f980491c0a0b0c1a0801b0a0e11041198049288e54840ff82a3058a10acad5918d1332410a031c063069a0b0c2648d430882000c003826d019200a41c040638882000c089801700c602ac1c080370b7a23c47c18a4680c711040018007070242e425d81612ca900ae1c0802a807b09041964031a06a409480a903704f6404a00ed143223a0ecc4ac4017802e00f458e89f701de007426195d30062018c5368b1104fe12dc58c83af162a1be421a8b17093246e2031c4c5003900f601e800c8063005c00e84c3163e1c4c0188b1d00c6039c588806700de2c5c25b86f916322c5434b85bb2ba603bc0ca89110caa198c715806880df005c031806f05f62bec1ac8031163a126403385670ad20bbc58880e7003a130c58f8713126e574c9fa93c7237246043cb87a1086a0f348f98b151df208942dd81ef0fba1a543c7406f802e2bb2033c01700622c740318067162e2bb41778017003a130c58f87130ce6227c3e988a7108e215424c863305f62bec45e807f0205019e00b8b11003a130c58f84b70df22c6458a85cf01d9018e00b801d0986574c588811b04fe018c0b08d0b23720f349a7406380e6057c0b540318236005c00e8aed060211ec31094ef0f52006c01f867f2ac900760068031003a032c01ec301002e1294588401d802e2c7c00e80319636005e018803d09862cd4018803d0986018c53e8a03002e2d1cb0b87fb0ece1fdc4518b2905ee1c844a7941516761be45a0810f154619ca031c4c5007b00c400b803d00c6019c2648a7880cf005c01e89ff1662019cb0b87fb0ece1e1c3fb88a30fae1dec006803100c60d3417b818f016e50541f081cb245606749a6811b02be0db40a08afe8063005c01e80311662005c01e803113fe019cb0b87f9111a1fd444387f7164a003417b81fd0e4222fc4a785ab14f22cdc08292d5213e0d2c59e86eb2c962bfc0b48663044500c60fe872106aa)))) (q (q (ReplayFast.packedGroup 6 0x1164005895901ce00fc0ec82130f2e4824009824705de005caf780510986243c0298025077e122c036813f028e07a2029c02301ce007c154890f098657bc0458247000a00fc0ec82130f2e48241808231054e0bbc00b800101de584c3f9924924b6017c1df848b23b6014a02fc01f0046022c17d80a3000a00fc153800b03c6061c00e831d00a9014601195ef054e0aa4002845904620c0417d801f01160124073803f03b2084c3cb92090026091c3ce887705de005c13c8051077e017c036807103b201840af8af7060e0dcc8064061801623dc06c80f91a820182038c00b00a901b600591d103b2084c3ce88770f3e1d443b980471f6216f4036819300e223dc471962480e356dc0a780d480df05ec20b818b154101b689b914b080e3d0a02fd5ef001600040778b5b06d61fdc3f987d72492496c029805522a20ce4aae8bb680ab0af418740539f2652fc8cb9195064644ba028c005004608c418082fb003e022c15382a908b2039c01f81d904261e5c9048013048e0bbc00b8051004b0874139802510a629345ae401d803a0eb4095405183b2002c077802508aa01449c294e08093001422c80e7007e0aa40ec82130f2e482400982470f3a21dc15382ef003e014c024818f098a02940c38489262e32845ae883b0cc628fa029c6b3098611040c3931710a62ae45ae4049abde091c00b8037009216f420b85ab146653544f2404981de4e14520401d851e047a009cc73051e0a4419280a7048e0a9c07382ef002e007c002803f00161164a589217093e12fc25b84bd082657bc395804912b20e2c00e911d00260d4458080530a860e7402a805f00d3035c20b813e80bf3d747f6912f0d6e463a02ad1db01de4e142b740498882061c015cca11076037a011c005003e119c04a8004803f099c002803f054a0ab4155833106820d3400b868b0056008c00f402b80560012011c2650046001400b805508b20d2c1a68341000a00fc152800b048a0b84146839b05be0b1415582ad0d160764109879d0fbe21dc198838b071a0b6404884b700be10d4274806d142201240b3816101b1012634583d11f620124332807e80bf12c41ec4055854a002c155801704ca47441a6825b000a00fc12282ad03b2084c3cf875b043609e401b85951a1633742de85ab12ae493409493fa80470a941558005004600ae2c0805e804700140158459000a00fc15682a50d160d34395800b048a0d2c16f82e107160e3416c809109960624011402b854a001401f82ad0d16005c1a5834d06820cc413c8037273a00acaac930312e501162de8054807b002c52483ed17e500ae01b802b11260a0c9ce402b80162f4c1ee8a26805340c44be917e800b0014006401980160c3c9fa9129204a198c39c400f9fce3e2ca528e5c800b001411882fb047e006400784c502250066002823f05f608c4af7800f800a039c00582a700860aa4385879d0fde21dc3cf87730f2e47cc45b82ef002e0d6c03d827908da5044182800f27ea002c0c6400f801e006435f88b3067a16f451596130bbe17741f34019a7ea002c0218fe9230a00f418c9035032652940c594e0801f4fd400580430e161e7c3b9879723e62bdc8c391891d9e40dc0c9962b294a062c7b8400785362204894905f204a2a648904005801a0014096807b0032002400583f3000a03140158045051608a401483c1001e001a022c00b280a0f5c5d78182805701ec00c8009065900a6005807b000a031400c83f305c218a416f835d05b2030c4794013814604ac8ea4005801a004c2b2806f000a1eb400b800b2bde00ac01480690156097413488b704261e5c9018045060a020c26181f11441011626195ef00f64fd40228087219101a6014802b002601bc00287ad00f601a4148807104be095412981d7175e01d499f8f2e80e3130c1d485d904d901a626187ad00f61364287945d075209fc63980451e5e01d2022c069138500a6015806f000a1eb400b800b000e22dc1098797240600a4055825d008a0c140388083805e34ec82992750fb64372038c00b1442267c067871f0a51011600388b704261e7443b807b09b2176c9fa8395267a439c45990e880530824003802b002608d42b2806f000a1eb400b807b001609b4022829104aa094c0eb807106420ecc8a1802900eb22dc109879b04c61e7443b838121ce432444790e880e3288423c899e808b1eb4085807b09b24754a2e834708a24fd41e280028057004c03780050f5a042c03d800b0ca611fc080856d1b7600ac16b93bd0e520d944d8864f060a095445a80c103a6077408a92fd014252341088797240601140178d3b20a643742848f2c808b002ca4682110f2e480c02280711a7601d40c08e4b080a3b6a03ac3fd1ca101c6005948d04221e5c901887f02ce500a022c00b070203bc00093cf10fe059c19c9122805701bc00287ad0026005c015804501820bf2022c007116e084c3ce887700f60404329800b09b2020c2ed830f267a18240b3914c805701bc00287ad000e22dc109879d10ee004c2b6807b020211fc329801704da028c78d812b09b2020c2ed876f0c1250c2009c00b048a01bc00287ad289a084c3cf8751280a086c00b868b07ae2ebc2de802f006a01543df92490fae1fcc5d795ef2c261b52002c00d000a01bc03d828d00123ebc2b28071098602fc009827f0089) (ReplayFast.packedGroup 6 0x39d477d8eed1dc611641c78ef512ee3b5a019c8350f8e00cca0b951d1ce2152422c8eef245e26240bb403381b2398c733838f0cc6528c72f402d800a002c0278efd1d32505c77c401f80260034159803f01ce0ac400591d10e16007c7348ef71dfe2c1422c8ef0803f004c00682b3007e039c158800b23a21c2c3ce88770f3e1d6c3cb87c723e60cc411882ef000a00ac00f80f31cea2bdc77d80f70a923bb407781fd06c6054c3fd802d09f617a48fa92e6805b0014079800d00160a1c744804d1dc61cfc1c78ed6803f003415882b3007e039c00591d10e161e7443b80130f2e1f1c198802d0066505c00f951a806700140058e95016211643e5402d800a002c72b8e670cc64f6a015c0050016394472094171c99007e32d80ee80270034159803f01ce0ac400591d10e161e6439887970f8e47cc0ec837f003e00ac028800d05620acc11880e7000a00cc009815f20963dec8608e2b00b2529411280f72a3a0b4412d834b1eca41ecaf78055081500ae00f800d056600fc07382b10016474438581d90462001401583970896036c0168797006e3e540af9048806f178c125857f04b63e8c0af90788057007c00682b3007e039c158800b23a21c2c3cc87310f3a21dc3cb87c723e648240ec823106fe001400a840701b600ac57b8037209a411c81f8239071e40ea01bc05902be116412d91c520fa02342c5402b800a036c20385e3005600dc023804902be410c1c7903c80933e441c78f8e808f02c481c4037880e1f1c8f98549134e5294112825b069657bc01b951d008e01241c7907304e209bc2e6820e809341d422c89892365011e8388459009100de7fe8047071e3fb200ac00d05660ac4029800d056200dc00591d10462178c00a815f2a36547466b8f1f05a21524112825b06963a2479195ef081a01561378311020e208a015c3710331007e006803f01ce0ac400f802b00a3471c0af900c8057007c00682b3007e039c158800b23a21c2c3cc87310f3e1d6c3cb87c723e608c4015803395ee057c8e5402b80164744002801302be412c7bd90c1294a0894a8e801d04b60d2c1a6907b2bde2d6c010401f801a0acc01f82b10056007c016d1c902be2bda00fc02b001a0acc01f80e70562002c8e8870b0f2e1f1c0ec833104620c041778033005a178c00f951b02be412416980ef03fa0d8c39987f91372144444685b923f1007e3cb920b241200fc8038fff1f2a03bc0fe801f1fea216c1f5401f807e11641c7801f200900ce01f8005217e057c7da402b801a0acc01f80e70562002c8e8870b0f2e47cc198823105de00ac57b80ef02be413489e80572c5500ae006823105620acc01f80e70016474438587970f8e1e7c3cc8731006601443ad833105de00aca8e80ef03fa0d8c0a787fb002e013600e81d5009900ae00682b3007e039c38587990e621e5c3e3920903b20ac4198823105f60c0417780ef03fa0d8c3fb877b005608e44d38f8d1f220efc2df405180a2014e1898af680a300342e680152a3a03bcb0d804d86960002019c00d056600fc07382b10016474438587990e621e7c3ad879723e60cc411882ef000a03cc01b804d02be405c6b28225003a03bc0fe8363029e0d2c3fd8033000101367d989a71f0900de0028f0502be3c9a016cf7902be3c4a015caf729f2178c09c81350509008eaf7802184e2083a00fc9131fdd005678189a71e21004e7cb89a7201100160068013003e005c01182ef01ce0a9c154830105f60974015801501860014264838b009a00fc0ec82130f2e11640d681b5097e13143958113004200b401b895307720e1c06e83ab136d00de03491da805b063c904823101ce00fc0058037077e1c244968413005a41c48cb9195232601264c4918e806f039c0ec8054804303c492a8a3b03c600845c14015800a00fc0ec82130f3a21dc02696d12d9e511400a8459006d0056002803f03b2002c35984c311a6005407a82a30bb6182c57b91bb02be3bb201bc0052d9e0224b68803f03b2084c3ce88770f2e480c02d8305116a590c024805109961bfc029803702be3e7a02dc0052d9e0264a2295ef007e0764109879d0fde09e400582a30bf617dc02e803708aa0c740bd9277082e01bc012814702e22af201bc3bf09d6122c0a6402b803e001490f8507005613240ba9445002a0a8a015c01f000a039c01f82a903b20a9c1778037031e11642628441005601567fe9571236500de002801f243e141c07382a9054e511415183052d9e0224b68825d007e0764109879d10ee1e5c901800b08b20124028805302be00dc02a8af70d7e3e92029c00b1d0a39545828e7e80a3002c4e692751fee057c7704049809241f483b907b28864182024c9cd24ea46a2016d4bf073a016c7384025945616f420b85190679007606780d30175004e011823106020bec0738005007e0aa40ec82130f2e482400f808b0026091c15382ef002e11640248051099225140db84c5022600b400e8025077e0984036848d0b6a04fc28c81e8803b008c180800500a2132400f84c5005a0a9c4a2823105f6022c024838b05521164005895901ce00fc0ec82130f2e482400982ef002e03bc00e8261107616d428c8a4e803b007c011808b05de03bc17d80a3000a00fc153800b03c6061c00e812700a90146002802304620c0417d801f011601241c582a70552)) (q (ReplayFast.packedGroup 6 0x59c8608e2b239646540b1904a8067439cafe9118803f000400d801f27ea00a2012d62d04321e5c3e3800700160914002909922f60a84486401d803a009400a846b0063001c002826500f9007600e8024805b439c014c167230100960008007070206bc0b390e6803b0054235801c803f00d400382110f321cc43cb92090002445c293802c803b00a41bf8015003a0efc047401d802e0034002800700fa0d34198803f0d160004229803500160914108879f0eb6086c012801d0f761c4c00f402da22e43c411c807280530014003807d066200fc345800108a600f400b402580020014003807d0662002c2108f350bca00e2011c4910241000600a8007000a0004234807c804318540d380fc80030994006834d0696005415b83310036001c002800b04b6000409080211aea101c06d8003004608d41eb92a70ac210dc462896302ce3cba011c01b006a53143cb852d000e002c1228025078a15fc014816721b643a421f81248043006c00393f50041000600b801b070200b4011821b0001008e003800b048a00942b28022805b0e0400380208053460c81891650bc6092c03c9158804b41a40b39052804700d4a62879f0eb600741ad879723e6480c29693df27f60c9c3f2869902e216f48fc871301ca22240e392490fc209dc9dc820f0a9a4dda010cf2d02ce3d4a00fc007001629941f68c18800300d4a62879f0ea203bc00092e30fe64924022401b88ce005600380150172047200ccb4d06f9005600a8013003200140038265004d006600c80070016001400d83f3046a0ef47f34019800e002c002801b07e608d41c08fe6802b001c002802704ca004c00a8007017219d200ac007001600d4108879f1012544c0338013800e0014232801a801f57f434e4007a7ea039c009800b000e3b3401a8005213208fc118962d230a40d410c87970f32480c8f987c70e62529411282d305a2003c132825d224e41b4a6891691b323fa40af9180801f4614b16800b1d9a372400290991eae1f64a7085bd0e32427c07280e303a222442f480ff0219001e9fa800d001e0ac40058007061e004c15a8ecf000a3a2c2f186bf047e3b2c24a8ec8800f4fd411f800d006a53143cc87310f2e1f1c8f99203001e0ad4158852d00260bec07382ef000a0054055804b037657bc3ed80070102031c118825d2916419401884c1002e52943ec94e10b96173406780eb0ec61d7c3eb816924920104aae80191b8a09d2003c00f001a0ad40dd87db298a1e5c158801301ce08c412e90650dca117407780010672001a00ac2310016039c0098015000a07e4006800f05620ad400f829b13d2461a00fc0e7000a004c00a81f9001a003c15882b5023614b4177801f22523d6439a915f12a20c2c837401f81ce004c00a800503f2003401a94c50f321cc43ce88770f2e003c15885e3003e01ac35f84e712c646ac834401fa04a269c0f540158462003407782ef0042003c0fe96130ff222341588013006a53143cc87310f36098c3cb920b23e60ad429680e7002a007c8c387210179007e08d852d000a007c19180f31eb203441858d2520dd007e2968005004603cc81b8f590e6a45ac185801f0449008e35f91fd09f615f424a9164802b0a6c81281eb134e50c2007d3f50016004c007800d0086531400a802305660c3c313823f1d9600147458c8d01561e5c17d82ef046239bc012800b1d9615240028e8b0a5a116c76385a300c900965ad80ef03fa584c3fd87fd0ece03a450f8a530b960b4c35c80ae8047001426740218026000a007d3f5001e057c006800500420b0400a80132246425412e906907be116c8bb400f80260014010823f1fce3f94073814b1f520054055800b008653143ce87ef0f2e47cc29682ef0462003c7c582d1044a1ce4a70866902ca090c067830916a20094077402184ca00560058013002a008418793f5001614b40028e5d1d161ffc7224021a7ea008c0af800d000a0054160823f0bfe002c0098043298a1e7c4048797241647cc07382ef04620082011d3f50046004c0058e451cba001474580f7002a0c3c0cd9226804700340028015058208fc2ff800b0026010ca62879f10121e5c90591f32412039c17782310042008c891917f212a00a40cd830b086641a400191652cc2467ca53841d22b1008e0098f52804314b4002814b1f523c2c7f3830b005a02cc39a8f9d12963f741f58fdf083a467a00ac015001a0acc009823f04624fd40058043298a1e7443b800500423b2c2ac8e8a8043002c02194c50f321cc40af8fe715ee269c7c540158026039c11f801522fe54fc1c040158026002c00a8ec91aea393200ac033046208fc00682b30016004c02194c50f3e20243ad87970f8e47cc0738023001a0acc0198231047e002c0098043298a1e6439887970f8e47cc29680e7000a258c9fa8063206207e400a91830052197ca5294e12a3a0564071830518e600848344023800a002ca899031212a3d4c8c18029294a0074a8e85cd04b6164c01190688067004c647402d844a3e2c1d29512805700140058e991dc25344741401388ce0034009800501c1007e4a583ea80270994073803f001a0acc0ec82b1066208c4002800b23a21c2c3cb879d0f3221dc3988013005a007c47a802b1ce63bfc22585e30496169447e402b800a002c47a803f005a076401584070066) (q (ReplayFast.packedGroup 4 0x9c1878085138204249408bd50032044c0108086802b004400780090016004c1eb4011800e002c00783f3000a1dc4003800b001e0fcc001800d000a0044013804b002a2f54b4c40158006004412e800100160c3c007800900260054b1682130f2e480c76c802300550056003800b000200bcb16821307021e647658ec91d821cc4171401184ca000a007c0310007002c001803f291a001c000802f000a00249fa8e8b1d9e3b2433393da8007003c003800b048a00040028011002607b43cb879f2416202400181e70016104c20e82dd29863b340b78e448007002c00981ed0f3e202400088672986000a008c00b0002004ca4681ed07ae00443cf8809002a530c0118866802b002c0038001005e3b2476081f31d95004e23380128023001c0058001005e3bf476a81f31df100060038005000200542308010802b0004007c0070016091410d800d04ce070c00b4001801e00249fa801b006a00540078001003e118c012400f800e001403e8265005200d400d88b704321e7c404801f003a00b400783c508761074afe8472805b001c00d8001005900a60038001003600d445b82190f3e2024019800500fa007c00e800b048a1dc40b380a904ca158403b803b12c5007e00f8009003e000400d8035000e001445b82190f3e20240198029046a) (ReplayFast.packedGroup 1 0x209a4001400180260044003800b001e0fcc05480150ac201dc004800301560004006800504ca09741178017086e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35023 : (runProg 6 (evenMask 217) (s35023,get4 s35023 0) p35023).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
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
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1117 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1257 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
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
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.upC 31 0 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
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
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1913 := (m.upC 36 1 [38, 52, 4] (by decide))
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
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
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
  have Z2398 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2494 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2518 := (m.upC 48 0 [52, 56] (by decide))
  have Z2519 := (m.upC 48 0 [52, 32] (by decide))
  have Z2521 := (m.upC 48 0 [56, 32] (by decide))
  have Z2524 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [49, 50] (by decide))
  have Z2526 := (m.upC 48 1 [49, 52] (by decide))
  have Z2527 := (m.upC 48 1 [49, 56] (by decide))
  have Z2528 := (m.upC 48 1 [49, 32] (by decide))
  have Z2529 := (m.upC 48 1 [49, 16] (by decide))
  have Z2530 := (m.upC 48 1 [50, 52] (by decide))
  have Z2531 := (m.upC 48 1 [50, 56] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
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
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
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
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3259 := (m.upC 62 1 [58, 30] (by decide))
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
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3342 := (m.bitC 2 1 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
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
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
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
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3939 := (m.poolC true [37] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4156 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4371 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4374 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4375 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4386 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4387 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4388 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4398 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4407 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4418 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [31, 37] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 61] [32] 0 0 (by decide))
  have Z4592 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [37, 44] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4615 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4616 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 37, 42] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [37, 38, 42] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [37, 38, 44] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5891 := (m.poolC false [18] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5935 := (m.poolC false [43] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5957 := (m.poolC false [3, 9] [30] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5989 := (m.poolC false [3, 33] [30] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 43] [30] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 57] [30] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6081 := (m.poolC false [5, 43] [30] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6117 := (m.poolC false [9, 24] [30] 0 0 (by decide))
  have Z6119 := (m.poolC false [9, 24] [46] 0 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6251 := (m.poolC false [18, 29] [46] 0 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6274 := (m.poolC false [18, 43] [30] 1 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6407 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6409 := (m.poolC false [24, 33] [30] 0 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6429 := (m.poolC false [24, 43] [30] 0 0 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6445 := (m.poolC false [24, 57] [30] 0 0 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6447 := (m.poolC false [24, 57] [46] 0 0 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6453 := (m.poolC false [27, 33] [30] 0 0 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6473 := (m.poolC false [27, 43] [30] 0 0 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6486 := (m.poolC false [27, 53] [30] 1 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6497 := (m.poolC false [29, 34] [30] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 40] [30] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 43] [30] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 53] [30] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 43] [30] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 43] [46] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 57] [30] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6650 := (m.poolC false [39, 57] [30] 1 0 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6669 := (m.poolC false [40, 57] [30] 0 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6681 := (m.poolC false [43, 53] [30] 0 0 (by decide))
  have Z6682 := (m.poolC false [43, 53] [30] 1 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6687 := (m.poolC false [43, 57] [46] 0 0 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 39, 40] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 40, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 24, 43] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [18, 24, 43] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [18, 39, 40] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [20, 40, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [24, 34, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [24, 36, 39] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [24, 36, 43] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [24, 39, 40] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [24, 39, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [24, 43, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 43, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [39, 40, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [43, 51, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h12 h18 h26 h36 h40 h56 h82 h84 h86 h88 h102 h106 h108 h110
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := negOk (f:=f) (i:=40) (fun eq => h40 ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u1 := Z1
  have u65 := Z2
  have u76 := (R u12 Z565 12)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u22 := (R u86 Z1076 86)
  have u24 := (R u88 Z1182 88)
  have u87 := (R u88 (R u86 (R u84 Z1209 84) 86) 88)
  have u96 := (R u88 (R u86 (R u84 Z1219 84) 86) 88)
  have u72 := (R u88 (R u86 (R u84 Z1220 84) 86) 88)
  have u120 := (R u88 (R u86 (R u84 Z1221 84) 86) 88)
  have u42 := (R u106 Z2136 106)
  have u46 := (R u110 Z2348 110)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have u17 := (R u49 (R u18 (R u1 Z821 1) 18) 49)
  have good : Claims4 f s35023 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3632,(R Z7156 u40 40),(R u1 Z3 1)⟩,⟨(R u15 Z766 15),(R (R Z4811 u72 72) u87 87),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z1923,(R (R Z5724 u96 96) u102 102),Z1923,Z1923⟩,⟨Z2966,(R Z6631 u40 40),Z2966,Z2966⟩⟩,⟨⟨(R (R Z164 u20 20) u36 36),Z3810,Z7568,(R (R Z164 u20 20) u36 36)⟩,⟨(R (R Z1256 u17 17) u26 26),(R Z5103 u26 26),(R (R Z1256 u17 17) u26 26),(R (R Z1256 u17 17) u26 26)⟩,⟨Z2212,Z5970,Z2212,Z2212⟩,⟨Z3112,(R Z6788 u108 108),Z3112,Z3112⟩⟩,⟨⟨(R u1 Z424 1),(R Z4048 u72 72),(R (R Z7668 u40 40) u108 108),(R u1 Z424 1)⟩,⟨(R u84 Z1435 84),(R Z5441 u87 87),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u49 (R Z2524 u17 17) 49),Z6134,(R u49 (R Z2524 u17 17) 49),(R u49 (R Z2524 u17 17) 49)⟩,⟨(R u127 Z3254 127),Z6883,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4436 u102 102),(R Z7761 u108 108),(R u79 Z648 79)⟩,⟨(R (R Z1733 u36 36) u42 42),(R (R Z5555 u26 26) u102 102),(R (R Z1733 u36 36) u42 42),(R (R Z1733 u36 36) u42 42)⟩,⟨(R u49 Z2712 49),(R Z6466 u40 40),(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3451,Z7035,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3670,Z7341,(R u65 Z26 65)⟩,⟨Z936,(R Z4836 u72 72),Z936,Z936⟩,⟨Z2007,(R (R Z5759 u36 36) u102 102),Z2007,Z2007⟩,⟨(R u106 Z3007 106),Z6667,(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u65 Z233 65),Z3859,(R Z7600 u108 108),(R u65 Z233 65)⟩,⟨Z1286,Z5126,Z1286,Z1286⟩,⟨Z2314,Z6006,Z2314,Z2314⟩,⟨(R u127 Z3151 127),Z6820,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4176,Z7691,(R (R Z484 u26 26) u42 42)⟩,⟨Z1479,(R (R (R Z5464 u36 36) u87 87) u102 102),Z1479,Z1479⟩,⟨(R u49 Z2542 49),Z6167,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 (R u56 Z3273 56) 63),Z6936,(R u63 (R u56 Z3273 56) 63),(R u63 (R u56 Z3273 56) 63)⟩⟩,⟨⟨(R Z695 u46 46),(R Z4550 u96 96),(R Z7802 u40 40),(R Z695 u46 46)⟩,⟨Z1791,(R Z5600 u96 96),Z1791,Z1791⟩,⟨(R u56 Z2755 56),Z6522,(R u56 Z2755 56),(R u56 Z2755 56)⟩,⟨Z3496,(R Z7077 u108 108),Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,(R Z7377 u40 40),(R u1 Z44 1)⟩,⟨(R u88 (R u84 Z1015 84) 88),(R (R (R Z4859 u36 36) u72 72) u102 102),(R u88 (R u84 Z1015 84) 88),(R u88 (R u84 Z1015 84) 88)⟩,⟨(R (R (R Z2082 u72 72) u102 102) u120 120),(R Z5795 u102 102),(R (R (R Z2082 u72 72) u102 102) u120 120),(R (R (R Z2082 u72 72) u102 102) u120 120)⟩,⟨(R u127 Z3049 127),Z6718,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R Z273 u22 22),Z3882,(R Z7625 u108 108),(R Z273 u22 22)⟩,⟨(R Z1339 u82 82),(R Z5151 u36 36),(R Z1339 u82 82),(R Z1339 u82 82)⟩,⟨(R u110 Z2384 110),Z6031,(R u110 Z2384 110),(R u110 Z2384 110)⟩,⟨(R Z3198 u46 46),Z6839,(R Z3198 u46 46),(R Z3198 u46 46)⟩⟩,⟨⟨(R u15 Z531 15),(R Z4340 u87 87),(R Z7715 u40 40),(R u15 Z531 15)⟩,⟨(R u86 Z1531 86),(R Z5498 u87 87),(R u86 Z1531 86),(R u86 Z1531 86)⟩,⟨(R Z2593 u82 82),(R Z6276 u108 108),(R Z2593 u82 82),(R Z2593 u82 82)⟩,⟨Z3328,Z6986,Z3328,Z3328⟩⟩,⟨⟨Z718,Z4632,(R Z7832 u40 40),Z718⟩,⟨Z1847,Z5652,Z1847,Z1847⟩,⟨(R u63 Z2824 63),(R Z6551 u108 108),(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3540,(R Z7111 u40 40),Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3759,(R Z7439 u108 108),(R u1 Z102 1)⟩,⟨(R u86 Z1111 86),(R Z4899 u72 72),(R u86 Z1111 86),(R u86 Z1111 86)⟩,⟨(R u106 Z2171 106),Z5859,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3084,Z6740,Z3084,Z3084⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R Z4002 u72 72),Z7646,(R (R Z349 u72 72) u87 87)⟩,⟨Z1382,Z5182,Z1382,Z1382⟩,⟨(R (R Z2476 u40 40) u46 46),Z6094,(R (R Z2476 u40 40) u46 46),(R (R Z2476 u40 40) u46 46)⟩,⟨Z3225,Z6861,Z3225,Z3225⟩⟩,⟨⟨(R u12 Z581 12),(R (R Z4383 u26 26) u36 36),(R Z7741 u40 40),(R u12 Z581 12)⟩,⟨Z1619,(R Z5531 u26 26),Z1619,Z1619⟩,⟨(R u113 Z2636 113),Z6414,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3393,(R Z7009 u40 40),Z3393,Z3393⟩⟩,⟨⟨(R u79 Z749 79),(R Z4756 u72 72),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z1874,Z5683,Z1874,Z1874⟩,⟨(R u49 Z2920 49),(R Z6584 u108 108),(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3589,(R Z7130 u40 40),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3639,(R Z7165 u108 108),(R u1 Z9 1)⟩,⟨(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z4815 u26 26) u72 72) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96),(R (R (R Z810 u72 72) u76 76) u96 96)⟩,⟨Z1943,(R Z5738 u96 96),Z1943,Z1943⟩,⟨(R (R Z2989 u26 26) u42 42),(R (R Z6636 u40 40) u108 108),(R (R Z2989 u26 26) u42 42),(R (R Z2989 u26 26) u42 42)⟩⟩,⟨⟨Z194,Z3826,(R Z7581 u40 40),Z194⟩,⟨Z1262,(R Z5107 u26 26),Z1262,Z1262⟩,⟨Z2235,Z5984,Z2235,Z2235⟩,⟨(R Z3120 u108 108),Z6807,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u65 Z437 65),Z4140,(R Z7673 u108 108),(R u65 Z437 65)⟩,⟨Z1453,(R Z5446 u87 87),Z1453,Z1453⟩,⟨(R u113 Z2528 113),(R Z6143 u40 40),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),Z6890,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u79 Z659 79),(R Z4470 u96 96),Z7768,(R u79 Z659 79)⟩,⟨(R Z1737 u42 42),(R Z5573 u26 26),(R Z1737 u42 42),(R Z1737 u42 42)⟩,⟨(R u49 Z2719 49),(R Z6473 u108 108),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3458,Z7057,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3677,(R Z7348 u108 108),(R u65 Z31 65)⟩,⟨(R u84 Z951 84),(R (R Z4840 u72 72) u102 102),(R u84 Z951 84),(R u84 Z951 84)⟩,⟨Z2016,(R Z5777 u36 36),Z2016,Z2016⟩,⟨(R u106 Z3011 106),(R Z6679 u108 108),(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨Z244,Z3864,Z7606,Z244⟩,⟨Z1318,Z5132,Z1318,Z1318⟩,⟨(R Z2319 u46 46),(R Z6010 u108 108),(R Z2319 u46 46),(R Z2319 u46 46)⟩,⟨(R u127 Z3163 127),(R Z6824 u108 108),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨Z502,Z4188,Z7696,Z502⟩,⟨Z1495,(R (R Z5472 u36 36) u87 87),Z1495,Z1495⟩,⟨(R u49 Z2546 49),Z6246,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3296 127),Z6970,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z703,(R Z4584 u36 36),(R Z7810 u108 108),Z703⟩,⟨Z1799,(R Z5607 u96 96),Z1799,Z1799⟩,⟨(R u56 Z2765 56),Z6536,(R u56 Z2765 56),(R u56 Z2765 56)⟩,⟨Z3503,Z7097,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3724,(R Z7389 u108 108),(R u65 Z65 65)⟩,⟨Z1037,(R (R Z4866 u36 36) u72 72),Z1037,Z1037⟩,⟨(R Z2105 u42 42),(R Z5807 u102 102),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u127 Z3057 127),(R Z6724 u40 40),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z300,Z3886,Z7633,Z300⟩,⟨Z1345,(R Z5156 u36 36),Z1345,Z1345⟩,⟨(R u110 (R u106 Z2393 106) 110),Z6062,(R u110 (R u106 Z2393 106) 110),(R u110 (R u106 Z2393 106) 110)⟩,⟨Z3208,(R Z6843 u108 108),Z3208,Z3208⟩⟩,⟨⟨(R u79 Z556 79),(R Z4354 u87 87),(R Z7724 u108 108),(R u79 Z556 79)⟩,⟨(R u86 Z1535 86),(R Z5509 u26 26),(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R u49 Z2598 49),Z6290,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3342,Z6991,Z3342,Z3342⟩⟩,⟨⟨(R u15 Z731 15),Z4676,(R Z7847 u108 108),(R u15 Z731 15)⟩,⟨Z1854,(R Z5657 u96 96),Z1854,Z1854⟩,⟨(R (R Z2855 u87 87) u120 120),Z6561,(R (R Z2855 u87 87) u120 120),(R (R Z2855 u87 87) u120 120)⟩,⟨Z3555,Z7116,Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,(R Z7448 u108 108),(R u65 Z116 65)⟩,⟨(R u88 (R u86 Z1118 86) 88),(R Z5089 u87 87),(R u88 (R u86 Z1118 86) 88),(R u88 (R u86 Z1118 86) 88)⟩,⟨(R u110 (R u106 Z2181 106) 110),Z5868,(R u110 (R u106 Z2181 106) 110),(R u110 (R u106 Z2181 106) 110)⟩,⟨Z3088,Z6745,Z3088,Z3088⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R (R Z4010 u36 36) u72 72),Z7651,(R (R Z376 u24 24) u40 40)⟩,⟨Z1390,(R (R Z5418 u26 26) u87 87),Z1390,Z1390⟩,⟨(R u110 Z2494 110),Z6106,(R u110 Z2494 110),(R u110 Z2494 110)⟩,⟨(R u63 Z3237 63),(R Z6866 u40 40),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨(R u12 Z588 12),(R (R Z4388 u26 26) u102 102),Z7746,(R u12 Z588 12)⟩,⟨(R Z1630 u24 24),(R (R Z5536 u26 26) u96 96),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u56 Z2658 56),Z6445,(R u56 Z2658 56),(R u56 Z2658 56)⟩,⟨Z3399,Z7015,Z3399,Z3399⟩⟩,⟨⟨(R u79 Z753 79),(R Z4762 u72 72),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z1893,Z5704,Z1893,Z1893⟩,⟨(R u49 Z2930 49),Z6598,(R u49 Z2930 49),(R u49 Z2930 49)⟩,⟨Z3595,Z7135,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u17 17),Z3645,Z7172,(R (R u1 Z18 1) u17 17)⟩,⟨(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z4820 u26 26) u72 72),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z885 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨(R (R Z1950 u40 40) u46 46),(R Z5743 u96 96),(R (R Z1950 u40 40) u46 46),(R (R Z1950 u40 40) u46 46)⟩,⟨Z2995,(R Z6648 u40 40),Z2995,Z2995⟩⟩,⟨⟨(R u1 Z207 1),Z3831,(R Z7590 u40 40),(R u1 Z207 1)⟩,⟨Z1268,(R Z5113 u26 26),Z1268,Z1268⟩,⟨(R Z2240 u108 108),Z5991,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3124,(R Z6811 u40 40),Z3124,Z3124⟩⟩,⟨⟨(R u65 Z447 65),(R Z4152 u36 36),(R Z7679 u108 108),(R u65 Z447 65)⟩,⟨Z1464,(R (R (R Z5454 u36 36) u87 87) u96 96),Z1464,Z1464⟩,⟨(R u113 Z2533 113),Z6148,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3265 63),(R Z6896 u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z676,Z4498,Z7784,Z676⟩,⟨(R Z1761 u102 102),(R Z5583 u26 26),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u113 Z2733 113),Z6482,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3464,(R Z7061 u40 40),Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3686,(R Z7357 u108 108),(R u1 Z36 1)⟩,⟨(R u88 (R u84 Z1001 84) 88),(R Z4848 u72 72),(R u88 (R u84 Z1001 84) 88),(R u88 (R u84 Z1001 84) 88)⟩,⟨Z2028,(R Z5782 u36 36),Z2028,Z2028⟩,⟨(R u63 Z3023 63),(R Z6686 u108 108),(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z256,Z3874,(R Z7612 u40 40),Z256⟩,⟨Z1326,(R (R Z5139 u96 96) u102 102),Z1326,Z1326⟩,⟨(R u110 Z2330 110),Z6019,(R u110 Z2330 110),(R u110 Z2330 110)⟩,⟨Z3175,Z6829,Z3175,Z3175⟩⟩,⟨⟨(R Z506 u76 76),(R Z4320 u87 87),Z7704,(R Z506 u76 76)⟩,⟨Z1500,(R (R Z5477 u87 87) u102 102),Z1500,Z1500⟩,⟨(R u49 (R u18 Z2550 18) 49),Z6254,(R u49 (R u18 Z2550 18) 49),(R u49 (R u18 Z2550 18) 49)⟩,⟨Z3320,(R Z6975 u40 40),Z3320,Z3320⟩⟩,⟨⟨Z708,(R Z4600 u102 102),Z7817,Z708⟩,⟨Z1809,(R Z5616 u36 36),Z1809,Z1809⟩,⟨(R u86 Z2797 86),(R Z6543 u40 40),(R u86 Z2797 86),(R u86 Z2797 86)⟩,⟨Z3519,Z7101,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3730,Z7422,(R Z87 u82 82)⟩,⟨(R (R Z1048 u17 17) u22 22),(R (R Z4874 u72 72) u102 102),(R (R Z1048 u17 17) u22 22),(R (R Z1048 u17 17) u22 22)⟩,⟨(R u106 Z2112 106),(R Z5816 u102 102),(R u106 Z2112 106),(R u106 Z2112 106)⟩,⟨Z3068,Z6730,Z3068,Z3068⟩⟩,⟨⟨(R u15 Z309 15),(R Z3978 u72 72),Z7637,(R u15 Z309 15)⟩,⟨Z1355,(R Z5163 u102 102),Z1355,Z1355⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z6074 u40 40),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3214,Z6848,Z3214,Z3214⟩⟩,⟨⟨(R u12 Z568 12),(R Z4366 u87 87),Z7731,(R u12 Z568 12)⟩,⟨(R Z1549 u96 96),(R Z5517 u26 26),(R Z1549 u96 96),(R Z1549 u96 96)⟩,⟨(R u113 Z2621 113),Z6311,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3357,Z6995,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z741 15),Z4696,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z1863,(R (R Z5663 u36 36) u102 102),Z1863,Z1863⟩,⟨(R u56 (R Z2881 u24 24) 56),Z6567,(R u56 (R Z2881 u24 24) 56),(R u56 (R Z2881 u24 24) 56)⟩,⟨Z3561,Z7120,Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,(R Z7456 u108 108),(R u65 Z127 65)⟩,⟨Z1142,(R (R Z5093 u87 87) u102 102),Z1142,Z1142⟩,⟨Z2191,(R Z5935 u108 108),Z2191,Z2191⟩,⟨Z3095,(R Z6774 u108 108),Z3095,Z3095⟩⟩,⟨⟨Z406,(R Z4026 u72 72),Z7658,Z406⟩,⟨(R u12 Z1400 12),(R (R (R Z5422 u26 26) u87 87) u102 102),(R u12 Z1400 12),(R u12 Z1400 12)⟩,⟨(R u49 Z2510 49),Z6120,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u63 Z3241 63),Z6871,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4407 u26 26),(R Z7751 u40 40),(R u15 Z621 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5541 u26 26) u96 96),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u84 Z2688 84),Z6451,(R u84 Z2688 84),(R u84 Z2688 84)⟩,⟨Z3417,(R Z7020 u40 40),Z3417,Z3417⟩⟩,⟨⟨Z758,(R (R (R Z4799 u26 26) u72 72) u87 87),Z758,Z758⟩,⟨Z1911,(R (R Z5713 u36 36) u96 96),Z1911,Z1911⟩,⟨(R u113 Z2946 113),(R Z6604 u40 40),(R u113 Z2946 113),(R u113 Z2946 113)⟩,⟨Z3613,Z7144,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3661,Z7331,(R u65 Z22 65)⟩,⟨(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R Z4825 u26 26) u72 72),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26),(R (R (R u18 (R Z889 u17 17) 18) u22 22) u26 26)⟩,⟨(R Z2001 u40 40),(R Z5752 u96 96),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u106 Z3003 106),(R Z6654 u108 108),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u65 Z225 65),Z3848,Z7595,(R u65 Z225 65)⟩,⟨Z1280,(R Z5117 u36 36),Z1280,Z1280⟩,⟨(R u12 Z2252 12),Z5996,(R u12 Z2252 12),(R u12 Z2252 12)⟩,⟨(R u63 Z3128 63),Z6816,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z455,Z4160,Z7687,Z455⟩,⟨Z1470,(R (R Z5459 u87 87) u96 96),Z1470,Z1470⟩,⟨(R u113 Z2537 113),Z6158,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 (R u56 Z3269 56) 63),Z6920,(R u63 (R u56 Z3269 56) 63),(R u63 (R u56 Z3269 56) 63)⟩⟩,⟨⟨Z685,(R (R Z4520 u96 96) u102 102),Z7795,Z685⟩,⟨(R Z1786 u36 36),Z5596,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2744 113),Z6494,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3489,Z7067,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3701,(R Z7365 u108 108),(R u1 Z40 1)⟩,⟨(R u84 Z1005 84),(R (R Z4854 u72 72) u96 96),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z2078 u72 72) u102 102),(R Z5790 u102 102),(R (R Z2078 u72 72) u102 102),(R (R Z2078 u72 72) u102 102)⟩,⟨(R u63 Z3035 63),Z6706,(R u63 Z3035 63),(R u63 Z3035 63)⟩⟩,⟨⟨(R Z268 u22 22),Z3878,(R Z7618 u108 108),(R Z268 u22 22)⟩,⟨(R Z1335 u82 82),(R Z5144 u96 96),(R Z1335 u82 82),(R Z1335 u82 82)⟩,⟨(R u110 Z2377 110),Z6026,(R u110 Z2377 110),(R u110 Z2377 110)⟩,⟨Z3186,Z6833,Z3186,Z3186⟩⟩,⟨⟨(R u15 (R u12 Z518 12) 15),(R (R Z4328 u87 87) u96 96),Z7709,(R u15 (R u12 Z518 12) 15)⟩,⟨Z1516,(R Z5486 u87 87),Z1516,Z1516⟩,⟨(R u113 Z2570 113),Z6260,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3324,Z6982,Z3324,Z3324⟩⟩,⟨⟨Z714,(R Z4615 u102 102),(R (R Z7825 u40 40) u108 108),Z714⟩,⟨Z1814,Z5630,Z1814,Z1814⟩,⟨(R u63 (R u56 Z2811 56) 63),Z6547,(R u63 (R u56 Z2811 56) 63),(R u63 (R u56 Z2811 56) 63)⟩,⟨Z3525,Z7107,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3739,(R Z7429 u108 108),(R u1 Z91 1)⟩,⟨(R Z1075 u87 87),(R Z4882 u72 72),(R Z1075 u87 87),(R Z1075 u87 87)⟩,⟨(R u110 (R u106 Z2167 106) 110),Z5831,(R u110 (R u106 Z2167 106) 110),(R u110 (R u106 Z2167 106) 110)⟩,⟨Z3075,Z6736,Z3075,Z3075⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z3994 u26 26) u72 72),Z7642,(R u15 Z318 15)⟩,⟨Z1366,Z5168,Z1366,Z1366⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6082 u108 108),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u110 Z3220 110),(R Z6856 u40 40),(R u110 Z3220 110),(R u110 Z3220 110)⟩⟩,⟨⟨(R u12 Z576 12),(R Z4374 u26 26),(R Z7736 u108 108),(R u12 Z576 12)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R (R Z5522 u26 26) u36 36),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),Z6409,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3375,Z7000,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z745 79),Z4720,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R Z1869 u108 108),(R Z5675 u102 102),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u56 (R (R Z2885 u24 24) u40 40) 56),(R Z6576 u40 40),(R u56 (R (R Z2885 u24 24) u40 40) 56),(R u56 (R (R Z2885 u24 24) u40 40) 56)⟩,⟨Z3577,Z7125,Z3577,Z3577⟩⟩⟩,⟨⟨⟨Z139,Z3793,(R Z7480 u108 108),Z139⟩,⟨Z1235,(R Z5098 u87 87),Z1235,Z1235⟩,⟨Z2198,Z5959,Z2198,Z2198⟩,⟨Z3101,Z6783,Z3101,Z3101⟩⟩,⟨⟨(R u1 Z415 1),(R Z4036 u72 72),Z7664,(R u1 Z415 1)⟩,⟨(R (R Z1416 u20 20) u26 26),(R (R Z5430 u26 26) u87 87),(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u49 Z2516 49),Z6126,(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u127 Z3250 127),(R Z6876 u108 108),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z643,(R Z4420 u26 26),Z7756,Z643⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z5550 u26 26) u36 36),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2700,Z6456,Z2700,Z2700⟩,⟨Z3433,(R Z7028 u108 108),Z3433,Z3433⟩⟩,⟨⟨(R u15 Z762 15),(R (R (R Z4803 u36 36) u72 72) u87 87),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R Z1918 u102 102),(R (R Z5719 u96 96) u102 102),(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u113 Z2955 113),Z6619,(R u113 Z2955 113),(R u113 Z2955 113)⟩,⟨Z3617,Z7151,Z3617,Z3617⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3633,(R Z7157 u40 40),(R u1 Z4 1)⟩,⟨(R u15 Z767 15),(R (R Z4812 u72 72) u87 87),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1930,(R Z5726 u96 96),Z1930,Z1930⟩,⟨(R Z2986 u42 42),(R Z6632 u40 40),(R Z2986 u42 42),(R Z2986 u42 42)⟩⟩,⟨⟨(R u84 Z177 84),Z3813,(R Z7573 u108 108),(R u84 Z177 84)⟩,⟨(R (R Z1257 u17 17) u26 26),(R (R Z5104 u26 26) u96 96),(R (R Z1257 u17 17) u26 26),(R (R Z1257 u17 17) u26 26)⟩,⟨Z2214,Z5978,Z2214,Z2214⟩,⟨Z3115,Z6791,Z3115,Z3115⟩⟩,⟨⟨(R u1 Z426 1),(R Z4130 u87 87),(R Z7670 u40 40),(R u1 Z426 1)⟩,⟨(R (R Z1443 u76 76) u96 96),(R (R Z5443 u87 87) u96 96),(R (R Z1443 u76 76) u96 96),(R (R Z1443 u76 76) u96 96)⟩,⟨(R u113 Z2525 113),Z6135,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),Z6885,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4456,(R Z7762 u108 108),(R u79 Z656 79)⟩,⟨(R (R Z1734 u36 36) u42 42),(R (R Z5557 u26 26) u102 102),(R (R Z1734 u36 36) u42 42),(R (R Z1734 u36 36) u42 42)⟩,⟨(R u49 Z2713 49),(R Z6467 u40 40),(R u49 Z2713 49),(R u49 Z2713 49)⟩,⟨Z3452,Z7036,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3671,Z7342,(R u65 Z28 65)⟩,⟨Z937,(R Z4837 u72 72),Z937,Z937⟩,⟨Z2009,(R (R Z5760 u36 36) u102 102),Z2009,Z2009⟩,⟨(R u106 Z3008 106),Z6669,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u65 Z237 65),Z3860,Z7602,(R u65 Z237 65)⟩,⟨Z1287,(R Z5127 u96 96),Z1287,Z1287⟩,⟨(R Z2316 u46 46),Z6007,(R Z2316 u46 46),(R Z2316 u46 46)⟩,⟨(R u127 Z3152 127),Z6821,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z491,Z4184,(R Z7692 u108 108),Z491⟩,⟨Z1490,(R (R Z5467 u36 36) u87 87),Z1490,Z1490⟩,⟨(R u49 Z2543 49),Z6168,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3274 63),(R Z6941 u108 108),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4552 u96 96),Z7805,(R Z696 u46 46)⟩,⟨Z1796,(R Z5603 u96 96),Z1796,Z1796⟩,⟨(R u56 Z2756 56),Z6530,(R u56 Z2756 56),(R u56 Z2756 56)⟩,⟨Z3498,Z7079,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3719,(R (R Z7378 u40 40) u108 108),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u84 Z1016 84),(R (R Z4862 u36 36) u72 72),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨Z2083,(R Z5803 u102 102),Z2083,Z2083⟩,⟨(R u127 Z3050 127),Z6719,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u86 Z281 86),Z3883,(R Z7626 u108 108),(R u86 Z281 86)⟩,⟨(R Z1340 u82 82),(R Z5152 u36 36),(R Z1340 u82 82),(R Z1340 u82 82)⟩,⟨(R u110 (R u106 Z2386 106) 110),Z6038,(R u110 (R u106 Z2386 106) 110),(R u110 (R u106 Z2386 106) 110)⟩,⟨Z3199,Z6840,Z3199,Z3199⟩⟩,⟨⟨(R u79 Z550 79),(R Z4348 u87 87),(R Z7716 u40 40),(R u79 Z550 79)⟩,⟨Z1532,(R Z5504 u87 87),Z1532,Z1532⟩,⟨Z2594,Z6282,Z2594,Z2594⟩,⟨Z3331,(R Z6987 u108 108),Z3331,Z3331⟩⟩,⟨⟨(R u15 Z726 15),Z4636,(R Z7834 u108 108),(R u15 Z726 15)⟩,⟨Z1848,(R (R Z5653 u36 36) u96 96),Z1848,Z1848⟩,⟨(R u63 Z2826 63),(R Z6552 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3542,Z7112,Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3760,Z7444,(R u1 Z104 1)⟩,⟨(R u86 Z1112 86),(R Z4900 u72 72),(R u86 Z1112 86),(R u86 Z1112 86)⟩,⟨(R u106 Z2172 106),Z5862,(R u106 Z2172 106),(R u106 Z2172 106)⟩,⟨Z3085,(R Z6741 u40 40),Z3085,Z3085⟩⟩,⟨⟨Z354,(R (R Z4006 u72 72) u96 96),(R Z7647 u108 108),Z354⟩,⟨Z1383,Z5183,Z1383,Z1383⟩,⟨(R Z2477 u46 46),Z6095,(R Z2477 u46 46),(R Z2477 u46 46)⟩,⟨(R u63 Z3233 63),Z6862,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨(R u12 Z582 12),(R (R Z4384 u26 26) u36 36),Z7742,(R u12 Z582 12)⟩,⟨(R Z1627 u24 24),(R (R (R Z5532 u26 26) u36 36) u96 96),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨Z2645,Z6428,Z2645,Z2645⟩,⟨Z3394,Z7010,Z3394,Z3394⟩⟩,⟨⟨(R u79 Z750 79),(R (R Z4757 u72 72) u96 96),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z1880,Z5686,Z1880,Z1880⟩,⟨(R u49 Z2921 49),Z6590,(R u49 Z2921 49),(R u49 Z2921 49)⟩,⟨Z3591,Z7131,Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3641,(R Z7166 u108 108),(R u1 Z11 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R (R Z4816 u26 26) u36 36) u72 72),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R Z1945 u40 40) u46 46),(R Z5739 u96 96),(R (R Z1945 u40 40) u46 46),(R (R Z1945 u40 40) u46 46)⟩,⟨(R (R Z2990 u26 26) u42 42),(R Z6642 u40 40),(R (R Z2990 u26 26) u42 42),(R (R Z2990 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z199 1),Z3828,(R Z7583 u108 108),(R u1 Z199 1)⟩,⟨Z1264,(R Z5109 u26 26),Z1264,Z1264⟩,⟨(R Z2236 u108 108),Z5986,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R Z3121 u108 108),Z6808,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4146 u96 96),Z7675,(R u65 Z440 65)⟩,⟨Z1454,(R Z5450 u87 87),Z1454,Z1454⟩,⟨(R u113 Z2529 113),(R Z6144 u40 40),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3261 127),Z6891,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4478 u102 102),Z7774,(R u79 Z660 79)⟩,⟨(R u106 Z1752 106),(R Z5576 u26 26),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u113 Z2727 113),(R Z6474 u108 108),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3460,Z7058,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3680,Z7353,(R u65 Z32 65)⟩,⟨(R u84 Z952 84),(R Z4843 u72 72),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z2024,(R Z5778 u36 36),Z2024,Z2024⟩,⟨Z3013,(R Z6681 u108 108),Z3013,Z3013⟩⟩,⟨⟨Z247,Z3866,(R Z7607 u108 108),Z247⟩,⟨Z1320,Z5134,Z1320,Z1320⟩,⟨(R u110 Z2326 110),(R Z6011 u108 108),(R u110 Z2326 110),(R u110 Z2326 110)⟩,⟨(R u127 Z3164 127),Z6826,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u106 Z503 106),(R (R Z4314 u26 26) u87 87),Z7697,(R u106 Z503 106)⟩,⟨Z1496,(R (R Z5473 u87 87) u102 102),Z1496,Z1496⟩,⟨(R u49 Z2547 49),Z6248,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R (R Z3316 u96 96) u120 120),Z6971,(R (R Z3316 u96 96) u120 120),(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨(R u110 Z704 110),(R Z4587 u36 36),(R Z7811 u108 108),(R u110 Z704 110)⟩,⟨Z1800,(R (R Z5608 u36 36) u102 102),Z1800,Z1800⟩,⟨(R u56 Z2767 56),Z6538,(R u56 Z2767 56),(R u56 Z2767 56)⟩,⟨Z3505,Z7098,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3725,(R Z7390 u108 108),(R u65 Z66 65)⟩,⟨Z1038,(R (R Z4867 u36 36) u72 72),Z1038,Z1038⟩,⟨(R Z2107 u42 42),(R Z5810 u102 102),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u127 Z3061 127),Z6725,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z3895 u72 72),Z7634,(R u15 Z302 15)⟩,⟨Z1349,(R Z5157 u102 102),Z1349,Z1349⟩,⟨(R u110 (R Z2398 u102 102) 110),Z6063,(R u110 (R Z2398 u102 102) 110),(R u110 (R Z2398 u102 102) 110)⟩,⟨(R u110 Z3209 110),Z6845,(R u110 Z3209 110),(R u110 Z3209 110)⟩⟩,⟨⟨(R u79 Z557 79),(R Z4356 u87 87),(R Z7725 u108 108),(R u79 Z557 79)⟩,⟨(R u86 Z1543 86),(R (R Z5510 u26 26) u96 96),(R u86 Z1543 86),(R u86 Z1543 86)⟩,⟨(R u49 Z2606 49),Z6291,(R u49 Z2606 49),(R u49 Z2606 49)⟩,⟨Z3343,Z6992,Z3343,Z3343⟩⟩,⟨⟨(R u15 Z732 15),Z4680,(R Z7848 u108 108),(R u15 Z732 15)⟩,⟨Z1856,(R Z5659 u96 96),Z1856,Z1856⟩,⟨(R u56 Z2860 56),Z6562,(R u56 Z2860 56),(R u56 Z2860 56)⟩,⟨Z3557,Z7117,Z3557,Z3557⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,Z7450,(R u65 Z117 65)⟩,⟨(R u86 Z1122 86),(R Z5090 u87 87),(R u86 Z1122 86),(R u86 Z1122 86)⟩,⟨(R u106 Z2182 106),Z5871,(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z3091,Z6746,Z3091,Z3091⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4016 u72 72) u102 102),(R Z7653 u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨Z1392,(R (R Z5419 u26 26) u87 87),Z1392,Z1392⟩,⟨(R u110 Z2495 110),Z6107,(R u110 Z2495 110),(R u110 Z2495 110)⟩,⟨(R u63 Z3238 63),(R Z6867 u40 40),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨(R u12 Z590 12),(R Z4398 u26 26),Z7747,(R u12 Z590 12)⟩,⟨(R Z1631 u24 24),(R (R Z5537 u26 26) u96 96),(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6446,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3403,(R Z7016 u40 40),Z3403,Z3403⟩⟩,⟨⟨(R u79 Z754 79),(R Z4764 u72 72),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1894,Z5707,Z1894,Z1894⟩,⟨(R u49 Z2932 49),Z6599,(R u49 Z2932 49),(R u49 Z2932 49)⟩,⟨Z3596,Z7136,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3647,Z7297,(R u65 Z19 65)⟩,⟨(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R Z4821 u26 26) u72 72),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26),(R (R (R (R u18 (R Z886 u17 17) 18) u20 20) u22 22) u26 26)⟩,⟨Z1977,(R Z5745 u96 96),Z1977,Z1977⟩,⟨(R u106 Z2997 106),(R Z6650 u40 40),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u1 Z211 1),Z3832,Z7591,(R u1 Z211 1)⟩,⟨Z1273,(R Z5114 u26 26),Z1273,Z1273⟩,⟨Z2241,Z5992,Z2241,Z2241⟩,⟨(R u63 Z3125 63),Z6812,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u65 Z449 65),(R Z4154 u102 102),(R Z7680 u108 108),(R u65 Z449 65)⟩,⟨Z1465,(R (R (R Z5455 u87 87) u96 96) u102 102),Z1465,Z1465⟩,⟨(R u113 Z2534 113),(R Z6150 u108 108),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 (R u56 Z3266 56) 63),Z6898,(R u63 (R u56 Z3266 56) 63),(R u63 (R u56 Z3266 56) 63)⟩⟩,⟨⟨Z677,Z4500,(R Z7788 u108 108),Z677⟩,⟨Z1765,(R Z5586 u26 26),Z1765,Z1765⟩,⟨(R u113 Z2738 113),Z6486,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3465,(R Z7063 u108 108),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3688,Z7359,(R u1 Z37 1)⟩,⟨(R u88 (R u84 Z1002 84) 88),(R (R (R Z4849 u36 36) u72 72) u96 96),(R u88 (R u84 Z1002 84) 88),(R u88 (R u84 Z1002 84) 88)⟩,⟨Z2029,(R Z5784 u36 36),Z2029,Z2029⟩,⟨(R u63 Z3024 63),(R Z6687 u108 108),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z258,Z3875,(R (R Z7613 u40 40) u108 108),Z258⟩,⟨Z1327,(R Z5140 u96 96),Z1327,Z1327⟩,⟨(R u110 Z2331 110),Z6022,(R u110 Z2331 110),(R u110 Z2331 110)⟩,⟨Z3177,Z6830,Z3177,Z3177⟩⟩,⟨⟨Z512,(R Z4322 u87 87),(R Z7705 u40 40),Z512⟩,⟨Z1503,(R (R Z5479 u87 87) u102 102),Z1503,Z1503⟩,⟨(R u49 (R u18 Z2551 18) 49),Z6255,(R u49 (R u18 Z2551 18) 49),(R u49 (R u18 Z2551 18) 49)⟩,⟨Z3321,(R Z6977 u108 108),Z3321,Z3321⟩⟩,⟨⟨Z709,(R Z4604 u102 102),(R (R Z7818 u40 40) u108 108),Z709⟩,⟨Z1810,(R Z5619 u102 102),Z1810,Z1810⟩,⟨(R (R Z2800 u102 102) u120 120),(R Z6544 u40 40),(R (R Z2800 u102 102) u120 120),(R (R Z2800 u102 102) u120 120)⟩,⟨Z3521,(R Z7102 u108 108),Z3521,Z3521⟩⟩⟩,⟨⟨⟨Z88,Z3733,Z7424,Z88⟩,⟨(R u86 Z1057 86),(R (R Z4875 u72 72) u102 102),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R u106 Z2113 106),Z5823,(R u106 Z2113 106),(R u106 Z2113 106)⟩,⟨Z3071,Z6732,Z3071,Z3071⟩⟩,⟨⟨(R u15 Z314 15),(R Z3980 u72 72),(R Z7638 u108 108),(R u15 Z314 15)⟩,⟨Z1356,(R Z5164 u102 102),Z1356,Z1356⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6078,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u110 Z3215 110),(R Z6851 u108 108),(R u110 Z3215 110),(R u110 Z3215 110)⟩⟩,⟨⟨(R u12 Z569 12),(R Z4368 u87 87),Z7733,(R u12 Z569 12)⟩,⟨Z1553,(R Z5519 u26 26),Z1553,Z1553⟩,⟨(R u113 Z2622 113),(R Z6323 u40 40),(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3359,(R Z6996 u108 108),Z3359,Z3359⟩⟩,⟨⟨(R u79 Z742 79),Z4704,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨(R Z1865 u108 108),(R Z5668 u36 36),(R Z1865 u108 108),(R Z1865 u108 108)⟩,⟨(R u56 (R (R Z2882 u24 24) u40 40) 56),Z6568,(R u56 (R (R Z2882 u24 24) u40 40) 56),(R u56 (R (R Z2882 u24 24) u40 40) 56)⟩,⟨Z3572,(R Z7121 u40 40),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3771,(R Z7463 u108 108),(R u65 Z128 65)⟩,⟨(R Z1151 u24 24),(R Z5094 u87 87),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2192,Z5954,Z2192,Z2192⟩,⟨Z3096,Z6776,Z3096,Z3096⟩⟩,⟨⟨(R u1 Z408 1),(R Z4028 u72 72),Z7659,(R u1 Z408 1)⟩,⟨Z1401,(R (R Z5426 u26 26) u87 87),Z1401,Z1401⟩,⟨(R u49 Z2511 49),Z6122,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u63 Z3247 63),Z6872,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4408 u26 26),(R Z7752 u40 40),(R u15 Z622 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R (R (R Z5542 u26 26) u36 36) u102 102),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u84 Z2689 84),Z6453,(R u84 Z2689 84),(R u84 Z2689 84)⟩,⟨Z3418,(R Z7021 u40 40),Z3418,Z3418⟩⟩,⟨⟨(R u15 (R u12 Z759 12) 15),(R (R Z4800 u72 72) u87 87),(R u15 (R u12 Z759 12) 15),(R u15 (R u12 Z759 12) 15)⟩,⟨Z1912,(R (R Z5715 u36 36) u96 96),Z1912,Z1912⟩,⟨(R u113 Z2947 113),Z6607,(R u113 Z2947 113),(R u113 Z2947 113)⟩,⟨Z3614,(R Z7147 u108 108),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3663,Z7332,(R u65 Z23 65)⟩,⟨Z917,(R (R Z4827 u72 72) u96 96),Z917,Z917⟩,⟨(R Z2002 u40 40),(R (R Z5755 u36 36) u102 102),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨Z3004,(R Z6655 u108 108),Z3004,Z3004⟩⟩,⟨⟨(R u65 Z226 65),Z3849,Z7596,(R u65 Z226 65)⟩,⟨Z1282,(R Z5118 u102 102),Z1282,Z1282⟩,⟨(R u12 Z2261 12),Z5999,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨(R u63 Z3136 63),Z6817,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z459,Z4168,Z7688,Z459⟩,⟨Z1471,(R (R Z5460 u87 87) u96 96),Z1471,Z1471⟩,⟨(R u113 Z2538 113),Z6159,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3270 63),Z6921,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨Z688,(R Z4538 u96 96),(R (R Z7798 u40 40) u108 108),Z688⟩,⟨(R Z1787 u36 36),Z5597,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2745 113),Z6495,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3491,Z7070,Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3703,Z7369,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u84 Z1006 84),(R (R Z4855 u72 72) u96 96),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u120 120),(R Z5791 u102 102),(R (R (R Z2079 u72 72) u102 102) u120 120),(R (R (R Z2079 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3036 63),Z6707,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R Z270 u22 22),Z3879,Z7620,(R Z270 u22 22)⟩,⟨(R Z1336 u82 82),(R Z5146 u96 96),(R Z1336 u82 82),(R Z1336 u82 82)⟩,⟨(R u110 Z2378 110),Z6027,(R u110 Z2378 110),(R u110 Z2378 110)⟩,⟨Z3188,(R Z6834 u108 108),Z3188,Z3188⟩⟩,⟨⟨(R u15 (R u12 Z519 12) 15),(R (R Z4332 u36 36) u87 87),Z7710,(R u15 (R u12 Z519 12) 15)⟩,⟨(R (R Z1521 u22 22) u26 26),(R Z5487 u87 87),(R (R Z1521 u22 22) u26 26),(R (R Z1521 u22 22) u26 26)⟩,⟨(R u113 Z2572 113),Z6270,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3325,Z6983,Z3325,Z3325⟩⟩,⟨⟨(R u110 Z715 110),(R Z4616 u102 102),(R (R Z7826 u40 40) u108 108),(R u110 Z715 110)⟩,⟨Z1815,Z5643,Z1815,Z1815⟩,⟨(R u63 (R u56 Z2814 56) 63),Z6548,(R u63 (R u56 Z2814 56) 63),(R u63 (R u56 Z2814 56) 63)⟩,⟨Z3536,Z7108,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3741,Z7431,(R u1 Z92 1)⟩,⟨(R u88 (R u86 Z1104 86) 88),(R Z4890 u72 72),(R u88 (R u86 Z1104 86) 88),(R u88 (R u86 Z1104 86) 88)⟩,⟨(R u110 (R u106 Z2168 106) 110),Z5833,(R u110 (R u106 Z2168 106) 110),(R u110 (R u106 Z2168 106) 110)⟩,⟨Z3079,Z6737,Z3079,Z3079⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z3996 u26 26) u72 72),Z7643,(R u15 Z320 15)⟩,⟨Z1369,Z5170,Z1369,Z1369⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6083 u108 108),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3221,Z6857,Z3221,Z3221⟩⟩,⟨⟨(R u12 Z577 12),(R Z4375 u26 26),Z7738,(R u12 Z577 12)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R (R Z5523 u26 26) u102 102),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),Z6410,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3378,Z7001,Z3378,Z3378⟩⟩,⟨⟨(R u79 Z746 79),Z4732,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R Z1870 u108 108),(R Z5676 u102 102),(R Z1870 u108 108),(R Z1870 u108 108)⟩,⟨Z2912,Z6579,Z2912,Z2912⟩,⟨Z3578,Z7126,Z3578,Z3578⟩⟩⟩,⟨⟨⟨Z141,Z3794,(R Z7481 u108 108),Z141⟩,⟨Z1247,(R Z5100 u87 87),Z1247,Z1247⟩,⟨Z2199,Z5960,Z2199,Z2199⟩,⟨Z3106,Z6784,Z3106,Z3106⟩⟩,⟨⟨(R u1 Z420 1),(R Z4042 u72 72),Z7665,(R u1 Z420 1)⟩,⟨(R u84 Z1422 84),(R (R Z5432 u87 87) u96 96),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u49 Z2518 49),Z6130,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u127 Z3251 127),(R Z6877 u108 108),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z645 79),(R Z4428 u96 96),Z7757,(R u79 Z645 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R (R Z5551 u26 26) u102 102),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2705 49),Z6459,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3434,(R Z7029 u108 108),Z3434,Z3434⟩⟩,⟨⟨(R u15 (R u12 Z763 12) 15),(R (R (R Z4804 u72 72) u87 87) u102 102),(R u15 (R u12 Z763 12) 15),(R u15 (R u12 Z763 12) 15)⟩,⟨(R Z1919 u102 102),(R (R Z5720 u96 96) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u113 Z2956 113),Z6622,(R u113 Z2956 113),(R u113 Z2956 113)⟩,⟨Z3618,(R Z7152 u40 40),Z3618,Z3618⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3635,Z7160,(R u1 Z5 1)⟩,⟨(R u15 Z768 15),(R (R Z4813 u26 26) u72 72),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z1931,(R Z5730 u96 96),Z1931,Z1931⟩,⟨(R Z2987 u26 26),(R (R Z6634 u40 40) u108 108),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u84 Z183 84),Z3817,Z7577,(R u84 Z183 84)⟩,⟨(R (R Z1259 u17 17) u26 26),(R (R Z5105 u26 26) u36 36),(R (R Z1259 u17 17) u26 26),(R (R Z1259 u17 17) u26 26)⟩,⟨Z2229,Z5982,Z2229,Z2229⟩,⟨(R Z3118 u108 108),Z6792,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨Z429,(R Z4134 u26 26),(R Z7671 u40 40),Z429⟩,⟨Z1447,(R (R Z5444 u36 36) u87 87),Z1447,Z1447⟩,⟨(R u113 Z2526 113),Z6139,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),Z6888,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4464,Z7766,(R u79 Z657 79)⟩,⟨(R Z1735 u36 36),(R (R Z5558 u26 26) u102 102),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u49 Z2717 49),Z6470,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3455,Z7055,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3672,Z7343,(R u65 Z29 65)⟩,⟨(R (R Z940 u17 17) u20 20),(R (R Z4838 u72 72) u96 96),(R (R Z940 u17 17) u20 20),(R (R Z940 u17 17) u20 20)⟩,⟨Z2010,(R Z5763 u36 36),Z2010,Z2010⟩,⟨Z3009,Z6671,Z3009,Z3009⟩⟩,⟨⟨(R u65 Z238 65),Z3861,Z7604,(R u65 Z238 65)⟩,⟨Z1315,(R Z5128 u36 36),Z1315,Z1315⟩,⟨(R Z2317 u46 46),Z6008,(R Z2317 u46 46),(R Z2317 u46 46)⟩,⟨(R u127 Z3154 127),(R Z6822 u40 40),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u106 Z492 106),Z4186,Z7694,(R u106 Z492 106)⟩,⟨Z1491,(R (R Z5469 u36 36) u87 87),Z1491,Z1491⟩,⟨(R u49 Z2544 49),Z6234,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3291 127),Z6961,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R Z697 u46 46),(R Z4568 u36 36),Z7806,(R Z697 u46 46)⟩,⟨Z1797,(R Z5604 u96 96),Z1797,Z1797⟩,⟨Z2761,Z6534,Z2761,Z2761⟩,⟨Z3500,Z7080,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3721,(R Z7381 u40 40),(R u65 Z62 65)⟩,⟨(R u84 (R Z1020 u82 82) 84),(R (R Z4863 u36 36) u72 72),(R u84 (R Z1020 u82 82) 84),(R u84 (R Z1020 u82 82) 84)⟩,⟨Z2099,(R Z5805 u102 102),Z2099,Z2099⟩,⟨(R u127 Z3051 127),Z6721,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u86 Z290 86),Z3884,Z7631,(R u86 Z290 86)⟩,⟨Z1341,(R Z5153 u36 36),Z1341,Z1341⟩,⟨(R u110 (R u106 Z2387 106) 110),Z6042,(R u110 (R u106 Z2387 106) 110),(R u110 (R u106 Z2387 106) 110)⟩,⟨(R Z3200 u46 46),(R Z6841 u40 40),(R Z3200 u46 46),(R Z3200 u46 46)⟩⟩,⟨⟨(R u79 Z551 79),(R Z4350 u87 87),(R Z7717 u40 40),(R u79 Z551 79)⟩,⟨Z1533,(R Z5505 u87 87),Z1533,Z1533⟩,⟨(R u49 Z2596 49),Z6283,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3335,Z6989,Z3335,Z3335⟩⟩,⟨⟨(R u15 Z728 15),Z4644,(R Z7836 u108 108),(R u15 Z728 15)⟩,⟨Z1850,(R (R Z5654 u96 96) u102 102),Z1850,Z1850⟩,⟨(R u127 Z2846 127),Z6558,(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3543,(R Z7113 u108 108),Z3543,Z3543⟩⟩⟩,⟨⟨⟨Z113,Z3761,Z7445,Z113⟩,⟨(R u88 (R u86 Z1116 86) 88),(R Z4903 u72 72),(R u88 (R u86 Z1116 86) 88),(R u88 (R u86 Z1116 86) 88)⟩,⟨(R u110 (R u106 Z2179 106) 110),Z5864,(R u110 (R u106 Z2179 106) 110),(R u110 (R u106 Z2179 106) 110)⟩,⟨Z3086,Z6742,Z3086,Z3086⟩⟩,⟨⟨Z364,(R (R Z4007 u72 72) u96 96),Z7649,Z364⟩,⟨Z1388,Z5189,Z1388,Z1388⟩,⟨(R (R Z2478 u40 40) u46 46),Z6098,(R (R Z2478 u40 40) u46 46),(R (R Z2478 u40 40) u46 46)⟩,⟨(R u63 Z3234 63),(R Z6863 u40 40),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u12 Z583 12),(R (R Z4386 u26 26) u102 102),(R Z7743 u108 108),(R u12 Z583 12)⟩,⟨(R Z1628 u24 24),(R (R (R Z5533 u26 26) u96 96) u102 102),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2647,(R Z6429 u108 108),Z2647,Z2647⟩,⟨Z3395,(R Z7011 u108 108),Z3395,Z3395⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z4758 u36 36) u72 72),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1885,Z5700,Z1885,Z1885⟩,⟨(R u49 Z2927 49),Z6591,(R u49 Z2927 49),(R u49 Z2927 49)⟩,⟨Z3593,(R Z7132 u108 108),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3642,Z7170,(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R (R Z4817 u26 26) u72 72) u102 102),(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R (R Z1946 u40 40) u46 46),(R Z5741 u96 96),(R (R Z1946 u40 40) u46 46),(R (R Z1946 u40 40) u46 46)⟩,⟨(R (R Z2991 u26 26) u42 42),(R Z6644 u40 40),(R (R Z2991 u26 26) u42 42),(R (R Z2991 u26 26) u42 42)⟩⟩,⟨⟨(R u1 Z200 1),Z3829,Z7588,(R u1 Z200 1)⟩,⟨Z1265,(R Z5110 u26 26),Z1265,Z1265⟩,⟨(R Z2237 u108 108),Z5989,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R Z3122 u108 108),Z6809,(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4147 u96 96),Z7676,(R u65 Z441 65)⟩,⟨Z1455,(R Z5452 u87 87),Z1455,Z1455⟩,⟨(R u113 Z2530 113),Z6146,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3263 127),Z6893,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z669,Z4492,(R (R Z7777 u40 40) u108 108),Z669⟩,⟨(R u106 Z1753 106),(R Z5579 u26 26),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u113 Z2731 113),(R Z6475 u108 108),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3462,Z7059,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3682,(R Z7355 u40 40),(R u65 Z34 65)⟩,⟨(R u84 Z953 84),(R Z4845 u72 72),(R u84 Z953 84),(R u84 Z953 84)⟩,⟨Z2025,(R Z5779 u36 36),Z2025,Z2025⟩,⟨Z3018,(R Z6682 u108 108),Z3018,Z3018⟩⟩,⟨⟨Z249,Z3868,Z7609,Z249⟩,⟨Z1321,Z5136,Z1321,Z1321⟩,⟨(R u110 Z2328 110),(R Z6012 u108 108),(R u110 Z2328 110),(R u110 Z2328 110)⟩,⟨(R u127 Z3165 127),Z6827,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u106 Z504 106),(R (R Z4316 u26 26) u87 87),Z7699,(R u106 Z504 106)⟩,⟨Z1497,(R (R Z5475 u87 87) u102 102),Z1497,Z1497⟩,⟨(R u49 (R u18 Z2548 18) 49),Z6250,(R u49 (R u18 Z2548 18) 49),(R u49 (R u18 Z2548 18) 49)⟩,⟨Z3317,Z6972,Z3317,Z3317⟩⟩,⟨⟨(R u110 Z706 110),(R Z4592 u102 102),Z7815,(R u110 Z706 110)⟩,⟨Z1801,(R Z5613 u36 36),Z1801,Z1801⟩,⟨(R Z2778 u22 22),Z6539,(R Z2778 u22 22),(R Z2778 u22 22)⟩,⟨Z3506,Z7099,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3726,(R Z7391 u108 108),(R u65 Z68 65)⟩,⟨(R (R Z1044 u17 17) u22 22),(R (R Z4870 u72 72) u102 102),(R (R Z1044 u17 17) u22 22),(R (R Z1044 u17 17) u22 22)⟩,⟨(R Z2108 u42 42),(R Z5812 u102 102),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u127 Z3062 127),(R Z6726 u108 108),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u15 Z305 15),(R Z3915 u87 87),Z7635,(R u15 Z305 15)⟩,⟨Z1350,(R Z5159 u102 102),Z1350,Z1350⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6066,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨Z3210,Z6846,Z3210,Z3210⟩⟩,⟨⟨(R Z562 u76 76),(R Z4362 u87 87),(R Z7726 u108 108),(R Z562 u76 76)⟩,⟨(R u86 Z1544 86),(R (R Z5511 u26 26) u36 36),(R u86 Z1544 86),(R u86 Z1544 86)⟩,⟨(R u49 Z2609 49),Z6292,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3345,Z6993,Z3345,Z3345⟩⟩,⟨⟨(R u15 Z735 15),Z4688,Z7852,(R u15 Z735 15)⟩,⟨Z1857,(R Z5661 u96 96),Z1857,Z1857⟩,⟨(R u56 Z2870 56),Z6563,(R u56 Z2870 56),(R u56 Z2870 56)⟩,⟨Z3559,Z7118,Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,Z7451,(R u65 Z118 65)⟩,⟨(R u86 (R Z1127 u82 82) 86),(R (R Z5091 u87 87) u96 96),(R u86 (R Z1127 u82 82) 86),(R u86 (R Z1127 u82 82) 86)⟩,⟨(R (R u106 Z2186 106) u108 108),Z5891,(R (R u106 Z2186 106) u108 108),(R (R u106 Z2186 106) u108 108)⟩,⟨Z3093,Z6747,Z3093,Z3093⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4018 u72 72),Z7654,(R (R Z378 u24 24) u40 40)⟩,⟨Z1393,(R (R (R Z5420 u26 26) u87 87) u96 96),Z1393,Z1393⟩,⟨(R Z2505 u108 108),Z6117,(R Z2505 u108 108),(R Z2505 u108 108)⟩,⟨(R u63 Z3239 63),(R Z6868 u40 40),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z618,(R Z4400 u26 26),(R Z7748 u40 40),Z618⟩,⟨Z1659,(R (R Z5538 u26 26) u96 96),Z1659,Z1659⟩,⟨(R u84 Z2682 84),Z6447,(R u84 Z2682 84),(R u84 Z2682 84)⟩,⟨Z3412,(R (R Z7017 u40 40) u108 108),Z3412,Z3412⟩⟩,⟨⟨(R u79 Z755 79),(R Z4766 u72 72),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1896,(R (R (R Z5708 u36 36) u96 96) u102 102),Z1896,Z1896⟩,⟨(R u113 Z2940 113),Z6600,(R u113 Z2940 113),(R u113 Z2940 113)⟩,⟨Z3598,(R Z7140 u108 108),Z3598,Z3598⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3649,Z7322,(R u65 Z20 65)⟩,⟨(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R Z4822 u26 26) u72 72),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22),(R (R (R u18 (R Z887 u17 17) 18) u20 20) u22 22)⟩,⟨Z1989,(R Z5748 u96 96),Z1989,Z1989⟩,⟨Z2998,(R Z6651 u40 40),Z2998,Z2998⟩⟩,⟨⟨(R u1 Z213 1),Z3842,(R Z7592 u108 108),(R u1 Z213 1)⟩,⟨Z1274,Z5115,Z1274,Z1274⟩,⟨Z2248,Z5994,Z2248,Z2248⟩,⟨(R u63 Z3126 63),(R Z6813 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u65 Z450 65),(R Z4155 u102 102),(R Z7681 u108 108),(R u65 Z450 65)⟩,⟨Z1466,(R (R Z5456 u87 87) u96 96),Z1466,Z1466⟩,⟨(R u113 Z2535 113),(R Z6151 u108 108),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3267 63),Z6899,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z679,(R (R Z4518 u96 96) u102 102),(R Z7789 u108 108),Z679⟩,⟨Z1783,(R Z5587 u96 96),Z1783,Z1783⟩,⟨(R u113 Z2739 113),Z6487,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3467,Z7065,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3697,Z7360,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u88 (R u84 Z1003 84) 88),(R (R (R Z4850 u72 72) u96 96) u102 102),(R u88 (R u84 Z1003 84) 88),(R u88 (R u84 Z1003 84) 88)⟩,⟨Z2061,(R Z5785 u36 36),Z2061,Z2061⟩,⟨(R u63 Z3025 63),Z6702,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z260,Z3876,(R Z7615 u40 40),Z260⟩,⟨Z1330,(R Z5142 u96 96),Z1330,Z1330⟩,⟨Z2347,Z6023,Z2347,Z2347⟩,⟨Z3182,Z6831,Z3182,Z3182⟩⟩,⟨⟨(R u15 (R u12 Z513 12) 15),(R (R Z4326 u87 87) u96 96),Z7706,(R u15 (R u12 Z513 12) 15)⟩,⟨Z1504,(R (R Z5480 u87 87) u102 102),Z1504,Z1504⟩,⟨(R u113 Z2568 113),Z6256,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3322,Z6980,Z3322,Z3322⟩⟩,⟨⟨(R u110 Z712 110),(R Z4606 u102 102),(R Z7820 u40 40),(R u110 Z712 110)⟩,⟨Z1812,(R Z5623 u102 102),Z1812,Z1812⟩,⟨Z2806,Z6545,Z2806,Z2806⟩,⟨Z3522,Z7104,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3735,Z7426,(R u1 Z89 1)⟩,⟨(R u86 Z1058 86),(R Z4877 u72 72),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨(R u106 Z2116 106),Z5826,(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨Z3073,Z6733,Z3073,Z3073⟩⟩,⟨⟨(R u15 Z315 15),(R (R Z3990 u72 72) u87 87),Z7640,(R u15 Z315 15)⟩,⟨Z1361,Z5166,Z1361,Z1361⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6079,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨Z3216,Z6854,Z3216,Z3216⟩⟩,⟨⟨(R u12 Z573 12),(R Z4370 u26 26),(R Z7734 u40 40),(R u12 Z573 12)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5520 u26 26),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),(R Z6330 u108 108),(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3372,Z6998,Z3372,Z3372⟩⟩,⟨⟨(R u79 Z743 79),Z4708,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R Z1866 u108 108),(R Z5671 u36 36),(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u56 (R (R Z2883 u24 24) u40 40) 56),Z6571,(R u56 (R (R Z2883 u24 24) u40 40) 56),(R u56 (R (R Z2883 u24 24) u40 40) 56)⟩,⟨Z3574,Z7122,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3773,(R (R Z7469 u40 40) u108 108),(R u65 Z129 65)⟩,⟨(R Z1153 u24 24),(R Z5096 u87 87),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2193,Z5957,Z2193,Z2193⟩,⟨Z3097,Z6778,Z3097,Z3097⟩⟩,⟨⟨(R u1 Z411 1),(R Z4032 u72 72),(R Z7660 u40 40),(R u1 Z411 1)⟩,⟨(R u12 Z1404 12),(R (R Z5427 u26 26) u87 87),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R u49 Z2514 49),Z6123,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3248 127),Z6873,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u15 Z630 15),(R Z4415 u26 26),(R Z7753 u40 40),(R u15 Z630 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5545 u26 26) u36 36),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u84 Z2693 84),Z6454,(R u84 Z2693 84),(R u84 Z2693 84)⟩,⟨Z3420,Z7024,Z3420,Z3420⟩⟩,⟨⟨(R u15 Z760 15),(R (R Z4801 u72 72) u87 87),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z1913,(R (R Z5716 u36 36) u96 96),Z1913,Z1913⟩,⟨(R u113 Z2952 113),(R Z6611 u108 108),(R u113 Z2952 113),(R u113 Z2952 113)⟩,⟨Z3615,Z7149,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3665,Z7333,(R u65 Z24 65)⟩,⟨Z934,(R (R Z4828 u36 36) u72 72),Z934,Z934⟩,⟨Z2004,(R (R Z5756 u36 36) u102 102),Z2004,Z2004⟩,⟨(R u106 Z3005 106),Z6662,(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R Z7598 u40 40),(R u65 Z227 65)⟩,⟨Z1283,Z5123,Z1283,Z1283⟩,⟨(R (R Z2263 u36 36) u42 42),(R Z6002 u40 40),(R (R Z2263 u36 36) u42 42),(R (R Z2263 u36 36) u42 42)⟩,⟨(R u63 Z3137 63),Z6818,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u12 Z460 12),Z4172,Z7689,(R u12 Z460 12)⟩,⟨Z1473,(R (R Z5462 u87 87) u96 96),Z1473,Z1473⟩,⟨(R u113 Z2540 113),Z6163,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z6925 u40 40),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R Z693 u46 46),(R Z4540 u96 96),(R Z7800 u40 40),(R Z693 u46 46)⟩,⟨(R Z1788 u36 36),(R (R Z5598 u36 36) u96 96),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2750,Z6497,Z2750,Z2750⟩,⟨Z3493,Z7072,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3704,(R Z7372 u108 108),(R u1 Z42 1)⟩,⟨(R u88 (R u84 Z1013 84) 88),(R (R Z4857 u72 72) u96 96),(R u88 (R u84 Z1013 84) 88),(R u88 (R u84 Z1013 84) 88)⟩,⟨(R (R (R Z2080 u72 72) u102 102) u120 120),(R Z5792 u102 102),(R (R (R Z2080 u72 72) u102 102) u120 120),(R (R (R Z2080 u72 72) u102 102) u120 120)⟩,⟨(R u63 Z3037 63),Z6711,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R Z271 u22 22),Z3880,Z7622,(R Z271 u22 22)⟩,⟨Z1337,(R Z5147 u96 96),Z1337,Z1337⟩,⟨(R u110 (R u106 Z2380 106) 110),Z6028,(R u110 (R u106 Z2380 106) 110),(R u110 (R u106 Z2380 106) 110)⟩,⟨Z3190,Z6836,Z3190,Z3190⟩⟩,⟨⟨(R u15 Z524 15),(R (R Z4334 u87 87) u102 102),Z7711,(R u15 Z524 15)⟩,⟨(R (R Z1522 u22 22) u26 26),(R Z5495 u87 87),(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u113 Z2573 113),Z6271,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3326,Z6984,Z3326,Z3326⟩⟩,⟨⟨(R u110 Z716 110),(R Z4618 u102 102),(R Z7830 u40 40),(R u110 Z716 110)⟩,⟨Z1817,Z5646,Z1817,Z1817⟩,⟨(R u63 (R u56 Z2815 56) 63),(R Z6549 u108 108),(R u63 (R u56 Z2815 56) 63),(R u63 (R u56 Z2815 56) 63)⟩,⟨Z3538,Z7109,Z3538,Z3538⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3756,Z7432,(R u1 Z100 1)⟩,⟨(R u88 (R u86 Z1105 86) 88),(R Z4892 u72 72),(R u88 (R u86 Z1105 86) 88),(R u88 (R u86 Z1105 86) 88)⟩,⟨(R u110 (R u106 Z2169 106) 110),Z5853,(R u110 (R u106 Z2169 106) 110),(R u110 (R u106 Z2169 106) 110)⟩,⟨Z3080,Z6738,Z3080,Z3080⟩⟩,⟨⟨(R u79 Z341 79),(R Z3998 u72 72),Z7644,(R u79 Z341 79)⟩,⟨Z1371,Z5171,Z1371,Z1371⟩,⟨Z2454,Z6090,Z2454,Z2454⟩,⟨(R u110 Z3222 110),(R Z6858 u108 108),(R u110 Z3222 110),(R u110 Z3222 110)⟩⟩,⟨⟨(R u12 Z579 12),(R (R Z4378 u26 26) u96 96),Z7739,(R u12 Z579 12)⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5528 u26 26),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2634 113),Z6411,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3380,(R Z7004 u108 108),Z3380,Z3380⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z4753 u72 72) u87 87),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z1871,(R Z5678 u102 102),Z1871,Z1871⟩,⟨(R u49 Z2914 49),(R Z6582 u108 108),(R u49 Z2914 49),(R u49 Z2914 49)⟩,⟨Z3579,Z7128,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u12 Z146 12),Z3797,(R Z7482 u108 108),(R u12 Z146 12)⟩,⟨Z1248,(R Z5101 u87 87),Z1248,Z1248⟩,⟨Z2210,Z5966,Z2210,Z2210⟩,⟨Z3108,Z6785,Z3108,Z3108⟩⟩,⟨⟨(R u1 Z421 1),(R Z4046 u72 72),Z7666,(R u1 Z421 1)⟩,⟨Z1424,(R (R Z5433 u36 36) u87 87),Z1424,Z1424⟩,⟨(R u49 Z2519 49),Z6131,(R u49 Z2519 49),(R u49 Z2519 49)⟩,⟨(R u127 Z3252 127),Z6881,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z646 79),(R Z4432 u36 36),Z7758,(R u79 Z646 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R (R Z5553 u26 26) u102 102),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6460,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3437,(R Z7030 u108 108),Z3437,Z3437⟩⟩,⟨⟨(R u15 (R u12 Z764 12) 15),(R (R Z4808 u72 72) u87 87),(R u15 (R u12 Z764 12) 15),(R u15 (R u12 Z764 12) 15)⟩,⟨(R Z1920 u102 102),(R (R Z5721 u96 96) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u113 Z2958 113),Z6623,(R u113 Z2958 113),(R u113 Z2958 113)⟩,⟨Z3619,(R (R Z7153 u40 40) u108 108),Z3619,Z3619⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3637,(R Z7164 u108 108),(R u1 Z8 1)⟩,⟨(R u79 Z788 79),(R (R Z4814 u26 26) u72 72),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1934,(R Z5731 u96 96),Z1934,Z1934⟩,⟨(R (R Z2988 u26 26) u42 42),(R (R Z6635 u40 40) u108 108),(R (R Z2988 u26 26) u42 42),(R (R Z2988 u26 26) u42 42)⟩⟩,⟨⟨(R (R Z189 u72 72) u76 76),Z3823,Z7578,(R (R Z189 u72 72) u76 76)⟩,⟨(R (R Z1260 u17 17) u26 26),(R (R Z5106 u26 26) u102 102),(R (R Z1260 u17 17) u26 26),(R (R Z1260 u17 17) u26 26)⟩,⟨Z2230,Z5983,Z2230,Z2230⟩,⟨Z3119,Z6806,Z3119,Z3119⟩⟩,⟨⟨(R u65 Z434 65),(R Z4136 u26 26),(R Z7672 u40 40),(R u65 Z434 65)⟩,⟨Z1452,(R (R Z5445 u87 87) u102 102),Z1452,Z1452⟩,⟨(R u113 Z2527 113),(R Z6142 u40 40),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),Z6889,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4468,Z7767,(R u79 Z658 79)⟩,⟨(R (R Z1736 u36 36) u42 42),(R Z5565 u26 26),(R (R Z1736 u36 36) u42 42),(R (R Z1736 u36 36) u42 42)⟩,⟨(R u49 Z2718 49),Z6471,(R u49 Z2718 49),(R u49 Z2718 49)⟩,⟨Z3456,Z7056,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3675,(R Z7346 u40 40),(R u65 Z30 65)⟩,⟨(R (R Z941 u17 17) u20 20),(R (R Z4839 u36 36) u72 72),(R (R Z941 u17 17) u20 20),(R (R Z941 u17 17) u20 20)⟩,⟨Z2015,(R Z5775 u36 36),Z2015,Z2015⟩,⟨(R u106 Z3010 106),(R Z6678 u108 108),(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u65 Z239 65),Z3863,(R Z7605 u40 40),(R u65 Z239 65)⟩,⟨Z1317,(R Z5129 u102 102),Z1317,Z1317⟩,⟨(R Z2318 u46 46),(R Z6009 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,⟨(R u127 Z3162 127),Z6823,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u106 Z495 106),Z4187,Z7695,(R u106 Z495 106)⟩,⟨Z1494,(R (R Z5471 u36 36) u87 87),Z1494,Z1494⟩,⟨(R u49 (R u18 Z2545 18) 49),Z6242,(R u49 (R u18 Z2545 18) 49),(R u49 (R u18 Z2545 18) 49)⟩,⟨(R u127 Z3293 127),(R Z6966 u108 108),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z702,(R Z4576 u36 36),(R Z7809 u108 108),Z702⟩,⟨Z1798,(R Z5606 u96 96),Z1798,Z1798⟩,⟨(R u56 Z2764 56),Z6535,(R u56 Z2764 56),(R u56 Z2764 56)⟩,⟨Z3501,Z7081,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3722,(R Z7382 u40 40),(R u65 Z63 65)⟩,⟨Z1023,(R (R Z4864 u36 36) u72 72),Z1023,Z1023⟩,⟨(R Z2104 u42 42),(R Z5806 u102 102),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u127 Z3056 127),Z6723,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z3885,Z7632,(R (R Z295 u72 72) u102 102)⟩,⟨Z1343,(R Z5155 u36 36),Z1343,Z1343⟩,⟨(R u110 Z2390 110),Z6050,(R u110 Z2390 110),(R u110 Z2390 110)⟩,⟨(R Z3201 u46 46),Z6842,(R Z3201 u46 46),(R Z3201 u46 46)⟩⟩,⟨⟨(R u79 Z555 79),(R Z4352 u87 87),Z7722,(R u79 Z555 79)⟩,⟨(R u86 Z1534 86),(R Z5508 u87 87),(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u49 Z2597 49),Z6286,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3341,Z6990,Z3341,Z3341⟩⟩,⟨⟨(R u15 Z730 15),Z4648,(R Z7846 u108 108),(R u15 Z730 15)⟩,⟨Z1851,(R Z5655 u96 96),Z1851,Z1851⟩,⟨(R u127 Z2849 127),Z6559,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3553,Z7115,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7446 u40 40),(R u65 Z115 65)⟩,⟨(R u88 (R u86 Z1117 86) 88),(R (R Z5088 u26 26) u87 87),(R u88 (R u86 Z1117 86) 88),(R u88 (R u86 Z1117 86) 88)⟩,⟨(R u110 (R u106 Z2180 106) 110),Z5865,(R u110 (R u106 Z2180 106) 110),(R u110 (R u106 Z2180 106) 110)⟩,⟨Z3087,(R Z6743 u108 108),Z3087,Z3087⟩⟩,⟨⟨(R Z375 u40 40),(R (R Z4008 u72 72) u96 96),Z7650,(R Z375 u40 40)⟩,⟨Z1389,Z5192,Z1389,Z1389⟩,⟨(R Z2479 u40 40),Z6099,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3235 63),(R (R Z6864 u40 40) u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u12 Z585 12),(R (R Z4387 u26 26) u102 102),Z7745,(R u12 Z585 12)⟩,⟨Z1629,(R (R Z5534 u26 26) u96 96),Z1629,Z1629⟩,⟨(R u56 Z2652 56),(R Z6430 u108 108),(R u56 Z2652 56),(R u56 Z2652 56)⟩,⟨Z3397,Z7013,Z3397,Z3397⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z4759 u72 72) u102 102),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z1892,Z5703,Z1892,Z1892⟩,⟨(R u49 Z2929 49),Z6595,(R u49 Z2929 49),(R u49 Z2929 49)⟩,⟨Z3594,Z7134,Z3594,Z3594⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3644,Z7171,(R u1 Z16 1)⟩,⟨(R u113 (R u65 Z857 65) 113),(R (R Z4818 u26 26) u72 72),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R (R Z1948 u40 40) u46 46),(R Z5742 u96 96),(R (R Z1948 u40 40) u46 46),(R (R Z1948 u40 40) u46 46)⟩,⟨(R u106 Z2994 106),(R Z6647 u40 40),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u1 Z201 1),Z3830,Z7589,(R u1 Z201 1)⟩,⟨Z1267,(R Z5111 u26 26),Z1267,Z1267⟩,⟨(R Z2238 u108 108),Z5990,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R Z3123 u108 108),Z6810,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4148 u96 96),Z7677,(R u65 Z446 65)⟩,⟨Z1456,(R Z5453 u87 87),Z1456,Z1456⟩,⟨(R u113 Z2531 113),Z6147,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3264,(R Z6894 u40 40),Z3264,Z3264⟩⟩,⟨⟨Z671,Z4496,(R Z7782 u108 108),Z671⟩,⟨(R u106 Z1758 106),(R Z5582 u26 26),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u113 Z2732 113),(R Z6476 u108 108),(R u113 Z2732 113),(R u113 Z2732 113)⟩,⟨Z3463,Z7060,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z35,Z3684,Z7356,Z35⟩,⟨(R Z969 u87 87),(R Z4847 u72 72),(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z2027,(R Z5781 u36 36),Z2027,Z2027⟩,⟨(R u63 Z3019 63),(R Z6683 u108 108),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z251,Z3873,Z7611,Z251⟩,⟨Z1324,(R (R Z5138 u36 36) u96 96),Z1324,Z1324⟩,⟨(R u110 Z2329 110),Z6018,(R u110 Z2329 110),(R u110 Z2329 110)⟩,⟨(R u127 Z3166 127),Z6828,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u106 Z505 106),(R Z4318 u87 87),(R Z7700 u108 108),(R u106 Z505 106)⟩,⟨Z1499,(R (R Z5476 u87 87) u102 102),Z1499,Z1499⟩,⟨(R u49 Z2549 49),Z6251,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3318,Z6974,Z3318,Z3318⟩⟩,⟨⟨(R u110 Z707 110),(R Z4598 u102 102),Z7816,(R u110 Z707 110)⟩,⟨Z1808,(R Z5615 u36 36),Z1808,Z1808⟩,⟨(R u86 Z2788 86),(R Z6541 u40 40),(R u86 Z2788 86),(R u86 Z2788 86)⟩,⟨Z3517,(R Z7100 u40 40),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3729,Z7413,(R u65 Z70 65)⟩,⟨(R (R Z1046 u17 17) u22 22),(R (R Z4872 u72 72) u102 102),(R (R Z1046 u17 17) u22 22),(R (R Z1046 u17 17) u22 22)⟩,⟨(R u106 Z2110 106),(R Z5813 u102 102),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u127 Z3063 127),Z6729,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z3939 u102 102),(R Z7636 u40 40),(R u15 Z308 15)⟩,⟨Z1351,(R Z5161 u102 102),Z1351,Z1351⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6070,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u110 Z3211 110),Z6847,(R u110 Z3211 110),(R u110 Z3211 110)⟩⟩,⟨⟨(R u12 Z567 12),(R Z4364 u87 87),Z7730,(R u12 Z567 12)⟩,⟨(R u86 Z1546 86),(R Z5516 u26 26),(R u86 Z1546 86),(R u86 Z1546 86)⟩,⟨(R u49 Z2610 49),Z6310,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3352,(R Z6994 u40 40),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z739 15),Z4692,(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z1860,(R Z5662 u96 96),Z1860,Z1860⟩,⟨(R u56 (R Z2880 u40 40) 56),Z6566,(R u56 (R Z2880 u40 40) 56),(R u56 (R Z2880 u40 40) 56)⟩,⟨Z3560,Z7119,Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7452,(R u65 Z126 65)⟩,⟨Z1141,(R (R Z5092 u36 36) u87 87),Z1141,Z1141⟩,⟨Z2189,Z5915,Z2189,Z2189⟩,⟨Z3094,Z6769,Z3094,Z3094⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4020 u72 72),(R Z7655 u108 108),(R (R Z379 u24 24) u40 40)⟩,⟨Z1394,(R (R (R Z5421 u26 26) u36 36) u87 87),Z1394,Z1394⟩,⟨(R u49 Z2509 49),Z6119,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3240 63),(R Z6869 u108 108),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩,⟨⟨(R u15 Z619 15),(R Z4404 u26 26),(R (R Z7749 u40 40) u108 108),(R u15 Z619 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5540 u26 26) u96 96),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u84 Z2683 84),Z6450,(R u84 Z2683 84),(R u84 Z2683 84)⟩,⟨Z3413,(R Z7019 u40 40),Z3413,Z3413⟩⟩,⟨⟨(R u79 Z757 79),(R Z4767 u72 72),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1897,(R (R Z5711 u36 36) u96 96),Z1897,Z1897⟩,⟨(R u113 Z2943 113),(R Z6603 u40 40),(R u113 Z2943 113),(R u113 Z2943 113)⟩,⟨Z3602,Z7142,Z3602,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3651,(R Z7327 u108 108),(R u65 Z21 65)⟩,⟨(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R Z4824 u26 26) u72 72),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26),(R (R (R u18 (R Z888 u17 17) 18) u20 20) u26 26)⟩,⟨Z1990,(R Z5749 u96 96),Z1990,Z1990⟩,⟨(R u106 Z3001 106),(R Z6652 u40 40),(R u106 Z3001 106),(R u106 Z3001 106)⟩⟩,⟨⟨(R u65 Z221 65),Z3847,Z7594,(R u65 Z221 65)⟩,⟨Z1277,(R Z5116 u96 96),Z1277,Z1277⟩,⟨(R u12 Z2249 12),Z5995,(R u12 Z2249 12),(R u12 Z2249 12)⟩,⟨(R u63 Z3127 63),Z6815,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u65 Z452 65),(R Z4156 u102 102),Z7685,(R u65 Z452 65)⟩,⟨Z1467,(R (R Z5458 u87 87) u96 96),Z1467,Z1467⟩,⟨(R u113 Z2536 113),(R Z6152 u108 108),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3268 63),Z6900,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z682,(R (R Z4519 u96 96) u102 102),(R Z7790 u108 108),Z682⟩,⟨Z1785,(R Z5589 u102 102),Z1785,Z1785⟩,⟨(R u113 Z2743 113),Z6490,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3488,Z7066,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3699,Z7361,(R u1 Z39 1)⟩,⟨(R u84 Z1004 84),(R (R Z4853 u72 72) u96 96),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z2077 u102 102) u120 120),(R Z5788 u36 36),(R (R Z2077 u102 102) u120 120),(R (R Z2077 u102 102) u120 120)⟩,⟨(R u63 Z3031 63),Z6703,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z262,Z3877,(R Z7617 u40 40),Z262⟩,⟨Z1333,(R Z5143 u96 96),Z1333,Z1333⟩,⟨(R u110 (R u106 Z2375 106) 110),Z6025,(R u110 (R u106 Z2375 106) 110),(R u110 (R u106 Z2375 106) 110)⟩,⟨Z3184,(R Z6832 u40 40),Z3184,Z3184⟩⟩,⟨⟨(R u15 (R u12 Z517 12) 15),(R (R Z4327 u87 87) u96 96),(R Z7707 u108 108),(R u15 (R u12 Z517 12) 15)⟩,⟨Z1510,(R Z5484 u87 87),Z1510,Z1510⟩,⟨(R u113 Z2569 113),Z6258,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3323,Z6981,Z3323,Z3323⟩⟩,⟨⟨(R u110 Z713 110),(R Z4608 u102 102),(R (R Z7824 u40 40) u108 108),(R u110 Z713 110)⟩,⟨Z1813,(R Z5624 u102 102),Z1813,Z1813⟩,⟨(R u63 (R u56 Z2808 56) 63),Z6546,(R u63 (R u56 Z2808 56) 63),(R u63 (R u56 Z2808 56) 63)⟩,⟨Z3524,Z7106,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3738,(R Z7427 u40 40),(R u1 Z90 1)⟩,⟨(R u86 Z1059 86),(R Z4879 u72 72),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2135,Z5828,Z2135,Z2135⟩,⟨Z3074,Z6735,Z3074,Z3074⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z3992 u72 72) u87 87),Z7641,(R u15 Z317 15)⟩,⟨Z1364,Z5167,Z1364,Z1364⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z6081 u108 108),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u110 Z3217 110),Z6855,(R u110 Z3217 110),(R u110 Z3217 110)⟩⟩,⟨⟨(R u12 Z574 12),(R Z4371 u26 26),Z7735,(R u12 Z574 12)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R (R Z5521 u26 26) u96 96),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),Z6407,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3373,Z6999,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z744 79),Z4716,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R Z1868 u108 108),(R Z5674 u102 102),(R Z1868 u108 108),(R Z1868 u108 108)⟩,⟨(R u56 (R (R Z2884 u24 24) u40 40) 56),(R Z6575 u40 40),(R u56 (R (R Z2884 u24 24) u40 40) 56),(R u56 (R (R Z2884 u24 24) u40 40) 56)⟩,⟨Z3575,(R Z7123 u108 108),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3774,(R Z7474 u108 108),(R u65 Z130 65)⟩,⟨(R Z1154 u24 24),(R Z5097 u87 87),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2197,Z5958,Z2197,Z2197⟩,⟨Z3099,Z6781,Z3099,Z3099⟩⟩,⟨⟨(R u1 Z414 1),(R Z4034 u72 72),(R Z7662 u108 108),(R u1 Z414 1)⟩,⟨(R u12 Z1413 12),(R (R Z5429 u26 26) u87 87),(R u12 Z1413 12),(R u12 Z1413 12)⟩,⟨(R u49 Z2515 49),Z6124,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3249 127),(R Z6875 u108 108),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4418 u26 26),(R Z7754 u108 108),(R u15 Z634 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z5547 u26 26) u36 36),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R Z2694 u120 120),Z6455,(R Z2694 u120 120),(R Z2694 u120 120)⟩,⟨Z3432,Z7025,Z3432,Z3432⟩⟩,⟨⟨(R u15 Z761 15),(R (R (R Z4802 u72 72) u87 87) u96 96),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z1917,(R (R Z5717 u96 96) u102 102),Z1917,Z1917⟩,⟨(R u113 Z2953 113),Z6618,(R u113 Z2953 113),(R u113 Z2953 113)⟩,⟨Z3616,Z7150,Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3668,(R Z7338 u108 108),(R u65 Z25 65)⟩,⟨Z935,(R (R Z4829 u72 72) u102 102),Z935,Z935⟩,⟨Z2006,(R (R Z5757 u36 36) u102 102),Z2006,Z2006⟩,⟨Z3006,Z6663,Z3006,Z3006⟩⟩,⟨⟨(R u65 Z232 65),Z3858,Z7599,(R u65 Z232 65)⟩,⟨Z1285,Z5125,Z1285,Z1285⟩,⟨Z2295,(R Z6003 u40 40),Z2295,Z2295⟩,⟨(R u63 Z3140 63),Z6819,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u12 Z470 12),Z4174,(R Z7690 u40 40),(R u12 Z470 12)⟩,⟨Z1478,(R (R Z5463 u87 87) u96 96),Z1478,Z1478⟩,⟨Z2541,Z6166,Z2541,Z2541⟩,⟨(R u63 (R u56 Z3272 56) 63),(R Z6927 u108 108),(R u63 (R u56 Z3272 56) 63),(R u63 (R u56 Z3272 56) 63)⟩⟩,⟨⟨(R Z694 u46 46),(R Z4548 u96 96),(R Z7801 u40 40),(R Z694 u46 46)⟩,⟨(R Z1789 u36 36),(R (R Z5599 u96 96) u102 102),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2753,(R Z6514 u108 108),Z2753,Z2753⟩,⟨Z3495,(R Z7075 u40 40),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3706,Z7376,(R u18 (R u1 Z43 1) 18)⟩,⟨(R u88 (R u84 Z1014 84) 88),(R (R Z4858 u72 72) u96 96),(R u88 (R u84 Z1014 84) 88),(R u88 (R u84 Z1014 84) 88)⟩,⟨(R (R Z2081 u72 72) u120 120),(R Z5794 u102 102),(R (R Z2081 u72 72) u120 120),(R (R Z2081 u72 72) u120 120)⟩,⟨(R u127 Z3045 127),Z6713,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R Z272 u22 22),Z3881,(R Z7624 u108 108),(R Z272 u22 22)⟩,⟨(R Z1338 u82 82),(R (R Z5148 u36 36) u102 102),(R Z1338 u82 82),(R Z1338 u82 82)⟩,⟨(R u110 (R u106 Z2381 106) 110),Z6030,(R u110 (R u106 Z2381 106) 110),(R u110 (R u106 Z2381 106) 110)⟩,⟨Z3195,Z6838,Z3195,Z3195⟩⟩,⟨⟨(R u15 Z530 15),(R (R Z4336 u87 87) u102 102),(R (R Z7713 u40 40) u108 108),(R u15 Z530 15)⟩,⟨(R (R Z1525 u22 22) u26 26),(R Z5497 u87 87),(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u113 Z2575 113),(R Z6274 u108 108),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3327,(R Z6985 u40 40),Z3327,Z3327⟩⟩,⟨⟨(R u110 Z717 110),(R Z4620 u102 102),(R Z7831 u40 40),(R u110 Z717 110)⟩,⟨Z1845,Z5648,Z1845,Z1845⟩,⟨(R u63 Z2820 63),(R Z6550 u108 108),(R u63 Z2820 63),(R u63 Z2820 63)⟩,⟨Z3539,Z7110,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3758,Z7434,(R u1 Z101 1)⟩,⟨(R u88 (R u86 Z1106 86) 88),(R Z4894 u72 72),(R u88 (R u86 Z1106 86) 88),(R u88 (R u86 Z1106 86) 88)⟩,⟨(R u106 Z2170 106),Z5855,(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨Z3082,Z6739,Z3082,Z3082⟩⟩,⟨⟨(R u79 Z344 79),(R Z4000 u72 72),(R Z7645 u40 40),(R u79 Z344 79)⟩,⟨Z1381,Z5179,Z1381,Z1381⟩,⟨(R (R Z2475 u40 40) u46 46),Z6091,(R (R Z2475 u40 40) u46 46),(R (R Z2475 u40 40) u46 46)⟩,⟨(R u110 Z3223 110),Z6860,(R u110 Z3223 110),(R u110 Z3223 110)⟩⟩,⟨⟨(R u12 Z580 12),(R (R Z4379 u26 26) u96 96),Z7740,(R u12 Z580 12)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5530 u26 26),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2635 113),Z6412,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3392,Z7007,Z3392,Z3392⟩⟩,⟨⟨(R u79 Z748 79),(R (R Z4754 u26 26) u72 72),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z1873,(R Z5679 u102 102),Z1873,Z1873⟩,⟨(R u49 Z2917 49),(R Z6583 u108 108),(R u49 Z2917 49),(R u49 Z2917 49)⟩,⟨Z3585,Z7129,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u12 Z152 12),Z3800,Z7567,(R u12 Z152 12)⟩,⟨Z1254,(R Z5102 u26 26),Z1254,Z1254⟩,⟨Z2211,Z5968,Z2211,Z2211⟩,⟨Z3110,Z6787,Z3110,Z3110⟩⟩,⟨⟨(R u1 Z423 1),(R Z4047 u72 72),(R Z7667 u40 40),(R u1 Z423 1)⟩,⟨(R u84 Z1429 84),(R Z5439 u87 87),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u49 Z2521 49),Z6132,(R u49 Z2521 49),(R u49 Z2521 49)⟩,⟨(R u127 Z3253 127),Z6882,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4434 u102 102),(R Z7760 u108 108),(R u79 Z647 79)⟩,⟨Z1712,(R (R Z5554 u26 26) u102 102),Z1712,Z1712⟩,⟨(R u49 Z2707 49),Z6463,(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3445,Z7034,Z3445,Z3445⟩⟩,⟨⟨(R u15 (R u12 Z765 12) 15),(R (R Z4809 u72 72) u87 87),(R u15 (R u12 Z765 12) 15),(R u15 (R u12 Z765 12) 15)⟩,⟨(R Z1922 u102 102),(R (R Z5723 u96 96) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2965,Z6627,Z2965,Z2965⟩,⟨Z3620,(R Z7155 u40 40),Z3620,Z3620⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35023 ok35023)
