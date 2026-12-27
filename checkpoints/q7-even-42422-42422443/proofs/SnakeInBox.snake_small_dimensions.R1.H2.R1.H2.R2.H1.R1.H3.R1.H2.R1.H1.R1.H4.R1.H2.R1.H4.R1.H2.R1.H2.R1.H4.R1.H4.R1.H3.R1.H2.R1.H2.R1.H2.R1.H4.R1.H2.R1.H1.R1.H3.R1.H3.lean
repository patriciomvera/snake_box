import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1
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
private def s27300 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1080959579020197934) (lf 57349) (lf 57349)) (node (lf 11745452171) (lf 117654187327546) (lf 11745452171) (lf 11745452171)) (node (lf 138003407855819) (lf 1099000917913403462) (lf 138003407855819) (lf 138003407855819)) (node (lf 14020102025499227619436) (lf 11408965674) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 10403029131) (lf 131954482479200) (lf 10403029131) (lf 10403029131)) (node (lf 516155) (lf 1117024657305698416) (lf 516155) (lf 516155)) (node (lf 7852564549) (lf 120955406614536) (lf 7852564549) (lf 7852564549)) (node (lf 3473693) (lf 909824986230226994) (lf 3473693) (lf 3473693))) (node (node (lf 5838921751) (lf 95665833492508) (lf 5838921751) (lf 5838921751)) (node (lf 1663117) (lf 118753631862804) (lf 1663117) (lf 1663117)) (node (lf 68727060930667) (lf 8707809035685718540300) (lf 68727060930667) (lf 68727060930667)) (node (lf 3195219) (lf 8707854105766852788298) (lf 3195219) (lf 3195219))) (node (node (lf 1335331) (lf 927833890537193512) (lf 1335331) (lf 1335331)) (node (lf 48933972254741) (lf 13289119814) (lf 48933972254741) (lf 48933972254741)) (node (lf 112434676557187077582389332) (lf 107763145932836) (lf 112434676557187077582389332) (lf 112434676557187077582389332)) (lf 3506557))) (node (node (node (lf 1335443) (lf 116561319460922) (lf 1335443) (lf 1335443)) (node (lf 11142328850567594819598) (lf 1080981565829988416) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 68725987057749) (lf 1062964968028889170) (lf 68725987057749) (lf 68725987057749)) (node (lf 2105535) (lf 127555295051826) (lf 2105535) (lf 2105535))) (node (node (lf 1155211) (lf 756683906530738192) (lf 1155211) (lf 1155211)) (node (lf 1613893) (lf 972852292678778888) (lf 1613893) (lf 1613893)) (node (lf 16040927463) (lf 8117513223126915891208) (lf 16040927463) (lf 16040927463)) (node (lf 3260715) (lf 945863679390810168) (lf 3260715) (lf 3260715))) (node (node (lf 118757994446984) (lf 981901273039798300) (lf 118757994446984) (lf 118757994446984)) (node (lf 13893198023) (lf 1004410480049553444) (lf 13893198023) (lf 13893198023)) (node (lf 7584211023) (lf 11945787412) (lf 7584211023) (lf 7584211023)) (lf 3244381)) (node (node (lf 11342749829) (lf 7896026214343152943150) (lf 11342749829) (lf 11342749829)) (node (lf 990910679573217476) (lf 16376127604) (lf 990910679573217476) (lf 990910679573217476)) (node (lf 8121147495) (lf 945846087204667428) (lf 8121147495) (lf 8121147495)) (lf 954870333050617872))) (node (node (node (lf 13221601413) (lf 6442975267) (lf 13221601413) (lf 13221601413)) (node (lf 1466533) (lf 963883576398102606) (lf 1466533) (lf 1466533)) (node (lf 12986944728738600517664) (lf 6051162634893771505672) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 8658034785) (lf 120959433146436) (lf 8658034785) (lf 8658034785))) (node (node (lf 13892706439) (lf 9150404794865009737744) (lf 13892706439) (lf 13892706439)) (node (lf 8486466157489704943750) (lf 1004411577950584844) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7584161833) (lf 8707601870102859120652) (lf 7584161833) (lf 7584161833)) (node (lf 3375425) (lf 1044950569250865208) (lf 3375425) (lf 3375425))) (node (node (lf 270351) (lf 131949717749788) (lf 270351) (lf 270351)) (node (lf 63228026216531) (lf 1062972118612672548) (lf 63228026216531) (lf 63228026216531)) (node (lf 70926084186217) (lf 127550328602644) (lf 70926084186217) (lf 70926084186217)) (lf 3342691)) (node (node (lf 127005338427527) (lf 981880384600621102) (lf 127005338427527) (lf 127005338427527)) (node (lf 135804116066455) (lf 108858027065400) (lf 135804116066455) (lf 135804116066455)) (node (lf 9150697582724241866934) (lf 9002920925262728740900) (lf 9150697582724241866934) (lf 9150697582724241866934)) (lf 131952334995484))) (node (node (node (lf 1122313) (lf 1117005970372755534) (lf 1122313) (lf 1122313)) (node (lf 1107989974220161174) (lf 1117009264142909524) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1990887) (lf 7231862342004387381256) (lf 1990887) (lf 1990887)) (node (lf 3178765) (lf 134153975529546) (lf 3178765) (lf 3178765))) (node (node (lf 5570207763) (lf 92363272028188) (lf 5570207763) (lf 5570207763)) (node (lf 1663051) (lf 122606686879764) (lf 1663051) (lf 1663051)) (node (lf 1925227) (lf 129751768203276) (lf 1925227) (lf 1925227)) (node (lf 3408201) (lf 8117513256112264724548) (lf 3408201) (lf 3408201))) (node (node (lf 1564827) (lf 954855485616898088) (lf 1564827) (lf 1564827)) (node (lf 8929206034056095482002) (lf 1062940778773078054) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7718199347) (lf 1098993765584617492) (lf 7718199347) (lf 7718199347)) (lf 3309941)) (node (node (lf 57728185999369) (lf 8855392018564662329398) (lf 57728185999369) (lf 57728185999369)) (node (lf 136903762043093) (lf 1004418178778546244) (lf 136903762043093) (lf 136903762043093)) (node (lf 9445854497302812360920) (lf 118758396592166) (lf 9445854497302812360920) (lf 9445854497302812360920)) (lf 107213658783784)))) (node (node (node (node (lf 155659) (lf 107214061666350) (lf 155659) (lf 155659)) (node (lf 1400997) (lf 981897974504865856) (lf 1400997) (lf 1400997)) (node (lf 9224371956933029675210) (lf 1004421477716131914) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056879) (lf 8117369126630537445418) (lf 1056879) (lf 1056879))) (node (node (lf 13624369291) (lf 13087244384) (lf 13624369291) (lf 13624369291)) (node (lf 1564847) (lf 1004392885984198664) (lf 1564847) (lf 1564847)) (node (lf 16443580645) (lf 7305712368694143107080) (lf 16443580645) (lf 16443580645)) (node (lf 3490079) (lf 1044932977064607794) (lf 3490079) (lf 3490079))) (node (node (lf 1761431) (lf 1116992771199516700) (lf 1761431) (lf 1761431)) (node (lf 14832722061) (lf 127550328922132) (lf 14832722061) (lf 14832722061)) (node (lf 1639378441600868458) (lf 90163711868948) (lf 1639378441600868458) (lf 1639378441600868458)) (node (lf 3342675) (lf 9003002015344788996178) (lf 3342675) (lf 3342675))) (node (node (lf 417827) (lf 9150539916047970631720) (lf 417827) (lf 417827)) (node (lf 64327672045589) (lf 13556768842) (lf 64327672045589) (lf 64327672045589)) (node (lf 13724936101522781798484) (lf 118758262374436) (lf 13724936101522781798484) (lf 13724936101522781798484)) (lf 3441023))) (node (node (node (lf 1409359877) (lf 131954482479162) (lf 1409359877) (lf 1409359877)) (node (lf 855780147877691534) (lf 1080983764853276736) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 12839492374438441861204) (lf 1004423677678944344) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 2023663) (lf 13288128568) (lf 2023663) (lf 2023663))) (node (node (lf 1140973579) (lf 756683908678221840) (lf 1140973579) (lf 1140973579)) (node (lf 15369674949) (lf 1099000913752653832) (lf 15369674949) (lf 15369674949)) (node (lf 16040911047) (lf 8707854069482969071624) (lf 16040911047) (lf 16040911047)) (node (lf 3506479) (lf 1098986069003108408) (lf 3506479) (lf 3506479))) (node (node (lf 3959660571) (lf 116556554731548) (lf 3959660571) (lf 3959660571)) (node (lf 13893165199) (lf 909832139095752740) (lf 13893165199) (lf 13893165199)) (node (lf 16175194347) (lf 13556596756) (lf 16175194347) (lf 16175194347)) (lf 3318163)) (node (node (lf 30239724216359) (lf 954858784151830574) (lf 30239724216359) (lf 30239724216359)) (node (lf 1098999269854716100) (lf 882803389875388466) (lf 1098999269854716100) (lf 1098999269854716100)) (node (lf 7986896951) (lf 1062939679261130788) (lf 7986896951) (lf 7986896951)) (lf 107212048400400))) (node (node (node (lf 2617319431) (lf 131948912050211) (lf 2617319431) (lf 2617319431)) (node (lf 16376021156) (lf 113258019946574) (lf 16376021156) (lf 16376021156)) (node (lf 843877) (lf 7748263089678137262088) (lf 843877) (lf 843877)) (node (lf 8657838145) (lf 111063962566726) (lf 8657838145) (lf 8657838145))) (node (node (lf 10035172900632860393480) (lf 963849490866372624) (lf 10035172900632860393480) (lf 10035172900632860393480)) (node (lf 7047159879) (lf 1004418175020449804) (lf 7047159879) (lf 7047159879)) (node (lf 132506789404841) (lf 6567788564747913576460) (lf 132506789404841) (lf 132506789404841)) (node (lf 3506497) (lf 1044956066809086008) (lf 3506497) (lf 3506497))) (node (node (lf 778267) (lf 7822203205952626606120) (lf 778267) (lf 778267)) (node (lf 102157552558725185994768402) (lf 122606687027238) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1657395039200723048) (lf 945863679390810132) (lf 1657395039200723048) (lf 1657395039200723048)) (lf 3260781)) (node (node (lf 8486322021408760414342) (lf 1080959576402952238) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 9076798002144061472918) (lf 122609640030264) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 66528305946681) (lf 8560262117887677497380) (lf 66528305946681) (lf 66528305946681)) (lf 819747502097350696))) (node (node (node (lf 2751602697) (lf 116554675683395) (lf 2751602697) (lf 2751602697)) (node (lf 66524816023607) (lf 1080981565830070358) (lf 66524816023607) (lf 66524816023607)) (node (lf 1990851) (lf 9002749773083725561864) (lf 1990851) (lf 1990851)) (node (lf 3326221) (lf 129756465823826) (lf 3326221) (lf 3326221))) (node (node (lf 12013756563) (lf 92365419511836) (lf 12013756563) (lf 12013756563)) (node (lf 12175328519691862294538) (lf 1826836) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 7315742763) (lf 990868890009927692) (lf 7315742763) (lf 7315742763)) (node (lf 3539273) (lf 8560262135479863541828) (lf 3539273) (lf 3539273))) (node (node (lf 1826967) (lf 1116985074618155048) (lf 1826967) (lf 1826967)) (node (lf 64327403610195) (lf 11409285162) (lf 64327403610195) (lf 64327403610195)) (node (lf 16443662515) (lf 1062970465587003412) (lf 16443662515) (lf 16443662515)) (lf 3424633)) (node (node (lf 128104447402149) (lf 981884780768084022) (lf 128104447402149) (lf 128104447402149)) (node (lf 136354006221012) (lf 1044942872669577284) (lf 136354006221012) (lf 136354006221012)) (node (lf 1153058410315186392) (lf 134151559610406) (lf 1153058410315186392) (lf 1153058410315186392)) (lf 95668450836526)))) (node (node (node (node (lf 1138821) (lf 107214598045750) (lf 1138821) (lf 1138821)) (node (lf 1941675) (lf 113258019799104) (lf 1941675) (lf 1941675)) (node (lf 9224371956382669815962) (lf 1062960569982378058) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1007711) (lf 8117513241818613563434) (lf 1007711) (lf 1007711))) (node (node (lf 15944059559947) (lf 136352529088632) (lf 15944059559947) (lf 15944059559947)) (node (lf 565315) (lf 9127583752) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 882780298319167496) (lf 16443547845) (lf 16443547845)) (node (lf 3260709) (lf 8560181060790966075442) (lf 3260709) (lf 3260709))) (node (node (lf 14429642887) (lf 119852807749660) (lf 14429642887) (lf 14429642887)) (node (lf 1941725) (lf 1004393987374891044) (lf 1941725) (lf 1941725)) (node (lf 16175177963) (lf 990882084149297172) (lf 16175177963) (lf 16175177963)) (node (lf 3473751) (lf 9003056064037875679324) (lf 3473751) (lf 3473751))) (node (node (lf 1466531) (lf 981877084186689576) (lf 1466531) (lf 1466531)) (node (lf 119311307530437) (lf 14765514844) (lf 119311307530437) (lf 119311307530437)) (node (lf 16443662549) (lf 134151425392676) (lf 16443662549) (lf 16443662549)) (lf 10939293760))) (node (node (node (lf 2483134469) (lf 113262784528448) (lf 2483134469) (lf 2483134469)) (node (lf 8781505959233624260750) (lf 136347495694400) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 794719) (lf 1044956066809110620) (lf 794719) (lf 794719)) (node (lf 1958079) (lf 14764703800) (lf 1958079) (lf 1958079))) (node (node (lf 5301723147) (lf 783705504295010320) (lf 5301723147) (lf 5301723147)) (node (lf 5839118407) (lf 1004393985764278284) (lf 5839118407) (lf 5839118407)) (node (lf 15503777959) (lf 882782497342128140) (lf 15503777959) (lf 15503777959)) (node (lf 3309875) (lf 1044943972181000248) (lf 3309875) (lf 3309875))) (node (node (lf 14698111115) (lf 119853210615836) (lf 14698111115) (lf 14698111115)) (node (lf 1695889) (lf 945846088077295652) (lf 1695889) (lf 1695889)) (node (lf 16040943823) (lf 15570108436) (lf 16040943823) (lf 16040943823)) (lf 3473761)) (node (node (lf 88859811120685952352403462) (lf 1116988373153087534) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 103367511432038939215052822) (lf 990896933328093234) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 16712130791) (lf 8560172045895129923620) (lf 16712130791) (lf 16712130791)) (lf 100066497314844))) (node (node (node (lf 11208302727) (lf 136350381572160) (lf 11208302727) (lf 11208302727)) (node (lf 65424767508519) (lf 981901273442500692) (lf 65424767508519) (lf 65424767508519)) (node (lf 942187) (lf 738665108095533064) (lf 942187) (lf 942187)) (node (lf 3187075) (lf 127556637229126) (lf 3187075) (lf 3187075))) (node (node (lf 1224996691971768328) (lf 1116971880478670864) (lf 1224996691971768328) (lf 1224996691971768328)) (node (lf 5973254153) (lf 1062954524816015372) (lf 5973254153) (lf 5973254153)) (node (lf 136904835899561) (lf 9395699724) (lf 136904835899561) (lf 136904835899561)) (node (lf 3227973) (lf 1099005860212703288) (lf 3227973) (lf 3227973))) (node (node (lf 86441664369572614215221262) (lf 819747495453573160) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 118211795902611) (lf 1004413778718703654) (lf 118211795902611) (lf 118211795902611)) (node (lf 16175177961) (lf 1062957271447273492) (lf 16175177961) (lf 16175177961)) (lf 3408241)) (node (node (lf 22542605918217) (lf 954863182198341686) (lf 22542605918217) (lf 22542605918217)) (node (lf 5973401685) (lf 127550328922168) (lf 5973401685) (lf 5973401685)) (node (lf 113643749955258445145505848) (lf 8707908128071660404772) (lf 113643749955258445145505848) (lf 113643749955258445145505848)) (lf 92363473551400))) (node (node (node (lf 11342520453) (lf 116561319788628) (lf 11342520453) (lf 11342520453)) (node (lf 1405189058262908968) (lf 1080983764853325914) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 1876069) (lf 8560036922513145774088) (lf 1876069) (lf 1876069)) (node (lf 3490065) (lf 129756868477016) (lf 3490065) (lf 3490065))) (node (node (lf 46731190509587) (lf 95661404307484) (lf 46731190509587) (lf 46731190509587)) (node (lf 13893197963) (lf 107758515421204) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 7969876222341210996748) (lf 15906726059) (lf 15906726059)) (node (lf 3260747) (lf 8707908145663846449220) (lf 3260747) (lf 3260747))) (node (node (lf 1318945) (lf 963862685005905960) (lf 1318945) (lf 1318945)) (node (lf 51132995624981) (lf 1062972119015325738) (lf 51132995624981) (lf 51132995624981)) (node (lf 16846315699) (lf 7453232293481722200100) (lf 16846315699) (lf 16846315699)) (lf 3539321)) (node (node (lf 127554691580068) (lf 116553870213178) (lf 127554691580068) (lf 127554691580068)) (node (lf 104575551798932480008470554) (lf 909835982755938374) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 8389615675) (lf 909818389160460326) (lf 8389615675) (lf 8389615675)) (lf 107214061174830)))) (node (node (node (node (lf 1204359) (lf 107214598537270) (lf 1204359) (lf 1204359)) (node (lf 129753781928076) (lf 1080980466318344256) (lf 129753781928076) (lf 129753781928076)) (node (lf 53332555816989) (lf 990907379560972370) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105595) (lf 111062620389426) (lf 2105595) (lf 2105595))) (node (node (lf 1206980094170578948) (lf 79171279880208) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1614019) (lf 1004411577682149384) (lf 1614019) (lf 1614019)) (node (lf 7047274567) (lf 8117450172732132589576) (lf 7047274567) (lf 7047274567)) (node (lf 3326247) (lf 8117540267814424346674) (lf 3326247) (lf 3326247))) (node (node (lf 10738647176) (lf 8322023452) (lf 10738647176) (lf 10738647176)) (node (lf 1062970471896088716) (lf 1004400584444756004) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 1941733) (lf 882796790993436692) (lf 1941733) (lf 1941733)) (lf 3440987)) (node (node (lf 10773348921001831055364) (lf 92367299018792) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 121510599237829) (lf 15571083368) (lf 121510599237829) (lf 121510599237829)) (node (lf 16443547861) (lf 8560090981101837107236) (lf 16443547861) (lf 16443547861)) (lf 79169132453904))) (node (node (node (lf 4630814725) (lf 117660831105088) (lf 4630814725) (lf 4630814725)) (node (lf 12282388627) (lf 136347764326464) (lf 12282388627) (lf 12282388627)) (node (lf 1827035) (lf 1062977062656868447) (lf 1827035) (lf 1827035)) (node (lf 8658067569) (lf 108864805060676) (lf 8658067569) (lf 8658067569))) (node (node (lf 11745239183) (lf 783705508321542160) (lf 11745239183) (lf 11745239183)) (node (lf 1035945575865442498) (lf 122604942196748) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 62129454227497) (lf 738667308461096972) (lf 62129454227497) (lf 62129454227497)) (node (lf 3391803) (lf 1062960569982206008) (lf 3391803) (lf 3391803))) (node (node (lf 10477894764999764770828) (lf 131948912312348) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 1728595) (lf 990882084351082532) (lf 1728595) (lf 1728595)) (node (lf 16040714415) (lf 108856349229076) (lf 16040714415) (lf 16040714415)) (lf 3162467)) (node (node (lf 100616656707719) (lf 954858786836348974) (lf 100616656707719) (lf 100616656707719)) (node (lf 135804250415303) (lf 1062972119552196658) (lf 135804250415303) (lf 135804250415303)) (node (lf 16577880247) (lf 8707755005684329529380) (lf 16577880247) (lf 16577880247)) (lf 116561319460892))) (node (node (node (lf 11208417415) (lf 13087244352) (lf 11208417415) (lf 11208417415)) (node (lf 65424633159703) (lf 1117009263874277460) (lf 65424633159703) (lf 65424633159703)) (node (lf 1990885) (lf 990866690986377224) (lf 1990885) (lf 1990885)) (node (lf 3285391) (lf 118760812511306) (lf 3285391) (lf 3285391))) (node (node (lf 720655664502898824) (lf 9150539902853831098384) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 1477229060987322376) (lf 1099000914021089292) (lf 1477229060987322376) (lf 1477229060987322376)) (node (lf 1080992019110461608) (lf 115458116829196) (lf 1080992019110461608) (lf 1080992019110461608)) (node (lf 3162439) (lf 9002902928456405270596) (lf 3162439) (lf 3162439))) (node (node (lf 1564833) (lf 8855256902879259574312) (lf 1564833) (lf 1564833)) (node (lf 8929206034056162730178) (lf 1004421475300212774) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 7986913395) (lf 1044943972181000212) (lf 7986913395) (lf 7986913395)) (lf 3506545)) (node (node (lf 57727112241161) (lf 100063880151094) (lf 57727112241161) (lf 57727112241161)) (node (lf 6510288981) (lf 891820484734795844) (lf 6510288981) (lf 6510288981)) (node (lf 141303956283625) (lf 97867675353126) (lf 141303956283625) (lf 141303956283625)) (lf 954855490918711336))) (node (node (node (lf 2885787659) (lf 1117010368419266646) (lf 2885787659) (lf 2885787659)) (node (lf 11585104751532957909034) (lf 1117012562677792858) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 7047258149) (lf 108860778528776) (lf 7047258149) (lf 7047258149)) (node (lf 3277077) (lf 134155183489116) (lf 3277077) (lf 3277077))) (node (node (lf 1243039678052057092) (lf 981880382318559260) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8634058124478159274122) (lf 111057050353684) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16846250155) (lf 7748542315054057996300) (lf 16846250155) (lf 16846250155)) (node (lf 3440975) (lf 8117540278809540624454) (lf 3440975) (lf 3440975))) (node (node (lf 4362346513) (lf 1116985074618204200) (lf 4362346513) (lf 4362346513)) (node (lf 51133264076869) (lf 1826872) (lf 51133264076869) (lf 51133264076869)) (node (lf 66528306159701) (lf 93469494558756) (lf 66528306159701) (lf 66528306159701)) (lf 3391869)) (node (node (lf 1400875) (lf 131948912050234) (lf 1400875) (lf 1400875)) (node (lf 138003542139091) (lf 990900776048754758) (lf 138003542139091) (lf 138003542139091)) (node (lf 138004951548122) (lf 8707773021182350671910) (lf 138004951548122) (lf 138004951548122)) (lf 95668451147822))))) (node (node (node (node (node (lf 90117) (lf 1080959575597277230) (lf 90117) (lf 90117)) (node (lf 15772016811) (lf 136347495694394) (lf 15772016811) (lf 15772016811)) (node (lf 120410684874907) (lf 945866985240674378) (lf 120410684874907) (lf 120410684874907)) (node (lf 14020102025499227619420) (lf 108863060230186) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 11476787339) (lf 136350381572192) (lf 11476787339) (lf 11476787339)) (node (lf 516151) (lf 74773166194696) (lf 516151) (lf 516151)) (node (lf 7852564517) (lf 127552476479496) (lf 7852564517) (lf 7852564517)) (node (lf 3490077) (lf 945853783786061874) (lf 3490077) (lf 3490077))) (node (node (lf 1237139) (lf 100059853537308) (lf 1237139) (lf 1237139)) (node (lf 14832722117) (lf 120959097602068) (lf 14832722117) (lf 14832722117)) (node (lf 68727060930661) (lf 8560262104693537964044) (lf 68727060930661) (lf 68727060930661)) (node (lf 3227987) (lf 8117540285406610391122) (lf 3227987) (lf 3227987))) (node (node (lf 303139) (lf 7896161319033439420456) (lf 303139) (lf 303139)) (node (lf 64327403610133) (lf 13288333382) (lf 64327403610133) (lf 64327403610133)) (node (lf 13724936103172250681444) (lf 108862657576996) (lf 13724936103172250681444) (lf 13724936103172250681444)) (lf 3539325))) (node (node (node (lf 7158066364012550996100) (lf 117660831105082) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 96218744414351) (lf 1117010363385823296) (lf 96218744414351) (lf 96218744414351)) (node (lf 53332555767837) (lf 1062972121699680338) (lf 53332555767837) (lf 53332555767837)) (node (lf 2056439) (lf 129754318340146) (lf 2056439) (lf 2056439))) (node (node (lf 1187981) (lf 7600815242275805528080) (lf 1187981) (lf 1187981)) (node (lf 6778691653) (lf 990866691188293640) (lf 6778691653) (lf 6778691653)) (node (lf 16577798375) (lf 8707809033486695284744) (lf 16577798375) (lf 16577798375)) (node (lf 3309867) (lf 972885277557686328) (lf 3309867) (lf 3309867))) (node (node (lf 14496825480) (lf 116554675683356) (lf 14496825480) (lf 14496825480)) (node (lf 16040714443) (lf 891802892548751396) (lf 16040714443) (lf 16040714443)) (node (lf 7584210991) (lf 458772) (lf 7584210991) (lf 7584210991)) (lf 3277149)) (node (node (lf 1351813) (lf 95661807058990) (lf 1351813) (lf 1351813)) (node (lf 1098999269854716114) (lf 16375513183) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 8121147479) (lf 972867685371543588) (lf 8121147479) (lf 8121147479)) (lf 89619862126608))) (node (node (node (lf 13221798021) (lf 10939531328) (lf 13221798021) (lf 13221798021)) (node (lf 2007219) (lf 981897974907617358) (lf 2007219) (lf 2007219)) (node (lf 106390194929471084095537184) (lf 76974940848136) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 8658034753) (lf 127556503011396) (lf 8658034753) (lf 8658034753))) (node (node (lf 13892968591) (lf 79169132642320) (lf 13892968591) (lf 13892968591)) (node (lf 5973270597) (lf 909804096918732812) (lf 5973270597) (lf 5973270597)) (node (lf 8121032745) (lf 9002749775282748817420) (lf 8121032745) (lf 8121032745)) (node (lf 3408193) (lf 1098993765584617528) (lf 3408193) (lf 3408193))) (node (node (lf 778273) (lf 136347764326428) (lf 778273) (lf 778273)) (node (lf 50033618214931) (lf 1099000915631702052) (lf 50033618214931) (lf 50033618214931)) (node (lf 13577380161132323242088) (lf 134148203675668) (lf 13577380161132323242088) (lf 13577380161132323242088)) (lf 3211625)) (node (node (lf 6715398561535624495238) (lf 1080959575597514798) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 9076798002144061571270) (lf 122608834625592) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 2039929) (lf 8117513238520078680100) (lf 2039929) (lf 2039929)) (lf 136352529055772))) (node (node (node (lf 22541129293831) (lf 113262784905294) (lf 22541129293831) (lf 22541129293831)) (node (lf 1107989974220062870) (lf 981902372954128470) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1892547) (lf 7969732104954111623176) (lf 1892547) (lf 1892547)) (node (lf 3244301) (lf 118761349382226) (lf 3244301) (lf 3244301))) (node (node (lf 5570453523) (lf 927833887449874460) (lf 5570453523) (lf 5570453523)) (node (lf 12175328519692063694914) (lf 122606955347988) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 7449976939) (lf 134149814779916) (lf 7449976939) (lf 7449976939)) (node (lf 3424585) (lf 8707809066472044118084) (lf 3424585) (lf 3424585))) (node (node (lf 1826971) (lf 963862685005856808) (lf 1826971) (lf 1826971)) (node (lf 1744981) (lf 1062972118746890278) (lf 1744981) (lf 1744981)) (node (lf 16577896691) (lf 990910671452045332) (lf 16577896691) (lf 16577896691)) (lf 3342709)) (node (node (lf 10920940896786378440712) (lf 9150539923744552026166) (lf 10920940896786378440712) (lf 10920940896786378440712)) (node (lf 14564384981) (lf 972885278027612228) (lf 14564384981) (lf 14564384981)) (node (lf 1153058410315284712) (lf 120957419880486) (lf 1153058410315284712) (lf 1153058410315284712)) (lf 1080956280485314600)))) (node (node (node (node (lf 286739) (lf 100066497347638) (lf 286739) (lf 286739)) (node (lf 11476967565) (lf 113256140750912) (lf 11476967565) (lf 11476967565)) (node (lf 8191345281055680184474) (lf 990902981514461258) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1056863) (lf 909820588183715882) (lf 1056863) (lf 1056863))) (node (node (lf 13624500363) (lf 1117024662070427760) (lf 13624500363) (lf 13624500363)) (node (lf 11806492703664705568800) (lf 747672311309844488) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15638241477) (lf 7748434226463977652232) (lf 15638241477) (lf 15638241477)) (node (lf 3178789) (lf 1062947375842525234) (lf 3178789) (lf 3178789))) (node (node (lf 12282159251) (lf 113254932676636) (lf 12282159251) (lf 12282159251)) (node (lf 1810629) (lf 129749620613140) (lf 1810629) (lf 1810629)) (node (lf 1639378441399517284) (lf 882795691481792532) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3424597) (lf 8560280160873489334360) (lf 3424597) (lf 3424597))) (node (node (lf 1351843) (lf 954855488301465640) (lf 1351843) (lf 1351843)) (node (lf 64327135043605) (lf 14094426194) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936103172250566740) (lf 120957285662756) (lf 13724936103172250566740) (lf 13724936103172250566740)) (lf 3506559))) (node (node (node (lf 2483101701) (lf 136352529055802) (lf 2483101701) (lf 2483101701)) (node (lf 1071961176664260774) (lf 1117012562409111616) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 12839366271999406669852) (lf 1044953867785855064) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023647) (lf 13556596792) (lf 2023647) (lf 2023647))) (node (node (lf 1140973575) (lf 9150341744470226436112) (lf 1140973575) (lf 1140973575)) (node (lf 15369543813) (lf 76972189450252) (lf 15369543813) (lf 15369543813)) (node (lf 16040911015) (lf 9003001974662858768392) (lf 16040911015) (lf 16040911015)) (node (lf 3522863) (lf 909835981346619448) (lf 3522863) (lf 3522863))) (node (node (lf 6107144219) (lf 981902372551442460) (lf 6107144219) (lf 6107144219)) (node (lf 16040714383) (lf 909817291058266148) (lf 16040714383) (lf 16040714383)) (node (lf 16175194343) (lf 14093533204) (lf 16175194343) (lf 16175194343)) (lf 3375457)) (node (node (lf 56628540137479) (lf 981880382318706734) (lf 56628540137479) (lf 56628540137479)) (node (lf 1761367) (lf 1004410480989077554) (lf 1761367) (lf 1761367)) (node (lf 7986798647) (lf 7748515306650433257508) (lf 7986798647) (lf 7986798647)) (lf 92369915805724))) (node (node (node (lf 4765048839) (lf 131952334995520) (lf 4765048839) (lf 4765048839)) (node (lf 1499191) (lf 963886874932985940) (lf 1499191) (lf 1499191)) (node (lf 876645) (lf 8117197971152999383048) (lf 876645) (lf 876645)) (node (lf 17249018097) (lf 115462009143366) (lf 17249018097) (lf 17249018097))) (node (node (lf 1224988445433233416) (lf 981863889644290064) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 5973270537) (lf 1004421473555382284) (lf 5973270537) (lf 5973270537)) (node (lf 136904835915945) (lf 7453232280287582666764) (lf 136904835915945) (lf 136904835915945)) (node (lf 3522881) (lf 1062970465587003448) (lf 3522881) (lf 3522881))) (node (node (lf 188431) (lf 783718700582027304) (lf 188431) (lf 188431)) (node (lf 102158438020455122562727954) (lf 882796792805621798) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 1657395039200706664) (lf 972885277557686292) (lf 1657395039200706664) (lf 1657395039200706664)) (lf 3309933)) (node (node (lf 8486322024707295297670) (lf 1116988373421981742) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 9076798001593970114710) (lf 118753631862840) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 66527500640313) (lf 9002983975657512042532) (lf 66527500640313) (lf 66527500640313)) (lf 92369915953192))) (node (node (node (lf 9731907719) (lf 116561319559252) (lf 9731907719) (lf 9731907719)) (node (lf 66524279136297) (lf 1117010363385905238) (lf 66524279136297) (lf 66524279136297)) (node (lf 1990819) (lf 91268592222216) (lf 1990819) (lf 1990819)) (node (lf 3375377) (lf 134154512400466) (lf 3375377) (lf 3375377))) (node (node (lf 14161240211) (lf 1080956277062172700) (lf 14161240211) (lf 14161240211)) (node (lf 99740291233317385788735498) (lf 122607492284436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7181262891) (lf 1044912086343680012) (lf 7181262891) (lf 7181262891)) (node (lf 3162443) (lf 8560280149878373056580) (lf 3162443) (lf 3162443))) (node (node (lf 1564815) (lf 92367298707496) (lf 1564815) (lf 1564815)) (node (lf 48933972369429) (lf 1004413778987139114) (lf 48933972369429) (lf 48933972369429)) (node (lf 16577880275) (lf 1098999263142838292) (lf 16577880275) (lf 16577880275)) (lf 3449251)) (node (node (lf 128104447402121) (lf 1116992771199860790) (lf 128104447402121) (lf 128104447402121)) (node (lf 1794139) (lf 1062957271447494724) (lf 1794139) (lf 1794139)) (node (lf 1153058410180968664) (lf 801731996895559718) (lf 1153058410180968664) (lf 1153058410180968664)) (lf 107214061125678)))) (node (node (node (node (lf 1204357) (lf 954870335600754742) (lf 1204357) (lf 1204357)) (node (lf 1351821) (lf 963886874261880896) (lf 1351821) (lf 1351821)) (node (lf 1810525) (lf 1062972121162809418) (lf 1810525) (lf 1810525)) (node (lf 974959) (lf 8707854088174666743850) (lf 974959) (lf 974959))) (node (node (lf 15944059559941) (lf 756683904920027152) (lf 15944059559941) (lf 15944059559941)) (node (lf 581699) (lf 1004400582565707784) (lf 581699) (lf 581699)) (node (lf 15369543845) (lf 891787497708126216) (lf 15369543845) (lf 15369543845)) (node (lf 3309861) (lf 7969939293626715226162) (lf 3309861) (lf 3309861))) (node (node (lf 14429905047) (lf 6442975260) (lf 14429905047) (lf 14429905047)) (node (lf 1810573) (lf 1004396186398179364) (lf 1810573) (lf 1810573)) (node (lf 1941739) (lf 1044925280483049492) (lf 1941739) (lf 1941739)) (lf 3490135)) (node (node (lf 1351717) (lf 981877086065737768) (lf 1351717) (lf 1351717)) (node (lf 134704738771155) (lf 14764728412) (lf 134704738771155) (lf 134704738771155)) (node (lf 136905641205973) (lf 7305712384087305895972) (lf 136905641205973) (lf 136905641205973)) (lf 136352529055779))) (node (node (node (lf 4630618117) (lf 116553870213155) (lf 4630618117) (lf 4630618117)) (node (lf 1466419) (lf 8322285632) (lf 1466419) (lf 1466419)) (node (lf 778331) (lf 1062970465587028060) (lf 778331) (lf 778331)) (node (lf 9445859000902036996286) (lf 15570108472) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 5301723143) (lf 7822203192758487072784) (lf 5301723143) (lf 5301723143)) (node (lf 6912860231) (lf 12818939916) (lf 6912860231) (lf 6912860231)) (node (lf 9076870068535266164902) (lf 1062926485121302540) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3211577) (lf 1062958370958917688) (lf 3211577) (lf 3211577))) (node (node (lf 119857170497674) (lf 1080983764853276700) (lf 119857170497674) (lf 119857170497674)) (node (lf 16174932113) (lf 1004418176631062564) (lf 16174932113) (lf 16174932113)) (node (lf 16040943791) (lf 15838576660) (lf 16040943791) (lf 16040943791)) (lf 3490145)) (node (node (lf 100617059377319) (lf 95665833639982) (lf 100617059377319) (lf 100617059377319)) (node (lf 119311441748167) (lf 990889780932476978) (lf 119311441748167) (lf 119311441748167)) (node (lf 16712130775) (lf 8707745998485074772004) (lf 16712130775) (lf 16712130775)) (lf 10939219996))) (node (node (node (lf 13355786375) (lf 136347495456832) (lf 13355786375) (lf 13355786375)) (node (lf 65424767508503) (lf 8855419056655101018196) (lf 65424767508503) (lf 65424767508503)) (node (lf 106994141370981130044981282) (lf 9126969352) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3219847) (lf 129755660517446) (lf 3219847) (lf 3219847))) (node (node (lf 9731956873) (lf 79173159223312) (lf 9731956873) (lf 9731956873)) (node (lf 7046995977) (lf 1062926485121916940) (lf 7046995977) (lf 7046995977)) (node (lf 136905372803241) (lf 107761535320076) (lf 136905372803241) (lf 136905372803241)) (node (lf 3260741) (lf 7748524331441874059332) (lf 3260741) (lf 3260741))) (node (node (lf 1319067) (lf 7822239234749645635624) (lf 1319067) (lf 1319067)) (node (lf 120410819158163) (lf 945847187588923430) (lf 120410819158163) (lf 120410819158163)) (node (lf 17248952553) (lf 1098986069003108372) (lf 17248952553) (lf 17248952553)) (lf 3441009)) (node (node (lf 57727112241189) (lf 100062001102902) (lf 57727112241189) (lf 57727112241189)) (node (lf 6510288983) (lf 129749620613176) (lf 6510288983) (lf 6510288983)) (node (lf 136905775554793) (lf 9003056033251550101540) (lf 136905775554793) (lf 136905775554793)) (lf 107213658521640))) (node (node (node (lf 11342585993) (lf 117658683703382) (lf 11342585993) (lf 11342585993)) (node (lf 1405189058732695592) (lf 1117012562409160794) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 7315726437) (lf 97865662087176) (lf 7315726437) (lf 7315726437)) (node (lf 3522833) (lf 134154915053656) (lf 3522833) (lf 3522833))) (node (node (lf 1243008891726479364) (lf 95661806960668) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 15772377291) (lf 122608700391444) (lf 15772377291) (lf 15772377291)) (node (lf 16040943819) (lf 8560172032700990390284) (lf 16040943819) (lf 16040943819)) (node (lf 3293515) (lf 9003056050843736145988) (lf 3293515) (lf 3293515))) (node (node (lf 2214830097) (lf 981877083783823400) (lf 2214830097) (lf 2214830097)) (node (lf 64327135158341) (lf 1099000916034355242) (lf 64327135158341) (lf 64327135158341)) (node (lf 16309182643) (lf 8117315080136474017828) (lf 16309182643) (lf 16309182643)) (lf 3187075)) (node (node (lf 1044928033423917192) (lf 117653516058682) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 104576584825608357357961242) (lf 1004413780866187334) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 8255135803) (lf 1062940778772758566) (lf 8255135803) (lf 8255135803)) (lf 927837191689322542)))) (node (node (node (node (lf 1335431) (lf 10939269178) (lf 1335431) (lf 1335431)) (node (lf 1433647) (lf 1117009263874179136) (lf 1433647) (lf 1433647)) (node (lf 68725718605909) (lf 990907373118521426) (lf 68725718605909) (lf 68725718605909)) (node (lf 2105591) (lf 115460666966066) (lf 2105591) (lf 2105591))) (node (node (lf 1206980094371930116) (lf 6420223621556246741008) (lf 1206980094371930116) (lf 1206980094371930116)) (node (lf 1630403) (lf 909801897895477256) (lf 1630403) (lf 1630403)) (node (lf 7047274535) (lf 8117459179931387346952) (lf 7047274535) (lf 7047274535)) (node (lf 3424553) (lf 8560280139982768406578) (lf 3424553) (lf 3424553))) (node (node (lf 118757994446984) (lf 981897974504865820) (lf 118757994446984) (lf 118757994446984)) (node (lf 1695823) (lf 105014366765092) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 909818389160312852) (lf 1957999) (lf 1957999)) (lf 3473755)) (node (node (lf 10773348921001831055364) (lf 9150666016837537234984) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 134705007239381) (lf 15839256684) (lf 134705007239381) (lf 134705007239381)) (node (lf 1117027414004498644) (lf 882795691481956388) (lf 1117027414004498644) (lf 1117027414004498644)) (lf 89619861864464))) (node (node (node (lf 9463472261) (lf 119852807749667) (lf 9463472261) (lf 9463472261)) (node (lf 16308953267) (lf 8043735292514105196622) (lf 16308953267) (lf 16308953267)) (node (lf 1827031) (lf 1099005865245966440) (lf 1827031) (lf 1827031)) (node (lf 8658067553) (lf 111063828348996) (lf 8658067553) (lf 8658067553))) (node (node (lf 11745222795) (lf 819734301314039824) (lf 11745222795) (lf 11745222795)) (node (lf 963883583311200390) (lf 882782499154460684) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7047258153) (lf 7231862344203410636812) (lf 7047258153) (lf 7047258153)) (node (lf 3506491) (lf 1098989367538040888) (lf 3506491) (lf 3506491))) (node (node (lf 10478164982626875818004) (lf 136347495694364) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 50033618231379) (lf 1044940127917113380) (lf 50033618231379) (lf 50033618231379)) (node (lf 8855513644349823500462) (lf 115454224302100) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3228003)) (node (node (lf 127005875314855) (lf 963865984212058158) (lf 127005875314855) (lf 127005875314855)) (node (lf 119311441649815) (lf 1099000916571226162) (lf 119311441649815) (lf 119311441649815)) (node (lf 16577781975) (lf 9002902910864219226148) (lf 16577781975) (lf 16577781975)) (lf 117660831105052))) (node (node (node (lf 13355901063) (lf 954876383787122766) (lf 13355901063) (lf 13355901063)) (node (lf 135801968418983) (lf 116556554829908) (lf 135801968418983) (lf 135801968418983)) (node (lf 1876163) (lf 1044909887320129544) (lf 1876163) (lf 1876163)) (node (lf 3293443) (lf 120959835799626) (lf 3293443) (lf 3293443))) (node (node (lf 1204243) (lf 981863890047156240) (lf 1204243) (lf 1204243)) (node (lf 1477237857080344584) (lf 90166329114644) (lf 1477237857080344584) (lf 1477237857080344584)) (node (lf 1117020816129425576) (lf 118756651761676) (lf 1117020816129425576) (lf 1117020816129425576)) (node (lf 3211591) (lf 7748542345840383574084) (lf 3211591) (lf 3211591))) (node (node (lf 1826977) (lf 819747499480105000) (lf 1826977) (lf 1826977)) (node (lf 8043744303020015894674) (lf 990883183862710310) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7852679251) (lf 990902974870536212) (lf 7852679251) (lf 7852679251)) (lf 3539313)) (node (node (lf 31338833158153) (lf 927841585239539766) (lf 31338833158153) (lf 31338833158153)) (node (lf 66526963769429) (lf 1004411581708681284) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283609) (lf 11140530214) (lf 141303956283609) (lf 141303956283609)) (lf 954855485616971816))) (node (node (node (lf 5033271307) (lf 117660831416406) (lf 5033271307) (lf 5033271307)) (node (lf 11585104751532957909018) (lf 1117024657037197408) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 7852630117) (lf 111059801817096) (lf 7852630117) (lf 7852630117)) (node (lf 3293461) (lf 129757942218856) (lf 3293461) (lf 3293461))) (node (node (lf 10182981046450943836164) (lf 95663954444316) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 1663173) (lf 122609103093780) (lf 1663173) (lf 1663173)) (node (lf 15772246187) (lf 8117477196528920117260) (lf 15772246187) (lf 15772246187)) (node (lf 3457359) (lf 8560262136579375169606) (lf 3457359) (lf 3457359))) (node (node (lf 6509830161) (lf 92367298756648) (lf 6509830161) (lf 6509830161)) (node (lf 64327672078421) (lf 13154902084) (lf 64327672078421) (lf 64327672078421)) (node (lf 68727329415253) (lf 765702100364902436) (lf 68727329415253) (lf 68727329415253)) (lf 3416479)) (node (node (lf 58827831894059) (lf 136347495432250) (lf 58827831894059) (lf 58827831894059)) (node (lf 121510733439131) (lf 1044943972181205062) (lf 121510733439131) (lf 121510733439131)) (node (lf 68727732084845) (lf 9002920926362240368678) (lf 68727732084845) (lf 68727732084845)) (lf 95663954616366))))) (node (node (node (node (node (lf 155653) (lf 1116999921649516590) (lf 155653) (lf 155653)) (node (lf 15771984011) (lf 1117024657037197370) (lf 15771984011) (lf 15771984011)) (node (lf 138003407855771) (lf 945866978798223434) (lf 138003407855771) (lf 138003407855771)) (node (lf 14020102025499227553884) (lf 111062083518506) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 13624270987) (lf 136352529055840) (lf 13624270987) (lf 13624270987)) (node (lf 516143) (lf 122604673466376) (lf 516143) (lf 516143)) (node (lf 6778560549) (lf 129751499767816) (lf 6778560549) (lf 6778560549)) (node (lf 3522845) (lf 972875381952938034) (lf 3522845) (lf 3522845))) (node (node (lf 1237127) (lf 954863182198259740) (lf 1237127) (lf 1237127)) (node (lf 15906463941) (lf 120952655151124) (lf 15906463941) (lf 15906463941)) (node (lf 13429788193594314408036) (lf 9003074034455920082956) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3277139) (lf 9002984000946279481426) (lf 3277139) (lf 3277139))) (node (node (lf 319523) (lf 954855486422417448) (lf 319523) (lf 319523)) (node (lf 64327672045637) (lf 14966898758) (lf 64327672045637) (lf 64327672045637)) (node (lf 13724936103172250681428) (lf 111061680865316) (lf 13724936103172250681428) (lf 13724936103172250681428)) (lf 3359103))) (node (node (node (lf 1089541) (lf 10939531322) (lf 1089541) (lf 1089541)) (node (lf 131403384971431) (lf 117656066375744) (lf 131403384971431) (lf 131403384971431)) (node (lf 68725987057693) (lf 1099000918718709842) (lf 68725987057693) (lf 68725987057693)) (node (lf 2056431) (lf 134152364916786) (lf 2056431) (lf 2056431))) (node (node (lf 1155205) (lf 7822176171160722800656) (lf 1155205) (lf 1155205)) (node (lf 5704818693) (lf 1044909887320743944) (lf 5704818693) (lf 5704818693)) (node (lf 15638257863) (lf 8560262102494514708488) (lf 15638257863) (lf 15638257863)) (node (lf 3326251) (lf 990899676335603768) (lf 3326251) (lf 3326251))) (node (node (lf 1269787) (lf 1080980466318344220) (lf 1269787) (lf 1269787)) (node (lf 13893197967) (lf 1004411579561197604) (lf 13893197967) (lf 13893197967)) (node (lf 7449927727) (lf 13153894420) (lf 7449927727) (lf 7449927727)) (lf 3293533)) (node (node (lf 1876133) (lf 95663954542638) (lf 1876133) (lf 1876133)) (node (lf 1098997070630109380) (lf 16376389748) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 8121147447) (lf 990882084149461028) (lf 8121147447) (lf 8121147447)) (lf 107212048171024))) (node (node (node (lf 882795696314450053) (lf 6442999872) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 16443138213) (lf 981897976786665550) (lf 16443138213) (lf 16443138213)) (node (lf 12987084341976450695200) (lf 7231754255613330292744) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 8657969249) (lf 129755526299716) (lf 8657969249) (lf 8657969249))) (node (node (lf 7600842263877932630150) (lf 927820693310537744) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 7047012421) (lf 1004413776973873164) (lf 7047012421) (lf 7047012421)) (node (lf 108807751488355205487820840) (lf 6272640659568023879692) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3440961) (lf 1044953867785797688) (lf 3440961) (lf 3440961))) (node (node (lf 221207) (lf 6715398561528040243240) (lf 221207) (lf 221207)) (node (lf 63228026183699) (lf 12819152934) (lf 63228026183699) (lf 63228026183699)) (node (lf 1657386792662171752) (lf 891820483057057812) (lf 1657386792662171752) (lf 1657386792662171752)) (lf 3178861)) (node (node (lf 8486322024707362447522) (lf 1116988373153349678) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 8191327264458147414166) (lf 111057050353720) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 66528306077785) (lf 9002956954059747770404) (lf 66528306077785) (lf 66528306077785)) (lf 10939760668))) (node (node (node (lf 1140924423) (lf 963886881576763476) (lf 1140924423) (lf 1140924423)) (node (lf 9076653868811560468630) (lf 9150566962934502342742) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1892515) (lf 8117306057544056471560) (lf 1892515) (lf 1892515)) (node (lf 3260685) (lf 120960372670546) (lf 3260685) (lf 3260685))) (node (node (lf 12013723795) (lf 954855485616750620) (lf 12013723795) (lf 12013723795)) (node (lf 12175256455500754599946) (lf 1564692) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 8255283307) (lf 891789696731381772) (lf 8255283307) (lf 8255283307)) (node (lf 3457353) (lf 9002956971651933814852) (lf 3457353) (lf 3457353))) (node (node (lf 1237135) (lf 981877083783774248) (lf 1237135) (lf 1237135)) (node (lf 51133264076883) (lf 1099000915765919782) (lf 51133264076883) (lf 51133264076883)) (node (lf 16846332147) (lf 1044953867785797652) (lf 16846332147) (lf 16846332147)) (lf 3252619)) (node (node (lf 10920940896786378424328) (lf 954863184882860086) (lf 10920940896786378424328) (lf 10920940896786378424328)) (node (lf 16711885015) (lf 1004421477313478724) (lf 16711885015) (lf 16711885015)) (node (lf 1153058410315284696) (lf 127554489745446) (lf 1153058410315284696) (lf 1153058410315284696)) (lf 92369916493864)))) (node (node (node (node (lf 77978150488493595035746308) (lf 107214597996598) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15906201765) (lf 1080977167783411776) (lf 15906201765) (lf 15906201765)) (node (lf 9224371956933029675162) (lf 990902975072010314) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1007735) (lf 8117477213021594533930) (lf 1007735) (lf 1007735))) (node (node (lf 7453250302387237781643) (lf 131952335093872) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1441222253865320480) (lf 1004393985495842824) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 15638241445) (lf 8117369107938839773192) (lf 15638241445) (lf 15638241445)) (node (lf 3195173) (lf 7748515314347014651954) (lf 3195173) (lf 3195173))) (node (node (lf 14429642899) (lf 116553870213148) (lf 14429642899) (lf 14429642899)) (node (lf 1941701) (lf 129757338238996) (lf 1941701) (lf 1941701)) (node (lf 1639378441600868452) (lf 945846087204503572) (lf 1639378441600868452) (lf 1639378441600868452)) (node (lf 3359063) (lf 9003002018643323879512) (lf 3359063) (lf 3359063))) (node (node (lf 1368227) (lf 963862685677174824) (lf 1368227) (lf 1368227)) (node (lf 102762974726248130400632852) (lf 14497079384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905641320661) (lf 127554355527716) (lf 136905641320661) (lf 136905641320661)) (lf 3539327))) (node (node (node (lf 4630585349) (lf 10939760698) (lf 4630585349) (lf 4630585349)) (node (lf 1071961176664260750) (lf 119855089664064) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 14832853205) (lf 1062968266563772504) (lf 14832853205) (lf 14832853205)) (node (lf 2023615) (lf 14093533240) (lf 2023615) (lf 2023615))) (node (node (lf 3154255887) (lf 756683910557270032) (lf 3154255887) (lf 3154255887)) (node (lf 1026937276495052932) (lf 122604941901836) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16577781959) (lf 738667307118788620) (lf 16577781959) (lf 16577781959)) (node (lf 3162419) (lf 945864778902454328) (lf 3162419) (lf 3162419))) (node (node (lf 6107389979) (lf 117654187327516) (lf 6107389979) (lf 6107389979)) (node (lf 8781650092016033906830) (lf 1004413778584485924) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16175194319) (lf 14496235540) (lf 16175194319) (lf 16175194319)) (lf 3408225)) (node (node (lf 88859811084653856798556166) (lf 95663954591790) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 65426781003799) (lf 1004411580500721714) (lf 65426781003799) (lf 65426781003799)) (node (lf 7986667575) (lf 7969876235535350530084) (lf 7986667575) (lf 7986667575)) (lf 107213658325020))) (node (node (node (lf 9597689991) (lf 131954482479168) (lf 9597689991) (lf 9597689991)) (node (lf 31339772796967) (lf 9150548947436481200212) (lf 31339772796967) (lf 31339772796967)) (node (lf 942181) (lf 8559919828922833928200) (lf 942181) (lf 942181)) (node (lf 17249009904) (lf 118760544075846) (lf 17249009904) (lf 17249009904))) (node (node (lf 1224996691971784716) (lf 79171280175120) (lf 1224996691971784716) (lf 1224996691971784716)) (node (lf 7047012361) (lf 990896930777956364) (lf 7047012361) (lf 7047012361)) (node (lf 136905372803301) (lf 9002758782482003574796) (lf 136905372803301) (lf 136905372803301)) (node (lf 3547567) (lf 1098999263142838328) (lf 3547567) (lf 3547567))) (node (node (lf 778263) (lf 783718702461075496) (lf 778263) (lf 778263)) (node (lf 120410953392339) (lf 1004410480183771174) (lf 120410953392339) (lf 120410953392339)) (node (lf 132507192107241) (lf 990899676335603732) (lf 132507192107241) (lf 132507192107241)) (lf 3342701)) (node (node (lf 1384489) (lf 954863182198292534) (lf 1384489) (lf 1384489)) (node (lf 1777753) (lf 120952655151160) (lf 1777753) (lf 1777753)) (node (lf 113643749955258445950943320) (lf 8560280132286187012132) (lf 113643749955258445950943320) (lf 113643749955258445950943320)) (lf 92363272028195))) (node (node (node (lf 11342520455) (lf 1080980471888609364) (lf 11342520455) (lf 11342520455)) (node (lf 66524816023593) (lf 117656066457686) (lf 66524816023593) (lf 66524816023593)) (node (lf 1597603) (lf 747672308692598792) (lf 1597603) (lf 1597603)) (node (lf 3408145) (lf 120960775323736) (lf 3408145) (lf 3408145))) (node (node (lf 14161436819) (lf 1116985074618007580) (lf 14161436819) (lf 14161436819)) (node (lf 14698537163) (lf 6375800852) (lf 14698537163) (lf 14698537163)) (node (lf 16040960235) (lf 1062926485121597452) (lf 16040960235) (lf 16040960235)) (node (lf 3195211) (lf 8707854102468317904964) (lf 3195211) (lf 3195211))) (node (node (lf 1826959) (lf 927833887450071080) (lf 1826959) (lf 1826959)) (node (lf 51132995625029) (lf 990885382885965866) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880243) (lf 1099005860212703252) (lf 16577880243) (lf 16577880243)) (lf 3473785)) (node (node (lf 128104447385737) (lf 100063880413238) (lf 128104447385737) (lf 128104447385737)) (node (lf 51133398278219) (lf 1098986074036666436) (lf 51133398278219) (lf 51133398278219)) (node (lf 2056315) (lf 7453286337776762372134) (lf 2056315) (lf 2056315)) (lf 95668450885678)))) (node (node (node (node (lf 1597573) (lf 100066497658934) (lf 1597573) (lf 1597573)) (node (lf 1941669) (lf 981901273039798336) (lf 1941669) (lf 1941669)) (node (lf 53332555817045) (lf 1099000918181838922) (lf 53332555817045) (lf 53332555817045)) (node (lf 909407) (lf 11945836594) (lf 909407) (lf 909407))) (node (node (lf 1206973497100812292) (lf 783705503086903312) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 614467) (lf 74773166489608) (lf 614467) (lf 614467)) (node (lf 9003074085041038983332) (lf 972852292208754696) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3326245) (lf 8117513246216660074546) (lf 3326245) (lf 3326245))) (node (node (lf 14563860617) (lf 131948912050204) (lf 14563860617) (lf 14563860617)) (node (lf 1941645) (lf 12819136548) (lf 1941645) (lf 1941645)) (node (lf 16175177957) (lf 1098968476816801812) (lf 16175177957) (lf 16175177957)) (lf 3359067)) (node (node (lf 1315073083908046852) (lf 1080956277062631464) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 134705007206611) (lf 14967079004) (lf 134705007206611) (lf 134705007206611)) (node (lf 16712114405) (lf 7748434241857140441124) (lf 16712114405) (lf 16712114405)) (lf 89619861569552))) (node (node (node (lf 2483200005) (lf 116561319460928) (lf 2483200005) (lf 2483200005)) (node (lf 11289668611578869858322) (lf 1117024657037197376) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 778327) (lf 1098999268176199772) (lf 778327) (lf 778327)) (node (lf 2105473) (lf 15838576696) (lf 2105473) (lf 2105473))) (node (node (lf 5301985295) (lf 783705506442493968) (lf 5301985295) (lf 5301985295)) (node (lf 98531217821735768159698950) (lf 9396019212) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 6125057699778824273932) (lf 1908841) (lf 1908841)) (node (lf 3277113) (lf 972888576092618808) (lf 3277113) (lf 3277113))) (node (node (lf 15944730714125) (lf 1117012562409111580) (lf 15944730714125) (lf 15944730714125)) (node (lf 1974417) (lf 972867685841567780) (lf 1974417) (lf 1974417)) (node (lf 16040911055) (lf 16375513108) (lf 16040911055) (lf 16040911055)) (lf 3514795)) (node (node (lf 96218610196615) (lf 8043735274921919152174) (lf 96218610196615) (lf 96218610196615)) (node (lf 135804250415315) (lf 1044940128856637490) (lf 135804250415315) (lf 135804250415315)) (node (lf 16712130743) (lf 9002893903664964468772) (lf 16712130743) (lf 16712130743)) (lf 10939269148))) (node (node (node (lf 11208351879) (lf 136352529055808) (lf 11208351879) (lf 11208351879)) (node (lf 30239992635415) (lf 981901275321548884) (lf 30239992635415) (lf 30239992635415)) (node (lf 1892581) (lf 882780298318872584) (lf 1892581) (lf 1892581)) (node (lf 3227907) (lf 134153707094086) (lf 3227907) (lf 3227907))) (node (node (lf 9731940489) (lf 954842292282884112) (lf 9731940489) (lf 9731940489)) (node (lf 7047159817) (lf 1062972117002059788) (lf 7047159817) (lf 7047159817)) (node (lf 1117024664621465828) (lf 108861046964236) (lf 1117024664621465828) (lf 1117024664621465828)) (node (lf 3293509) (lf 7969885260326791331908) (lf 3293509) (lf 3293509))) (node (node (lf 1319063) (lf 7896026211044618059816) (lf 1319063) (lf 1319063)) (node (lf 133604958691475) (lf 1004418176765280294) (lf 133604958691475) (lf 133604958691475)) (node (lf 1153054011731837160) (lf 945864778902454292) (lf 1153054011731837160) (lf 1153054011731837160)) (lf 3457393)) (node (node (lf 31338833174537) (lf 1080963973643763766) (lf 31338833174537) (lf 31338833174537)) (node (lf 66526963769431) (lf 129757338239032) (lf 66526963769431) (lf 66526963769431)) (node (lf 136905775554777) (lf 9003074047650059616292) (lf 136905775554777) (lf 136905775554777)) (lf 927848736896958504))) (node (node (node (lf 756683911430455428) (lf 117660831187030) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 32439015923739) (lf 119855089713242) (lf 32439015923739) (lf 32439015923739)) (node (lf 7852597349) (lf 9127264264) (lf 7852597349) (lf 7852597349)) (node (lf 3178773) (lf 127558113624156) (lf 3178773) (lf 3178773))) (node (node (lf 10182981046450943836164) (lf 954858784151683100) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 14698504331) (lf 108858027065364) (lf 14698504331) (lf 14698504331)) (node (lf 16040943787) (lf 7969885229540465754124) (lf 16040943787) (lf 16040943787)) (node (lf 3342667) (lf 9003074065242245660740) (lf 3342667) (lf 3342667))) (node (node (lf 4362346525) (lf 92365419708456) (lf 4362346525) (lf 4362346525)) (node (lf 46734814781461) (lf 12819251250) (lf 46734814781461) (lf 46734814781461)) (node (lf 9224480056519836713138) (lf 8707610890496253411364) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 3219847)) (node (node (lf 127554691580040) (lf 119852807749690) (lf 127554691580040) (lf 127554691580040)) (node (lf 104576584825608357357895706) (lf 1004418178912763974) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16846315739) (lf 7748515307749944885286) (lf 16846315739) (lf 16846315739)) (lf 954870335063883822)))) (node (node (node (node (lf 1597575) (lf 13086752826) (lf 1597575) (lf 1597575)) (node (lf 11142328850567594852390) (lf 116556554731584) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 51133398294557) (lf 1004423677276291154) (lf 51133398294557) (lf 51133398294557)) (node (lf 2105583) (lf 118759201898546) (lf 2105583) (lf 2105583))) (node (node (lf 9731940491) (lf 6715371526736136437776) (lf 9731940491) (lf 9731940491)) (node (lf 1663171) (lf 945830694914506760) (lf 1663171) (lf 1663171)) (node (lf 7986798631) (lf 8560181037701221892104) (lf 7986798631) (lf 7986798631)) (node (lf 3522857) (lf 8707854092572713254962) (lf 3522857) (lf 3522857))) (node (node (lf 14496825494) (lf 113256140750876) (lf 14496825494) (lf 14496825494)) (node (lf 12322920488879339945998) (lf 122606552809508) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 7584211051) (lf 945847186716147732) (lf 7584211051) (lf 7584211051)) (lf 3490139)) (node (node (lf 1315106069256880132) (lf 1080956277868068904) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 134704738771141) (lf 15838576735) (lf 134704738771141) (lf 134704738771141)) (node (lf 2023543) (lf 891802890870915108) (lf 2023543) (lf 2023543)) (lf 79169334018064))) (node (node (node (lf 11074084997) (lf 119852807774272) (lf 11074084997) (lf 11074084997)) (node (lf 16308920467) (lf 954876377143345230) (lf 16308920467) (lf 16308920467)) (node (lf 1827023) (lf 1099008066416705644) (lf 1827023) (lf 1827023)) (node (lf 8658067521) (lf 115461874925636) (lf 8658067521) (lf 8658067521))) (node (node (lf 13892706443) (lf 7822239221555506102288) (lf 13892706443) (lf 13892706443)) (node (lf 1035941177349128326) (lf 1004410478438940684) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 8121098345) (lf 7453223273088327909388) (lf 8121098345) (lf 8121098345)) (node (lf 3522875) (lf 972892974139195448) (lf 3522875) (lf 3522875))) (node (node (lf 10478164982626875817996) (lf 8322285596) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 63228026200147) (lf 1044925280483532836) (lf 63228026200147) (lf 63228026200147)) (node (lf 1974385) (lf 118753161838612) (lf 1974385) (lf 1974385)) (lf 3260771)) (node (node (lf 100617059360903) (lf 963865986091106350) (lf 100617059360903) (lf 100617059360903)) (node (lf 135804116164807) (lf 107758515421240) (lf 135804116164807) (lf 135804116164807)) (node (lf 16577781943) (lf 8117477209723059650596) (lf 16577781943) (lf 16577781943)) (lf 10939531292))) (node (node (node (lf 13356032135) (lf 113260637192270) (lf 13356032135) (lf 13356032135)) (node (lf 855784546461073558) (lf 9150666041026793046100) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1876131) (lf 1062924286098046984) (lf 1876131) (lf 1876131)) (node (lf 3318163) (lf 127556905664586) (lf 3318163) (lf 3318163))) (node (node (lf 1543675923) (lf 783718697226534940) (lf 1543675923) (lf 1543675923)) (node (lf 1477237858288320520) (lf 122606552645652) (lf 1477237858288320520) (lf 1477237858288320520)) (node (lf 1117024664621465768) (lf 120955675049996) (lf 1117024664621465768) (lf 1117024664621465768)) (node (lf 3227975) (lf 9002920942854914785348) (lf 3227975) (lf 3227975))) (node (node (lf 1269911) (lf 92363272175656) (lf 1269911) (lf 1269911)) (node (lf 8929188018558074372242) (lf 1004423674323501094) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 7852679219) (lf 972892974139195412) (lf 7852679219) (lf 7852679219)) (lf 3178869)) (node (node (lf 57728185999397) (lf 9150512902146787754038) (lf 57728185999397) (lf 57728185999397)) (node (lf 8120901717) (lf 909834883244310596) (lf 8120901717) (lf 8120901717)) (node (lf 136905641238745) (lf 107763280150566) (lf 136905641238745) (lf 136905641238745)) (lf 963877533915988008))) (node (node (node (lf 5033517067) (lf 119859854671962) (lf 5033517067) (lf 5033517067)) (node (lf 11585104751532957843482) (lf 131949717749856) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7315693637) (lf 115457848393736) (lf 7315693637) (lf 7315693637)) (node (lf 3326229) (lf 134155988795496) (lf 3326229) (lf 3326229))) (node (node (lf 1243039678521843716) (lf 1080959575597105180) (lf 1243039678521843716) (lf 1243039678521843716)) (node (lf 1810635) (lf 115455096930324) (lf 1810635) (lf 1810635)) (node (lf 9224444023324234301610) (lf 8707773006888699510796) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3490127) (lf 8707836089169320017990) (lf 3490127) (lf 3490127))) (node (node (lf 6510092321) (lf 7822347321140702724136) (lf 6510092321) (lf 6510092321)) (node (lf 51133264076821) (lf 13154115652) (lf 51133264076821) (lf 51133264076821)) (node (lf 68727597867109) (lf 97867541135396) (lf 68727597867109) (lf 68727597867109)) (lf 3441021)) (node (node (lf 10994736874783047434250) (lf 116554675683386) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 138003542139083) (lf 1062958370959122502) (lf 138003542139083) (lf 138003542139083)) (node (lf 68727329366109) (lf 9002956955159259398182) (lf 68727329366109) (lf 68727329366109)) (lf 107214061436974))))) (node (node (node (node (node (lf 155655) (lf 95668451377198) (lf 155655) (lf 155655)) (node (lf 1053937981793255562) (lf 954876376337989696) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 138003407790235) (lf 972888576562495562) (lf 138003407790235) (lf 138003407790235)) (node (lf 1056891) (lf 127554758180906) (lf 1056891) (lf 1056891))) (node (node (lf 11476885643) (lf 10939760736) (lf 11476885643) (lf 11476885643)) (node (lf 1564855) (lf 738665112055087112) (lf 1564855) (lf 1564855)) (node (lf 15906709733) (lf 134149546344456) (lf 15906709733) (lf 15906709733)) (node (lf 3359007) (lf 990889780730855474) (lf 3359007) (lf 3359007))) (node (node (lf 1499287) (lf 100062001020956) (lf 1499287) (lf 1499287)) (node (lf 13624713357) (lf 127556167467028) (lf 13624713357) (lf 13624713357)) (node (lf 1639371844329750628) (lf 11006148628) (lf 1639371844329750628) (lf 1639371844329750628)) (node (lf 3293523) (lf 8707854110164899299410) (lf 3293523) (lf 3293523))) (node (node (lf 352291) (lf 8855392010868080934952) (lf 352291) (lf 352291)) (node (lf 51132995510293) (lf 13557555274) (lf 51132995510293) (lf 51132995510293)) (node (lf 13724918087124272316500) (lf 115459727441956) (lf 13724918087124272316500) (lf 13724918087124272316500)) (lf 3383707))) (node (node (node (lf 872488965) (lf 13087014970) (lf 872488965) (lf 872488965)) (node (lf 131403384938639) (lf 119853210615872) (lf 131403384938639) (lf 131403384938639)) (node (lf 68725718556701) (lf 990910671653404760) (lf 68725718556701) (lf 68725718556701)) (node (lf 2056383) (lf 13153894456) (lf 2056383) (lf 2056383))) (node (node (lf 1171471) (lf 7895963147455695224848) (lf 1171471) (lf 1171471)) (node (lf 11953940565910645915652) (lf 1062924286098661384) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15638257831) (lf 8560280116893024223240) (lf 15638257831) (lf 15638257831)) (node (lf 3359023) (lf 1044942872669356088) (lf 3359023) (lf 3359023))) (node (node (lf 1946378259) (lf 1117009263874179100) (lf 1946378259) (lf 1946378259)) (node (lf 16040714439) (lf 909817289648889892) (lf 16040714439) (lf 16040714439)) (node (lf 7449731119) (lf 13288128532) (lf 7449731119) (lf 7449731119)) (lf 3342685)) (node (node (lf 1368103) (lf 95665833590830) (lf 1368103) (lf 1368103)) (node (lf 1098999269653364932) (lf 122607492333618) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 7986896983) (lf 1044925280483213348) (lf 7986896983) (lf 7986896983)) (lf 89619862355984))) (node (node (node (lf 1105927) (lf 13087014976) (lf 1105927) (lf 1105927)) (node (lf 2007205) (lf 1117005965339394126) (lf 2007205) (lf 2007205)) (node (lf 12987084341976450662432) (lf 7305541231908302716936) (lf 12987084341976450662432) (lf 12987084341976450662432)) (node (lf 8657969217) (lf 134153572876356) (lf 8657969217) (lf 8657969217))) (node (node (lf 1187857) (lf 954842291477413904) (lf 1187857) (lf 1187857)) (node (lf 4765294601) (lf 945860934504169484) (lf 4765294601) (lf 4765294601)) (node (lf 136905372803303) (lf 91268860657676) (lf 136905372803303) (lf 136905372803303)) (node (lf 3473729) (lf 1062968266563715128) (lf 3473729) (lf 3473729))) (node (node (lf 221199) (lf 783718698434543656) (lf 221199) (lf 221199)) (node (lf 102158438020456222141603906) (lf 1004400584578973734) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 1657395039200723052) (lf 909834881834975252) (lf 1657395039200723052) (lf 1657395039200723052)) (lf 3244397)) (node (node (lf 8486285992611741450374) (lf 95665833902126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9076798002144061571222) (lf 115455096930360) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 66528306077753) (lf 8117540260117842952228) (lf 66528306077753) (lf 66528306077753)) (lf 13087244316))) (node (node (node (lf 1140924421) (lf 116554675683363) (lf 1140924421) (lf 1140924421)) (node (lf 35737953558569) (lf 981902374833176662) (lf 35737953558569) (lf 35737953558569)) (node (lf 1990891) (lf 8707601867903835865096) (lf 1990891) (lf 1990891)) (node (lf 3293453) (lf 127557442535506) (lf 3293453) (lf 3293453))) (node (node (lf 14161207443) (lf 981877083783626780) (lf 14161207443) (lf 14161207443)) (node (lf 12175328513094792527882) (lf 778260) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 7315742795) (lf 972854491232010252) (lf 7315742795) (lf 7315742795)) (node (lf 3490121) (lf 8117540277710028996676) (lf 3490121) (lf 3490121))) (node (node (lf 1564823) (lf 92365419659304) (lf 1564823) (lf 1564823)) (node (lf 48933972369477) (lf 12819185706) (lf 48933972369477) (lf 48933972369477)) (node (lf 16443662547) (lf 1044956066809085972) (lf 16443662547) (lf 16443662547)) (lf 3375481)) (node (node (lf 92919941079177) (lf 9150548930943806783542) (lf 92919941079177) (lf 92919941079177)) (node (lf 16711885013) (lf 990899676537126980) (lf 16711885013) (lf 16711885013)) (node (lf 1121531563521933528) (lf 129753513033766) (lf 1121531563521933528) (lf 1121531563521933528)) (lf 107213659013160)))) (node (node (node (node (lf 1106053) (lf 100066497396790) (lf 1106053) (lf 1106053)) (node (lf 1400973) (lf 1117005965339246656) (lf 1400973) (lf 1400973)) (node (lf 9224371956933029609626) (lf 1044946171204460618) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1007727) (lf 9002920928561263624234) (lf 1007727) (lf 1007727))) (node (node (lf 1155085) (lf 131954482577520) (lf 1155085) (lf 1155085)) (node (lf 1597507) (lf 12818907144) (lf 1597507) (lf 1597507)) (node (lf 16443613413) (lf 8560090965708674318344) (lf 16443613413) (lf 16443613413)) (node (lf 3227941) (lf 8117459203021131530290) (lf 3227941) (lf 3227941))) (node (node (lf 12282159239) (lf 117653516058652) (lf 12282159239) (lf 12282159239)) (node (lf 1613965) (lf 134155384815636) (lf 1613965) (lf 1613965)) (node (lf 16175177963) (lf 972867685371379732) (lf 16175177963) (lf 16175177963)) (node (lf 3424599) (lf 8707908156658962727000) (lf 3424599) (lf 3424599))) (node (node (lf 1400995) (lf 9150548923247225389096) (lf 1400995) (lf 1400995)) (node (lf 121510599237843) (lf 14496292952) (lf 121510599237843) (lf 121510599237843)) (node (lf 16712114419) (lf 129753378816036) (lf 16712114419) (lf 16712114419)) (lf 13086752803))) (node (node (node (lf 1409392645) (lf 13087244346) (lf 1409392645) (lf 1409392645)) (node (lf 1071961176664227982) (lf 131948912312384) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 14832845012) (lf 1044956072647655516) (lf 14832845012) (lf 14832845012)) (node (lf 1958111) (lf 14496235576) (lf 1958111) (lf 1958111))) (node (node (lf 5301739535) (lf 783705503892357136) (lf 5301739535) (lf 5301739535)) (node (lf 1630279) (lf 1004392886252634124) (lf 1630279) (lf 1630279)) (node (lf 16577781927) (lf 9395404812) (lf 16577781927) (lf 16577781927)) (node (lf 3277107) (lf 990900775847247928) (lf 3277107) (lf 3277107))) (node (node (lf 14698111123) (lf 117656066375708) (lf 14698111123) (lf 14698111123)) (node (lf 1974479) (lf 945860936114782244) (lf 1974479) (lf 1974479)) (node (lf 16175194287) (lf 14764703764) (lf 16175194287) (lf 16175194287)) (lf 3440993)) (node (node (lf 88859811120682653817520134) (lf 1080959575597252654) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 103367511432038939215151126) (lf 1004418177570586674) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16712130803) (lf 8117450188125295378468) (lf 16712130803) (lf 16712130803)) (lf 95668450738204))) (node (node (node (lf 10134560903) (lf 136347495432227) (lf 10134560903) (lf 10134560903)) (node (lf 31339772698647) (lf 963886876812034132) (lf 31339772698647) (lf 31339772698647)) (node (lf 942183) (lf 8707493781512778776584) (lf 942183) (lf 942183)) (node (lf 3162371) (lf 120959567364166) (lf 3162371) (lf 3162371))) (node (node (lf 1224996691971784712) (lf 1080943082922835984) (lf 1224996691971784712) (lf 1224996691971784712)) (node (lf 7047159877) (lf 990868890211549196) (lf 7047159877) (lf 7047159877)) (node (lf 132506789388457) (lf 97865930522636) (lf 132506789388457) (lf 132506789388457)) (node (lf 3178821) (lf 1062977062656868408) (lf 3178821) (lf 3178821))) (node (node (lf 778255) (lf 819747495050919976) (lf 778255) (lf 778255)) (node (lf 133605092925651) (lf 1004411579695415334) (lf 133605092925651) (lf 133605092925651)) (node (lf 16175194345) (lf 1044942872669356052) (lf 16175194345) (lf 16175194345)) (lf 3285391)) (node (node (lf 31338833174565) (lf 927841584031465526) (lf 31338833174565) (lf 31338833174565)) (node (lf 53332287348821) (lf 127556167467064) (lf 53332287348821) (lf 53332287348821)) (node (lf 113643749955258445950812216) (lf 9003001990056021557284) (lf 113643749955258445950812216) (lf 113643749955258445950812216)) (lf 92369916002344))) (node (node (node (lf 9731907717) (lf 1117009268907638868) (lf 9731907717) (lf 9731907717)) (node (lf 11511308769138242404392) (lf 1117010363654537302) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 8929278100447367282850) (lf 8117315064743311228936) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3457297) (lf 127557845188696) (lf 3457297) (lf 3457297))) (node (node (lf 945853788618670227) (lf 92367298560028) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 15772278987) (lf 14965735444) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 7305793435686459179020) (lf 16846266603) (lf 16846266603)) (node (lf 3244363) (lf 9003002007648207601732) (lf 3244363) (lf 3244363))) (node (node (lf 8191210140627507527822) (lf 954855485616947240) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 64327672045651) (lf 1062942977796333610) (lf 64327672045651) (lf 64327672045651)) (node (lf 16846315731) (lf 91270471270436) (lf 16846315731) (lf 16846315731)) (lf 3506553)) (node (node (lf 92919873962120) (lf 9150666024534118629430) (lf 92919873962120) (lf 92919873962120)) (node (lf 104576584825608357357961290) (lf 1099000917779185732) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 8389615707) (lf 8560090982201348735014) (lf 8389615707) (lf 8389615707)) (lf 95662008434734)))) (node (node (node (node (lf 1138823) (lf 107214598307894) (lf 1138823) (lf 1138823)) (node (lf 1941645) (lf 116554675683392) (lf 1941645) (lf 1941645)) (node (lf 68725987057755) (lf 1004421478253002834) (lf 68725987057755) (lf 68725987057755)) (node (lf 115457138689183988937637950) (lf 107764085456946) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 1206980094371930122) (lf 79169132396560) (lf 1206980094371930122) (lf 1206980094371930122)) (node (lf 680003) (lf 882780300131205128) (lf 680003) (lf 680003)) (node (lf 1892455) (lf 1044909887320424456) (lf 1892455) (lf 1892455)) (node (lf 3162407) (lf 8560235103986494619698) (lf 3162407) (lf 3162407))) (node (node (lf 14563942537) (lf 136347495432220) (lf 14563942537) (lf 14563942537)) (node (lf 15906414733) (lf 11006631972) (lf 15906414733) (lf 15906414733)) (node (lf 1974509) (lf 11140382740) (lf 1974509) (lf 1974509)) (lf 3391835)) (node (node (lf 1315106069458231330) (lf 1116985074618466344) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 134704470319301) (lf 15570821224) (lf 134704470319301) (lf 134704470319301)) (node (lf 16712114389) (lf 8117369123332002562084) (lf 16712114389) (lf 16712114389)) (lf 783715955024183312))) (node (node (node (lf 4630683653) (lf 117658683621440) (lf 4630683653) (lf 4630683653)) (node (lf 11289920813158002606098) (lf 131949717749824) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 778319) (lf 1099000919389798492) (lf 778319) (lf 778319)) (node (lf 8658067577) (lf 16375513144) (lf 8658067577) (lf 8658067577))) (node (node (lf 9731956875) (lf 8855220860888101011472) (lf 9731956875) (lf 9731956875)) (node (lf 127008023109831) (lf 1004400582834143244) (lf 127008023109831) (lf 127008023109831)) (node (lf 66528037642343) (lf 90169349013516) (lf 66528037642343) (lf 66528037642343)) (node (lf 3359035) (lf 1044946171204288568) (lf 3359035) (lf 3359035))) (node (node (lf 51129237020685) (lf 119855089664028) (lf 51129237020685) (lf 51129237020685)) (node (lf 16107815056) (lf 990896932388569124) (lf 16107815056) (lf 16107815056)) (node (lf 16040911023) (lf 107756703383572) (lf 16040911023) (lf 16040911023)) (lf 3539297)) (node (node (lf 127005338443943) (lf 954858784957300782) (lf 127005338443943) (lf 127005338443943)) (node (lf 119311441748119) (lf 1044932977064927282) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577880279) (lf 8117459195324550135844) (lf 16577880279) (lf 16577880279)) (lf 13086752796))) (node (node (node (lf 13355835527) (lf 10939760704) (lf 13355835527) (lf 13355835527)) (node (lf 65424633258023) (lf 1080980466318442580) (lf 65424633258023) (lf 65424633258023)) (node (lf 1925349) (lf 891787497707831304) (lf 1925349) (lf 1925349)) (node (lf 3260675) (lf 115462277578826) (lf 3260675) (lf 3260675))) (node (node (lf 10805715081) (lf 8855391997673941401616) (lf 10805715081) (lf 10805715081)) (node (lf 1477237858288320580) (lf 1098983321835044876) (lf 1477237858288320580) (lf 1477237858288320580)) (node (lf 9150666052579048063144) (lf 111060070252556) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3342661) (lf 8117459212916736180292) (lf 3342661) (lf 3342661))) (node (node (lf 1319055) (lf 819747497601056808) (lf 1319055) (lf 1319055)) (node (lf 120410953375891) (lf 972868785353195558) (lf 120410953375891) (lf 120410953375891)) (node (lf 1990771) (lf 972886377069330452) (lf 1990771) (lf 1990771)) (lf 3482023)) (node (node (lf 57728185999399) (lf 1116992771199598646) (lf 57728185999399) (lf 57728185999399)) (node (lf 8120901719) (lf 134155384815672) (lf 8120901719) (lf 8120901719)) (node (lf 136905775456473) (lf 8117333095634495160358) (lf 136905775456473) (lf 136905775456473)) (lf 954855485616750627))) (node (node (node (lf 1006739467) (lf 1117010366271782998) (lf 1006739467) (lf 1006739467)) (node (lf 67623924949035) (lf 1080983765658763354) (lf 67623924949035) (lf 67623924949035)) (node (lf 7047258181) (lf 107761266884616) (lf 7047258181) (lf 7047258181)) (node (lf 3227925) (lf 129757136912476) (lf 3227925) (lf 3227925))) (node (node (lf 1243039678521843730) (lf 963865983540641820) (lf 1243039678521843730) (lf 1243039678521843730)) (node (lf 120410416439435) (lf 122608834625556) (lf 120410416439435) (lf 120410416439435)) (node (lf 16846250187) (lf 8560181039900245147660) (lf 16846250187) (lf 16846250187)) (node (lf 3359055) (lf 9002956972751445442630) (lf 3359055) (lf 3359055))) (node (node (lf 6509830173) (lf 1080956277062369320) (lf 6509830173) (lf 6509830173)) (node (lf 64327135158293) (lf 1564728) (lf 64327135158293) (lf 64327135158293)) (node (lf 2007157) (lf 9002758795676143108132) (lf 2007157) (lf 2007157)) (lf 3375485)) (node (node (lf 127554691563656) (lf 6442975290) (lf 127554691563656) (lf 127554691563656)) (node (lf 121510733439179) (lf 1004421477447696454) (lf 121510733439179) (lf 121510733439179)) (node (lf 16846250203) (lf 9002893904764476096550) (lf 16846250203) (lf 16846250203)) (lf 95663954444323)))) (node (node (node (node (lf 1204363) (lf 113262784528442) (lf 1204363) (lf 1204363)) (node (lf 11142328850567594852366) (lf 117654187327552) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 68725718605853) (lf 1044950569250971730) (lf 68725718605853) (lf 68725718605853)) (node (lf 2105567) (lf 120958225186866) (lf 2105567) (lf 2105567))) (node (node (lf 9731940491) (lf 756683906128085008) (lf 9731940491) (lf 9731940491)) (node (lf 1728707) (lf 1004418174752014344) (lf 1728707) (lf 1728707)) (node (lf 6912794663) (lf 8117477194329896861704) (lf 6912794663) (lf 6912794663)) (node (lf 3162411) (lf 891820483057057848) (lf 3162411) (lf 3162411))) (node (node (lf 14496743560) (lf 113258019799068) (lf 14496743560) (lf 14496743560)) (node (lf 12322920488879339913230) (lf 882795693293994020) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 7584211047) (lf 1098969576328445972) (lf 7584211047) (lf 7584211047)) (lf 3178845)) (node (node (lf 1384613) (lf 1116985074887098408) (lf 1384613) (lf 1384613)) (node (lf 134705007206597) (lf 15839518828) (lf 134705007206597) (lf 134705007206597)) (node (lf 8121147507) (lf 909817289648832548) (lf 8121147507) (lf 8121147507)) (lf 107212047908880))) (node (node (node (lf 13221568645) (lf 119859854393408) (lf 13221568645) (lf 13221568645)) (node (lf 1089971177395601554) (lf 954876379022393422) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 12987084341976450695256) (lf 630578715964833800) (lf 12987084341976450695256) (lf 12987084341976450695256)) (node (lf 8658034801) (lf 118760409858116) (lf 8658034801) (lf 8658034801))) (node (node (lf 11745222791) (lf 7896026197850478526480) (lf 11745222791) (lf 11745222791)) (node (lf 1035945575395639430) (lf 891817738975625228) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 66528037642281) (lf 8560027917512914272268) (lf 66528037642281) (lf 66528037642281)) (node (lf 3350935) (lf 990907372917112888) (lf 3350935) (lf 3350935))) (node (node (lf 270359) (lf 1117024657037197340) (lf 270359) (lf 270359)) (node (lf 50033483997203) (lf 1062939679261450276) (lf 50033483997203) (lf 50033483997203)) (node (lf 62129856946281) (lf 120952453529620) (lf 62129856946281) (lf 62129856946281)) (lf 3309923)) (node (node (lf 127005875364007) (lf 981880382721572910) (lf 127005875364007) (lf 127005875364007)) (node (lf 118211661586583) (lf 122608700391480) (lf 118211661586583) (lf 118211661586583)) (node (lf 16577650871) (lf 8560199067492894195748) (lf 16577650871) (lf 16577650871)) (lf 13087014940))) (node (node (node (lf 7305658333200028598407) (lf 113262784675918) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1107989974220161190) (lf 1080980467123880020) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 1925351) (lf 90169080578056) (lf 1925351) (lf 1925351)) (node (lf 3350935) (lf 129755928952906) (lf 3350935) (lf 3350935))) (node (node (lf 3422724115) (lf 819747494782369820) (lf 3422724115) (lf 3422724115)) (node (lf 1477237858288304136) (lf 91265840758804) (lf 1477237858288304136) (lf 1477237858288304136)) (node (lf 1117024664621449384) (lf 127552744914956) (lf 1117024664621449384) (lf 1117024664621449384)) (node (lf 3375433) (lf 7969939303522319876164) (lf 3375433) (lf 3375433))) (node (node (lf 1269903) (lf 927833887450021928) (lf 1269903) (lf 1269903)) (node (lf 8929206032956583854226) (lf 1044926379995160614) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 7986896947) (lf 990907372917112852) (lf 7986896947) (lf 7986896947)) (lf 3277173)) (node (node (lf 57727112224777) (lf 954863183003811894) (lf 57727112224777) (lf 57727112224777)) (node (lf 8120967257) (lf 945863680263340100) (lf 8120967257) (lf 8120967257)) (node (lf 141303956185305) (lf 111061815083046) (lf 141303956185305) (lf 141303956185305)) (lf 92369916264488))) (node (node (node (lf 9597722763) (lf 131952334995552) (lf 9597722763) (lf 9597722763)) (node (lf 532543) (lf 136347764326496) (lf 532543) (lf 532543)) (node (lf 7315693605) (lf 118756383326216) (lf 7315693605) (lf 7315693605)) (node (lf 3391773) (lf 134156257230956) (lf 3391773) (lf 3391773))) (node (node (lf 1237015) (lf 1116988373152940060) (lf 1237015) (lf 1237015)) (node (lf 1941707) (lf 122609640030228) (lf 1941707) (lf 1941707)) (node (lf 1941613) (lf 9002920912068589207564) (lf 1941613) (lf 1941613)) (node (lf 3162451) (lf 8560280150977884684358) (lf 3162451) (lf 3162451))) (node (node (lf 1319057) (lf 927833888658145320) (lf 1319057) (lf 1319057)) (node (lf 64327403610181) (lf 14966882372) (lf 64327403610181) (lf 64327403610181)) (node (lf 68727597867093) (lf 11006312484) (lf 68727597867093) (lf 68727597867093)) (lf 3473789)) (node (node (lf 10994736881380117200906) (lf 1117009263874179130) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 138003542139035) (lf 1062972120894373958) (lf 138003542139035) (lf 138003542139035)) (node (lf 114852675792889672658419804) (lf 8707908129171172032550) (lf 114852675792889672658419804) (lf 114852675792889672658419804)) (lf 1080959575597105187))))))
set_option maxRecDepth 524288 in
private def p27300 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36394800c8e4b1ca439246678e52199a383c7290e0d1d563ab87548df71d5c37d46e58eae1b92385c76b0e151c3e3b5870e8dc71dac371475f8ef61de238bc77b0e2d1ae63bd86b88e771e1c39d465b8f0e196a38ac7870e291c363c3870c8def1e1c37b46b78f0e1ada3a7c74f0ebd1c8e3a787228d6b1d3c35a47218eca1c82377c7650ddd198e3b286628d671dd435946898ee61a22327c7730c9d1bfe3b986fe8c2f1e3430b473f8f16185a39ec7890c2d1cee3c2861688a71cf422947398e76114a344c73908a51a1e39f845282a31a240a8465b8d0e0542006c65b0019195e32b800c8cab1954006464f8c9e003213dc28104f509f6140827c87e710cc1f943af886a0eba1d8c43507610c7e21b831e85cb0a5417242e9852a0ba2171c29505c50d2e14b834a888710c4221443f886210fa220c43108813c561c08f149beb05f46fa42ad85320ab27d5c18d1f553e5e21d8f969f67063c7d94fe182f63e02789c6491e253dee2b98f7a9eab0a447aa4fb188fe3d827b6c2811ed91436144850c84570a241154231851208c2196c43d0659102621c840885f30a7417c425f850e097a131c28704c50996143826486b30a7c1ac41c9831a07220e2c18d0389072e0c681ca86c30a7c1b0435b853e0d6a0e1c18d03850afe14d82be879710ec1e543c988760f221e3c43b078d0976143825c84c30a1c130423f832208fa103c18f040d0af614d82bc85730a6c15c42bb85360aea1afc29f06bd0f0e21d83c2878b10ec1e2441188721042206c4390819102e21c840a881f10e420742c185360b027d4c29f1f5111b62368fb09e9f10ec7a74f59850e3d627efc77b0ef2180a116c1c3039212ac1164fdd862608627edcd910bfa362a33dc7290cf603e234dc76b0d351c4e39a87129fb314bc2aa4d1f9a32347a7ebcf8d0ec13f5625784a70bc5089e319822702dd0b0602e84b1058102ee05f80bb00453f4e231801d038d3b7e14385b5020e09826fac4310c92110a68ecd1d06d20e0c1bf8d489a3b34741bb83731a9534766ae838b1dbd0d7614f835c9a33346468e838b1be934661bb83731a313f462118fb49f9f0a2405c850c9f9b04a409d4fcb86ee3b827e4c131016e05ba7e3c48709b53f160bb873702761a1636686849f6b05f47da412d825a17cc19d83f29b5f05fc08c4d119a2236ac68583711b5d111e2188446855b00fc1564fc388760fa27e0c4a709b53efe295852908dd3ef6143810704b93eee39787698ed61da27dcc43102ee108c2214eef9432288419d8a289bfb35ac77783751e110d762b9835c9bef10ec78f8fab0b760f2268fcd1f1bfa0dd46fb4fb79c8e34d41ba8e6a86bb03b41ae4fb5886219242218f6f1e393ece14e84fb08dd3ec6231801d03911d060a9815d02311a96274807908a607f43a086bf0d493ebe0ad816902313eb67d38fab80a207227d4c43908760d627d3c4af095618ca11bc189046d34466e18d0d06da34426e1c38706ea370a7d2c29f06b93e8e0bf81209f43041c1314f9f8536129415e4f9d831a129c0e2465f815a088224ec49d0abe095c22981af0cbe1d02117c289045d3bee1158ee98a6e14cc2374ed59df63ba41668ed49df70b4c1638efa9f37188c30c85e89f3318e43014f9782120f1a7cac0331f2711f415346d58e521b527c8c0e1006a0ddc7a88f8f9e8e03e27c6c7290cf53dae14881371eaa3dac7c5c6d70cfb1afc33e4f8988be11842fc4f8788ae11642fc4f1f89623c7a7c2c523050a02b410f428d8c7609fc0be828c9f0718f41454f81886219142224f7f8aba0e0c06f80f9046e1ab433a4f7d80fa07f2356c7730d593bd67be848308fe3bd27becdb308f636d2091cd8103a2377208fc11f02aa048a7bdc0ed06c13c4e13f8f129ef31b04353c7870d4d3dde396867f8ef619fa0e3c18d038d3c7e0c68f1e9eeb051c0664f738a4615227b8c43102fa3c4c2228f6f8d921cce39a87329edb17cc096827a9ed70e2c06f80fa833711e40cd45eb81aa01d22f3c5eb0c36179a7b4c7470d1d3d9e0ef81989ecb17f42854f638bfa0e242c44f61830600c40ce4f5f89ce141a7aec50b1eb71b443a3c7650e8d196632c875f0b113d662df811304c11bae37587730d9d3d5e37587730d153d56240803707160a9a7a9c37701c203ea7a8c48303393d3e2df8113078d3d360bb815108861a1c3c3872a9e970a5c2ad80e1069519b606787790ef619b27a4c0fb1e8f1a4433cc74f0cf13d1637587730cc13d0e2e985d90c653d060ab8155045e18a4131450d8a5e08ba284c5d70bbe18ca225c50d0896142279fc4e70a153cf61238d429e771ab43b9875c9e730a241164f37887a14e41964699820e046232fc65f0d313cd63ae86d98ee61baa328c6510db11a7e3b9869e8e8704240b747058cb21c12329c6530e851abe32c86ae8db7194c36d4f338dde1d943814f318cba1a8a797c50b1e5b1bac3b987448de718e42a44229851208a232ec65d0de51a5e3b986969e570a641564f2981a23c9e398866f8eae19ba088c10d0222008a792c10f0216008a791c1050206008a790c0ad019d3c7e02e81c89e3b09fc1464f1b88ea171c2c04f19870a0db476141998306066278bc05500b205ba78ac36706f2357a656cf151e2e009c0158cac9e2f3c546288031187d3c56014802f006a3102789c17d0515) (ReplayFast.packedGroup 6 0x14c15f512980fa13ac174512780f60262892c6d5054d448e2e283830b0d448634986670131447e348874f0b0544762ee911b8ace166a88cc03501f1445e143911581da15cc11f502d811e40b2882d1050129444e23f8506a2231aac30b510f82ce056408c510d8086124c795510b8aba037c33d826922111ac62ae80df221619ee11b867b0d61442e135910981f23f5c2c35073a0e60262883c07901314416331868ea207122c7955101806a43fe07c8f47033543f601a90fb81f23d1c0cc50f9876643de25282bea1eb12441ce82aca1e706742c390f18e9e1a42877c491055943b62ae8586a1d7122c15650e99e4e431a873c2870512439602881c2a1c7148c2a350e1850217c439d50df8c8e40ce0bc9032a1bb063c0c6822aa1b7192c26985548adb15c42b646058be2181286cc23d01de159c1245087804602ec84350d7806a065286acf39045e080c0db846ea1a7168c1eb85cca1a3193c835c67501f11c4605a906a8df7186c31485548c1302bc388870d0df61cac18f8609218d3f9631d8fe4a19f01bc0358022a19b04a42f8827aa19718ec20b8444a1931924863c17b088d4316212813ca18739441638e42a18310944c550bf83b6363285ecc751c66077c6bf50bb9e4a008c11c8260a173107c20e8a5a9df312f44ca4ee79df23b9c1628f0a94df12f44cf4a6587be0f4c532841714dd42de6c481dd1cdd42d608983caa16703ac073816ea163130416e50af990a0b1c72950ad883e0ba2855c27d0d731ae436150139ef2087a26fc17d2025137626e845509bd3dd60b986710d063dd2838c1730c8a108c83850a99e4e0332853c0bf037a08ba852c34d078d428e02481aea12314e484850a19fe6283a84fc10b04b9427637d8730a137044c1e4509982120f227f2c4431fca180a84bc361074d409e31d9026a12b02ec1175093853e0a742055091818608ba847c2f50262103a846c11f00e23c8c08e504ba0961be2845c12f02dd42261f183c8a10f080479c465b85021adc32d827b01fe08cc1305065836608ac1148629210d0c7618f831d09324194174508782ca098a351cf8d0d454216258805d057d3fce0618ff2a10719a436b41ff83fe0124006c00d0d45420617486ef0ca941fe7f28442a0fb12b415f421d8d4e087283dc107023941e60be900e8e2f1c5c39650779e3a04f434186c88d5f04241e546578d5e195a83ac1f920a13fbe26080691fdd41ce334874ca0e3414c7f0506f8c7a40ca836c5b70c6541ae293831c8adb15b431950698ca61a32833c6c90e66111a832c65d0d0d418e0198098a0c313e4103505f8c7a3c7282ec72f20b71b8c16e505982e6149482a5057815a033282ac4250c761112829c7310eaa19bc39586a7015a148c7b9865f03b2033a828c1290be209f2827c4911e551d0e21d8742a09b1b94398504b8e1e0ec2800d0010a8d3f9e3228fe71fc140c63239030a0933c9c22350478d4e19aa822c1650231410e7928262a08302d418f503f8a2a11ba81ec3d3056240ee2d68101076114962f881290502109431d817708621cac39686b70cfe1d7c13e827b027604f430286031e8201e4274855d01be141c3a2869f0d5a1a240fe82370b56149439d503980e605fc06c5037820e0982806c521201940d605690339e3a40540665031a036400c2a3502f8d0a1e0a340c13d0d020332816c1f9043140ae02881c6a0530bb420550279fce11127bacf750279409625381c6a0471a1437450218256107c80fc5ef07e9407623f8fb10a973da428545458a9618242a2501b82ea40663238f1ca02f02bc78e80cf202b19c436450138c923c72808c1371a61403e3248f1d1ede1112806c0af0639402e24484daa0131d542a45007825204f2802c52105620c7a801c6cb0eb540067fc84469fff0ac416e4f939f2601d27fec12b0bde3fee19d83f29ff31ccc3ac4ff79efe033a7fac52f1e713fce29c8f389fe3149c1104d1d9a3a3eda7f7c0cf1efe1522340c66f0d013fb62468fc09fd71c143694fe98bde0fca7f3c6051fcb1d7c3964fe39fc23f2679380ce9f5b07646c64fa18e761caa7c9c04d009e05ba7c8c00d0d0d3ca67948fe09f07054439f4f7f8ce61d6a7bec0af019d3dc66c084811b213dae31d842508853d961b98d249ec71d542a34f518a5e08aa7a6c6bd0e6d3d06301847b0c09089e14482268d4b061c3524f2188623d32116c18d04593bee1438fa0893b061424e4df785123bea3c6c18d1f591e2e0c48f7e8f1306346fb478788f63d8a3c2c47b1ec91dee13f8f708ef310e47e4412d886604b232fc2850cbd1dd613f8f828ee7060c7c8476b85223e4a3b2c0371ed51d5e2758f7c8e6b05647a04729806a3d420cdc18303351c7601d85ea846b062411a41958306065210fc285043d07fe0c381fe83fb061c0fe42eb852a0baa366c1791e4111162188444835f06140d741ad830a06b20d8c18503610886142822085cf0a541734279850209e210ec2850439065e0c18196833b060c0ce428b84fe0a2a153c291054d0ad614982b4868f0a5c1a34349852e0d221f8c43307e10fd621983f4863b10dc18e43ef88660fba365c6cd0d951af636686bc8d571b34355469d8d9a1a72339c6cd0ce5054639a81508d071cd434146fd8e6a1bf2373c7350e3919c639a86708d7f1cd437346958d7e1a52334c6bf0cd1)) (q (ReplayFast.packedGroup 6 0x2d1c5c28a8d096a0b545fb4f7b970a2a3401581df08f20d8c57491fd21f52d1e5748b4723963dec1b1837523c647927bdcb85151a077c8fe802b21fd2d1e5c28a8d0056077c21d8439053e3dec5a391d323ce46ac1b1913915d1474e21d8439053e3dec5a38ae923d20d8c1c5835b1f52474c8f251e9970a2a340ef802b2271479621d843d23d12fde8f28bf6a4030e4c8d551fd81c2037c8fe91cb0ae62d1a8ffc6931f1a03ca8fec43b0872036c0708361239547d621d84390ab615748e58f7b168d47c6070836b01f147ae1bb8586968f10ec21e8b46a1e343c40cc4b47975a0b045a3444982d2056c224811ca39710ec21e8b5505822fd2224c4491f5d2b060ee8198889347f48df8499239e2fd48f891eb1582038424d8b49089212d407c86791f1a1b4c3b091f523ce48041ce91caa3eb11242279160a397187c31590ef239547ae24c849b06c60dd41bb91eb21de479a560cac1006a47d2560c025093612648e78b4f00a22ba40f3802f0bd62b028fec49b0932125c0b4862b04c247c48fe8b4f23fe00d401491f51532079c7d551fd892e47f2900c2a723d547fe8f881690c56098424c849b092e187c25a8faf239e2d3c5d68fab039a079c8fa913906c63f0c2f191ab21de2fd41ba91ea951b10ec21e8a9905822a328fec43b087a0ae25a4c43b087a2f0c1608b48958310ec21e8ac0a3eb10ec21e91f495c72bec8e18ae29e532bfc8d48aea97cb0b241628be494ef05ec794494194ee25028fdc395235516062fe858094ef29dc20c8a7c970b473c5c251f9854e420c04c51f78db245727b3c4791ecd47d624d849916232c441608b249beb05f4324828b1ede37d28f9c53d066d47c621d843d0936126457082c115ed475621d8439072247528f7c0131e5547b6057817b20934124067400b87da0a548a786f10cba1c14343800b069547ae21d843d093612648f4cb4d05822f6a5fbc43b087a2d641608bf6a3cf10ec21e8b65058230028f2c61f0c56472a8f1c491055a3eba7b0c4791ec147860ee819aa31b0fb48c6492b8ab646ec7a9491b87da246c158892a8cab1954377915ca3bf3eec2e851dd8dd61daa8edc4e70e061c1437786d305d2000c3b551d9806e03848bb876aa3af139c1f682e2a3ab0d6c7d491d38026116479551d1872e46aa8e7c43b087a469a8e6c6590da5472e2f18fc2a3930264332867901f9471e1c882aca38b119c1b04929887224a452a841914b5470e21c843d2383022c27d82f89f1700bc070829706ea3e2c7ca516581c202ce01b9164816302c4059864ea37f10ec21c91a8a37b03e48ddcfd70b1146e61308263047606ec23751b7a3520e9a8dac177235e11127c5cf8b01e9404e05a8527202546ce804828aa36319147f091af9ff2152281cc0a32071402680486c6a35b10ec21c80db01c2037c5648ab70ae60d828d5c5671f5146a614f8f7a95832b041608ab0a34f014c15d51a59252248620b8920a347139c8b6c47d22d946861cb82aca33f192c2f4519da1660e4c7d241ad809606b28cdc451069546667a48fb0a32f1bd48cac67d01e9464e34a8fb0a2eb081c10c516780f602528aec07b05cf139c1735149a2ea1c2285acf8f1f6141de2df90b49e5f01ec2738f2f05cd2ace01c8485054d08d65bd8235162a121401c836322ba12148b3423596f62c545f68ab3046a2dd25b3c54b033108d68c78b67046a2b941c08375172e2e2c8a48b8c846b2b9406f8387168a074c242803903321a2c356823484eb05d483b4235896a18c431082170aaa2ddc5a281a7050e09340f8823512a2237c4ac827502ea191c83b4b67841e2d9a8c6c0e32319464624280390339463e2429189807246228c6c5610695462e1268270a31345740ce450b89d2142a8c3c6cb0ee14616240803723061b5c153518381be45d2892d1250ec1460622b84670b3545fe1f6834a8cf7037c01b867aa0df05e4837517d894a44b28bdc44f046d2fb65f6917984822c528bbc6d722eb19f407c51738c9e19d28b4d1690e96142a2c1c75d0b0545c601b838b01c2459607c86790da63d525f6d165090a120c1218beca2cf00e48b38198a2df00e48b15167a2ce2d128b6c2a71eb6141a8b2cae516ee2dec88b916522d70dd45c55165968a00e48b251698daa3d528a3c487228d459e0e78b76a2cb073c8b1d15d033145862e38586a2bf0dd4153515da24a1a4a8a7c07b07da0ba28a2c197215b3da42834b45a2be0c3c856914f228a2d140e681df22c142b68a7915d228a11e40cc868b0d261a3c36c86670e8e458c8af915d228a453c23c8ab305f60c2c5c38b911e7e139c856516397360c348af5161a1ce2a3a8afcb7b229e2d1489a8b81858a2e028aed145006200e4559830f16f5456e1b180df01f1456603d82e6a29f453c5cb5145a29e2c545cb8b45228a44d45c082cd151d455e2b38fa4a2ab12241ce8f2aa2a7038407c515187463caa8a7c287168a0a247ce81eb221d45362338206a297177426a514984924476244911ca28f154426a514583ce439a4f1c26713c541a683484c4a28701e404a514188be072a89fc4fb0116081a89ed0f10f0d44ee27582e6a24711d4891513981be43fa891c55d224544de313816107220e642065135850e0a24899c4b100ba072a898c47f033a3da479f50ad80f642b404c512f80f64482896c3b32257) (ReplayFast.packedGroup 6 0x3fe67fc8544a55738bc73785c71ce54aa61638cf6a00319148004f6f82fa19242238f6f09bd4a9e8019018a373499c8dc409d8402027410c52a58bde04ac20f83f28d7f3ffc35f86ba9e9b3e547a690508343068403881f6a4b30d3c1f19258a54705740b2808d1e454a862bf83db08423f92945c04b035d190e321928aa53f105c488529d82fa111a94dc75f0bfd18c63188022a53307dc0f8806d0395477e32085a307aa477a94bc0ed06bd4a5602b83caa5271cec2fd85cca52316941349210a453012c91448bf8b4622fa947c42d06c20e92946c40902654a2e31b8a32a513067c0f845ad884a16b2318c6310c5e0394916504da09a0b72943c6410c8628ba942c419145548463219210837306e485d528389ea081a940c48924c149fe25482b8a4130554904527d92321064516524ba4aa492a93cc18f0316086293bd27724f2221293bc3df24ed49ee0cf81f6a4f30f4c43c527787ae21d2939c6310c4a18bc30e92729dff3bfc1638eeaa4eb020403f816e80af015c15e52338b460ac491983b0931f265c1e9898ea4e73e9c0e55271885a1022937c41902563c8291ec425247a4312934c2b124d2111a936c4a109b149a684e9040a30f49a408f477582ea1dd48c3925a8a771184233853aa4d7098412f810f038d40be213902ea4d304241f45267831a064412f5265a1c217c43bb8602a4c712f42e8526189421352614c5351851497e30e86290b1a49761f385e4869f0f8c1a7525b8c6e15fc2e75259a4aa11ba92bc1012419495614f829b0785494e0c8829f0ae611ba928c2690135493e11d9036a49b063c0c691f4a49704441e4434f869e3e5a924c57f0c05491e0bb8896a1130424844524582120f8c8524d578792355c1e1431f816a040418f502f8c0640bc09d507f8be209e22d6d07f0c090c7e15885ad063d490e0708b58a483130c16f523f8c82111a132c11304c93f167e28444a47b3ddc221523b847e0922825c63b0842110a18fd04b063d488e19d83ae9acb18fc25e83d70a86488c7ff4d57821a0d7a6a5cd4b1aae0b146b25239881e10240978fa4a46f191422352358c8a10fa919c14b063d48c601c82a6a45f166424a52158b324852916c0e902dd48ae2fd873aa453127c15a52278226098a912c0390331488e35f8758835b127c0d6522182ea1dd27abcf5705d1487e2e184dca43b0e2c8c7521b857a02fc11449e194ba286413489e0a43325dc1348958a42f01640e4521585521252903c641240d484e02e81c6a4230a2c8c385d08777016c1dd82be9adb353c6b38d6ca4073d6c3b55067a1061d5a82dc17d20cd1be682d86f898d3480c634520f85623ffc1d8870d0dbd4136826844698c300a4630520d85620ec2905c17d07be419a904c16501b1419e32490671e25481e1ef91dfa3be111a902c1b31df5480e1638dba813716942e840978136000c04b520180a63e7a7ddcfbb088d47f63b48752a3eb02e411451e9844a14ea8b9d17301f5479e0a9815f01b1479602982bca3c70c9c845409981f6002404c51d381be246a8c1d1830dad24ae1bb892aa28b11fc8a251998062466285ac03121694676900919ca10f437484350d59dd243528b0c47522c1160623d8580a2bf00dc8af5139806a44e2862c177218940d60bc90348f1b439c3c650a9894242a260ec17b183947460188198a39700d40cc4be586e22f928d5c033054d46961f3811ca173106485c505782f2415a807c17b201d3ff620e8ffca34307ac8bf41b9821e06e27b3c02b1ecd417e24891a0a0ab05d482f4f9582ee41523abc2911f291ca60c387568307060c3945189890a0e1c8c44acb86ee2b2a8cdc079231713a40fe4ac188ee00e4560509b8b7e426a8bfc4890bba3f0287fc4a1094618ca87dc1cf23153f9e2128fe68fc7130c25e87e2a17f016c15d50a989da121c237508b89520af27bdc05702dd06e60dc82629e93078485f4d67870a0e2c6b34bcf968a074c0e78bce986f1c843814c298a6211ba60ec0ad21523f823bdc6490ef5305e0578521063d30268ae84e7063647cc2834bf782fe1de48678baf8872422a5b9c5970bcd2d1e0bb813a816302bc058866101292b2e01a892a953f30548e18b729237157411b411b82362a7c5d791d117ee2d1c5658c1706162ba46148137087610e421e82fb123630225fbc30f175d2f96070917e975f2a7c5f2811a970b038406f8bae96bb10ec21c856706c12d6601a8f4903312d4607090fc953f2a7c5a88b7e96ab46944914b51873a478a5a4c39b085d2ac60f3807488932ba408d844916912a361f6919b229d11265c28b55151a2d1c5ac844917ee0e741cc8b6516ba11d42ad830f15620bec1868b5116c6139c0054bf7a3c62d1c5ac861f087618ac25a85e307d12e165a38b59023647545a4c2c516992d1e164811a9623107c4964a8d951a2dfc54fc2c502352a36546836308b23ea4248830b16212a361b182ad06c6046c21d8439151a0d8c1668a9f06ee478c5544b11962230dc1bb8c1c96230e241b88c24951b47bc1ad411b968e2c44546847723ca010c2388f2b151a11d48f3847702364792546cf7b17ee0a6487d91e723ea0d8c57491fd170a2a3401480f91f1a1d842c385c7169143ee5fb8f7b02372e140b4815b073a046a7bdcb47162244345fbcb85151a0b4c8f24b11887610f45884b479ef6))) (q (q (ReplayFast.packedGroup 6 0x4e8e21d843d272d43c624190f10b114e860708377273f156c1a5539d825e03ba9cdc42502ee3f922c9c5b3078516362c9858d08dd4e661218f58a72f129415c53958ace0e5c2cd5271826249c29c8d3910c014e4e0f584dc8eeb09a43ba53918f064e3e3658f1ca71b30841ba8beaa717129489553898912166a9c3cbeb21ea2a9a938c12f00450bce1799270948f0f9452353858bea17dc23753838d2a493a2dbc4a30b6e11ba9c0c0db21f94dfe375807ca6fb4dc409b86f10e4610aa383c0411e550bae383876080fb10dc219807d09d60baa9bdc21b226515869ba856126ed4dc621b843326e14de606f824d12354dde219843126ed30de21984350ab60d1a214c433086a156c1b78429186e0d1a214c433086217f41b784289fd710cc21a83730ab63fac3b553778bfa10a27f5cfeb068d4dd621b843309ce0b8a9b9c1dd23954dc603d82e4a6df04dc9b58c3708554db609b842aa6d710cc21a80e106911c7e17285618db21c7a11bc561046d3e8e0358fa2a6d3139c174536787ca4d229b2c425201d1c4605a8710956300f40288ab0a6c70a1c2da8632a07f144481f536180ba4d8278bc4cd098e11ba67acf17039533c66788cf5058a340a495c13712554d8625882bc879316ec1e4535f88be115c26d535d858631e2879c48321e5247e158891e8ad715bc2b586329ddb16dc319856f07953b8e6a88eed06e23b8a9adc4a703914d662b285630c653fc605a8ff0a6af121c26a53558b6216bc23753538c8e1b347bf8f72a2cf459c7a2915ca6a316d4902534f8c8a431a17bc2f706594d3631f90c70e5e1cc43b487550b9a184c2a4534b877e016c15f53498b660f229a3c523015a3fba881c04122054af695e8c7f1cde0b4c71f53459ce639e41bc8e46a57b4af416a82cf18ed4c1e084811ca5974c1c96581dd03ae35ba9a1c37126830dbc69a533f895a18ca99ed32d09b94cee25381eea6730b1c72353379c624cd671a85fd1c6d49fe842822f0a7249fa999d0dd004602ec028822e84630634118533182f244ea997c1791e394ad625e8f7296a318fc95a47118a4e1c445a88220a22310dc1428527222208828ffc03523fe066286cc46908d64364011532d83de129c26a530188c21352967d30125a64b3a906c5a307ae483202bc46100ad4cae1d483a10b220d8297dd2fb1c8239e41c58d2ea64b4c7c9928d2b070e38f2983ce33260e35fa994c05300e94c9e72082d319014c961b683711a494c8e4c484bd130d2e065bd8b81172d4c867338e4306ea34c298fce411cca0dd4697531d8c4a18642aa52b78c7e4ada5a8c6fd0d51046e08d8b9881fb12141ba8b5081ef03f400280f6a637129426c51b58c8a46d2746c0e101be3a32808d01119bd4c661128fb6a62f191431d8a36a62b244c989ca33083e289a988ca7114fa107c49c530f93224c364cc841f11d14b9621192e4a61713042a24acb89062b2a8f4c4f523d14b6e24292daa58313fc96046438c82190a943c63f250d41062939040a49f11fc8e852278b72493a1a7c5b7069d484e2df9226816312c4909407780ee02c2984ce332612389a95dd2bb246d4b2e6f281cf1b1915362a692caa6130b14714530783a6376a982d2ab0b92172c73e53038942122c26c5301a59e4bfe1bf83811a694b560f1869b0d894b4632489789f6f014496c47218e421b4268ac089080604ca686cd0d25aa3452686c373071634320d8c04b03613d969688f651f6d4bf666f81d3198d4bee97d8d35070a349297dc389070e391a97cce751c9e0b1472052f784d2254a4b2c12b02522592976d2ed13d7099c13689eaa5eb287c1eb8a3081b302e406c52f3895607128f4c4ab23d1076663a8e3303b2376a978c4a1091a1362705c4e709d2382a977c30b218544ee89d9018a5db28c413589d2a5d725d44ab8269132d4ab60be92aca5d325d40ba88e8a55b05dc4704c4d9c66389c1698c74988f311c1628c4c94bb130c2608a5ca277400c9564f0980fa44ea6afc36b06fa3c221b4c38306f60da46af52e7996e341c09b8d8aa5cb105447352e3870a463a970c04b1f214b7e69b8d4306e634ea96ec1db18d51a863a786a098e3120c73f4c6d98da07740e78c7098db31b464b52db88fa11dc6e84ef188f211fc2428ef0a5b312ac0e352d79cfe0e2c6994c6d83a631b27b8cf71090612147234ec3a5ae0e2c1ba8ec2a5af3aa41bb8ea0a5ab0dd46e252d39ce60e2c69652cf9c8e38fc1c18d249f5b3eb464192cf18bd3eb685e8fad1add42f60ef81d11bc93d2685e8f491906077462f52d19f6e0ddc1c58e3ca59f077c0e98c6aa59b1d3c2c4c55b0b1136ae6d58d0b06ee36d2726ce4d18fe0b3473752cb8942121c26c52199c86463c6c650c3a186320c63c82c518ed430e86182cd05a638e2357c6af07d1266e90c899a931f263c1eb83df13194b2663f8e3f058e3932963c6d50ed538162738e048c630644318467b849a19ea904d2091b5d4a5e2b99296a58b00d462a52c382fe461a960c47d1de94afe7138e29058e31d2857d0af1c894ac695892bf1ca20b0c72152bf85920b3c71c52bd99060b4472152bb8c8a46ba804c6472012406a13ac12904e9461e8c38118a57342cc1ad52b7a46e12f48d752b5897a1522959cd5f06e63532958ce6f1c9a0b1471f52af99be171c67152ad8c8e151a7b2cf651a55) (ReplayFast.packedGroup 6 0x3e0629085231e1f217ca0b87fc9e0f057408e4efd85320a7c2cb83a49a33503c4324859879a215614d829f28391ae635c90cc82c7058c31948479b12073c6f04835890a4892418c5b504bd204641a884710b22154408883103da116c23188618a2e136242ac85910c211f442a486190b2204414c829b10c207b4958486190c201ec0198811003a005403a80c7012a19a436b8d192355215614d8efd10220b1478781ed10a9340e375915c90c3218400e88111a0600542f54749a59a1d2268cc29f1a5a20d41ba8e629a073464681886110a9346625a8830968f091470e486190b220440f6883090b30a6414d92b1106a0a7c6c48e6310aa073407e8d2c90ab204400e845b08c6005403a884d866a1362423c29d1cb120fe2e190fa907312148b74835853238fa418c29905364ac240ec02b08fe42b40cc47dd8c7648f23eac7dd05621f52408c29905364b22402c5230a422184a0b88048fe3188c30c85e48fa7127c94547b7833e07ba3cfc17b0c92111c39787690a5e145c86d87b70f3e3f6425a925111211e7ea0b829b053e186c431860910f61e7c1e5811524a91ede3db852f0a2e505c0bd87d3096a155430d920510311f4e32484470e5e1b8c16e829b053e1f4c83b88188fa721ec15888628f6f018428b817b0c92111c39787690f3f14bc86d94170c920a6c14f886311221e3c40c860924a221ec25a8109285615523c7c10703661cd408c4717903241dc43d43ad90b21edc4238717075a215431b8f07086205dc212941f08861cac870881c8e2f01dc3f885230a4e21341978830875b1e7c423863b084a1c5c3c7883f0bde507c0959425107205dc21880770fe20a14221926f0e56040438a881107e60f9c2da8efb075a3f4c39d93b10a4621323cfc0770fe202b405a879f066220c23c7c717085a424c0a9815d23491c5e423842502ee18ec03b801d0532118c14f8835103a04a42f8941310720f3c2218fe50e561cb435b867f219a2d1c119837707163b7c75081cb1022093468c4141884a05dc31d83cf1ffa1c5c221407790b220742f887b702521f4c4268639282e20c429084370f1e086c147884702ee10947c08fc50e561cb435b90e10cfe1d7c866859d200e050406f802f102201dc32d47d3866a1f4aa18c0af0a423fbaa17c08f200d50b6218843710bd50ae30d83caa853205c83b8874a84f509c44286451115509e31f8641110150961f0941aa847222420c887ca84314947ca5419a832109c212886aa8331ee421087be8fa71f4c2979418a83b04241e2541b8b664952783c29b053e16942d1881120ee20e23e9d4190f3e0a6414e884702f61f4c28b8319011e1edc42c941d084a1cb433f941a9dc73b8c6b483751e0d50767ca87b68fa70c443db879f108e0a6414d8313283a018403487d321862164a1081f9045607a410c54219e9a2072a0ec8470f3e05eca0b88310f6e5074398866f1ef9507e14f83df07a621549ec8838a83b3e5442c541ba00e207295bc3df256d506619b94178a72505a304c2b1207a0f4c304541785360a74061832ca82b0a6c14e852d0659504e14f93d8a8230ac4197885ea81f0a7c1ec83dd07a222149ec8874a81b0a6414d8eeb19323b5e1668ed69e6f030c79b4813902641dc432540b88aa118426393aca81315bc1ac540786420c62a02c32f26c1500ea01899707ba2612a01c3df07b22622a00c3df07b2286a910c96712ea266447490510d7248829ffc7cd12ba25ec29288e0a61f04241f2811ca5cb4b94987508ba122422c11753fd8c6610049fc53fb8b2a179a9fcc56b06bd4fde13193f5895a16fc89546f98df241029f9c645097a0f7c82653f187be130c8264f9787c63e5a813c42502ee409a9f7c331234d4fb625685b322554fae20083a6a7d30f948d353e7848e0862276c4ed09de18ca9f2c5190a2611ba96dc59509293bc62b3835e8bd318a430e85e89b673bc496d8db308e636c29f1c2ef09f94f862d983c6a7ab119c9ea528fa51e0ea29efc8a104d222729eec97504d2255a160c0b11e3e3fcc7ac82c0a7b702e411753d9821216cc1f283c6a78b04ac9e25005815e0f4c802909d269d4f5e0bb84190889417682e9236a16348dc39786e3216148fe0bd923e84cb16fc13243f787ee4a5a9eac2031bed4f4e1909360a7a313349aa53cf88c2116426a53cd83923e7402a8f38a7973e3407b434b8dfe0d2a9e4c1b3045d4f1e2da8efaa4c7168c1eb9262a78b05dc20c8f810e2e0fca884c491218b165c795464f870a46aa0d5c6ad030a157406f86890c9e06ac48d506d887641b22d5c46108b2136a2d4c56d047d050635b84250be204a482890e10c0a3d0486285a90b561a92097c55b01c24422068c12f06a6102a065c0cb028203429e1c37d06f634d22ffc57d0a0617fa9e0c0af21bd4efe222871707e942ae80d812921553fe67fc8fe0a77b073c0e88c74a5bb4b746ed51af8a4619148d7934ea5bf0fe41ac4ec39d864b7a9ddd29720ed078e25f81e2846f038c11b53b988f2065a9dbc6291f6e098a9dac4cb09a211ba751cea31d7a0dd469e4231831e08c29d9d09b0162484a9d8c4d3233d48b6143810b245a16d413053af847209729d6cfbf0aa943460c2804921a14eae1909200a75311fc856924ea0171774805431f8a4e0c7a9d3c2670352376a9d2c18700f2193a970c18525c1)) (q (ReplayFast.packedGroup 6 0x3eaa3c9c3b321091d6e01b84810d6117562ea85db0c651cfe84293f51df51cde1c383751d7d1af66c4836b1b0d1ace24284771b191a8e69693c31a5d1a16314861d0bc115fe2d884b28afb00fc03a4525883a109c2118a7488d305dc0ba81731199116e0b2811c879f191c8d943ad859a3a7a14fcceb058a339214dcc93058a325a14cc2c705a63ac2146c1eb09b1005600a83ad05320a6c22d88810c8e3e0414f87a502f234647f787e1079e152425a90c3066e0184a0b87fd051a069c94443cf88b60f3a14fc45b002a22047c083ad0c8e0a7c2a483cf8eb61b2c00a8881075a406c3df429f802a116c4408299053612d426090c300e61f8200ac0150c960f3c40883e7053e4f641d6829905360cd428b832f08b621d4435885f0f4a0ac405781791c72392c23483730a4a39542ee8fd888d3005414f93d9079e204414c829b019e018403490c308d2134c2ee87d51caa0dcc71c4525875a0f3c335866f0dee1cc4864887520821ff2236c32d066d11a614c829b053e31f472582c71c79116e1d683cf1edd037629180dc853b4ef496e428f893e0384970428d8d9a411c32f414d8d661a3209ecf270d9903760d3822080ef16d41314015802a03744134015879e00541478421027a3ed403b413d8a4a19040a683ad04960a3406e817d079e04f423187ea829b0f3c2928015051e10840a6872f0ed2037440685a508da496a147c0dd105d0a3606e8827051a0a3ca0b8525079e2024198832f0f52223c25e91ae851f1494320828d282e00541e78421029a1cc43aa832f01ba149441492b50fd50a3606e881e802b037400a882085031b3c7aa414d8c8210fa09ec29b053e208c83b880c81bb0374292813d0f7e00543dc83ad0be205f4950413d8f8e03761d6852501ba22240bb83cf0c820054438813d08861cac39b86cb029a17b414e829f0be621f4208815d02a60a6c78982691032047483b83e8829b1adc3208431051a04a4140873b029a202403b8f1304d209f4136881903f241943f3414d8a4e148c431832f111d04f6211888881bb0054a0c845b002a03740bb886a81bb0374a16845b002a216c3c985250c6e05343fa8077271e005422d85250c6e0f3c39b813c83571a8c07c414d8be20a041e785270e7e1ccc09ec44310d5037622d87930a4a18dc2f8812905020054147941706620cbc3fa87a110da05cc056852308d2053430b92650d0a1aac35e857d027a3f347c28221219a01e401780dd03f606ac8354469879e3c84435445b802a11a422d859b0a4a0a642bf829f079e18dc2f886030eee1adc866823327363b0c12483ad04da067c3f047938a4a005414d829f0b46169440945258f860054437888511220a7c41585f1050214944458805284e10c41e7829b1f721cac39d859d0d5e2042292c885002a21bc3c983cf051e14f441588910c761f0c2928fb88f3f3bdc1c58ed28f1f326464d82c5194d1c5e37f875d0b111be61628d24851b0a6c14f85a30e2d03fe0bd8fc8802b005407f828d07590cce6c58e651c8203f4697428d8c760f3c14686c90e664a7207fc7c7002a0f3c07f905b075903fe00a88910c8203fc42a887b079e0a6414f83330df21ea4863872f0ed2434c2bb83a70826403c1d6471382ae1a6237cc89102fe01cc34c881908db09a41d643338c8212f42e3888f075a09a440c810708da0ccc2e7c0731b5d11b625a83cf05320a6c0308ed505a60b343a08ed907365034849942286670f3c3d490c70e6219bc366879f101103fe07f889110aa21ec00a87e709861f1c2e7833288c7149c934433382ee477a07fc01501fe1eb43e188550f760eb4261817d04da477a080c4c11ee503fe00a83cf084a3ed41d6401d885a0e9a00ac015079e204200ac85510ea222407f84350f7e22147708637240a0f3c22d84630fc2136c261801511023e0400e87a502020184198885f1ffe359436f86e50eda4a4a080c17f0c6e1a6440b810104d6498c3b78713241a0cc442f401d9f0205cc68c8fee802b1f84261829b002a00743d280692822327200ec3cf02fe0ccc34c885f102e11b418f8fcf0ff900563f084c3003a005414d80750666217c1588eb10b9f09b41d640ff8f7e2224442885510ea0f3c07f85cf0f1e0eb40ba9291065e205c42f86990562018437c8fff0ffa1b7c83286b720ea209a3c7c88501fe1efc440878f0759173e07f87bf079e05c40ab817f022e0eb494888170b9e22043c7cf812011173e444941510be209c3d28d191dc218dc2f8819f0f1e07bc3fe81a7222103fe42a8875096a12f444085cf01fd21561f1885481ff12d444486370f7e209c197942d10be073409485f105320a6c14f82b101fe171c69c8e9f1d5a03f40cf8d9c8b9f0f3c408811724f503fe1d688271dc248141e780ff0b9e09a440b869900c201cc3d287670ffa149c36686730c2d1d9e0d9928881ff3b8490283cf0ede1d9c38986b70e76483492b827b0a4e03fc40b82330ffa06cc12e4ee185360a7c2d185a52851346605780ad1e1d1c5e2d2871690f34a6c396486586d63b8242cc3651a910f3e42c9277079a3bf491e83cd1a320f3c42a8864879f0f3c1ea886e90cb21941ed88789a3348f41e6941b07a6346291ed23d10b221d41e683d71dfa221291ed40f10d548962bb85e6a40b09fc14280770ff9410642f8fe5856241027e9c6470a91) (ReplayFast.packedGroup 6 0x468433c8b4d0d22073c86b467b8f4e0d8c33d8825090a48c48b786d70cfa07343ca85dd09121e9c1c983631f8220dc421d11904862e12412c7950bba1e9c1c9836316662b740708faf01f219e43698824906f2bbc0e78ae0904b1e9c1b1843d054e1dac2428b410aa20cdc03984dc8cf71e542ee87a706c62094153876b089a3ebc8d081ed09ba091428b8bd5161a2ee433d8b62904b1b5c33e86cf0dfe1e542ee87a707260d8c21c843d048a3ebc0f6803d09ba4d7c19a8075002e0be441287a706c62bfc575918d15f520965c280f890371e549d187a706c62f6c40d8b25104a0e4c2ee8af717ea00dc070917727462bdc01b87a706c61dac5ff8faf03da145c26e4825a7462f6c3d38363082630041d38af7237e46145d6481ba7462f6c3d38363090a45bc3ca93a317861e9c2098169087618ac21c81cf03b62d3c54c91a10f4246dc1304237849a08da40cc1ed0a2e135a40ac4a709b1203e21d843d123e24ba405d1c505f11f3e20b88e68f934da4004939e8f83156c2ae87c116651f1e27384e9165a470c58947c5887610e45dc91a918451f0e3d38363235a43f23e0d1bf16311efe34a88348f7b12f426088ec8f6b11dc01b82a68f6309b44f147a78f621e9c49447b1887214943d88415083624f23d8c4390a4a24dc21089308f4f10e43d3892112451e9e21c8425083e29423d1d1a917911e6e1eb8a4a8f2b056c0b4811c8d7717747e14681802e01d222ed1bf17550ff61fe93ea87ab1864311925c84cb18a430e85350a62096612a85e484af2f3c40c42558b2a163c237418189020e142fe91cd0ed5032612a8231031a032440d87b9274e202a064c25501921ed4118818d0f724e9c3d840c984b2095c11880ad0252032442b8181011e1f1c3404181819249e427f88570f86096428b884b1fce210a064c255039a117423280c924f221843f040c984b2095c0c080c904ca0cbc44640c9811e09541188259015a1efc364867100d2032212ac2550f4e095442b87c504ca20944464265a036221c1328f6e84ab1f3c0c0832f04aa1e8c3cd9079084a1e5212ac25504af05e440a425584aa21fc6fb87c084ab08c4056863904aa1ccc33880cf04ae3e5422387b504ca1efa12bc0610462148c0c5818d0f7a210c12b900884ab1b2480c88430d92406411880ad0a461aa41108f850d7618e42188231015a0a143da87c310361f241ea90cd04aa203a416c061023d1f3e3d587e50f9e415436487331f2a1f7a412c32f030120560bd88428f5f06440c687ae8f67358c78a8d4c84cb099411840cd82f603323d6c6450a911e460568d188a4f404c78e4181a3e60602132c6c90d8e19c43aa86cd05aa205a0c0c181104a1ecc40d9079084a20b20c0c18104b31e543d1879b20f210943d3418184b23ab40c0851704c906060c087b50f22416442b4265846219243d6903484b3221c42e87bd108604a41188527086e1efc132863d0d8209648704265846206440c6884310ba205431e8265265e21cc36486fd1fc90f5611882850322063413287bb106e21441ea85a31f4248fa756c7c110fe22346fbc42520f2212a67bc2c319ed37ce02d8f7a9acb03040114d5f80a615f269cc12b02ee4efa68cc17b1fc50006000800701f133ae23284a7094a017e02f802299cb13344488132993b282c4d689d3063e287a64cc555192f18a430e85e299273fdc5a8428d894e0a32254c4a9267d005600a93e498db0054a054c29802a42525fbc01527a12cee00a93d4963700549da458d802a1632448c015270916de00a85b6911f00549d6488b802a49c2444c0152665221600a9354910700548214881802a3c5a43ec015207d18c600a863090f700549514877802a46e20dcc015037121d600a8c2890e300545fb486f802a42a2436c015219d21ae00a908690c7005486a485f802a42ea42dc0151dd1215600a908c905f00547df482b802a37da414c0151e49209e00a8f22822300540884023802a008a237c01508dd208e25e90d28adf15bc1fc8360904317f422546578cae246a40fc81f07be0f4c43b481f91060f5c4394819968a2cec0eb8b1a82c705840b145ad82ee16b23eec1770fb9205e2918fd28bd700fc2f54813a17a31b2408c3d3063d2036324929c901315bc96f48078a5e4f22402c0e9047d193e240864e900311e49b947fd820a3e8a085c10b275d1fe632493168177005410d823101751fd60bb8fc48b5b18ec2d647f387ae48ca231c3d308c51fb62b3919c8fd70e0c6af429d853a35bc6bf81d518bd1fa620b901e8fcf11f428247e18316063496547d589be3de411047c9903604a43da47c78f6a109442147c38be2206a12cc6c10d4e1b2414280ad02f2197c12c81508f7f18f499790550f2907ee13d81fb04f91eee0c8818d10611e0e0199106893b117423284d883f707ec24e42318f0606340c791f504611ebe7de87c884ef04249b34257896a07ca118c78304621ebc19b425584ee095412b8f828f5f06340c78f508f53109483c47979be63b3c0e98da88463030c29c82308f07201c3c187ed0a2e0cbc93c87f3011e028c3cb80af20dd1e0e3d487af0fda200440385770c8e1fa42f887bb0c061b2e3c186cb20a91eee21287f88f7306440c68fbc8f5b023c93c47a98322062c124413d827a432204dc64101351e9645588a707aa22a23d0c4a703d6)))) (q (q (q (ReplayFast.packedGroup 6 0x13b602584ec8c9f012c9fe463780964fe2284c04b0a1116a602585a88c67012c916462b80964ae230fc04b1dd9169e02592748ad7012c2b5456d80964d6222ec04b19e911260258f92887b012c9b1443b809643fa21cc04b0ad90bae02590b2844f012c11342a580963e9a0f3c04b0f1905be0258f4282d3012c319415b809605ba08dc637249103d644285e4816714f490f404b80961e5421e843b1f5e469c0f380f5172a187c3158ae9173200dc16280b31f86178c8fd8bf506ea03848bb815a8167079c5cc843d08763ebc8d382c515d21e5407a8b9506c60e6c1c78c0122ca2fd204ac38b0165012e3ca80f5172a046c02582eb012a05a417e8c128313156c14741698f2a046c5d281e7009611743ca811b08760bac04a81690eae1b4c3a7918f08fa03d45ca818908a21f1c27485870b860fa41c78ae303ce0904224418983ce012c22e8795023610f4175809502d21d5c36887470dae19a48c7803308fa03d45ca85070a7a0cdc17e80c7165a450c1048b6a82d303d45ca82fd1589025622e8169012a2ab456c81e7231e2abc8c28241156d02560f39067012905a622e81e715aa2c3461e809521063d5204ac1e700f600cc07a8b95087a02540638337062214f48d18b9e80971e547d7811b08ba10f421d91a703ce0a940258c0107162bda025cba506c6079c1488faf02d210ec3158439087a0e2c1b98aef155a2bfc32791bf1f520d6c0c4826108ce036c00f87a105f22b8457d804b049a01ec32b43af8682169c1d747c180a207ac812471183521c420f3c1e716fd1e9e8828f608f47118422c84d88d770f4c5264663893e1a22327c43b08723ca2317c55d049a474c79d916088bb03d41898b9488932e14059431787324432175c0f506222e520f3c0f506162e520b6c39f21dd056e23b915e823703d45ca839b0d7503d657482eb01ea046c5cc815b03a611e43d38363239643f434980db1f1a2d7442140f585d62e640ad84790f4e0d8c20980f516f207745749139074e45bc22e40f582b62ba40b68bd7061e2ae407a86790d22060a0b6c2eb15d21e9c5cc815b08f20d8c0ee8801227243f4349869101c23e343a780f7026e198c3e185c7062e162c2fe87c482b705a40ad811902da05a40ad881b10322dfa0b6c2eb0c9e2ba440c8b990f4e0d8c209816d177e0e9c5f791bf175615748b087611f1a03dc09b8213157905b6175862b0c3e178c5cc87a706c610e40f384490c5e05b433184750b8e162c20f842514e505b6317844903ce05b4331c30f15b105b63d382eb15d22e641b184750b8e458407b858b0ab6157433a85fd0d5a05b418b87c48c5f0bac0ad8ae9005e04dc224862b0c3e178c5cc816905f60c3408e91d50cc6171c31789428cc700bc09b87a706c6305461e8c2509ce03848cb914e8c5f0bac5cc87a706c611d42e385fd025e308a224d1cf15d22f5c5e1830f157204dc1868bd50bfa203a0f3cae90ec23e3422481e701ea0c3c55c40f58f4e0d8c21d8439026e00bc07a866301c21e8c5d344498ec23e3457487a706c610ec21c830f15b204dc01780f50cc603845dd91a91849079e3b08f8d0eba1ab43d38ae906c603dc09b830f02db0bac5748b990c5e05b40b4862b0482098455b91d3049a112402881e704123ce40e1464f9032193c1758b990f4e0d8c5448b1d164220945a1830f0f822abc574813722c24f2c3b0482582d2056c40dd0f50239206641282eb1732193c40c8a89239e0b14592481985d62ba45cc84770f4e0d8c15386d70cfa0a842098247074e46fc7d791cf0cc60b145d64663a2b61e9a327c15b02d2018408c42eb8f2a1e9c3278391073a0bac612830d184617f43ca87a70c9e0e441758aff27462fd4187880f026e2b22175c66310320bac40d483781b608fa175c7950f4e193c1ce93a3087610e421e83ed148a299c1588c0115ee156c5f282eb0f0d206e327866327460c3c17d8ac515f62fcc09b880e90332064186864e8e2f1c5c5f248198cc61e543d3864f073a0d8c61e8b0d0ab620645a084831596162409b875d15aa1bfc1838be51825206658693a317fe203c09b821315a9198e33185fd0ab6206c3278819106e212c1f68be50e061bbc894830d168208245b8484b965a085460948378c9e0c145cf46638f2a1e9c327839d06c62c3c41b80e115b204dc01780fb0cea19dc33d8663220e2a7a40dc7950f4e193c1ce8363106e206c23f848310322b6461e80e1006a04dc18280fb182a19ec33a4837861e193a40dc7950f4e193c1ce82a906c60f9c40d8bd7161e038487e81cd039e3f045b2481b8bfa1dcc40cc64f061a2c3233dc6d90dfe2a32327c81b0f4e104c33d83a716fe20dc3278037237e1e9c1b188191776460c153876b090a30f410a8b42903300dc8df87a706c610ec21c84811eaa1b4c3a791851096036c1b084610aae11640c085871772170c26d8819039a45bc58c484b8f4e0d8c059464f82d218ac8df82610f421e9c1b18aef161e2bac5708481049a212c918864f15ba084c556484b8aba10ec21c86cf0da61a5c356874f0fa6246c2c381cd01b6170c2d58360906f2dfc3d384130cf60e9c40d8837058e2a1241bd1bf106e037c1638a92906f1e9c1b180b3058e2aa233dc67b16fe209601b8ae88cf719ec41282471641209633d8af30f2a1e9c1c98be101c22efc1b18faf2232) (ReplayFast.packedGroup 6 0x2ba679e8d3715c70e1469f4ae194b22984212892695bb250c210893a95b32b646a78c5b058e356256ccad905a60b1462b4ad998aa0b346a24ad78b7a16e42374ad591222b46445840e959b12442cb82ac89ef13dc0b44acb84aa0922564cd9b1b4e0b146ce4ac789e211ba562c5710bf10f06439822e80b7016c1e04abf8106031255ed1bb01f52ae61d982ba956f0b147594aaf992e436a556c01911112aa61f090848c33188c30c85e2953f014c9b0908a95333ccc8c64a93870e45ba546c255192d1ce64a88971128e20444b646b1a33e179c24788848cf3045c08a815a8cef251c4b6846312e119d62cb90ea8a0f36146c58d870b0232da229ce771cbe33842c08e6887ab222c206419591221022023c739061e011a04cc02f1f1a199c04c4189852a0622023c30b05f62a641869279043219dc2839201091600fc19a80470aa6153c2648a9f00da073493c821921d60d8c2458675003e08142378591244e0f545258453032a038460186b1183119d60e690eb007e008c413810b149619d40a980e910aa0e74124467581b643ac1b180ef04860e8c08b815b032a114e2298a92832b00bc07c86750cf21b6437f8691032a2ca45978a8d166d2a7e0af8165009a020c86c80c5167611ba54cc33700e6011a229cb4515ae2b445638acd08a62afa549ccf9197a33f4070847f21f92a263498194949b0c2c1d14a4ba0be24be88a824890ff041c43f467b8cf639dc6c5892f1cc919ee35881371cbe395c33d8d8493c744840ca487f80ee098c25184d4909b189c20747c988be45d23a4c4832395062603d84e708f6062239cc1ed008d19ee07091988cef014425381eb109915f63a3882088a7061424f84528a0f011c0398047039a07b417d830d061e0cdc29e8d07195e34cc69484eb89ce4ea224bc293052e392a203ce291bb638d40c2849f1c6e1ce4718440589ce3d5a1eac5a90491006e00c801b002e131c672428b880e13dc17c4187880a058a059d3c709b6128c77d404fa5aa0a2a023c2fb061a0c2c187857d00a2013c0268019002e4804875848b0cf60cdc2a9850d0a9e1f244f184db087629342be830d0cf60c2c19b85530a9e14f4028804d0a1a1f2424590eb2402006402782fb13c6136c251843b092e02cc33b8295002e011c1ea807b20c2141c7c48e131d3a35a41f5818709d6037c01790808a0f139c03d8f8907d60ba436c87450a0e11ec73c449780a2006477d85a887ab02cc185830f19b902ce059867721d60c34187836319c21ac469940b38cee15f433d830b066e14f42a98051009a14343e490eb0a9e0bec186830f009e006400b920106c6122c3a4887f07aa136c24b84a30876292c3588a4d26be139c14a8051009e006400b8363040e098c2d48a89030a338c0598cce951333146648ccd030e02ca525c30f195e16ac186830b061e006400b90eb1496293683093e6949701ec27383a306c20fac17486d90e8a208469a47498cee19ec19b853d21d60c3c1b1839d0722292c69587491a69292e875839106c61ac4525874919b1292e875839d19c51ac603d8137005e472233bd0eb05f619dc35883911cad1ac6525857d0cf60c2c19b855300a2013428687c921d6153c17d830d061e013c00c801724020d8c245887f07aa136c251849726be081c13193e70b5239644c78a4d1bf2332c6fd8ded1be2346c017847b0d6129360c28a4d19ae398470c8d29150b00bc533c24d0f15293675d8eb91d56382c74082930165292e18582fb1cb5212e448840e8cef43ac18582fb061a0c3c2be804706c60a5c33b8d5b1e0233ec07090b5005e36f407c8675274a0824706467785f60c3c425867719ad212e17d8d288e9311ec2fe8749104119de33b82fb061a397a33bc13721d60d8c33d80f70cee1d1c2be8047005e038414b8675274a0cdc29e855300a2013428687c905f60c341878017104242d452593e7149a165c4254a4da0c210ea525cdc10412383a3e4d0eb05f60c34185830f009e005c1b1848b02b246943e484db27ce125c08e8391149502ce2ae80b294972d140c28b9b170e2e445d084531715278e13b83e707ab46942cb815307460f54207856b06c11f269af82068e7338ac2298e2c8cf701ac2be428f85260a3a2c0c0e1026e00bc33d867501f514162ad8be4816711ec2fe87390d121d1c3ae850501661602229c47b09ce0a541f6855b0e72114c37787050f910a3e2ad847b00f600bc273828e925f038485a492991160bd404649219972369409b8d08911b0bd4205457d8afa43ac4468597066a137248fce8701be34fa473c9eb25e922362be90eb007e213423284a708c205fc44684dd278e4694413809f020608fc124820905f621ea446c3350af921362be848b10990d561aa83a2910f122c443803f05f60cc419680c100e9221e296926c90ff0f249a4884a87830f0483e487382ae4112430c287020e056a42ec64b09a63f6205bc0bd016e0cda42bc64102f601a49f848518b6e492a179c34d05e5212e24584da9087121c98d411b884e046a02cc05900aa056a412c02f026e3d4a40cc39d2219203e40788191ac20e146a4481986da0dbc6a9480fa56635aa3e3cf5922651f16043815a8f8717c49cd4795844a4a0a2b1c59b0f1a158c2b2854f0aa605a23c6d3010b35195e23f81968097012c6f944a9809612a22eac04b0ba9)) (q (ReplayFast.packedGroup 6 0x162c22685849d67105c8658d190e56051c38a8fe8994b076c65244afa10a0f0e7a78f1f07860f1425792169d63148c800486589164c6a3eac52508421f5242cca1d084a24323d9cf150f660df442c47b39e2a21943d94eaf8ce23df2756ceeb231e3732743cef9132d36ae743859a9a1b34346d54e19930a277c4db871114790e861ae880e85eb0bd41d04b6b9962067229dc53b08712c4e4458410961f165c1d440e98c522daa072c0e501d112ce29584b2901f2c3c40783891625178e31686210bc5369e6d38e189d3f06fc2bf4d9d845a47d264cc187193135b61618d829acf35b46b38d9c9d3b0e046914e878a7615b227bc4f309ed37266e48037006632ba740c4531a65392e7258ea705863ac2725c2c9059e3a7a658c0391961369e2618da7146938666d389769acf35b46b383871e212d061438b409c273e9468e4df79bee390c73e8d310eb63882707cae516ea38361c59184847f453411f4e0b9e9a25726adc2031ab537f6120939c9bf716d442f4df9807237026fbc1d71beb37646ee8d170eb637a26f9c45f08ae1362658c031006a32c26f6c05323c515d631486250aea21d26f0c96f20b626126edce371a460e2c713437ba68a0dec71f83851cd91e9e03d87a686f70dfc1bd8e408d7b1af46834dd5a7861a8c1c18e78927f378c73a81d31b151ef63de893f098623aa2e2d305255638cc2e28e3692d323b44cb899f1e9a25a26e7c85b045d3726669802f1a4937060198cb69b7b429c4354da7898212f44bc4d9d9de60e2477547ab8fc21eaa6b5cf89054935a60ee92e69ac338bc71382cf1c6508b6873805121ca02e41164d5b837e11ba43ece2d19a238ac71885811a451ca63948f31225116e619a80c9110616e42de887d0df52abe2698aae97eb0ddc5fa4d39883234e26a9c15708b531e61e98ffe9047186c63c475b87161d6a31fc63f104530a686e8c289677115c59d48639a92218a415cd49105533366668b76911b05dc7b542f38bee0bca443c887008d04c6098888c9a9b0cd40644d49a49a0322152c1a7054934ee01490d0825f0ddc09745ff8c7e17fa42fd26710bd346e1c9911a99fb3d640df925286d71574352436786ce34dc1b58ea0973f0cd40648b9e99f737740e78d808f631ec44e8826b14350d9e1b383811a7533e69678c70900b2014124468180221a0267bc54f0aa6058a67ac6430c7628e25d6cbad031a0972589c37116263b92679ce27231e35fa677c1bf0a19220e9338882992b3254757498993124bdc4b74ce5840a0862074c0e902b52fde473898e84b3131c3258bf704b133365a281cf1629254e4c1897d12a620444a4479b8f362962665c64b0bc5240e48b826b120533264ad88df25d616b44a7461f82124264316861e929f25744a7826912d105d60ba92912422168c4aa4cc5a506005c9394cbd88ce13e42e08168822304441e34b9f905e2e7a587cdfd161e3f2c40743a187420bac99546bb87b20f7c35d456f8ade0ea264cc2eb0c6d21e631d8879088932561628ec881af035c069815a961b2c340b44c6d8c9631b263cc18d0c462b5c0f3405980b2071a638ce3f231e3622631c8471c5d316e175835e98af2184044886c98ab02c49fb4c479b463b140ef8c948f4f00c43d34a8d8a5214ac54642a5968a0a92622c0512056439423082a510c2222c2fc4c3d9116102a426c161109916061b88580984b43044724c23a55a4ba2414c15d011a20a23ecc7e10fb1276650889d9144a20444d94c19930a37d44b74c1593ce39d2609c2d518f1300e211842111dd279e64082cd1c9d239e47383df07a6279c1338a228c3f187c1e4846e8f9700e465c410d821a1f2a600c52f1f6d24de97e8cb68247048c63b48df91da237c13488e08fab105449b40b5816a1f525ffc45508c2166a17cc08911160be25fac029025d2fce413811c97df192c63686fb0aaa178c5f2c52904a92f864cc8f6f12f52f6e6e481e118c5256e4ad897b04d2267a5ebc2d319092f5612082608adf15bc1d245c1894617025e7ccdf19a60b1466a4bc998be360c1638d80978736346c182c51b01141e2838d068df334c437c8d26977f3784739862f1c392eee01b8d06977311fc6384bad95ae09825d5cad7206d2e9e27785f8974b0e44886445d8e821a6422e413fa41e0ac409f904c95ef15b457b4b9f89fa11ba3f2c45d03dd1f2e1a883c48f571f2c3f287df0b5a1eaa5ccc9670be226622e8c63f0ba1250624084852582375222ec4a708b924ce4a08425082e24ca5cac6290c3a17925c2c5bf03712dfe25283c896d7188c5b54b79884a4a7a5b8cfd50bc616d40e54b6b89fa2b5a5b2d115074d2d8e7ac908496bb15ac7d24b4f8c963262025c04b057d1dd62d28774969b48e41ac4b4388f247fa5a0cad702d12cce12a85e2965f01540e44aad802e2ab258ecb1d188e0b4c9544b2d88c23e92594c21b04620a240b4822f15ae12bc0e44b258a5e086c11882890c9622140b44a93890a2a4a590c169054a2b5c0e44b1d99de33cc1668c4496330e1c1c58dce96270e1c4074b0f901e0e2c6fe4aad801e2ab2586d06d0b7611ba57dcafb19de0b246794aff904e436257dc2cf19ed182651989d9143a28441f18609144922f646388d904d222f257bc56b074d2bce2b58aef85d63e92574cae915d72bac1c383891d512bae752838b1d99) (ReplayFast.packedGroup 6 0x24d453283d714da2c445314d639ac63c0c6e38f0b01c244027bcc52320113a7e94289168a7f14fc915409b888e477c39789550ed2026a45fc5a5117d373e0b280ef14d52de620f842513211ace5bc927c86a31acc6c084791c85044600f8351022108ae7fa8b2f0455300e1b88ea0948310c421a8437148125a66018969133133f615281ca999703bc0a9811c997b354c7fa4c6d84462afa62bc8851995311618882ff081511763e0845c92871eec4a14b558eb649623d9c3cd0f652cee043823e8a6f14dc74f4b339a92373a080c64502012bfe2328c6c95af352459d428b81120a2a563c18f158d18360c68c4483f718340fd446b88d62bfa27ac4f5197929e60bf8c5688bb443c22e49438b6a2cca2b1c4890ac524ee67e92128fab4bb4975441b96aa1f5420d46898a3a147c344493594f224ec4a18417126929fe56b8f7893c700c44f14a7994fe109420c8a789d533c647544f7990520982208c3b508213dae53d905b14691d6e30d875a9ed303dc7eb8584924f05ec9234905920a249c134890c9eb7041c43bcad710ed39ce136826b117537560e191e90b511a8e6ea86a31ce60e2473641c39e3e3cdc0e14e559caa0b346434f5798a634c41668d269e87399469783771cf13c366b18f0d06ee3c0a79ec1b510d5311e1db83b5188d3cc66c588391c813c5688f81969e03395499c8c8695d72bac6694ef9a5ca258277bc0572265398e9648e6305a24d72731cc77059638e26fecd07231e3492644c2c51911015e7f98056817f49fc05f80c3057537869938e7480af015c9b08455243516de2db90989807300c4b04229817608a253fcf1514fd2b860bb844695bb2b8456e8423084e29fa6b5c7b3263e398c1b68e3e9acb00b401b8c5090570bfc79b40579fe64d844158057045134566c58e7503be3202612c4bd0a8a47f42e841c38162070c979805506592c3625e934c94df4a1c31d8645150129ae05e8d648d7703942d443dd8d760f741e88a6a94b31d6c1e34711935227443888a06931735ac0e3498994de26724b0cc251309237e08483c70c36237a20dc93d083624c2236c2ff08d9237e311862916191f6e0bd90528f3703ac68a475b8c4618a43168b0c8be71aec3cd405f8a2e017c77b854f00be134c08f84c7099a0cd4064875b07ce1f5c2ee83e707ca443c2848891281217ca3ebc3350a7a23943ed88a50fae26144c5905912c11ec62738f0e8eb71ec43ad829c8f633cc4626441191221042293c90311bd068e3d8898880bf017c0fa85170df6047c77d83cd0a4e068c7d6875b848e09043ad4969884e23a2481c90304da099c48445f3885e203a0d1cbe125d6237c7b781a3111917064698425112d149e02f8c4c892f285c4ef826914b111062f98d3887fb19047dd86410b99017e2a887b7023e153c3a088730a1a017c7de92131df61a64059862302e2123424483e9053a3bcc1fe83a723523be420741a38fa2068a1fec3cd08260e3c189821903f244fc4b4832d0c86125c1fe89751296149c4bf43fd88823dbc0d1c53d27fd017e2a8811f0a9e154c0d183fd221e153c2a98f0110e614343a08551023e0cd406485c10946129421d8f891e7a017c12445c18f6e4d7c26d8f57091a16a488a829d003e26248ba8313101d0ff688783cd0f6e16ac9af83e30b8205a42f685f91e8637841fe8249042610b418c4de18aee091c14e88df25d64e6c4ad41a390e6443c3a087b7023e0f342a78553066a03246fe8f011bc23d5c12484a3094a10ec7c4805f8346084c10483e90d5e10041ab805e9bc3090488a829d1d8637826fec873221e1d043db85ab26be047c2a78553066a03241f185c102d217e47a18f57094a3d6c12483fd0346084c104805f10f60d4c6fe4f5b8aa2047c439850d0e82091c1cd839308163be689f8ef89eaf136c805848d04913d0e121911500393cf688a86ae9e7737743e98e389e670b1c6214f319e62348c7138247048238dc7068e149e63047c14e8d7f1a46389c07e8e2d257e0ecc19793969e5313a401b916c9e4b2b5c77d4f23a07625c2225d20308951f1604187c4942b112c7b48656875b171c23a8bf48537243450a841f14390a661d6829905351f9e1c285fd0fcd193e1da864e9def0cd46a1c0c917dd34de1b18fa51d852e7e31e93908b6316c45cf475b9dee37d40ea875a98e70854124475b990e31cc3ad8c5295ef0f8457b90969923320472782c71c812bae66f82d318851f9e3f3876a95c72bac69b8ae31a850eb675383ad19213c86019916c9e2f13a48b6482982ca20a260ccec318311f9e7ad87e69e2b107c5394f1192ca1f723e7c4250f9d251613489449e1f11fc856819c9e0315b49c449eb93d6500a77ec52f1b793be618082189def31dc0ea8ddc9de70cbc15c4eed814a0112775c4e71039017e046887b00bd0536139814d03313ba627c85f880b30a9402c42b9a6c20ae21e4c10921360f240e44ee5894a0cb2762c18f1d893b86770898d07a22612770c3d307b2260a090c15902ce04825cfc6230b5e2e7a652d3df1155012e252804a93d71ec41ec83dd13d628c264cc3051d8d311e64c815a8573484c15c90bf095a098a02dc25f00b609725edcc4717b607746524ed9894e4f3276ac3a5075210b48d44ed39b16076c6404ec995ae097a762c58b04a93aee9358f9c8b1713d427c816e8b0b))) (q (q (ReplayFast.packedGroup 6 0x8048e0886d01ca062c29dc42f04220c620c5d0f501b34434124409b82fe02e41f280c701a6023408a88710c5601bc2e780d5079a0cd406c8633278e29e4815845508be0ab4306842f0bb60c6440784ff013503661988335079a239a06bc0d5221a261a063c0a3241102e6198808d07d204240bf80b9050e0bd415c8f5920ee063448180ed0ef221b48c340b9811a0cd42e784dd01460cc41f480b9018e036487292cb221a062c069806f00d6042429d82fd01ad14ee19a808d0b9e028c19883e90172058426e80d921ca4b2c88684dd048e2ba43ad8d6682c3137447281a31c65036604683e9021236ba05cc109011a05fc14480d9017235244388a9f12063674100886d05d60f2c30d86230c52079c9ed40c7811a0fa408485cf10c2034c063824b050e31543d788711205031e430806f00d6173c06980a3011a0fa408480c7062249e417e830b066a137406bc42f10e2189c58983b31701031e1e680c7042a0cd4051910d0316137418c82470482058406b8b7b0f564bec472416191161e6c77c880f03463062063c33101460cd426e80c7130e19344c7851905fe058406b8235109a3be459b8c2f0f4e302a0b0c1611b560584402853b0491263e18c913f0431261e87a830d055a086422b8459040e007c91d48e7832219dc473475b9b4e130c260826713dd19de956875b1ede191433b4163810e41840b147e380f64da20bacda702ea1f8a071c4e901c5173e81c81650b9d25967b2895386ba0922472ca5d2645026e4c288e5130e026c4a44941811a05fc4388c5a92074eec7ac47e58fca07da430c08d2585207e9b090c2902328744f2826914c11fd64a08ef4853745247a540b5883642e429289b514a628ec528829b0a4602d23adc99512ee3f44475445b942e28f452b8923136e404c80d439f9d4a1cdc69f43538bba137217ad213278e0fa212bca4f147e26e440889e48323254c4c240ef8eb60f2a075cd3105a6314a071c47b22d1027e8578c910bfa3c02046c0a30119026e0bb8eb0811b4824069808d241201cc03780eb013e05fc19a84ff042a218404d821101de056c3a1836306220bfc43d8b0f103e31c204dc3cd07c60f9c33c8ccd1992026a046c0eb02fe02340c88861011a038c0c8c17f08b5038e046817f01c603be0b3811c81c705fc93c808d241201cc037806b01d6027c06b874317e6038c18c887b085a07e41048201073e0cd426e864d13164b2c4c78b3a81c70bf417a408d811a03ac9048115050e035a046d20901a6482403983e7066a1374075867907c60f3404681f90412095c59d408da4f2482407586790c4e027c10c8247011a0bf407183a7211e0d4c436408da41203ac08a809f063202341c7886d048203ba071c09f16f60cd403983e709ba04541f183a701c61eac0c88b03186a38345d847ab98762c1c7068bb48bd705fc08e439f8b2e08b676a824881d71eac10a815d02fe04741f183cd066a479c03991a509ba1eac120824702c2057c0c5887100c2049404f8363066203ac20982fd071e06941048965045a36742f585270faa1fe421f87f50e561adc6fb87d50a4e253c1cf895b0f86383486645eb866a137448183350bd6026a481cea71da23b048b88d408f5705740bf811d07c60f3419a91e700e6469426e890309fe084418882ff0a32144c4ea85770b22090c3d583350c9a01cc26e806f02c2057c0ae887108de17e453f82a52596026c29387d512b61f0c4a749d582fe04741f1809f0492038c1d3490382ba05fc08e816102be027c198927910e2086404391c110da0c64072880b87360922201c79b063103ae1d3831901d60224201880a813f028c4f4809f00de062c0bf82fb12060474104887a9207027c12089e9013e062c0698c9900e60e441f383e3079a0bec198830b061a0aa415083630412240c4b2c0e9206d240e03083351b3a0e7c43e890325da05dc53784470e5e1b8c92082df126a41e46d3439f8136256c29387d51336253c31c8ae112ca2de478887c30b5a1cbc39587f508f61b8c35b802f05be433488589d4813f0e7c04f817f023a041c124911514990e7e4f4809f07320f8c1f38391073d326608a913710e10e7e1e6833500e60e7c037806b02fe0c3406982fb043249e40fc8c3d049219345368b3b2596095c0728dd496770cd404d8b11929e256c2938f4d0fa929b6143886113db039453645bba34e47942dd8f9693d30c3c90449d7a10a07ca483c9ed120e107c4f449d593aa12f450789d714460c7c4d84a7b99060b2c7284a6d810e04ca4eaca0d135e275418f8a208e73239c82d873891cf252c4c68957063e25fa0bac4c309823daa04dc09b02ea4a1c968409b82ea4ab482d8da7013625e20bac99711d225d44ca84bd02e91f8e82d8e868ef7056c0728b3a8bd7369c26184c10ef629ea1cfc48b14d9038e88b80e2832324d4261898916f21ef2071c191235205fc1a9877910d9027e2cb833509220e7408f807314da05fc08e810700de0e7c1cb83630486091c2f588e7013e038c3ea8527084a42dc4ad409f80de239c0ae8073066a0c1c04f840b104e24d43f18e6e81c7339c6d18ebd1d0a34f40718581216a326475a48e78212207c5328131104d17ae0bf811d020e042408f80730ffa17ac1868b1119d2239c7364ce9931e358a588cda5123e3b2c69f90b519d129b698d888694cb) (ReplayFast.packedGroup 6 0x39324a1c3f9063125060ba8e3292674cb40fb492d894e1eda1e2c3c7078a12b415e4929a7f62dcc79547ad819e3dfc3d640cda1d203323fec3631c251ae63f58f0c880b12343fe406f80f6493c20284e70d72107c03748e7807e01d2472caad00e9229e17e8f3691470cbc02342a583e20a9494c47c7a2d62b922b2d10d095113b6247805d09620afc1dc82bd226a06342ed84ed08de15942b4906d0a721f1a130c16504c22cba44fc933262115d62ba832c84bb498477284d4821f043c12e489b91363aa4766489b91363afc1b98ea491373c641b78ea09117192c2f24887a282081a441c1bb1e4921c601991f890db03dc7eb90ec90d7047c0f685e686f30de41c383811cd90de669683791a5d218646a9079118d21367af883780f641ca1afc88b06bd20a63599314902f156c8f548078c820f7c034904885d33ec434586d909ce01ec17483eb085d098e248839d0e0d03a641480e904c51ff60f488148227044c77b47f383b603f23f0c4a50fbf12248a547d989ba3f0402f465b8062077432d845120391ebe03593288f57073c8e547a783d61e96028871c8f37014403a478d9abe221a3bccf4701ed1d9609b86b88113022433c475b8be2409a390c5dd07364e22389c95d20b6259a2f1c5e3054d1c4639082a685730ae483b46b9806244bc8e84677806200ac621465b8906447c0cc463394d6220c318c62927ea0cb2315c06b007a07b4994462782563fea306ce311a4633447138e150eca38da2ddd091066d06ce2dd941c817706cc403810b0e2601c405d45f38d9e0a9a2f5c55d01be2af22f1ccb11b81178635c90548b9f4a9c40b44df902e400c26f454d89063c522a5c38b107114ee71388391afd14de244878c8a6704dc4f1452d9c8e20e46c843dba1ee275a1d5c96912c10c7e79380ca828b0cd40a28d43115505160a283351152482c4504145866a0514453831f114a0f8c2e188a9194a4ecc65e889f03f2224c7a688ac863f0cd445483db1ede22820a2c335028a0cbc4514145866a22a418f88a107561e94406872b0dee1cbc38788ab02fa10d437d903d241a1fcc44e814b028a183c32d889e863f0cd432585550a5a228c7ec889b0a522bfc37d80c90a66227418f83cd07a217842c688a48a6714a4325894289e7005c008807580d601d21eec3dd0be512a60f481ed00bd12762ee856283870bfc0e144638026006403a40c5809a031222dc3a70d5d0ede0af8dce856f0adc5aa43a39e4625421b3c8e11c1625ea17bd2d71c890a2e2608a8084af391c64382d31cf906be5eb8e44832329ec1648c1283170e8c18583a482ff0edc57740eb88723ba40b440d781d63492069c47b08e639f2063c49b035d026e2748e04811b040c08e407386ce3a8a037c47f0a96493a035c06b00de059c2f5406f80d60cd4063807301a6035c26e87a3093a02349c5806e811b04244a093e080df026c06380d302fe01ac037833500e6035c24e8bf31be61e8c26e827704ae12242e985d9051a49b47928b3302d217b42fc82f7011a05fc0638073066a035c3d180d315de01ac3fe806f093a2fcc06a818b125204c463181f90826064422d9079121a2764144cf4d13e1095e0638073066a035c26e809b02fe01ac3fe806f093a2fcc00f87a3172a21ac3e093c72475026e123809a83230f441ec8a0114d2287c855892c83173b84473409b866a031c06b848d051a01cc24e8df31e4a034c0bf806b0ffa01bc3d184dd0fe2023498d827715de2ccc87580d5023a3474104887b05c20bf41ea809b0662386438890790836109412b409b8662026a06bc06b02fe4c1c06393ef01ae031c037806b011a05fc08e907b0206062c7958459092248ea0c5c06b2561035e035808d221a4ac205cc4a9057d026e4c2897d12de25244c192ad0c92118a035c0c701720f942e7808d066a01ac144828701ae2dec04d87a30bba2e84572809d016b20dc04a409d9c1e2e8204dc28705120cc41e6833511ce178c1238ccc80d7031c05c833101a6035408a806f00d6173c046817f066a056c04d8d4910e202d487587a31be6027205ac17f01720f9406380d3011a045404d8d4910e201bc2e7815b0662469c06a80b5031618cc29b8dbd0c3a14cc4a1418b866203540468d9d238214ea05ac30d221a062c4f682188137173c19a809b093a02e404d85cf066a37cc3d1808d018e43ac08a80d302fe056c19880d500de01ac438809d85f202742178318813b153400a8f890a11026e04d87e10662031c06980d5022a01bc05c83e50b86173c046817f066a21c4315809d278e069c815845508be0ab4306842f0bb6372405a8e751cf239946978e4108ee04ba04ec0b9018e034c046811510e2173c04d833101aa439406b8191085e02720c8c21525950276872817f07ca04540ad91a700de01ac18c82f901120a2c279886d0baa03946fb93088137031c069817f00de02e42e78335013606446a486270c6636f443692f10a9a0272313c0c700de01ac2e780d30172177419a817f1b3a4d6c10093db0c624bc41244191811a05fc05c83e5018e034c2e7833501361e8c57785dd21d60cc422e93c71eca064204dc33101720f942e783cd011a0cd404d8d490fb219dc3ef409b818e02e41f28331234e034c2e7809b0c4e367479c8537192e14cc12a46278136031c069811510e20cc406a808d02fe)) (q (ReplayFast.packedGroup 6 0x2c12044d15d1e5a1ee2042c0850111223e24684d925e213747c4850889af12242ee84d689eb31a46da44f188ae119c27884f5111d26e62e3906923c126de6a282c91a9d16be3d185af111526a6119824891eb2c6c7cd48b3936e26a403588b313724d9447a4653884a194a530c3df1edd2976072824894a711fc5b346b99b1239c466d8e6d00de39621b7cf4314a64d04695436986de1ae41b48d348b1311ec2c449ed98ba27b4627427b825209ea52acc751c660b34714436f8d723c3469a836f1ab9294e7a18371071239aa527ca4f039e07746ff4a4f9ba2075c6ba409d9a2600dc6d84089813a02223e2c09d0f8902e604e80b882ff02740bf40eb813a03aa3f2c09d0fc91dee04e877a9307027462348df813a237a35dc09d0d75193e04e864e928702744c14059813a016245dc09d16b9012e04e804a8f3f0274762458b813a162a072c09d01c91d0e04e8aee89ef027427b44f5813a13d233cc09d0cf1158e04e85628bab02742ea4637813a18da284c09d0a1116a604e85a88b4f02742d3456b813a15aa2b6c09d0ad9112604e84488a6f02745d7443b813a1d0a21cc09d0875105604e843885d70274175416f813a05ba0b4c09d02d1056e04e815a86b7027457942b1813a2c8209fc5dd072614da096c3cd00c21e34231813f0bbe175c2ee83e507ce4e2c46488c7119a22ec465835b067604b419788c505621e7c6aa412d882a233c91a872b0e2a04b446148bb918e232445084b5019222ec46787a30c8a3e944078413087e1cbc39886e30eaa31e408088c50f8e22c245dc09d099a131c448854f02d104fe25a806111a2137445d89e9065e04fa45dca4f128616ac46884630f1a228425a8061027e231c5298fa51a6e347c13581cf1176343424680b294a712d446889431142484c46688bb04d6169449392069287137446884630f1a12d403087a1094e30043d38fc7149e480409f83e90b7e41dc4818553013a193c4a18168827f23141e683e3119a232432085a3027d293e19784dc949b014c38e49e98b564e2224ec09d09390c2621783091625256621783330837106c85c852514aa10945284951807a23920bbc42502ee3e547bb900690f70e74827481b82ca4a523f6c09d0f8a081a3e3c2ed1e6d1d8e008801f0d191a861ab939c8ca71cb433f872b0d6e194c803468d9e7a30a233ac3e11205198e35090ec8cab0f842d990a48ca740b48284575813a0ecc3f64295807e1eba0ead2cb0caa07540e682950926091c32982410412084c01e87af00d6032417d88e7061621ec02685750b8a198a2bac49300d603245d28575066d198e08e815309360cb4312840f126a39b472782c91ce919560ea81cd052a124c12386530412084c32a803d00d6032498e82fb061621ec331811d0b8a054c20789351cea38c40eb8de28cc701ac231868106160bec01e8ba5251a18b232ac30d0529194e2f383e7055918b604e806b022e1122310c2ed0659126e0358336860b21d419b429583aa00f41208247039a07540358df70cc507666a9850c812b036c04a41d5852a07640f081d51bc90a566358c8303ae0762143c46704b216aa11ad1f70d15066e23f84791cf505ae40086910e9e171c1c485fd0b09059e2e38d3482b31a443a78816824304dc07b40fd852a01ec32a40d985f60cb204ecb7701b22e5c09080fd013a03645cb89d7221d04860908ba101b22e5c04e86210c5a170c2f28ae502b2275c18b8ba5221a2a3c5c88b8b06c600a45fa829b08f60fb45cd8305170d05660908ba115ca170c5a28b15199a120c3a4868b0d221ab43a788171716445c9bc8b74824303645cb809d02b217740b3878d0241059e0b380d9172e056404e8b45034e19d40f7416781b22e5c0ac809d0916010c862415981b22e5c04e80fd0086275c8aa812081fb02745a281a702d603f44a881ee81fb02740b381590f1a046206cc09d02ce056406c881b0231036606c8b7515ca445c5c58ba108ea171c40b87630d2a20048bc40d9968a08cc04e8ae5221e03f45d0862f06c6036207ec09d02ce056440d409d968a2dec04e8b7701fa2fb411a8b7515ca29341238ba081fb2b9407e8b77013a2dec5a2824704822e845268b7481fb2dec019809d168a2ddc0eb84b5034e0a1c58a81f103361a4434686b50ca62b9407e8b8b222e2dd412690fb097a126c4ac44c580da01c4011409d95ca2e5c04e8b7b04862e84120921d162902765728b7b013a2c5490e918f17420d8c3e3911d13d102765bd82470139126e29e8b4509362dec23b8287059e13142e185c7129e149c4ad87c327b929361c5862e947f037c0794a3b894e3aea500c3b322ad27b609b8ca88e9702643a5429b81c20a6a3f5c319065e470235cc6b90fd60e241b88f0490db04dc43649e996f60e045c64663a6524c22149c2930cc50886291822093cb354c11749e388c2489c0e4479b807e1e6a4ebc1ed0f1927560358ab0936b00640098074931f076c87e497d81be15748de46b18aa21ac23ddc7bb12f901be23f806e8f7311f47af46278f723d6a20ec41d0c4d04460098110930f0894662405580aa31b23c6c06b0f19249e0be806b124d260e57b83a88c9f193c5ae418f831e356a1f7c5ef082e0fba4bec5b5037125a621289619f2a1d6c7a6872d09fe07e433f942f0431254624588a3008e0bec12e41918322) (ReplayFast.packedGroup 6 0x172437584770a8513be04a824716550a8e55a807d00662be42e48b0a827f0c8c04a831105fa2ad409f8af916162a041238ada827f0254191842d06220bf403e8ab5086e0e0409f8a4109de01ac19b853d0112301c24e83b3181e0b145f8413f80fa0e04151832306220bf41978281082604fc2b04281848e025209fc3fb00fa0a8455a809516d61b4c345813f0db24dc4607828105a62fc454d83290cf1158655a807d006602542bb8611086e050c0a7860b16562cd459f9167027e3cbc59e860305a619b2191c5610a7a01f455a8437086610d4218832f123a145c2f983230c021d5c79086cf08a21bfc1a38afd026e306a300c323086e10c42b0832f123a01f404a85770c2205240a1860b149240bc213837518350c8e03e82a10ac210dc19784310a2e0c645208ae106ae0d345058a49086e10c448e807d148202542bb86110292050c305902f084e0e04613939906461dd44ed456180d615822f9c5f3156915862b082ed066d17ce58581371865158603e82a1012a15dc308860b08620c6427f85610be629f451786cb0c0117ce30a9031012a15dc30a86110c1610c451986011ec61dfa2b0c6150862226449c9331122513be03e82a1012a2c2c9c6838106ae30b4500849d17fa10ae1628c3888531efc37a4281858a01f655a8b7d00fa025418582fb061a10a414090ef20be0d8c21584330862303457c936f180910ae9b886f10e0a2b9c38f936b18350a0604a828115f22a0c5858a8105aa2b6c40c8b008503025418584ef050229a42b0842b0be6010c43d8c070e3e309a2f9cb390e3e2caa2b0cc330e3e3042215c43308622a047b38c0d0d2604dc392842a89df02542488363221a3cac00984ef181a2ce45408c3289df0d8c04a837d06e213bc2f985671f4a1b4c1d98561059a4e1c5408a9a8da7301c5408c2c8be730145408c208ac32ff45408bf089df02545438b3516620b342b38fa507662c8a214cc311612303c61c871f15020d8c8868b3c85030b5454182fb14d101f65be82fb16fa2ad45c48ae7012a10dc185828106c60e5c38f8c1b26d61c0c377915d00fa30cc1088b6c85030c2c886830d173a02545408adb16721c7c1b1837d093a2cd20b7c4890aa605bc21c84da841b11cc797420b8dba1bbc9ba412189de05ba04ac121012a082c106830b159d0836090820b15560834569809517460e242b082fb1585082e1878095974610a404a820b05022f9a2d3d37517b9082e53980958852169c04a802d14f208345d187230be60b4416386d90dfe1c4461b83010da63d54608872718421b5c03e87930d2a2dbc5b0820b167e07443a445f38b4e02540168ba3090217ca388c20d17462fe43888bfc8e4708345d18a9f1609169e2148121041a2e8c55d8beb0e462f9a04ac429024208345d1809515762fac5f385a70e4715841808bdc8b4f02542148be717460a061c48af0812b10a45d187b9151e10a404a8b05041a10a461980370b921c8a04aca8f00d608345d18ae7006e1c44553803b012a30e41408c2d05862ff431587af167e073441c4281841a2e8c01b871100d6025461c87a716c200ec2d38bfd148e194414045a780d60324214843308624eac8be8053074e30f4528409580762e8c01b87110192083416782c5185a2ff40298115022e169c04a8022953f1c445854a8f974610a40908acf070a29e401b8aaa8e470c04606471189021c42369cba309020a9c36987230b924ddc60d8c0d17f22a3c6134a7997461204090820d15a62b3c388c71126ed1c9e1068ba3185a2c046038037071617268ee9374885304841898ab482432e8c54f847b14f204840198feb054e1bac369872326ee10a460282fd183510a653c812117462a7c23d86eb0b9210a417e8af8885300cc23d82a70da61c8c9bb86d70d2a1b3c32886eb181a3ec421445c997462a7c53c8121006611ec15386d30e464ddc36b86950d9e194437581830e4e3034214c4290b911c9e5d18a9f14f2048423d86eb05fa2e222e4cb39184e0b3c61885c905a22a8a2e4c62b00d62ac45fc8a4716b510a654782fd17f22ce41638a47154627545ad412194f22a7c5d185c908520bec1858c0d26ee1c9c33e81210b9210a417d8af894ff0f8ca0e44298b922e8c54f8bdd085217245ee8a79153e2e8c53f8be70bfa2af41768ae1886e10c4520834d14792af6219843114e929fe2e48abc88532f7c2148a7e8b9329e45d18a9f16fa10dc8ae86f10e464ddc3828c370b920c2c60d8a81174a2ce22e4c30b086e4574378872326ee1d3c23d8c2715022ce41208bb3179a17248764a81886e2a0255ec2fd17b92a068ae91930de929e653c8b7d14e72e8c1c58ae6948f10dc21a92288cb7171c32d4323951e2fe42198431148e0bb41918a730c6e0b142ef8c30948f10dc2188a47148129e653c8363153e4434185843716723ec434586d922ba2a0253ccba3070a0e2454f8ba30bfa11ec5be82fb086e3cbc57c471f80f610dc219871f14f12a7e1068b9c951f0ecc1908a4095030bec6064a7f85fa2f9a53dcbe9059a2a5a53cc43308624db2534c43308622a6c9be8aa28dd74dc437591aa841b0c545d18a69041a2ad45b4830d16fa29e41c28311172529e62408a7905fe2e2253cd37f235529a65d18b1706220c345c992e316f907865348a8703c22cf2534c1dd03b62a923dcc3850716))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4d84091819882871e4c8be8ddd028631da06ac53d01a9052631584a9091a1f6206ad1131b0101f6245832f1f3e4e5c007807c812b12242b6846e800b001404a830f1c75025627f832f272e3e7c00780050632122c03ec3e31e55001617d93ab27a6017a000c2a3171e0d9400082e5012a122425285dd09aa053c000833501920b942528095091201f421b843308620c04197819514850006000807d000a0744000800502922fea002c1df000a035413e828117a2307c3f98b0885030524002427d800a0354140827c83bf001406a828103be09f61698b3c83bf0a8c14080d500c2077c5ed87931025077e00280d503be0b4c5e841df800a0354151809503be0d24105c3931401077e00280d5054603b441a869105a61ad46158bb70f26053c41f8b5e800b03540308281012a10d4164800506ca2fa458f8bbd17ce077c1058bdf07260ecc500879306ba07cc5a5909f175209344aa420b859200145f480d505022c7c0ef847904fa0786070837121f9053e04a83930766280400c8bff057d0016002807c82930b4c06ac3230546000403e8095086603545e58a9517820d941808bcd178a045c5768315027e0e1c5e98bc723b64daa06ac3230502035454381e106ca2a8c41a86930daa2acc1c38a8281ab0c8c21582810546035459a81dd08520a8c03e8301180e4dd410540d588560c8c140800101aa2bd4215828100020c8c06a8b2300fa200434986d502920e1c0a7414986461ed421540d580fa035403f80c9007602541b2805306024ca401181cd022e0c5406d813f029200dc2268dc31656172459f414980fa0354064803b160a2b6c57e836d0291113623b88010d1643f436c8387181a4dd4619442b86460a04151800100fa30ac5fd8aa5167a0d9402980d5007612149948c31019201fc0e68b0900460e1c9c0432385020254164842b21ea2c7c19186f515e22ef434a880117d110ae164807d012a098c54b434985a630aa1a3cb631ded0b26151807d061e2f8a151c2a305922a42151c07d06020d1c03e8ae705460e0401b82cf181e172418a8c38868f0b9403e803b15ce0a8c1c0862b0f5e073441c8b1685cb00045c142c985a20a8e2268b7c83a30c3c5ec414f86262fe20a4c00100fa10dc219843506022acc36786d90dfe0d2400480db05ca008c0298bf08003053c0a4800103a20b14615420b862a30b20e8c2c3029f0524000844d17d20b245f141498002113403e814917c60c8c37686db148e2d2c16587a7152d052603e8301029e00040a486dd0dde0b0c6169375180d052625a8001058e291c1618148824321bc2449357024211ba0a1c02b03a20662000c09500020e4c24e807d02860c542268346828701f421580d5093211340a18be917ba082c5238b4b177a2ac458f8af110021a2c36c8322828701f421580d509320b1423e8c0f26ea1bd437686950db6050c5238b5f00a22ac438e82a3167910ae21582c5058e2a92215c44d14f50d1e2158bea80031134000807d012a2f7c16282c7183e2a740a791a118422d4c52386dd0dde4dd41a34499860201f21a3c30118090c8e03e83150602169c5f5407f80fe020433c40418f4a0752000c07d061e0002002c04110f60252000c00515e20d1c191800517c603849b587090e0219f436d8a47169610dc21a84ef17d2126400082b489df025424485dd2342053c7e08a9717d62ef40f48b1f08fe263a1a3c00500fa09f41b8834686cb0c4c03e4323800a01f41918365061e0d1e1898be68647001419187010db60d1a226c30f00f90d1e03e830f148e2d2c03e82cb05922a5c3d38be8864700149b5827d80fa0c3c5784005858600141b6837500fa0c4c5824005800a1b3c32886ff058e291c162936b06450016219843504fa0d241a38005089a0a9a13ec7010db60b1c523827d058a0c8e0a48143858a291c04a832302862c22191c2c7150509f638086db148e0b1c384869505420254162814904fa2a9454584890bba053c2538fc1154e13540e684a908fa472c543427d806e0b1438086db148e1c2434a807d01aa09f45af8ab100a22cf438e8485054707348e5427d948e01f43d3814f0ed62d820a7c31500f9052603e8aa116ae1e9c6154143a3422b7a09fc3b3234e0ca42ba407d827e01f41b1842f086210cc09f893100fa14945c9407d886610c409f8931086e290c03e8ab50c2a050c0a7860b14a20cc419788db14e23fbc4c88839029209f409b819f15b5052603e813f086610c421b8a430662236c0a1814f0c2a182c1978a711fde20e40a482a3042a2b6a13ec433086210dc09f8a43064201f417e8433086210d45318bf905860f8c6134149886610c409f8931156a04dc52880950aee1844305814904fa29d47ef875084fb10cc218813f086e290c55a807d006618540a1814f0c160cc419788db14e23fbc2a18f73107217244df8b2b04123fca0a4c07d156a025423b82cf0dd6301c1cd8c0c827f01f404a85770c2210dc0a48143029e182c2188323082610b409f8a3d14b627f4198832f11aa295c30187810eee1dfc33886b70eaa09f40fc8ff311663dcc16980ce827f2b9c09f832306220bf403e82a1156a02549c68375180a2a041238b30827f0254191842d05fa104c55a807d006615dc30a86110286053c3058431027e2b8452d8331065e235452b8fef1072180c3bf875509de) (ReplayFast.packedGroup 6 0xd8c00584a9030238fa086c4cf000604342b2802b0006073471f818106924b3a0c0c8391b110436156811e805700ac005c8a3001500ae25484cf0992000c2a884d3039a00ac084800b00da01c40868181065e0f141ab8563085e106c9678f3083030cd406480230302032401685b6821b0cd40648b55021a00b4011410d821a060619791e4805b0284672402b8006047c00184a909a60f7411681cd0aa2132426784a909a60f74895802b06c6060401688391c8906062c883dc805b0cd4064853d08de13848a2402b9ada3602005c11f000700b4015800b000612a426784d30aa207340a181810312363c683847d070e0a9c36b867d1a36454c6c34189839a134c015802d0a9e154c2b6883906c64e220c0cd1b066500b600580030952073401692fb1e6100b6015800b0006073401680c5a5f620e2016c5510056000c25480c50a7a317c6c78d91005a1f9c228818081df0b1c6db402b800615447228003095236040628c77005611fc0058e410992073419a80c90a7a20740cc85530a9e1384347809501dd03e634884510cb103be3a388211c8d002e00184a9018a15440e6853d00160e3c1cd80ef01f21fd418982fd195a06643478747031239147af8edb0ee63b720c4cd511ebe351a07cc0ef00160e6c1b18003095215440e680390fea458a077c0030952002c1cd838f1b02341c6c891711b0d026601592c48017134c1f480c50e8210bc19a80c90992133c44885530a9e0bf420881688007002c15080c5099e134c26481cd066a032429e80990616154c2a7830f05f6000c07d80ef01f2319462584eb193d03e60e6853d1cb6139c40e8d8a81df44340f4839d01de34bc72d8cdd1bc6399473c8e4f00520622077cc591896327c6558ca118de0a3c64d40998616154473b800b861e03bc0058551066a032420983cd099e13242a9854f01f6026466c8e69026e17f449e8f6f1231026604c80ef00160cd406484c9099e104c2a9854f01f61544070855b071200a407c8f8d0ec21e1c10240fb872247bc1fe400b8826133c2648335019210a418780fb06c6154419a80c9082603bc15084cf09a6132417d832f032a34ac6998caf1a52156c00185fd08f6139c1f6800b1a4e0acc52240fb899e0cd4064841309920bec0ca841a81df03bc69a839d093903be04c84cf01f63cac0078013093a03ba102c4131cd20dc417d845281df159420984cf09a6154426481cd066a032429e8d910aa6153c19783fd07d23e7c08480ef09c220741d340fb81320d8c1ce839105f603ec1878d9103d200a46718e6b1cc237a409b829701c201ec0c2804922e503ee0c98391073a0d8c04c80c50aa2073429e830f06da08147758cfe8133031404c826301f6314a131c0c5190d03ee2a880c501f60c1c2678707072232141b185fd08f631f463d855b0e2d03ee0628551190a02640628c4301f6098c5d28c7c84c714f4062809918860734643882104c61d349c18c5084c714f40628c43026e0e243a5882081f7314c9a180e1005e04dc07d8f8d0ec2321c2fe8588813303142a881cd0a7a0e741319155079615940128099085630fc6248c4106e2038423f8199142a3c3c5ac868b08a2107c1a5442b98a604dc63e837101c2466462f4099882627b46518c5d189e319c1b88099151110a61c88f2b0026154c2a783fd8c9e22ec31b884b076a061a1e5c4cf0722134c88d43a79a6639a401483a6840b33046598d05195a081468043a788260dbc6998e7f040a363a1b6c1371772490c73542058e921a4c7c6868b0dfe43c49d0841f1ea504b67138d7f1c6e152c691410b81da0922074c3cb0652206a062c54f0aa604940f581ed099e132419a80c9022e03a49098249082a16a435d846f003e2b5c06240e98a9e154c451812503d607b426784d30aa213241f4806d00e20cd40648249082a11bc096810b0046021403f820501d104b619a80c9222a13c47ee83a6818b0cbc0624125866a04b403f85dd093a0e4c092836d2342083c7a8803b03da07341cd836321ea018406483cd0aee090c0368023022a0f8c7de939d066a12d41978f31126a0ff4483826919390ff649386b307fa4a4445f85a3027a26821b6c12d024a12741b181ed21ea083c2a8853d06d904b624e839b21ea154418c8125093a15440f68219099212242c88fb2824b43d424485dd2342127480580b3022e091c1c984a514fe14ac19a8363025a023c01d844911ca0494197842886db0db46d48d9b1a123ca46bd442999e60f3429387d50fba3dbc4ec412d8bba122487a8577079a468424e839b201602cc123852b066a1a049af839306c615440b791750bda424421485270faa04b47b7939b0c1110a61b68cb9124236a46cd8da11f1634221b6d18f1c4d0d966d2918f1d4904b6652812d04ce09b446042379a223b8c32b91450d1613a43568e091bae08dc708434989a6158a191c5dd279e1c82172c01f040d0b26366901520310a8e50f83df14450a06244843909b108c610d823110b509f624887068003000429f422780023e0a0efc00121c10746000873c82a300040a8414f8002185a0a4c0010e75050e0a18bbb1b01050e01c80351a490356028869903890166113805880fb20dc79f40058726455a001c07d1c82001403e814909ce03543a2874d0db21a546c0847f094a050c71e83ed23ae4da418d800323ca)) (q (ReplayFast.packedGroup 6 0xf9400281d5264a0eac79842bb8a2e0c4403a803d024a01ac0c6848f21ea15dc1e68d1b0192144c79281d508ba4c9429d899b0faa2c341be42b18a2e126a0f3c57f07ca0aea0c6c18d091e014427e838f00d6118c1d384ed0bb6145c19b831108da0bfc0af80c30816262a0c6c48f00a213f428988230a2e134c1f1908500d606340f3864d0562090c2fc90370952439227ec18d08c213f40e441e780a21874312838f0ad2079a27ec4670ad22eaa269c9e30b3512069578cd0877f0efc596934a85370ddc14d445d933e25e4476899726ca01ac455443d8b1e1654431438f84624b62195ce9d1c5d0a3657d8cf083e702b406ed1af269e12d439586a701ba07ca12ccb63106108d66c08c5f05a636320dfc45508be06fc764422f800607da07ac06b035203d419b85d90bbe18743c685c31aa608bc1d293d927160cb417e82ed08360a1a117c06b01ea177c0d48337063617643d184630f1a0e3c13b88430c560c849678183879637f40c18d8f231e39120c1c22f231e060c71d823519a508be65b8d851b02340c3ab40f580d609640d48df30d0203d42ca926d102a4c6c6a9846d048e08bc8ba40f580d609645ca87f1087a03240d48df301ea123423185a9049109660d487a300d6177408a833704b214e49db92f10656201433c42879cf234bc7328e411b92120409742598352142403583370bba1a0423182870b52092412c803d05da00ac03a428787ca4e2c2eb811700d63bec22e828d09523e1a0d4c06b0192192c2638003099a118c34081a90bba175c2a8854f0a12224412c85a901d602cc4ea821884b30924099822b807a18b20d4c55100d6000c231878d0192054c269862b13aa09041238259050e09dc104822b0fe22e543fe84fd251e0e3c17e88b30fae18342068dc91bea106c0d48e791c3e34bc3c58e6c89a7154410c84cd0006134c059806b08c6131c3cf85af24751586177832c806300c42b08d06806300d40188cae8ac300bc65b454b996232ec0178d0a8a8717749c444ef9c563c247004353913e12f449a415982b21d22092c12506a5075e1c984ee818f176c68d40078d5a1a5c12681d71236001c063453f891210c2292c631206d00ae029802a8a1f0cdc178832c8a1707dc283c0030bba13c6244933c89df17744f444eb8bba0ccc25284a30d5d136e1f492b089ab249c23489128453118c11441e7831a2eac0f344d380a220540ec902488a7114c9ab44cf89ba24b4218439f873e1cdc60144c9894e10c2089c113210912a63e38336893f00e46b2449d806e00d4630449988be115c218430789420c1a1e0cf890871058e1ae9213222903ee2fe8d2e80230bec186830b061e122c29e8d4d1146153c2a9848500222bfc2ee80fb02c632b41b78507049215c444084e11e1e3a020b1c01107ce4432008c48b0a9e154c24288a305f60c2c2188011174a10dc7c44011861a0c3c245854f0aa6121410c84310c460bec18583c120c2058c0088f2b0722102c7c443c18916153c45180031f820f02242c50908ef10e42184453a6761372226d13d0e9110de3a0840a886b00647d2443394de111a1becca51ce60df2218c4db00061352215c239049110a60ed8e36882342140f743fd8d2e1ab48bd90a283b3154c0ec43cb9b22463c72341d980060f2c246822b1f8207621e5c3cb0492000c115852f09123f044f243cb8796047c3d081d8879714bc20a800304560cd4064811f0f1a041c9af8463023a055c39a8cef04b602540b485f9079649142b743cb80060cd4231878d0796501484c43cb8ffa0f74638422b8796131c11585b511161e7c65e422b8796133426380030a5e08ac3cf87f104062c921e5c64b1fb2143c19a80c90d610f160bd87ac874f0f9c1f28fa4871f4a3c7d2437d9156234413388c080fb01f471b830b061e0bec6688e2b1a46417c718836d8b0238b203ec57705f60c3c1868e371a4601f46768eb9005e0c2c43e8ecb026e449c33286670e9e1a4c0c18da913ae2e947678ec722460904745407d861638dc23d830f1a4633447188e2b005e04dc2fe807c86cb1e6c0ea4357894a0cca1a5c06b0192115422f88828693494c5d643338fbe000c805431f8b7e4222183c4a5087218847c442b38716390a147ce7f0b8e39ea131c335019216442cc882e846f0cbc40f422d8c9233d20a9c1531e0d081603580c916aa12942db41e99bd6074c74441b1893e06c20e2c03308fa1a4c34786670daa1d1c3c1876b084e142a0c4d2ff25a505be4538336813f027c5f0410d863e48fa039c5930ace355a00dc313061e043418a864b066a032405280a115fe0624001854f0036177404a879f0ba605bc2b685f7249607142cb83590836091c001853d048628ec0f480730f66211c11b41e98fae0d946f181cf1b15071657f8ad703d208aa00dc1890602192c00d85e5099a0c5410785b080370c4c0c4854f01420294187810d0036084c0e2401b8a9e1424001871d003618b20e2c003062a017c0e281e9041e3b620f4c1bd1bf5071602f833501922bfc26685091122175c3258003038a071c51d8675003246a44a1880f08360d9476987d683130c545a7833501920c5457f864b17ca1552066c641019906061bc8d2506fa38fa086c32f26c20c3c02f9201234e0f948cf93ed00bd00ae026832c8017343c1c58dca8007000c0e6802b021a) (ReplayFast.packedGroup 6 0xd5c80d86c10d6e296c82881f9076a1b2434190cd0be219c4094817910ce21a41bc8577048e2e7c280902d0272037c32390df206a032c05480ab03fa019c006414986ae191c13f88d510ce21a451e8521278202bc804814900f2157c18e4379a0361b0435b90cd046617c4361875f0d921a0c323817906f209d47e68f991e8238c4049910a876b23540bc835709fe0cdc7f9856f11650de66398249033e4cd44c282671dbe277a1abca1900d6235c52f863d06ae1b24997435794be1ccc4928f9514ad0cc61e990c6856f03d401d87af092d08a6303860f0a9101de1898076842f0d8c0b1880e80ef084c10b820f045201dc29e830f0fea4bec0a18dfd07960adc0ce921d0d1e39042be8e4480ef1f0403580c900760284413846309ba1e8c03b923a845300ec11480a1066108a601d806b04510cc63d0805110be096c12442b79b1e35e478b8d80848b06dc848422b9c923c2470140b980a602e20f4d0c3000a4ac20c4c0950bb214fa0c0c08301160cb2088c111062a144c28c8181031207542888e62831304442898519030220549584181908603cc0ea41118936060408892bc83030cc406485190a260bfc18a83110a22118c3408f9b0bd200ac011803d02a6354c063840f08da3cc420d82b7265504464218e6281e702c478f908512763d3a077c87508d9031e1bc81811c81016601b867d01ee28fc1c081891c3a091433e80f7071600dc51f81891c4a03bc07980db06ea0d8c250869500b2386c09280051de2082c06383fb04560a846d985b7106a07a43d58ac11bdd031e74d82c51d1d016609280db06ae159c8ab8ef102220ed44ea80591b2e3a6c560891e80b30fe41fd81170cf201641308455018d0d5e0928e9706ae27546ca435795823a0a122c67d01ee0e2c01b8a3f0312389407780f301b60dd41c084a109ae0d5c749842922fe0912214cc8b05420b4c2148e9686af19f407b803701e6036c1c58a3f031238941c083630ace3874105854306ad135e74c8c8d1d2a082c1638e8e8853017c26b4189848603bc01b867d01e6002407b86950cd20a84120842903124644686418986c64a5c0c4838b2322418c58c8cc307f600ec31644298cfa03dc120838b1b221a5433e80f7071620d42148c8681df00dc33e80f7071628fc34a82a1039a20d407784f50b9238947b2838b06c60d741d982411ba60b146dd45c9848e1a540e688350b9219f407b83751b0d172627a80ef0d2a073441a80370cfa03cc06d8a3f0416090c2dbcd99058a364a2d8c1170f8a131227ac695039a20d433e80f7070200dc51f82a109ea36221abc3571912323a1abc2c705a63a42122cc8b05a63a5a077c67d094203dc1c08695039a20d407781ed1b12000c1c58d910646362a077c0370cfa28fc25080f706c60e2c1ba8695039a20d4001811f01de16c4163838b048a0904712424586ae0c8c1228e8e8b63321c1918245191913d65a392ce81df0a840778e251b8a15cc21a84f481df0d5c19984610e4203ba250c38701ed0486001831106b604842658bff05fe129425085b100d616dc1c9864d078204c406884c48b6f354c23641218242451a2d8c24706b6122400181ef267a129c090c58f024110469c58410821b051422e810d0fa9125e180832c850725dc475899d0f5226520b9c8d9118e09b445240dd892e05cc2db80dc82e705cc40889051f2a145c0d1819f00d622f40bd865313e217244ff417380c201ac45e817b13c205cc45980ad0a4634646498adc82e72784408806b117a05cc9b2890482e7068c116881100d622f40cf8a1b13a250042d885a5050648fc39581490a42241450384251fe608440b940dd8346067c50d806b117a176c48289e110223e5421287310eaa03743db81f7036e451c0b940dd916602b429180dd0b961bca2edc00324f5172613489cc8b6f01ac45e890526ca20422d8c5f113e105ce0b98fe1201e287432989f08b5f021c33c459b8baa166a2d3d3b92322435c6a74435876610d487c44d78736135a077c0ef18c9168e2c08e668b2743d428545898bea17dc47a435fa2ae254a175c15b05d60d7a26bc5dd17fe135a2bac4a5228d15c625191468adf148c89d45699532475a06cc047271603622b2c34d27b107fe32f81ff043d15466578ce30716334a159ce7d056634c22a5c94f0e2515061218b648a7712fc42645159e3e0752288c0f509b913f60be817b11a113b61f587e287fb037c12683fc89d717f449544d39c8634947238ddd0c5e385a1dfc67925610a4e0bd8806805b144c016420587c608120c2c1850525039e07383be88cb37e42a541bf88ca06fa247c39d09d5026601c8098871f0f9c08f413d8a9e4c0a088c16502790086010811086b701ac06442bb8542178a000c54100010a1e0bd8eb2831b293c3cb417f93060d6a09ec15502fd001603580c9000a04f42e183e707ca0634188833705fe0c5407a8c970c3200ac03a803d061a09241ae82870812106a0c6c5110a2a063209ec2bb061a001410a813d1a450aee002830d06220c5428b84dd042a145c97d83cb2432171c3de8d6908b9063618a81a918ad04f671b8d7f243a389a002c517091e01ac0648337000a014c026846d10ea159c17f8f37062204940c690f500c20f340ea93250b2225244b78985027a2292002c075007a01ac2318125031a43d418882bb07ce))) (q (q (ReplayFast.packedGroup 6 0x1ac449457f80d622822b4c06b118511be1ad846e8abf01ac44a453180d622e2295c06b116113d603588b489af01ac46244d380d6231a256c06b119d128e03588a8890701ac456446380d6225a224c06b113110c603588b6866f01ac464432380d62332182c06b11a10b0e03588d2851b01ac46541ed89ae264c3e78990838b389c6c081db18ed061e298828c828b39d47218d8d1cf6381c66f81c51069043e6a589b705860b3c6ac40c99cd639e42c08e60800f067c00340a380d60184459835702721e4443040098dae00248ca403d9c4239742b48e66800f043c1978007079a032408780a313aa07540358681007a16e4002931d022e1124231848300c2043418582fb174a4a32086c14508ba4c2437c87d50a4e043432091ed026e3ed44b6410f814627540ea803d019201d44ea818703da090408741ed85061174035806106fa1f5424e817b063a4adc28d89510959061e03584830146157a064c00707ce443401e807500d6120c00280a313aa03240d281d517de061c2bf833700560bbc17e825525f60eac27a41878192325c2c783048147001c08b803d0c5607b424689d7030e00f40f68075009a028a0c3c06b0892137421884a30a5604942a98cf7030e3e22051c1ed091a03d400d83230145068e28b90da800f001c123886b0bce084c07a400793aa09047de8247007a01ac0648007259e134c31581ed091a137424c85ab0d02118c03b8209042a14f44288dc90bba4a3c0d145dd9c4e380478b8e3489a7358496784d30bba00dc69682cf1a6117762ee8d311bca39bc73e8a671c41177616785e2800f27547de807d13ae0c348869305061e0c2c1b183250bba17a46998d351a2e348406985fd000d17a62f48de71bb2331c6f480d310d917a62f48ce31c4a04dc12689088bd318bc7118ccf0bcb17f409b8f688bc72efc69645dd9a62337c6f28e6f1cfa2a147104325864a39d22e4c45b256116de9c5908503e116d69c584a527b210a22d9c38722d905260a48a3a8b373bc435745838a2e1bea2bec517155d15066f38de90bfa378a283ce7b1cfa17f473a421d843a1b0219ad28909620952043c1790a0d021688a85410d5d008e001845b2562145c197807100da000c19a80c9022a045c011819f03e2086402a85b101ca14dc405842e8047145c19a80c906320214011819f0a2e0cbc001833503e2086402a85370fd5020604080870431116e197936108b50916122826b04da273a22dc0032511061e0b4818707fe116a2b7c517169d157e03e93088a6b4fb419793e9233d14c66a581371dcd0e4e1c9817e869f118c1a79089090648ea225c1d90f810e161c2844a895b25144a34485914241e44544483807a4ca208dc5f102350c7e28f86a4849f421415f84ad1df5089e18f8902829f02b40a782270d56093c32f44378c3e0f721edd0151ef90f1e37c8bcf25f238ec1a887651b010eee97c83498df22a4c5e143278f1e3bfc1698ed683eb04dc1c487790e91046600181f4817305a41dc80b88227421425881131dee0d241e340e7865e469a06cd3030d09012e025811f1aa600fc88480d8809701ac17d833700960f6c07390f50af9039e21b806b06160cdc193804b05f60f9c88681190e82039c1dd840b04923e242ea4437809601ac19b82fb07b60f9c88680c9065a14c429a8aca87b70f9c1f2830b00d60324439803f055a43d487583b708b2157a0acc48b0bbe49b4242410589060562025c56f0096041406cc11d023e179c5ca810901b10416566811e8097090c17d806b06160cdc1f383e506ba15bc2be843707ce106c2b7806b06160cdc2be82fb07ca0f9c88681190e821a64082804b065a3cdc3f2813c820b01ac19b810506ba345464b832d07b60dbc27a457d85f60f9c1f282ad21d6325c22a832d00560afa2b7c06b02ca354c1f3910d066e02dc06180c1023200fc15690eb11ce37ec22a92988abf18645a6402187c600822a4c06b18110de6526851080170de40058dac8a87118c1d34507a54e151227ac98520f225ba277c94b0b9e25d226bc3eb261a1f3c20c88ee899312742e740738b6601ca250d09122e9127625e84c108b9123e24584c88853122c218400d81be0032207c47f03390f2e8308168878b3e242cd407981b6082a006c079001a466a003c55d000e160a1dac125023d0e7e806909d1fc10de697f8d0b070636d2192cd2f1bc60c9473c43339cc2160473543258c5e387a191d26d056d05460a886a904410c7629180ad078909164ee8267141d075e1cf8d22824b049418e837903da075c2478125000601ac19183330fc217740478121066e091418c832509124984287849922e90de6123850702490c7609280030fc21774035848924c20c741708337065a075c092806b0192090c1db807110e50c7618e83330946075c09280030fc217743578363091e048472b8e3b1a52476472f431d8666128c0eb812500061f842ee86af06c6123c0e6830119a6335441c8cb703da3cca13ac49d1a15075e2ee84891a3504960eb81250bba12243ec41d783ae123a0fec8150539028e0518336829316d47ce4139924627f450b835711aa406c36086b714b6433482881f90d921a0c2f886c30ebe1bf432381790b8604e4209842f04ea18147e68f991e820fac0498501221643b40a4875d06360bb436c84ee8273285c46a89fd1246) (ReplayFast.packedGroup 6 0x156001819100064bbc0018c150006430c001822f05f62e9472e85a31ead014e00185171cf500ce00185171cf614f40e6803309ce4512019c1930066014c00181cd0a2e0bf417d83010289014e00184fb045e07c419782fb00a24f4c02a807105f20efa019c0031cb900261288275001208e415085171b6631d44da8d2300a60aec36b8033124207fc41c40539a460a841958ae303ae0e1c1058c948067348c02c8238801308e415085171b6600cc9b08d23192a0a7c09b8387057600244384037865e145c13a825104720a8418c803726c20a8428b853d00662b240e987b1056100de01b8d22806700cc3e5403784ea094411c8037031a0bfc11c8c7500a614d4188418d8a2e14f40c68da92346367a188c2bd05420d8c1958ab917fe3b0a17fc0370542145c14f8ac9031a0d8c0e982e905632adc76741d39d6e0b14755418d8a2e14f441c818d2346074a13acc7500761ebc128823905424c22128cc7504a209d407a85110a9e154c197920105fe08e46bf82b1231d0bfe24c8125091210dc71742b184720a846ed427584a2001463a89b504720a843d3871d149a013413a849b09ba1e8c1808313092e09dc30e86251f4a0a0444d840684eb094400282390a7a006c6bf89e9062600e471b93371c6a0e147184253972a0ada128cd7f06c6463c11cc07d1c4d08560e6804706c903e62fe80f883ff24dc09b893e80fb01f463a41d39be2367c0e98eb681f30e2407c4127815a04a409381fe84233dbc09c41038206332a077c0ef05190816003811e82cb07740b241fd822a16c20f4c4912729078628b85548387145c42e41bb8a2e4c7206ac0d5038d059623a89b881d3059407440cd87be03320d9c1db03c1057e28b87ea82a30f8c0d940f988fe3ec407c901c822725ac7b6899282231f0c8668e0d1f9902de05b850e81ff0a14128825302a103ce234892704ea1352077c33b066d00c61768636802b03fc9a74005802a001410a803101de145c32680f325120c348a385710aea04841e08249010a445421686ae81e700540028215006203bc1e6851709ba075422e8c230222152c5f093dd12d2149a00ac0050a2e070c0798015036e12c425582150062145c28c893300a20014077864d19fa2e9c236815f188a346c49740f3842a00c428b85191266014400284610396084402b80f2800b044c00281bb0a26146400a823b0cc90016089821501de145c00285130a32199411c823b002a12ac258849b08da0c34776863082273bec91385bd00290446018851709ba03bc1e689408063044c018821501de001428c8111061a0c446f083e70755044e28b803101de001428c821502220a0c24d83cd09fe12d4421854510561d643998c23246e13ba088c51703fa3d22018c0ef033e00c418692890a32144c0e6831105fe0c540888f31022612c43c98aa9032a106a089c349078d04460cf81cd25f60cd41dd83c68063067c28981cd0b860484306855706220c54186803125f63dc429690f30b0e44946c040f38a2e100a077c0ef0a2e126c2898519023e001c0798449008e0734090807100da1fc418882ff06f61904798841b1aa60812079c30d01de179c08f80070a2e1464289860902224a2495885b7022612c49ec8567158d03be079851701de137415881d508ba145c15881d505060c3461192bd03d212f403082af1c664fcc9ee42b18a2e070e0e1849a81df146424392890aea145c9e782b10a2e03ba243c0f30a2e193424382b11056127c3129261033e0a9224fc5170c9a03cc2438d5308d9121e2899361210a0174258862f069615ac00a434b8a7249ca079c34b090e1464289830d0c3e03cc95844878a32144c313434b8a2e451c1a584dc89073dbc2694449890e145c42187a3093603be6a980ee880720ac24d43fb82660fec20143db85f63cdc24d42f1802621ea057c283015e177447488e311c21fe480b40af815e25ec241898107b6406a057c2f10afe25b44ba80af084a3462178d01b0f521b244bf8eaf0945059e2c4842e817b059c691404785f60bc4023878d00060c3c186848b093207ac84889d704ba02f48ba43559a5e19ec66e42f18f1a000c0f5848b10fe275c02390eb07ce0c2c2658d5305e20814233835b149616d2102c2050c1a4e2c92f832c85e3132c1f382ef05e218342c6835509890d6e23786010ac10d3e111886284eb05e42244099893e026413a433586b60cd2035c06b069d150e03585428ccb0d6c5d5448580d6121221bc35b086d16c61ad85b0898b0d6c262413980d604e20c4c35b031103be035835b01dd05ce035817289fb01ac27e458986b61622175c35b05d5143e035850e89ab01ac26a416f80d605ba254c06b095111b6035846c812b0d6c04a465f86b62b2a32cc35b10a90c261ad83088b7701ac2dd463386b618ca1dbc35b076d194e1ad8b848c830d6c568463d86b621da31bc35b18790f561ad83d480ab01ac02a463186b629aa317c35b11bd18b61ad8a588c5701ac55f437d80d60df22e0c06b0b81187e1ad8f2485f30d6c17c461786b62d0230ac35b151918461ad8ad4832b0d6c0ca425586b60952132c35b04c911a60358468802b0d6c00a460d86b62c6a2c6c35b0b19182e1ad88908c130d6c44241b986b606e2300c35b10e917de1ad88268beb01ac45745f380d61e722f4c06b0f31178e035889c8bbb)) (q (ReplayFast.packedGroup 6 0x47940238499096a03cc4da84f30026006c28b821922ea07e410d81d91b7a0f341f4801d004a09241b1823300a6016416f8cfb0dbe1b9422e86b70e62190c223899920fe259a02cc5170a7a463c15386cf0da21a5c3a3805900d606c46bb88211ae901ae28b853d1b7220846dd40599ae606c46db40538026000c00485830036008c24c851709e645d40ec8249046600dc2df83e906c618a44da8dbd004a00741e6821b043207e4125806104a2186c311847708e2011c25a832f0b3a03cc20982fd085a014c03580590dbe1b8c35b8cfb00fe181c3218279140501fe28b918f1b1e14f48d1916d164e138c27281d080b3006c28b82df00b20b72035c2fd0826008c00d8517045a110c826872f0dc60b7c02cd18f054e1b3c36886970db21d1c0d88cb51ae215246ba405388ba190c02984430e5e1cac37186b7022641fc4b18c7912bd014e4c8897f12ce263435f8f6c806f00242c18003004616ac4da80132475002600189b509e6018400980230036145c004824900a63bec10c923b03f208fc23085ab0a5e424455681d523ca239c04282fd162200da029c003136a004c02889e32476002400ec0030f36004c1248117136a13cc011801b0a2e086402982230cf229b41fd832f057200741f440538036000c28b87c901a90026004800300a2278c009879b136a48ec2258ef3256100260098efb00a601640308003065e00dc17e800880b3008c00189eb00d62fda029c0230036000c28b8e2f18c6149c3ea821903f20252009c0230036000c28b8013093204940ec805300b213cc8ba4059876a004a029c013024a0812009c2470036145c00982fd0486014c1cd8395043207e408f832f0b06008c001806102a200dc81b852717ee1f5485b809480a7090c00982fd0616160c011800317fe01fc0118003065e160c00d8517043207e40298061006e40dc58840538006008c02f9361206e2c4414c40138486006c28b8013063201642c8921504323ecc89f81bf02be07e413181e10c6a0cbc2c181bb0046000c92280bf0966070404583cd1a360f54022806100a6149c3ea837d012a47b4122409592b63d344a7408b8046006c001811f00a6149c5fb818680b3008c5ff80130b06000c121805900ff3d2403f81d480b3006c001832f0b06008c02c936100fe40dc14c8ad9163a0c9c09b852680ff40dc7d540598b06008c001805f04be014c07983ab0a4e1f544ad8961129d004e197858303760bec02c81d500fe413c009800f21de008c0f48bff08120af42cd811e80ff006c001851706c60e5c20481ed06a90166001832f0b06008c9b0879b03d2047c1ce86ae80a701840038003065e0022011c64b00460784011861480670c2c6c540238a9e008c00d81a90066004402f40338022000c26385d7099a14243058053158a09840a4801b1fea00cc0af4053898e1334284860b0bae192c00d851709ee0c64019c3e7085d008e00d81a9023d008625284990311007e05580ce8037000c00f802100ee006a010c021024a006e001801f09e6006c0308021079a0c3c1978a4d0f4a00ec28b81d50b720432010c30f0006007c279801b007617dc52680070f4a018401082752562158c29f848906c62dfc0598bf718e10086001801f061e293403b92b0803f006c187805f065e4d84861830f00be0cbc9b08e63079a0c3c2a7805f094e12642a98095065e4d84189801f0006145c04f401f861e017c197936100061f64246801f06c607148c78bc8803f000c00f811f061e017c01081250162069c1e6808f0a2e0cbc18992fb257e42bc7808c91116605cc56e85fd015a03340298a328043000c00f830f00be02c4861401f90e6083c7fa400380064a2400f8021061e06ec0cf822f0076014422d83130602190420d92f88043176c01084c5003e000c03f830f0b9100862ed8023000e0082011c30f003d008606d85db06c6000c2c181cd0a2e36cc01080e7178643f437c401f803e008c001832f21864d8494440238046007e00f81c3000614bc2c181bb0a2e02ec22d830b05f64a2401980070542018411c803f036e06d43b182190d1a080c111805902a64264235846f055212445a6836901b9016687a811714b900ce00f822f0086000c01981c308b60c2c17d9289036e06d4249861100ab010c4f3819114aa24d443d8ba50b8e120419980bc803f007c08c800300aa50140c84055803e0464a028059003e08bc00181bb0066430c52a804300aa21ec1858ba513ce102449a85c71ca9016600f811900064f4c17d90c280ab000c2c1857d1032467a00fc517000e08640368023003e43d408b81fd065e18ac52e401f804601b40388517000e000c2c181bb08b6426418582fb0c820164016801f206e041c31e824323520aa41b4841b0115007e28b800300aa001c2c181a300460c2c17d806d00e206ec3208059003e116c84c81cd2532115423082ad06c20d8c0458a650d71022e28b835480b307c40368071043206e44434055800e015428b82191bda14a40018583039a40dc8ba82e50116090c0fe856f2136172418586270d720aa41ee40558c3a000c0dd82a480a7415c335866f0d4e1cc47f8880d149100ce1978055000600cc08c936121860c3c66f403380a614f40198003000e32fc180830f062636fc6d88dcd09ce344c04e85b280ab000c944803300064d8402a80071b19) (ReplayFast.packedGroup 6 0xc4e440298062011c0148cde806300cc08f402981c20c2c66e837100660c3400884730052001c10a90fd196d00a617d8029006100ce1858cdd06e20384186801121ea04941ce8c4319be11cc8868cb7131e3342014c003061a00440148cdd19ae00cc40c8ce30a0a1c0c37791d70636126a019c3390926010c1239150805300cc014830d002200dc2c082471cc211ec27540378066396c03d8205221a20641b1802f0006038414b84051a76378a019c0071902310c2c08c7a806312d417d830f061a00447a486b905aa32046218c5f00de31ea017c30f000300c42e28033042a018403e802f006e0c345dc91cb0d221d3c3498f8d006a053413f80110616014c351858701ee161422785590a0e41540b280010d81014e0198215061a00440178ce31cf201bc029403780660c34008806100fa00bc6988d35195e0c2c07d865a806300cc1868011005e085402a80311a6a02f41878caf1ec21a3c3a380371a5e0e6418182e91a5100c6187800300b201540178033022e012c10a830d0022018403e807903fa11742e38031255d01e6017830d00d7064c10c4059805e064c0198215061a2ee49c0830b02160dba02ac02f032600cc02a806d1cfa34c408b8115007e1dcc7338391238e1164175810b000618c424d4055800600cc10a8e7d005e34c43a4868b0d2e045c0258115061a2ee4008806100fa239c3cd829508ba01346f28e510fa606b4126824b043638843bd8e070ee613a47338185072215e40b04033805e00cc0358e7d061e0c2c66f8e7501f234c2019c02f061e0c2c019830d002201542e38481017a03e47184055805e00cc185830f00aa334466e816b195d0156017847903263d24187867703321a3c3a3868b0db200cc185803705f6152472d40378bfa1e14228854c806700bc0c98f49061e0c2c6718e79061a0bec02a8010805f016401b802f1b12364468380331afe01e41878cb680f30e0c2e3813701ee3e343b085850bfa01ae1868010805f016401b8d7f1b22171c23a830f061632dc6c5806b1b0e0e4418680110bfa0bec6c28d0725ce00bc1c485eb0b0a35f43ae92970db213b2035c059006e0c2c6c5830f196e35fc6c885c708ea364468388171fae209201bc007221a0d8c0358205061e0e4401b8ce3188633641d68cae806f001c185807905f60c3400880370b8e01fa01bc0371a6901fe2fe85e51a5234ac273855b229e3cd478d40799cf2320469783ad1cc901ae185910d1c6201ac717830f05f60e446918cd106da38aa035c2d500f9017e18d801c80b33634102910d061a00440698007190639f41b183991a62141c014897d0482388202ac06f1cc1014e17d8e60806f0c2c17d8ba5019100c601a8e7d01a60bec1858e611cf201bc09b853a8047000c26e40198006006200ec0030935006e23e8f5d0ed5006624b849a802f02b4054918a802700c4068840b02620654060815d19d50046001800f190a34cc0098e7105a20b541658e451cf6394c17d830f0616219472f8ce11cee073403d80110a66363a008c003002639c4699800f190a0b5473d82d11c8a0c2c73b830f05f6338472f8e350052443420285811bce39a41cb8e7f14ce0042009cd33001e32140148013002e2e9440c83171cd239fc73b829b07da0bec72f4017802634cc0078c851c6a363c0ed80171cf6066c1668e53061e0c2c6708e77036607d409b8e691cfe01e45a140178006003c6428e351b1e076c0098d33024a122c73f933d0b8604147348391220633840fa830b1ced004e71a800f190a39140d78e7b024a0bdc0098d8f03b620e2009cd33001e06bc73d81251cfe391470680118482388a007c0110026003c7384013800e363c0088e451a660e048c740119a66011c73d80071b1e085471a88010d221ad40088e7121ea39fc147810504e20924734824b222900460038d8f008e39ec6998e3510021a4435a86931f1a085401a85cb23e209c4734824b1495003e00786d70d2a34cc72280071b1e0044092921d1cfd00460038d8f1a6639ec4008e34801f39146998f551cfe049473d82d30f6a32141ba82c51cd2394c08b813e801326d491d4003801200442c18003020e2f52001c009000e003c886811f07c6004c8428317174a1d0400881bb081a0bec001801b004621f42938c1500aa4042009c009001e001c886811f062e2e943a0801103761034197858310e60f3400183e306c6004c0ea850d1df607b439c82410649004600480070022003e00480070046000c02f8fed0012001c11b805e8013003c00b8efb002e0024007805f0046160c2de8428802f0024007802300060a7422e801b0a2e08640fc8b112442482c1b340118022047a007c0190036145c10c80090026008c001801d1e920cbc22e9361006e003c0de8017227e115c86185c509023cac7ab830b06c60e4433d4037803a0cbc9b080091e92160c0dd80190a2e006c10c8013000600dc0e390c308be0c2c8ba8c15211e07b201bc20110be092477682ab0476063a00ec0230032006c28b82190012004c0018499091e005c812801b008a10ac77e4017802e06f410340198a2e006c10c81f90012004c0118003003a149c3ea80951e9216ac9ad8019247500760018f1f0012295400480031e3e008c24792be8013002401b85bf049618a4011858300060184128861b0c4611dc2388439065e)))) (q (q (q (ReplayFast.packedGroup 6 0x1a42348a330c7250c45059347135a04e405580730a72030c63f80f1856e179a055c3231466022c23483cd01560abc79b815f05c2289c81087190e361c3c3378755019e1bcc0a5861304ee488c50f40ab879a0c8c519846901160b7436f86e90dc61c343398753019e1bcc0a5861307620f9450f40739226009c1918a330272109c0318469011618e4a188a0b268e26b429c8069098215dc03983cd0baa17b405582af05ba1b843af8f98815701cc01385950b1e244c1918a3300c611a404586392862282c9a389ad0a72030c1ad815f078901ce013858f0aee244c1918a330272018c04584690c724d1c4d6809502c2057c0c8807306b235aa04ac913004e0c8c5198139084e018c04584690c7201a426082af13ee04a42f8902f0c061df437182db07020b72046c157011a18c2033c0f11f21009e033810500c603cc0a08a31012a009c42789170c8a4d1ca188a2b1d3e01a44d88a0f27ae346453b91b51ff214e4061872f015602a4049860f0dc64f1469c82e101fa0b9c196833f0db20abc367876b05b505060798067020a008c031814112260594157818b13ee068c1e683d705463d6412185c48347022c03482dd0dbe1ba437186b70e1a19cc3a980cf16a208a40a586130762287c7ac823304f5062e011851500c505960a0806301e6019c321808b2862282c9a389ad0a72244c034810500463cdc17081ad0322058451382ef02ca274c9768e4b0b4a01a40e08c250ede1dc43b686710dce1a743aa80cb204207940d18b5082cb00149138227143e02f441485f907ae329c7738617000e48bc1f4414180ce018c3218857055e050404e8165016602b41494165803a057c79b808500fe0b8422041418046018c42b82af07be01a491f872f0dc64904150801d01e6041400a92b7269a029c28d8577065a06b417e80bd0d66329c7738007136a071c7564067860a027c19183df00c603cc91b872b0e5a1cc433f875f0eaa04042b48463013e19142f982c30b8206aa032c5970315018e4bd897502ea01942e1810507be15fc8d7817b02ca1cc43aa872d0ebe19fc39587d1256e4d342a286130bfa2384031895c80cb11744ba81d900c20e3c2bf897b12ea077c4b883d303b2238421281750c8a0cc4396875f0cfe1cac35b900512da019c032817b0f9a25bc0a0897312ba43348038fcd0f86181411980f10aee0e2c07e82ed0492443471d41df88ba0f944ba882d03b315fc22e897b02ea05ec0ec827707ca4f641578339050e25cc1a6896f07b21084825905d0e5e12d4371870b244a0b640ef838c83b315fc22e897b02ea19144b883d30662401400a872f0e5625b40a380ad0e1e1c544a381d9055e42149e383a283bf15fc4bd817527b20ce41438973069a25bc1ec838b11c21f0c4ae41d99e6e057c17087e912e5053e2e1814e83af13e43058ac483a7501c00e4083810616ba0e8c56d0b1e02f20e3c3630c9e203a0d5c5f100c6401c3028f4d1e8216842cf86a481bf3f84396875f0cfe1cac35b817b0c8a401c3028fcd1e9a433404980df0356466a031c6b70c8a401c2f890cd0c0a077c7a685ff1f32157418f401f80c6007a0e1c4b70a3e46d20e0c5a504d612fc2e8415d869a19540ae840a837f44341ae835f05e209220dec2430741053e26180ae824f348c7188d7f1526389a024d2971de20922013c305012a0fac5188a39122e1094013821b13f63d340fc8729073e4282013c0951362148c51c83051462245c7ca872b0d4e10943c8884f10a6307401380910e621d5432290e3015a087c27481270a060884024814f143641c435b81bc829f28e418280951462245c7ca87310eaa1cac35b86a7084a191427e8853109e053c4d88523015a1e4460e90530442087c8718027012201242748503024e06f64fd81fb03bd053e1b18a39012a28c448b8f950e5a1d7c39586b7084a191410d89fb1e9a1d6c2f8817704f6466c28186630c0503fe29180ad050a03fc0a740358bfa00d4226845114a506ee06e8e268373011c08f4029805233620d9d15d1c7505ce4d490cc81f703ec261817283633fcc00e41af863206b6176801c8353183c114820d0a8d068e28e901c8337321c6298f5518ed03166c5819b19020c3c6f08e41018a0b4473640c59c820494062419b9b16007418d800500223374927868b0db2457472d82fd06420bec64840af893a05d2001c003015d065600182108323000c1ed40a38006028a0c6c00309e10626001845281b3000c06c404b8006012a0acc00302b1061e0018378830b000c1ab4139800604e20bac003050505ce001828a82df000c28840b7800602da0b5c00306a50596001843282c3000c0b7415f800612a20a8c003099d0526001933c828b000c140413f8006223a09bc00310c904c600185ba8233000c202411380060972086c003279d042e0018174820f000c3de41058006369a07dc003131103e600187a281ef000c6f940e7800621fa070c0032725035600187f881a7000c8f440d1800649b2066c003250103260018eee8183000c26c40bd8006193205dc003140902ce00189ae8163000c506409f800612b204ec003122902560018a348117000c5174085800627e203fc003145101f6001843080f7000c4e14079800623f2037c00313dd0166001884880ab000c401405380061ffa01bc003144100ce0018a368063) (ReplayFast.packedGroup 6 0x11c02c804f00be3c4c3648733066201a490588f711fe4f642b2833911f20a1c480405f809e0074006804704da017c47f404f803a003402387a9009e09b44e5805f8b2e0f9c1c785e71aa6094a027c00d00b20d8c0238f130d9219c4362869b0f520014008817d0c9201a404b84c1009e07940478093079e069c0c9851d03aa006c009816f02450166006855f0f5214c2023c94b001a25343d488dc8087086c89f40138372017c18b8047174a122c88682fb0086007400980590f6e04fa02fc0470916052402c81ef061e0c3410c8159027a04dc0c880b720c10166023811f091e0c34245830f0232129c09282490432075c28480d3130e08ec3004037868e01742588259069e072a019c26d03c5009e00281d2801b00cc039800d004e0f640c2402780e600cc006802707b22872013c07300b200cc06a800d004e018c1ec80370e621d54337872f0dc605ec829890d07a601a404b84c12616284c13b82af05b61d5c367869f23360a2201bcfe11f2a10844864033804e00742cb800d079a009c019804b01b2055c04a4033863600dc039805902f6035400683cd004e018c1d483a508260ce4222803300fe01a482984c11a3203c40538094806705ec06a84450e621d54337872b0e2a01a404b80cf028e3fa41f983f1035200ca01bc0270aca01cc006803707a6243a01bc0270aca0164006807300c60d8c02f842507a601a401b89f30f22037a02fc3d3144901660068073004e016414683d307b2005419b834d09a5016623182c30bde027c0068073004e4f1419c801587a64f6419b400d80ca018c013807300b203cc006801500be282406a86b3088601fc82989ab0a72030c042c3e70129017e00a831b01510056006807301aa009c032801500be02c48f68061071d017e00a803300e6035407980590d66110c3958715013a4a9419c902105c2019400687310cde017c0318069019e02b405980851e6d017e1f38026802b017c00a800d06c6019403980d501e6016435984430e621d54337872b0e2a1cbc3718063012e4c2c260806905be1d5c04486cf23ee4082042c4af21210056032807301e6018c055806300e6021448c80d501e6016435984430e6201943aa9431055e03545088f3705c2005469c400d80ca01cc06a80f300b21acc221872b0dee009c031800d006624640428a2d143a032451293d904ee4a5c1578edf182e3c7c8488a1081931cc43aa872b0e2a107400ac4c10451003602c807301aa03cc35984430e6219bc0318065003e1cb433f872b0d6e005403f8911107620f48298097012600344fa40ab80d242c2054c05900fe019403980d501e6018ca188a08802b019403980d500b21acc03180a901e6110c04e87310cde005404b40a980e6035407980590d66110c396867f0e561c5401392a506724f640548ffd13e61f0c1bb8fcc815303cc03980d500c60164359844300ca1cac38a92a5004e0ce49ec80c920421cc43aa866f14260d0c0348833003e3df453b809301fa4c2a032c07301aa03cc02c86b308861cac38a802705860a3423192a50672019426993d901dd0196231807301aa03cc02c86b308861cac38a828d05864a9419c802707ce019204bc0690195022603980d5087e1cc4337872b0e2a1cbc3718063012e027c01980690bde3df406780b1014e051c05680a9277e0fcc05982e10a720cb415782dd05b212ec044887106e621e204bc07301aa10fc39887550e561c5401380630982040498592bb0a4200542f985e90586025c29584d70156198436c868922ba0fbc19c8341067a0cdc269909107c20f0a00ac4c125761474290843f0e621d54114872f0dc601a400a82df028e02a49df90631e8a4562055c4b90a06151202cc06300b201a4055400d884a16b47e68f4d219a00340bb40ab80e60354031809f0586130407984630b82111c95d872f0e561cb429186e30d6e19fc295815f055e15a408882d6810b035401982c313661f6c9a74059820a01cc06a808523da05ec02c8063088e1cc433780cf014e027448590b10a7202aa082c073010a016404e88f3015a0052042c46300b301cc06a806308d2016404f82c3111a1cc43aa84c1209a0404157815f0a55016603980d523da11a403184470e6219bc06780ad00b200cc50889b305da3cdc15784c120990166234807301aa111c398866f019e02b4031872f0dc6041402c84c105b202cc157815e80b3018c14884c100e60164a108084820b01cc21280d508d2111c398866f019e02b405391ed01e24134055c2af015503c628d91b1016214e405940ab8c420072045c005085a06ba039c02700c60c8c045891308d228cc31c9431268e282c4d6807306c602ac07882ed085a057c0ae80be81e30c8c0458469146618e49a389ad2862282c03484c1108a21045139313025617bc07883f5254a0b8479b82af05ba1ba437186730ea6007c065930b0de6024c8ae85030a02147c07e865d068a1a1a078c639286201a426087190e361b8c387866f0eaa0b7416f801f019e032c98586f30296140c3ab851f0d9e194434483af056902ae1e6807300c6244c23483230116009c51986392862282c9a389ad0a72030c04ac59701e20e3a039c32300c6022c4898469004e28cc03484c10272109c03983d1143e09dc157809513ee0e0c1bf8fcd20460b6a039c0271226018c04584c10646)) (q (ReplayFast.packedGroup 6 0xc07980a1004a007c0158049098a05d4264800c8057007c0c98249000a00846d98003014200ec01280610bce18641f383e506ba009c03684c50612036c0de8038804f03cc1d580548007001401081930432000c013803f0056080401790ef092243d482f82430b22040c11888888057001410c913f001e0074017831b21de43d482f816d04860d8c0a98355205205ac01e4027800a064c00180bd04320084012802b0406080402c80270262014498c822313c6012c0268bff03924ac49cc873e809b0014917808b1dd22ca2025c175017a045c1c9849d00a5009e1218025004201840c9928900e201b43b381b7098a089411185f703a211bc2cc804d00c6012c013815f021e106c77383811c81012e217804b02bd018e05e811702fe14dc4ac4059800a086410080bd092a092402f89b500b204c202fc2012512131411e834e8057008400281931b66000c0798219004a018400f913f06320074209831b00aa0024121802b1aa6017c5ff85252531017e0c98363072a20e46fe8e8d007100ae08a8117073646043f640098492060c9678f6501da07f2001c193000a03cc10c8021004a018401992db0012090c2c785970056080c1188255155a017c111834f09620eac958800325f218845a4405fa122079c4f2402b9dbe03cc002821900c2007c89f8319003a104c300802b00aa07c401b8181110d01560ba800d05921212004c0210326001410c82490bce045c1f28083003a00248488223017e039433c815f026500260028193043200842f38083006645d402a846725124f1c004405984321e5424a82490b5210540c7825b079501562e180250042169c34886b500a2069c0c98465000a03cc10c81f9003e45d45b8888709c218d4125800f025a3c3c1378523043a3c72026d18f01ba08e2025c027057e1a842174033807e24a408b804a804300cc038806d03d6008426584d1009a174c09285d90b2e09542c7858b09ee013c12a8597000a0074132816727c5013e0928d531666004c308841b018e028a026c193004a00cc0f58021000a170c00984b50fea065c34886b5008e013c1bd8b95009a2c3c8c7818513ca05c4713801f0b9e09ca027c005004a004c0c987f5032e1a4435a82490b860f341f383e5037a463c713819504e5011e1248013008e0f9c1f2835d0b6e104c0b08f650145011e20981eb00262e544f28047259e028a026cb95261e19642db80b68093036c076804e804300140c98033093207ac00e8049024a03340108d53016e125c25040498326004c012803300920d8c8c7804d07c616dc00287f5032e1a2c34b810d03d637f479d9381049648ea024c04d002600140c987f50066007408681eb00e20bd440280490cf218c406d804f9eca00e2026c193006607ac0098047009a0f7467c404d8326004c01981eb008e484c0248d1d231e06ea024c1630491011e1248ed5074a484c4974041824a03344f2403382de007438e804d149a125c30e8625028a01da012c04100a2073403a8025000a085401980610022103c34986d5008e0d8c3b5823903ba05bc7214047806607340b78055022e05540208051039a064c02380050066278c279804f136a4c6410a805907861e241e48049077a009c1fc8169017a4b6c0c74055808201440e68193008e001401989e309e6013c11189b5042a05bc02a81150212016684292b080ab04741e6815b039a064c02a83e500b207741fd805280b3042c7194055a10a1d0c0c9805303ba4c22029d3212431013e0e680050f9240aa023c005006601aa020c1cd006605bc0ea40398326050c0ce8f8f1bf900ce01981cd00c2064c13a4033839a01040e6801303261e9467d8039000a1e9438e81cf06260c0400e802b0c3a18940a28541002244c46ef40319ede003200fc053135a017c031805f006200cc47d90550d861d7c00f88b30236013a00fc05f006200cc27a805511f6415436387550d861d7c36086b70d8a1da405e801f008e067c32384bd010e2d44309804f0bc20164119841f0bfa09244df863f0b9a16644dd83cd02120d34179862c806300c44e240638062271a02fc053138e007c02388fb033e415436086b700be22cc2cb8173009d017e00f804700aa271c82a86c30ebe1b0435b819f084e013c02cc5f100c5015603d805380a626cc480853100623dbc8078423083222cc4e083d30aca26f2029c031009e016403e805300aa416403c4059809e17c400f804700b2017c47984251f2a1cac396819f0d6e1d7c031c1730aee3e6202fd3651ede403c2108417116623e42b283d311ed0166493804f003e011c2af819f12d100c60198030809f26944d385f513464d9447840318062272a019c03114c226ca018c0310abe00c43d4852a806300c447f8a6111e500c601887a9016500c62128fe126ca1cac39687ef13621adc3af81c31346109431d85f102ee3d343ad90cd0c0617fc1b5401f839a00c427a804f008e00340bc84c100d200c4002801d11f6004400f88b3138e415436286c920121a6c338851b019e029c042804f0062003402380230066271200fc7f70ff6271c260806902f2191c82a85030a02109c36486c320123dd434186710ebe183c28f80910126007c0678603028e15ec033813a806707540d38032809f01ec018c00d009e00c43d48078809f003402788b307b23dba027c00d0c92) (ReplayFast.packedGroup 5 0x174c2c785970bb209542c584f704320c4c027400b80c2004c25a80470492002c1d491150272061463884df063a0052007c013024a003a03dd289000a07dc01992db034200b49bd8072805b189c01687ba80eb07ac0324041814202943dd400f879a0f941f389650272003c7b7885900e900ae00180e30055007e020801e80f306c400f400380063f6a02fc05f003d01d610d80a28017000c005407380062f0a035c003046901a621e801e80cf000c5e440658262007a02bc057003d018e0018d0c80b3000c35e4055a6a2007a029c863003d01360018d8c809706d400f4049836e007a01fc203003d00f60018d808077000c6c440398006341a01bc0031afd00d60018d908057000c6bc4027800635ba010c0031b05005e0018d86801f04e40158184800700140088193000600d40078249004204947a486570d161a7c0ba83cd001a191c0138037011e3dbc5cc84a311d2259c8198017215500de0c980030022003c1248021024a3d2432b868b189a00e401b8d3100a63884861879307fa379201cc0030326003c1248021024a3d2400886570d1e1d1c34586d908fe314c6218c772312320417e854918f500de0018193001e092401081251e92004432b8c4d0d161b6416982cd1c2e349471c83fd1bba4f4c01b801c804f003c0c98003049200840928f49073a0c2c01a80030326009a01bc31b0366334a01ac003023e064c001800f0a160922015c1f30905003e007830f0486003c0098000804b178405d400f8486003c18a800f0326000c04c802b004a00448c883130d264bec963402b801e00ac1898193000602643fa81990d261b5400892fb0ed500ae00783130022349472380351c81009e1d580c4804b000c0c981c4801f003c010c003023d003e00281930fea000c5b586930daa003c0e2918f0336076c6ed400f801e463c01082c705a60d8c0088f650aa24bec1598573086a0ba41fb8e488043064c3fa8b6b0d261b54001819a801f064c3fa8b6b00221a3c3a3868b0db2391c6928cd3006a390417e85491c75000e001830f001e000c10781b0801f003c00f8003014200ec0128061032600840ba89b5001a11743d28275093a0074180826926a618cc2f140218006028401084c501b6003c0158005032636cc01c836317fe4a649cc873f09b5003e00f802b0042064c01280610b2e090c0138edf03e201b494c92730042000c0c98061004a00140158597041e009c0f8858f25b6090c01b82770b86169c34586d91b6603cc01d8143001e007418d8497011a0edc2ea83c5101210041f58127013608ac0a682e31e1e173c1628e3a8057000c10781b10326092401080051b66))) (q (q (ReplayFast.packedGroup 4 0xe4007800500760b3c01e82fb061a417c187830b00b219ec014400583ee01c494480370016164c08b803d00e616dc258912d07c60ee4074843b002e001404083750ca60372007c1f7006e013401c8035005e3dc42e3803d028601cc09782cf0b6e005c1d9803a8017003c0058015002603e407b8125091211bc06884a51cc603d46a98018802b003c123800b001e165c2c78595007200b400283e5003a18042ea8015006209f4019830b037e08643a090291dd100c6035803d0a860dd400b402d809a00ec08f82cf006600f200ac00d079a0652007c00b002a001c0d2811f10e6007400780c10bbe0c1a007c00b002a001c08f8005002203cc1f283cd001e4434109800d04ae2bac06b90c3189a421403281d5278e05d40188647133223a425189570bf604d407f40158016003c2e18039006a092400a801301f2050c7b8812f002e03b47d283a704ee061c08f4015849200d401c85c30bce00bc1a883e5028604bc1ae8016801f002c00783e7023e01dc0b7400f87ce179a005c19f0016003c268807510e6014c03481ef0096015408f82490bbe10541a5801c801f002c94481f7009200cc00292db00f2017c01f865e8017067c00581ef00f61344009800f26f6019a007c02d00820112005c06d00f600140f5800f09a201c407384cb0016) (ReplayFast.packedGroup 3 0x2410780050006002c0c48013062600e401e803500560042001c009062a0c4c1808005041e092400580e10026085c01e81430022026c001801a801300140058009031a002408f80050012004c0338009001600140a884550f6e0624009805d0f264f4c15e80630636060a004c00b000a038400780090242122410c801f1aa6010c00ac1130039002600a800b000a004c2ba92012756086418d8008801f00140928249001602f40078015800a092400580e1021a004c0e68039007a009c01a80211eaa1b3c34b87d3049602d2007c00b002615d42089201275637b419480b904320ee418c80eb07fe19e2002c1f7009a)) (q (ReplayFast.packedGroup 2 0x134057849d029e07547a48267042a014403780732732093a000c0050426002c00180230002001400382410412000c006800b0046430c62682c100b6015c0ea852702ea02bc7bc4005849208cc001800d0016000c011804d020e03ec24e814f0049000e0cf80050012000c09284890602002c6a980148007) (ReplayFast.packedGroup 0 0x1800d0002002c0118247006e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27300 : (runProg 6 (evenMask 217) (s27300,get4 s27300 0) p27300).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H3_R1.H3 := by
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
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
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
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z760 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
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
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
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
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2379 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2421 := (m.upC 46 0 [38, 62, 14] (by decide))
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
  have Z2537 := (m.upC 48 1 [56, 32] (by decide))
  have Z2538 := (m.upC 48 1 [56, 16] (by decide))
  have Z2539 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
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
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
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
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58, 48] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3108 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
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
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4225 := (m.poolC true [19, 41] [16] 0 0 (by decide))
  have Z4226 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [19, 41] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [31, 44] [16] 0 0 (by decide))
  have Z4535 := (m.poolC true [31, 44] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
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
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5963 := (m.poolC false [3, 17] [46] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5967 := (m.poolC false [3, 18] [46] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 23] [46] 0 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5983 := (m.poolC false [3, 27] [46] 0 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 23] [46] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6107 := (m.poolC false [9, 18] [46] 0 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6123 := (m.poolC false [9, 27] [46] 0 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6135 := (m.poolC false [9, 34] [46] 0 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6201 := (m.poolC false [17, 36] [30] 0 0 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6271 := (m.poolC false [18, 40] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6275 := (m.poolC false [18, 43] [46] 0 0 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6279 := (m.poolC false [18, 45] [46] 0 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6283 := (m.poolC false [18, 51] [46] 0 0 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6295 := (m.poolC false [20, 23] [46] 0 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6356 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6363 := (m.poolC false [23, 33] [46] 0 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6367 := (m.poolC false [23, 34] [46] 0 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6371 := (m.poolC false [23, 36] [46] 0 0 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6383 := (m.poolC false [23, 43] [46] 0 0 (by decide))
  have Z6386 := (m.poolC false [23, 45] [30] 1 0 (by decide))
  have Z6387 := (m.poolC false [23, 45] [46] 0 0 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [23, 53] [30] 1 0 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6396 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6435 := (m.poolC false [24, 45] [46] 0 0 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6459 := (m.poolC false [27, 34] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6475 := (m.poolC false [27, 43] [46] 0 0 (by decide))
  have Z6479 := (m.poolC false [27, 45] [46] 0 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6483 := (m.poolC false [27, 51] [46] 0 0 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 40] [30] 1 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 45] [30] 1 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6698 := (m.poolC false [45, 57] [30] 1 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 23, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 23, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [20, 36, 45] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [23, 24, 36] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [23, 24, 40] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [23, 24, 45] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [23, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [23, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [23, 34, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [23, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [23, 40, 43] [] 0 0 (by decide))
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
  have Z7570 := (m.poolC false [24, 27, 36] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [24, 27, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [24, 40, 43] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [24, 40, 45] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [24, 45, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  intro h24 h36 h74 h76 h86 h88 h90 h92 h94 h100 h102 h104 h112
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u30 := (R u94 Z1500 94)
  have u93 := (R u94 (R u90 (R u86 Z1531 86) 90) 94)
  have u96 := (R u94 (R u90 (R u86 Z1537 86) 90) 94)
  have u78 := (R u94 (R u90 (R u86 Z1543 86) 90) 94)
  have u126 := (R u94 (R u90 (R u86 Z1544 86) 90) 94)
  have u38 := (R u102 Z1924 102)
  have u40 := (R u104 Z2030 104)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s27300 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4358,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u86 Z1052 86),(R (R Z5694 u93 93) u112 112),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨Z2338,Z6600,Z2338,Z2338⟩,⟨(R Z3199 u30 30),(R (R (R Z7399 u24 24) u88 88) u92 92),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u65 Z225 65),(R Z4712 u112 112),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5872 u126 126),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u49 Z2549 49),(R (R Z6802 u24 24) u88 88),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3455,(R Z7570 u92 92),Z3455,Z3455⟩⟩,⟨⟨(R u15 Z531 15),(R (R Z5101 u78 78) u126 126),(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R u104 (R u102 Z1954 102) 104),(R Z6151 u74 74),(R u104 (R u102 Z1954 102) 104),(R u104 (R u102 Z1954 102) 104)⟩,⟨Z2755,Z7025,Z2755,Z2755⟩,⟨Z3699,Z7813,Z3699,Z3699⟩⟩,⟨⟨Z811,(R Z5291 u126 126),Z811,Z811⟩,⟨Z2151,(R (R Z6366 u24 24) u88 88),Z2151,Z2151⟩,⟨Z2986,(R (R Z7205 u24 24) u88 88),Z2986,Z2986⟩,Z3878⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4488 u93 93),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1154 u24 24),(R Z5740 u96 96),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2360,Z6667,Z2360,Z2360⟩,⟨(R u127 Z3252 127),(R (R Z7498 u24 24) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),(R Z4773 u96 96),(R u102 (R u86 Z283 86) 102),(R u102 (R u86 Z283 86) 102)⟩,⟨Z1712,Z6011,Z1712,Z1712⟩,⟨(R u113 Z2621 113),Z6870,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3522,(R Z7646 u92 92),Z3522,Z3522⟩⟩,⟨⟨(R (R u76 Z616 76) u92 92),(R Z5173 u78 78),(R (R u76 Z616 76) u92 92),(R (R u76 Z616 76) u92 92)⟩,⟨(R u104 Z2004 104),Z6196,(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u63 Z2814 63),(R (R (R Z7082 u24 24) u74 74) u88 88),(R u63 Z2814 63),(R u63 Z2814 63)⟩,Z3745⟩,⟨⟨(R u86 Z902 86),Z5437,(R u86 Z902 86),(R u86 Z902 86)⟩,⟨(R Z2184 u74 74),(R (R Z6398 u24 24) u88 88),(R Z2184 u74 74),(R Z2184 u74 74)⟩,⟨(R u63 Z3023 63),(R Z7232 u92 92),(R u63 Z3023 63),(R u63 Z3023 63)⟩,Z4024⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4537 u96 96) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u94 (R u90 Z1319 90) 94),(R Z5824 u112 112),(R u94 (R u90 Z1319 90) 94),(R u94 (R u90 Z1319 90) 94)⟩,⟨(R Z2476 u40 40),Z6714,(R Z2476 u40 40),(R Z2476 u40 40)⟩,⟨(R u63 Z3270 63),(R (R Z7527 u24 24) u88 88),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u79 Z344 79),Z4836,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨Z1817,Z6068,Z1817,Z1817⟩,⟨(R u36 Z2666 36),Z6915,(R u36 Z2666 36),(R u36 Z2666 36)⟩,⟨Z3614,(R Z7675 u92 92),Z3614,Z3614⟩⟩,⟨⟨(R u15 Z728 15),(R (R Z5191 u78 78) u126 126),(R u15 Z728 15),(R u15 Z728 15)⟩,⟨Z2095,Z6228,Z2095,Z2095⟩,⟨Z2870,(R (R Z7115 u74 74) u92 92),Z2870,Z2870⟩,Z3774⟩,⟨⟨Z962,(R Z5502 u126 126),Z962,Z962⟩,⟨Z2235,(R Z6459 u92 92),Z2235,Z2235⟩,⟨Z3068,Z7271,Z3068,Z3068⟩,(R Z4178 u78 78)⟩⟩,⟨⟨⟨Z141,Z4644,Z141,Z141⟩,⟨(R Z1390 u92 92),(R Z5852 u126 126),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R u113 Z2531 113),Z6754,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3372,(R (R Z7545 u24 24) u88 88),Z3372,Z3372⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z5062 u78 78) u96 96),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨Z1871,(R Z6108 u74 74),Z1871,Z1871⟩,⟨Z2700,(R (R Z6957 u24 24) u88 88),Z2700,Z2700⟩,⟨Z3653,Z7755,Z3653,Z3653⟩⟩,⟨⟨(R u79 Z749 79),(R Z5251 u93 93),(R u79 Z749 79),(R u79 Z749 79)⟩,⟨Z2135,Z6287,Z2135,Z2135⟩,⟨(R u49 Z2932 49),(R Z7162 u74 74),(R u49 Z2932 49),(R u49 Z2932 49)⟩,Z3848⟩,⟨⟨Z990,Z5635,Z990,Z990⟩,⟨Z2271,Z6548,Z2271,Z2271⟩,⟨Z3118,(R (R Z7315 u24 24) u88 88),Z3118,Z3118⟩,(R Z4240 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4368 u126 126),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u94 (R u86 Z1107 86) 94),(R Z5727 u96 96),(R u94 (R u86 Z1107 86) 94),(R u94 (R u86 Z1107 86) 94)⟩,⟨Z2342,Z6612,Z2342,Z2342⟩,⟨(R u63 Z3234 63),Z7419,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z4720 u112 112) u126 126),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5964,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2569 113),Z6809,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3465,(R Z7575 u92 92),Z3465,Z3465⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z5125 u78 78),(R u79 (R u76 Z545 76) 79),(R u79 (R u76 Z545 76) 79)⟩,⟨(R u102 Z1959 102),(R Z6159 u74 74),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R Z2777 u22 22) u38 38),(R (R Z7041 u74 74) u92 92),(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩,⟨Z3706,Z7839,Z3706,Z3706⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),Z5296,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨Z2155,(R (R Z6371 u24 24) u88 88),Z2155,Z2155⟩,⟨(R Z2990 u26 26),(R (R Z7210 u24 24) u88 88),(R Z2990 u26 26),(R Z2990 u26 26)⟩,Z3883⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4504 u93 93),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z1176 u88 88),(R Z5744 u96 96),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R Z2369 u38 38),Z6676,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3257 127),(R (R (R Z7503 u24 24) u88 88) u92 92),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨(R u15 Z302 15),(R Z4780 u112 112),(R u15 Z302 15),(R u15 Z302 15)⟩,⟨(R u102 Z1755 102),Z6028,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨(R u113 Z2632 113),Z6879,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3542,(R Z7651 u92 92),Z3542,Z3542⟩⟩,⟨⟨(R u15 Z621 15),(R (R Z5177 u78 78) u126 126),(R u15 Z621 15),(R u15 Z621 15)⟩,⟨(R u104 Z2010 104),Z6202,(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2834 127),(R (R (R Z7087 u24 24) u74 74) u88 88),(R u127 Z2834 127),(R u127 Z2834 127)⟩,Z3756⟩,⟨⟨Z922,(R Z5457 u96 96),Z922,Z922⟩,⟨(R Z2188 u74 74),Z6411,(R Z2188 u74 74),(R Z2188 u74 74)⟩,⟨(R u63 Z3031 63),(R Z7236 u92 92),(R u63 Z3031 63),(R u63 Z3031 63)⟩,(R Z4048 u126 126)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4541 u96 96),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R Z5834 u112 112) u126 126),(R (R u90 (R Z1338 u74 74) 90) u92 92),(R (R u90 (R Z1338 u74 74) 90) u92 92)⟩,⟨(R u49 Z2509 49),Z6725,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u63 Z3274 63),(R (R Z7531 u24 24) u88 88),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4853 u96 96),(R Z374 u24 24),(R Z374 u24 24)⟩,⟨(R u36 Z1826 36),Z6080,(R u36 Z1826 36),(R u36 Z1826 36)⟩,⟨Z2680,Z6919,Z2680,Z2680⟩,⟨Z3618,(R Z7682 u92 92),Z3618,Z3618⟩⟩,⟨⟨(R u15 Z734 15),Z5215,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨Z2105,(R Z6248 u92 92),Z2105,Z2105⟩,⟨(R (R Z2884 u24 24) u40 40),(R Z7131 u74 74),(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩,Z3814⟩,⟨⟨Z967,(R Z5507 u126 126),Z967,Z967⟩,⟨Z2240,(R Z6472 u92 92),Z2240,Z2240⟩,⟨Z3087,Z7284,Z3087,Z3087⟩,Z4202⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z4659 u112 112),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1401,(R Z5857 u112 112),Z1401,Z1401⟩,⟨(R u113 Z2537 113),Z6763,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3380,(R (R Z7555 u24 24) u88 88),Z3380,Z3380⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z5069 u78 78) u112 112),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R Z1896 u38 38),(R (R (R Z6116 u24 24) u74 74) u88 88),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u49 Z2707 49),(R Z6978 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3660,Z7760,Z3660,Z3660⟩⟩,⟨⟨(R u79 Z753 79),(R Z5256 u93 93),(R u79 Z753 79),(R u79 Z753 79)⟩,⟨Z2139,(R (R Z6295 u24 24) u88 88),Z2139,Z2139⟩,⟨(R u113 Z2947 113),(R Z7168 u74 74),(R u113 Z2947 113),(R u113 Z2947 113)⟩,Z3860⟩,⟨⟨Z1000,(R Z5643 u112 112),Z1000,Z1000⟩,⟨(R (R Z2289 u100 100) u112 112),Z6559,(R (R Z2289 u100 100) u112 112),(R (R Z2289 u100 100) u112 112)⟩,⟨(R Z3122 u92 92),(R (R Z7319 u24 24) u88 88),(R Z3122 u92 92),(R Z3122 u92 92)⟩,(R Z4322 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4428 u96 96),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u94 (R u86 Z1111 86) 94),(R (R Z5731 u96 96) u126 126),(R u94 (R u86 Z1111 86) 94),(R u94 (R u86 Z1111 86) 94)⟩,⟨Z2347,Z6623,Z2347,Z2347⟩,⟨(R u63 Z3239 63),Z7475,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z249,(R Z4732 u126 126),Z249,Z249⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z5975 u24 24) u88 88),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2575 113),(R Z6819 u92 92),(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3493,Z7602,Z3493,Z3493⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z5143 u78 78) u96 96),(R u79 Z556 79),(R u79 Z556 79)⟩,⟨(R u104 (R u102 Z1964 102) 104),Z6172,(R u104 (R u102 Z1964 102) 104),(R u104 (R u102 Z1964 102) 104)⟩,⟨(R u86 Z2783 86),(R Z7049 u74 74),(R u86 Z2783 86),(R u86 Z2783 86)⟩,⟨Z3721,Z7850,Z3721,Z3721⟩⟩,⟨⟨(R u113 (R u65 Z857 65) 113),(R Z5303 u112 112),(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨Z2164,(R (R Z6386 u24 24) u88 88),Z2164,Z2164⟩,⟨(R u90 Z3001 90),(R (R Z7214 u24 24) u88 88),(R u90 Z3001 90),(R u90 Z3001 90)⟩,(R Z3931 u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4524 u96 96),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1181,(R (R Z5748 u96 96) u112 112),Z1181,Z1181⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6691,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3261 127),(R (R (R Z7508 u24 24) u88 88) u92 92),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨(R u15 Z315 15),(R Z4802 u96 96),(R u15 Z315 15),(R u15 Z315 15)⟩,⟨(R u36 Z1770 36),Z6040,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨(R u113 Z2636 113),(R Z6891 u74 74),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3560,(R Z7657 u92 92),Z3560,Z3560⟩⟩,⟨⟨(R u79 Z659 79),(R (R Z5183 u78 78) u112 112),(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R u104 (R u102 Z2060 102) 104),Z6211,(R u104 (R u102 Z2060 102) 104),(R u104 (R u102 Z2060 102) 104)⟩,⟨(R u127 Z2846 127),(R (R (R Z7092 u24 24) u74 74) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩,Z3761⟩,⟨⟨Z943,(R Z5462 u96 96),Z943,Z943⟩,⟨Z2214,Z6434,Z2214,Z2214⟩,⟨(R u127 Z3049 127),Z7254,(R u127 Z3049 127),(R u127 Z3049 127)⟩,(R Z4138 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4546 u96 96),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1350,(R Z5843 u112 112),Z1350,Z1350⟩,⟨(R u49 Z2518 49),(R Z6731 u74 74),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3318,(R (R Z7536 u24 24) u88 88),Z3318,Z3318⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),(R Z4857 u96 96),(R (R Z379 u24 24) u40 40),(R (R Z379 u24 24) u40 40)⟩,⟨(R u36 Z1833 36),Z6094,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2688,(R (R (R Z6947 u24 24) u88 88) u92 92),Z2688,Z2688⟩,⟨Z3635,(R Z7686 u92 92),Z3635,Z3635⟩⟩,⟨⟨(R u15 Z741 15),(R Z5236 u96 96),(R u15 Z741 15),(R u15 Z741 15)⟩,⟨Z2113,Z6264,Z2113,Z2113⟩,⟨(R u104 Z2897 104),(R Z7135 u74 74),(R u104 Z2897 104),(R u104 Z2897 104)⟩,Z3827⟩,⟨⟨Z973,(R Z5601 u96 96),Z973,Z973⟩,⟨(R u36 Z2244 36),(R Z6483 u92 92),(R u36 Z2244 36),(R u36 Z2244 36)⟩,⟨Z3096,Z7290,Z3096,Z3096⟩,(R Z4211 u96 96)⟩⟩,⟨⟨⟨(R u76 Z181 76),(R Z4672 u126 126),(R u76 Z181 76),(R u76 Z181 76)⟩,⟨(R (R Z1418 u12 12) u26 26),(R Z5863 u112 112),(R (R Z1418 u12 12) u26 26),(R (R Z1418 u12 12) u26 26)⟩,⟨Z2541,Z6776,Z2541,Z2541⟩,⟨Z3397,(R (R Z7559 u24 24) u88 88),Z3397,Z3397⟩⟩,⟨⟨Z466,(R (R Z5090 u78 78) u93 93),Z466,Z466⟩,⟨(R u102 Z1901 102),(R Z6131 u74 74),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2733 113),Z6996,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3666,Z7766,Z3666,Z3666⟩⟩,⟨⟨Z758,(R Z5262 u96 96),Z758,Z758⟩,⟨Z2143,Z6344,Z2143,Z2143⟩,⟨(R u113 Z2956 113),Z7180,(R u113 Z2956 113),(R u113 Z2956 113)⟩,Z3864⟩,⟨⟨(R (R Z1018 u88 88) u92 92),(R (R Z5656 u93 93) u96 96),(R (R Z1018 u88 88) u92 92),(R (R Z1018 u88 88) u92 92)⟩,⟨Z2317,Z6571,Z2317,Z2317⟩,⟨(R u63 Z3128 63),(R Z7335 u92 92),(R u63 Z3128 63),(R u63 Z3128 63)⟩,(R Z4328 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4468 u126 126),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u86 Z1125 86) u88 88),(R Z5735 u96 96),(R (R u86 Z1125 86) u88 88),(R (R u86 Z1125 86) u88 88)⟩,⟨Z2352,Z6658,Z2352,Z2352⟩,⟨(R u127 Z3248 127),(R (R Z7493 u24 24) u88 88),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),(R (R Z4764 u78 78) u112 112),(R (R Z272 u22 22) u38 38),(R (R Z272 u22 22) u38 38)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5996,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u49 Z2597 49),Z6844,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3506,Z7623,Z3506,Z3506⟩⟩,⟨⟨(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R (R Z5147 u78 78) u96 96) u126 126),(R (R u76 (R Z612 u74 74) 76) u92 92),(R (R u76 (R Z612 u74 74) 76) u92 92)⟩,⟨(R u102 Z1975 102),Z6184,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨(R u102 (R u86 Z2798 86) 102),(R Z7058 u74 74),(R u102 (R u86 Z2798 86) 102),(R u102 (R u86 Z2798 86) 102)⟩,Z3737⟩,⟨⟨(R Z887 u22 22),(R (R Z5309 u112 112) u126 126),(R Z887 u22 22),(R Z887 u22 22)⟩,⟨Z2173,(R (R Z6392 u24 24) u88 88),Z2173,Z2173⟩,⟨(R u90 Z3011 90),Z7224,(R u90 Z3011 90),(R u90 Z3011 90)⟩,(R Z4005 u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4532 u96 96),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1264 90),(R (R Z5752 u96 96) u126 126),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6703,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3266 63),(R (R Z7522 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u79 Z334 79),(R Z4812 u126 126),(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R Z1812 u100 100),(R Z6056 u92 92),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2660,(R Z6905 u92 92),Z2660,Z2660⟩,⟨Z3591,(R Z7665 u92 92),Z3591,Z3591⟩⟩,⟨⟨(R Z692 u30 30),(R (R Z5187 u78 78) u112 112),(R Z692 u30 30),(R Z692 u30 30)⟩,⟨Z2083,Z6219,Z2083,Z2083⟩,⟨(R u127 Z2852 127),(R (R Z7109 u74 74) u92 92),(R u127 Z2852 127),(R u127 Z2852 127)⟩,Z3765⟩,⟨⟨Z951,(R Z5493 u126 126),Z951,Z951⟩,⟨Z2223,Z6444,Z2223,Z2223⟩,⟨(R u127 Z3057 127),Z7263,(R u127 Z3057 127),(R u127 Z3057 127)⟩,(R Z4164 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4552 u96 96) u126 126),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1361,(R Z5848 u112 112),Z1361,Z1361⟩,⟨(R u113 Z2527 113),(R Z6744 u74 74),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3324,(R (R Z7541 u24 24) u88 88),Z3324,Z3324⟩⟩,⟨⟨(R Z400 u88 88),Z4887,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R (R u36 Z1840 36) u40 40),Z6100,(R (R u36 Z1840 36) u40 40),(R (R u36 Z1840 36) u40 40)⟩,⟨(R Z2696 u100 100),(R (R Z6953 u24 24) u88 88),(R Z2696 u100 100),(R Z2696 u100 100)⟩,⟨Z3642,Z7740,Z3642,Z3642⟩⟩,⟨⟨(R u79 Z745 79),Z5244,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨Z2130,Z6276,Z2130,Z2130⟩,⟨(R u49 Z2914 49),(R Z7142 u74 74),(R u49 Z2914 49),(R u49 Z2914 49)⟩,Z3831⟩,⟨⟨Z980,(R (R Z5607 u96 96) u126 126),Z980,Z980⟩,⟨(R u36 Z2253 36),Z6535,(R u36 Z2253 36),(R u36 Z2253 36)⟩,⟨Z3108,(R (R Z7307 u24 24) u88 88),Z3108,Z3108⟩,Z4226⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4688,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1469 u30 30),(R Z5868 u126 126),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u49 Z2545 49),(R (R Z6797 u24 24) u88 88),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3417,(R (R Z7563 u24 24) u88 88),Z3417,Z3417⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z5097 u78 78),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨Z1923,(R Z6139 u74 74),Z1923,Z1923⟩,⟨(R u113 Z2744 113),Z7010,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3683,Z7787,Z3683,Z3683⟩⟩,⟨⟨(R u15 Z766 15),(R Z5266 u96 96),(R u15 Z766 15),(R u15 Z766 15)⟩,⟨Z2147,(R (R (R Z6356 u24 24) u88 88) u92 92),Z2147,Z2147⟩,⟨Z2968,(R (R Z7188 u24 24) u88 88),Z2968,Z2968⟩,Z3874⟩,⟨⟨Z1023,(R (R Z5660 u93 93) u96 96),Z1023,Z1023⟩,⟨Z2327,Z6587,Z2327,Z2327⟩,⟨(R (R Z3175 u93 93) u126 126),Z7375,(R (R Z3175 u93 93) u126 126),(R (R Z3175 u93 93) u126 126)⟩,(R Z4354 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4359,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u86 Z1053 86),(R (R Z5703 u93 93) u112 112),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨Z2339,Z6606,Z2339,Z2339⟩,⟨(R Z3200 u30 30),(R (R Z7402 u24 24) u88 88),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4714 u112 112),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u63 (R u15 Z1572 15) 63),(R Z5959 u74 74),(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u49 Z2550 49),(R (R Z6803 u24 24) u88 88),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3456,(R Z7572 u92 92),Z3456,Z3456⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),(R (R Z5116 u78 78) u96 96),(R u79 (R u76 Z539 76) 79),(R u79 (R u76 Z539 76) 79)⟩,⟨(R u102 Z1955 102),(R Z6154 u74 74),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨Z2764,Z7028,Z2764,Z2764⟩,⟨Z3701,Z7833,Z3701,Z3701⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5292,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z2152,(R (R Z6367 u24 24) u88 88),Z2152,Z2152⟩,⟨(R Z2987 u26 26),(R (R Z7206 u24 24) u88 88),(R Z2987 u26 26),(R Z2987 u26 26)⟩,Z3879⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4492 u93 93),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1167,(R Z5741 u96 96),Z1167,Z1167⟩,⟨Z2361,Z6668,Z2361,Z2361⟩,⟨(R u127 Z3253 127),(R (R Z7499 u24 24) u88 88),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4776,(R u102 (R u86 Z289 86) 102),(R u102 (R u86 Z289 86) 102)⟩,⟨(R u36 Z1726 36),Z6015,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u113 Z2622 113),Z6872,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3524,(R Z7647 u92 92),Z3524,Z3524⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R Z5174 u78 78) u112 112),(R (R u76 (R Z617 u74 74) 76) u92 92),(R (R u76 (R Z617 u74 74) 76) u92 92)⟩,⟨(R u104 Z2006 104),Z6199,(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u63 Z2815 63),(R (R (R (R Z7083 u24 24) u74 74) u88 88) u92 92),(R u63 Z2815 63),(R u63 Z2815 63)⟩,Z3746⟩,⟨⟨(R u90 (R u86 Z907 86) 90),(R (R Z5443 u93 93) u96 96),(R u90 (R u86 Z907 86) 90),(R u90 (R u86 Z907 86) 90)⟩,⟨(R Z2185 u74 74),(R (R Z6399 u24 24) u88 88),(R Z2185 u74 74),(R Z2185 u74 74)⟩,⟨(R u63 Z3024 63),(R Z7233 u92 92),(R u63 Z3024 63),(R u63 Z3024 63)⟩,(R Z4034 u112 112)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4538 u96 96) u112 112),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 (R u90 Z1321 90) 94),(R Z5828 u112 112),(R u94 (R u90 Z1321 90) 94),(R u94 (R u90 Z1321 90) 94)⟩,⟨Z2477,(R (R Z6717 u24 24) u88 88),Z2477,Z2477⟩,⟨(R u63 Z3271 63),(R (R Z7528 u24 24) u88 88),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u79 Z346 79),(R (R Z4838 u93 93) u96 96),(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R u36 Z1820 36),Z6071,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R u36 Z2667 36),Z6916,(R u36 Z2667 36),(R u36 Z2667 36)⟩,⟨Z3615,(R Z7677 u92 92),Z3615,Z3615⟩⟩,⟨⟨(R u15 Z730 15),(R (R Z5192 u78 78) u126 126),(R u15 Z730 15),(R u15 Z730 15)⟩,⟨Z2096,Z6232,Z2096,Z2096⟩,⟨(R Z2880 u40 40),(R (R Z7117 u74 74) u92 92),(R Z2880 u40 40),(R Z2880 u40 40)⟩,Z3794⟩,⟨⟨Z964,(R Z5503 u112 112),Z964,Z964⟩,⟨Z2236,(R Z6460 u92 92),Z2236,Z2236⟩,⟨Z3071,Z7279,Z3071,Z3071⟩,(R Z4184 u78 78)⟩⟩,⟨⟨⟨Z147,(R Z4648 u126 126),Z147,Z147⟩,⟨(R Z1392 u92 92),(R Z5853 u112 112),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨(R u113 Z2532 113),Z6759,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3375,(R (R Z7552 u24 24) u88 88),Z3375,Z3375⟩⟩,⟨⟨(R u1 Z426 1),(R Z5065 u78 78),(R u1 Z426 1),(R u1 Z426 1)⟩,⟨(R Z1892 u38 38),(R Z6112 u74 74),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u49 Z2701 49),(R (R Z6958 u24 24) u88 88),(R u49 Z2701 49),(R u49 Z2701 49)⟩,⟨Z3654,Z7757,Z3654,Z3654⟩⟩,⟨⟨(R u79 Z750 79),(R Z5252 u93 93),(R u79 Z750 79),(R u79 Z750 79)⟩,⟨Z2136,Z6288,Z2136,Z2136⟩,⟨(R u113 Z2940 113),(R Z7163 u74 74),(R u113 Z2940 113),(R u113 Z2940 113)⟩,Z3849⟩,⟨⟨(R Z995 u24 24),Z5636,(R Z995 u24 24),(R Z995 u24 24)⟩,⟨(R u76 Z2272 76),Z6551,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨(R Z3119 u92 92),(R (R Z7316 u24 24) u88 88),(R Z3119 u92 92),(R Z3119 u92 92)⟩,Z4242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z4422 u93 93),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u86 Z1108 86),(R (R Z5728 u96 96) u112 112),(R u86 Z1108 86),(R u86 Z1108 86)⟩,⟨Z2343,Z6614,Z2343,Z2343⟩,⟨(R u63 Z3235 63),(R Z7426 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u65 Z239 65),Z4724,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1629 u30 30),Z5967,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R u113 Z2570 113),Z6812,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3488,(R Z7576 u92 92),Z3488,Z3488⟩⟩,⟨⟨(R u79 Z550 79),(R (R Z5140 u78 78) u96 96),(R u79 Z550 79),(R u79 Z550 79)⟩,⟨(R u104 (R u102 Z1961 102) 104),(R Z6163 u74 74),(R u104 (R u102 Z1961 102) 104),(R u104 (R u102 Z1961 102) 104)⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7043 u74 74),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3710,Z7843,Z3710,Z3710⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),(R Z5297 u126 126),(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z2156,(R (R Z6378 u24 24) u88 88),Z2156,Z2156⟩,⟨(R Z2991 u26 26),(R (R Z7211 u24 24) u88 88),(R Z2991 u26 26),(R Z2991 u26 26)⟩,Z3885⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4508 u93 93),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1177 u88 88),(R Z5745 u96 96),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R Z2370 u38 38),Z6679,(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u127 Z3258 127),(R (R (R Z7504 u24 24) u88 88) u92 92),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨(R u15 Z305 15),Z4782,(R u15 Z305 15),(R u15 Z305 15)⟩,⟨(R u102 Z1757 102),(R Z6031 u74 74),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u113 Z2633 113),Z6880,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3543,(R Z7652 u92 92),Z3543,Z3543⟩⟩,⟨⟨(R u15 Z622 15),(R Z5178 u78 78),(R u15 Z622 15),(R u15 Z622 15)⟩,⟨(R u104 Z2013 104),Z6203,(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2837 127),(R (R (R Z7089 u24 24) u74 74) u88 88),(R u127 Z2837 127),(R u127 Z2837 127)⟩,Z3758⟩,⟨⟨Z937,(R Z5459 u96 96),Z937,Z937⟩,⟨Z2189,Z6412,Z2189,Z2189⟩,⟨(R u63 Z3036 63),Z7251,(R u63 Z3036 63),(R u63 Z3036 63)⟩,(R Z4122 u78 78)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4542 u96 96),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1341,(R Z5839 u112 112),Z1341,Z1341⟩,⟨(R u49 Z2510 49),Z6727,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3295 127),(R (R Z7533 u24 24) u88 88),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),(R Z4854 u96 96),(R (R Z376 u24 24) u40 40),(R (R Z376 u24 24) u40 40)⟩,⟨(R u36 Z1827 36),Z6084,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨Z2682,Z6924,Z2682,Z2682⟩,⟨Z3619,(R Z7683 u92 92),Z3619,Z3619⟩⟩,⟨⟨(R u15 Z735 15),(R Z5218 u112 112),(R u15 Z735 15),(R u15 Z735 15)⟩,⟨Z2108,Z6255,Z2108,Z2108⟩,⟨(R (R Z2885 u24 24) u40 40),(R Z7132 u74 74),(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩,Z3816⟩,⟨⟨Z969,(R Z5508 u126 126),Z969,Z969⟩,⟨Z2241,(R Z6475 u92 92),Z2241,Z2241⟩,⟨Z3091,Z7286,Z3091,Z3091⟩,(R Z4206 u93 93)⟩⟩,⟨⟨⟨(R u76 Z172 76),(R Z4660 u112 112),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨Z1403,(R Z5858 u112 112),Z1403,Z1403⟩,⟨(R u113 Z2538 113),(R (R Z6765 u24 24) u88 88),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3392,(R (R Z7556 u24 24) u88 88),Z3392,Z3392⟩⟩,⟨⟨(R u65 Z450 65),(R Z5070 u78 78),(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1897,(R Z6120 u74 74),Z1897,Z1897⟩,⟨(R u49 Z2719 49),(R Z6979 u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3661,Z7763,Z3661,Z3661⟩⟩,⟨⟨(R u79 Z754 79),(R (R Z5257 u93 93) u126 126),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z2140,Z6320,Z2140,Z2140⟩,⟨(R u113 Z2952 113),(R Z7169 u74 74),(R u113 Z2952 113),(R u113 Z2952 113)⟩,Z3861⟩,⟨⟨Z1006,(R Z5648 u112 112),Z1006,Z1006⟩,⟨Z2295,Z6563,Z2295,Z2295⟩,⟨(R Z3123 u92 92),(R Z7320 u92 92),(R Z3123 u92 92),(R Z3123 u92 92)⟩,(R Z4324 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4444,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u94 (R u86 Z1119 86) 94),(R Z5732 u96 96),(R u94 (R u86 Z1119 86) 94),(R u94 (R u86 Z1119 86) 94)⟩,⟨Z2348,Z6624,Z2348,Z2348⟩,⟨(R u63 Z3241 63),Z7484,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩,⟨⟨Z258,(R Z4751 u78 78),Z258,Z258⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5980,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2577 113),(R Z6820 u92 92),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3495,Z7618,Z3495,Z3495⟩⟩,⟨⟨(R u79 Z557 79),(R (R (R Z5144 u78 78) u96 96) u112 112),(R u79 Z557 79),(R u79 Z557 79)⟩,⟨(R u104 (R u102 Z1965 102) 104),Z6176,(R u104 (R u102 Z1965 102) 104),(R u104 (R u102 Z1965 102) 104)⟩,⟨(R u102 (R u86 Z2789 86) 102),(R Z7050 u74 74),(R u102 (R u86 Z2789 86) 102),(R u102 (R u86 Z2789 86) 102)⟩,Z3722⟩,⟨⟨Z864,(R Z5306 u126 126),Z864,Z864⟩,⟨Z2165,(R (R Z6387 u24 24) u88 88),Z2165,Z2165⟩,⟨Z3005,Z7218,Z3005,Z3005⟩,Z3966⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4525 u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1235,(R (R (R Z5749 u96 96) u112 112) u126 126),Z1235,Z1235⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6695,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3263 127),(R (R (R Z7509 u24 24) u88 88) u92 92),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨(R u15 Z318 15),Z4806,(R u15 Z318 15),(R u15 Z318 15)⟩,⟨(R u36 Z1771 36),(R (R Z6046 u24 24) u88 88),(R u36 Z1771 36),(R u36 Z1771 36)⟩,⟨Z2645,(R Z6899 u74 74),Z2645,Z2645⟩,⟨Z3582,(R Z7658 u92 92),Z3582,Z3582⟩⟩,⟨⟨(R (R Z669 u78 78) u93 93),(R Z5184 u78 78),(R (R Z669 u78 78) u93 93),(R (R Z669 u78 78) u93 93)⟩,⟨(R u104 Z2066 104),Z6212,(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R u127 Z2847 127),(R (R (R Z7093 u24 24) u74 74) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩,Z3762⟩,⟨⟨Z948,(R (R Z5463 u96 96) u126 126),Z948,Z948⟩,⟨Z2217,Z6435,Z2217,Z2217⟩,⟨(R u127 Z3050 127),Z7255,(R u127 Z3050 127),(R u127 Z3050 127)⟩,(R (R Z4142 u78 78) u93 93)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4547 u96 96),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1351,Z5844,Z1351,Z1351⟩,⟨(R u49 Z2524 49),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3320,(R (R Z7537 u24 24) u88 88),Z3320,Z3320⟩⟩,⟨⟨(R u104 Z386 104),(R (R Z4858 u96 96) u126 126),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u36 Z1834 36),Z6095,(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨Z2691,(R (R Z6949 u24 24) u88 88),Z2691,Z2691⟩,⟨Z3637,Z7735,Z3637,Z3637⟩⟩,⟨⟨(R u79 Z742 79),Z5240,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z2116,Z6271,Z2116,Z2116⟩,⟨(R u104 Z2902 104),(R Z7136 u74 74),(R u104 Z2902 104),(R u104 Z2902 104)⟩,Z3828⟩,⟨⟨Z974,(R (R Z5604 u96 96) u112 112),Z974,Z974⟩,⟨(R u36 Z2247 36),(R Z6487 u92 92),(R u36 Z2247 36),(R u36 Z2247 36)⟩,⟨Z3099,Z7291,Z3099,Z3099⟩,(R Z4212 u96 96)⟩⟩,⟨⟨⟨(R u76 Z184 76),(R Z4678 u112 112),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R (R Z1420 u12 12) u26 26),(R Z5864 u112 112),(R (R Z1420 u12 12) u26 26),(R (R Z1420 u12 12) u26 26)⟩,⟨(R u49 Z2542 49),(R (R Z6793 u24 24) u88 88),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3399,(R (R Z7560 u24 24) u88 88),Z3399,Z3399⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R (R Z5091 u78 78) u96 96),(R (R Z480 u12 12) u26 26),(R (R Z480 u12 12) u26 26)⟩,⟨(R u102 Z1905 102),(R Z6132 u74 74),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u113 Z2738 113),Z6998,(R u113 Z2738 113),(R u113 Z2738 113)⟩,⟨Z3668,Z7767,Z3668,Z3668⟩⟩,⟨⟨(R u15 Z760 15),(R Z5263 u96 96),(R u15 Z760 15),(R u15 Z760 15)⟩,⟨Z2144,Z6348,Z2144,Z2144⟩,⟨(R u113 Z2958 113),Z7184,(R u113 Z2958 113),(R u113 Z2958 113)⟩,Z3866⟩,⟨⟨(R Z1020 u92 92),(R (R Z5657 u93 93) u96 96),(R Z1020 u92 92),(R Z1020 u92 92)⟩,⟨Z2318,Z6572,Z2318,Z2318⟩,⟨(R u63 Z3140 63),(R Z7341 u92 92),(R u63 Z3140 63),(R u63 Z3140 63)⟩,Z4338⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4470 u93 93) u96 96),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1129,(R Z5736 u96 96),Z1129,Z1129⟩,⟨Z2354,Z6659,Z2354,Z2354⟩,⟨(R u127 Z3249 127),(R (R Z7495 u24 24) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4769,(R (R Z273 u22 22) u38 38),(R (R Z273 u22 22) u38 38)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5999,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2598 49),Z6852,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3510,Z7627,Z3510,Z3510⟩⟩,⟨⟨(R u76 (R Z613 u74 74) 76),(R Z5167 u78 78),(R u76 (R Z613 u74 74) 76),(R u76 (R Z613 u74 74) 76)⟩,⟨Z1977,(R Z6186 u92 92),Z1977,Z1977⟩,⟨Z2806,(R Z7060 u74 74),Z2806,Z2806⟩,Z3738⟩,⟨⟨(R Z888 u26 26),Z5310,(R Z888 u26 26),(R Z888 u26 26)⟩,⟨Z2174,(R (R Z6394 u24 24) u88 88),Z2174,Z2174⟩,⟨(R Z3012 u126 126),(R Z7228 u92 92),(R Z3012 u126 126),(R Z3012 u126 126)⟩,(R Z4006 u96 96)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4533 u96 96),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1265 90),Z5818,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6706,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3267 63),(R (R Z7523 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4827 u96 96),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R Z1813 u100 100),Z6063,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u36 Z2663 36),Z6907,(R u36 Z2663 36),(R u36 Z2663 36)⟩,⟨Z3595,(R Z7666 u92 92),Z3595,Z3595⟩⟩,⟨⟨(R Z694 u30 30),(R (R Z5188 u78 78) u112 112),(R Z694 u30 30),(R Z694 u30 30)⟩,⟨Z2084,Z6222,Z2084,Z2084⟩,⟨Z2855,(R (R Z7112 u74 74) u92 92),Z2855,Z2855⟩,Z3769⟩,⟨⟨Z952,(R Z5495 u112 112),Z952,Z952⟩,⟨Z2224,Z6448,Z2224,Z2224⟩,⟨(R u127 Z3061 127),Z7264,(R u127 Z3061 127),(R u127 Z3061 127)⟩,(R Z4168 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4624,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1382,(R (R Z5849 u112 112) u126 126),Z1382,Z1382⟩,⟨(R u113 Z2528 113),(R Z6745 u74 74),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3325,(R (R Z7542 u24 24) u88 88),Z3325,Z3325⟩⟩,⟨⟨Z406,(R Z4894 u112 112),Z406,Z406⟩,⟨(R (R u36 Z1841 36) u40 40),(R Z6103 u74 74),(R (R u36 Z1841 36) u40 40),(R (R u36 Z1841 36) u40 40)⟩,⟨(R Z2697 u100 100),(R (R Z6954 u24 24) u88 88),(R Z2697 u100 100),(R Z2697 u100 100)⟩,⟨Z3644,Z7742,Z3644,Z3644⟩⟩,⟨⟨(R u79 Z746 79),(R Z5246 u126 126),(R u79 Z746 79),(R u79 Z746 79)⟩,⟨Z2131,Z6279,Z2131,Z2131⟩,⟨(R u49 Z2920 49),(R Z7148 u74 74),(R u49 Z2920 49),(R u49 Z2920 49)⟩,Z3832⟩,⟨⟨Z984,(R Z5628 u112 112),Z984,Z984⟩,⟨Z2254,Z6536,Z2254,Z2254⟩,⟨Z3109,(R (R (R Z7308 u24 24) u88 88) u92 92),Z3109,Z3109⟩,Z4227⟩⟩,⟨⟨⟨(R u1 Z201 1),(R Z4692 u126 126),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R Z1470 u30 30),(R Z5869 u112 112),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u49 Z2546 49),(R (R Z6798 u24 24) u88 88),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3418,(R (R Z7564 u24 24) u88 88),Z3418,Z3418⟩⟩,⟨⟨(R Z484 u26 26),(R (R Z5098 u78 78) u112 112),(R Z484 u26 26),(R Z484 u26 26)⟩,⟨(R u104 (R u102 Z1951 102) 104),(R Z6140 u74 74),(R u104 (R u102 Z1951 102) 104),(R u104 (R u102 Z1951 102) 104)⟩,⟨(R u113 Z2745 113),Z7012,(R u113 Z2745 113),(R u113 Z2745 113)⟩,⟨Z3684,Z7788,Z3684,Z3684⟩⟩,⟨⟨(R u15 Z767 15),(R (R Z5267 u96 96) u126 126),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z2148,(R (R Z6362 u24 24) u88 88),Z2148,Z2148⟩,⟨Z2971,(R Z7190 u92 92),Z2971,Z2971⟩,Z3875⟩,⟨⟨Z1038,(R (R Z5661 u93 93) u96 96),Z1038,Z1038⟩,⟨Z2328,Z6591,Z2328,Z2328⟩,⟨Z3182,Z7376,Z3182,Z3182⟩,(R Z4355 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4364,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u86 Z1059 86),(R Z5705 u93 93),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨Z2340,Z6607,Z2340,Z2340⟩,⟨(R Z3201 u30 30),(R (R Z7403 u24 24) u88 88),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u65 Z233 65),(R Z4716 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5960 u74 74),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u49 Z2551 49),(R (R Z6804 u24 24) u88 88),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3458,(R Z7573 u92 92),Z3458,Z3458⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),(R Z5120 u78 78),(R u79 (R u76 Z543 76) 79),(R u79 (R u76 Z543 76) 79)⟩,⟨(R u102 Z1956 102),(R Z6155 u74 74),(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R Z2774 u38 38),Z7036,(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3703,Z7836,Z3703,Z3703⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),(R Z5294 u112 112),(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨Z2153,(R (R Z6368 u24 24) u88 88),Z2153,Z2153⟩,⟨(R Z2988 u26 26),(R (R Z7207 u24 24) u88 88),(R Z2988 u26 26),(R Z2988 u26 26)⟩,Z3880⟩⟩,⟨⟨⟨Z35,(R (R Z4498 u93 93) u112 112),Z35,Z35⟩,⟨Z1168,(R (R Z5742 u96 96) u126 126),Z1168,Z1168⟩,⟨Z2364,Z6672,Z2364,Z2364⟩,⟨(R u127 Z3254 127),(R (R Z7500 u24 24) u88 88),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4777,(R u102 (R u86 Z292 86) 102),(R u102 (R u86 Z292 86) 102)⟩,⟨(R u36 Z1727 36),Z6019,(R u36 Z1727 36),(R u36 Z1727 36)⟩,⟨(R u113 Z2623 113),Z6875,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3525,(R Z7648 u92 92),Z3525,Z3525⟩⟩,⟨⟨Z618,(R Z5175 u78 78),Z618,Z618⟩,⟨(R u104 Z2007 104),Z6200,(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u63 Z2824 63),(R (R (R Z7085 u24 24) u74 74) u88 88),(R u63 Z2824 63),(R u63 Z2824 63)⟩,Z3747⟩,⟨⟨(R u90 (R u86 Z908 86) 90),(R (R Z5450 u93 93) u112 112),(R u90 (R u86 Z908 86) 90),(R u90 (R u86 Z908 86) 90)⟩,⟨(R Z2186 u74 74),(R (R Z6400 u24 24) u88 88),(R Z2186 u74 74),(R Z2186 u74 74)⟩,⟨(R u63 Z3025 63),(R Z7234 u92 92),(R u63 Z3025 63),(R u63 Z3025 63)⟩,(R Z4036 u112 112)⟩⟩,⟨⟨⟨(R Z87 u74 74),(R (R Z4539 u96 96) u112 112),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R u90 Z1323 90),(R Z5831 u126 126),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨(R Z2478 u40 40),Z6721,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R u63 Z3272 63),(R (R Z7529 u24 24) u88 88),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z349,(R Z4851 u96 96),Z349,Z349⟩,⟨(R u36 Z1821 36),Z6072,(R u36 Z1821 36),(R u36 Z1821 36)⟩,⟨Z2669,Z6917,Z2669,Z2669⟩,⟨Z3616,(R Z7679 u92 92),Z3616,Z3616⟩⟩,⟨⟨(R u15 Z731 15),Z5209,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z2102,(R (R Z6238 u24 24) u88 88),Z2102,Z2102⟩,⟨(R (R Z2882 u24 24) u40 40),(R Z7128 u74 74),(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩,Z3810⟩,⟨⟨Z965,(R Z5504 u112 112),Z965,Z965⟩,⟨Z2237,(R Z6463 u92 92),Z2237,Z2237⟩,⟨Z3085,Z7282,Z3085,Z3085⟩,(R (R Z4186 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u36 Z148 36),Z4652,(R u36 Z148 36),(R u36 Z148 36)⟩,⟨Z1393,Z5855,Z1393,Z1393⟩,⟨(R u113 Z2533 113),Z6760,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3376,(R (R Z7553 u24 24) u88 88),Z3376,Z3376⟩⟩,⟨⟨(R u65 Z446 65),(R Z5066 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R Z1893 u38 38),(R (R (R Z6114 u24 24) u74 74) u88 88),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u49 Z2705 49),(R Z6973 u92 92),(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3656,Z7758,Z3656,Z3656⟩⟩,⟨⟨(R u79 Z751 79),(R Z5253 u93 93),(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z2137,Z6292,Z2137,Z2137⟩,⟨(R u113 Z2943 113),(R Z7164 u74 74),(R u113 Z2943 113),(R u113 Z2943 113)⟩,Z3854⟩,⟨⟨(R Z996 u24 24),(R Z5637 u126 126),(R Z996 u24 24),(R Z996 u24 24)⟩,⟨(R u76 Z2278 76),Z6552,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨(R Z3120 u92 92),(R (R Z7317 u24 24) u88 88),(R Z3120 u92 92),(R Z3120 u92 92)⟩,(R Z4250 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4424 u93 93),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u86 Z1109 86),(R Z5729 u96 96),(R u86 Z1109 86),(R u86 Z1109 86)⟩,⟨Z2344,Z6615,Z2344,Z2344⟩,⟨(R u63 Z3237 63),Z7464,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z244,(R Z4726 u126 126),Z244,Z244⟩,⟨(R (R Z1630 u24 24) u30 30),Z5968,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u113 Z2571 113),Z6814,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨Z3489,Z7591,Z3489,Z3489⟩⟩,⟨⟨(R u79 Z551 79),(R (R Z5141 u78 78) u96 96),(R u79 Z551 79),(R u79 Z551 79)⟩,⟨(R u104 (R u102 Z1962 102) 104),(R Z6164 u74 74),(R u104 (R u102 Z1962 102) 104),(R u104 (R u102 Z1962 102) 104)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7047 u74 74),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩,⟨Z3716,Z7845,Z3716,Z3716⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5299 u112 112),(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨Z2159,(R (R Z6382 u24 24) u88 88),Z2159,Z2159⟩,⟨Z2994,(R (R Z7212 u24 24) u88 88),Z2994,Z2994⟩,Z3886⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4510 u93 93) u126 126),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1179 u88 88),(R (R Z5746 u96 96) u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u102 Z2379 102),Z6683,(R u102 Z2379 102),(R u102 Z2379 102)⟩,⟨(R u127 Z3259 127),(R (R (R Z7506 u24 24) u88 88) u92 92),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨(R u15 Z308 15),(R Z4783 u126 126),(R u15 Z308 15),(R u15 Z308 15)⟩,⟨(R Z1762 u100 100),(R Z6032 u74 74),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u113 Z2634 113),(R Z6884 u74 74),(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3553,(R Z7654 u92 92),Z3553,Z3553⟩⟩,⟨⟨(R u15 Z634 15),(R (R Z5179 u78 78) u112 112),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z2029,Z6204,Z2029,Z2029⟩,⟨(R u127 Z2840 127),(R (R (R Z7090 u24 24) u74 74) u88 88),(R u127 Z2840 127),(R u127 Z2840 127)⟩,Z3759⟩,⟨⟨Z940,(R (R Z5460 u96 96) u112 112),Z940,Z940⟩,⟨Z2205,Z6416,Z2205,Z2205⟩,⟨(R u63 Z3037 63),Z7252,(R u63 Z3037 63),(R u63 Z3037 63)⟩,(R Z4124 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4544 u96 96),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1343,Z5841,Z1343,Z1343⟩,⟨(R u49 Z2511 49),Z6728,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R Z7534 u24 24) u88 88),(R (R (R Z3316 u96 96) u112 112) u126 126),(R (R (R Z3316 u96 96) u112 112) u126 126)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),(R (R Z4855 u96 96) u112 112),(R (R Z377 u24 24) u40 40),(R (R Z377 u24 24) u40 40)⟩,⟨(R u36 Z1828 36),Z6086,(R u36 Z1828 36),(R u36 Z1828 36)⟩,⟨Z2684,Z6931,Z2684,Z2684⟩,⟨Z3620,(R Z7684 u92 92),Z3620,Z3620⟩⟩,⟨⟨(R u15 Z737 15),(R Z5221 u126 126),(R u15 Z737 15),(R u15 Z737 15)⟩,⟨Z2110,Z6256,Z2110,Z2110⟩,⟨Z2886,(R Z7133 u74 74),Z2886,Z2886⟩,Z3817⟩,⟨⟨Z970,(R Z5591 u93 93),Z970,Z970⟩,⟨Z2242,(R Z6479 u92 92),Z2242,Z2242⟩,⟨Z3092,Z7287,Z3092,Z3092⟩,(R Z4209 u96 96)⟩⟩,⟨⟨⟨(R u76 Z175 76),Z4664,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1412,(R (R Z5859 u112 112) u126 126),Z1412,Z1412⟩,⟨(R u113 Z2539 113),(R Z6767 u92 92),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨Z3393,(R (R Z7557 u24 24) u88 88),Z3393,Z3393⟩⟩,⟨⟨(R u65 Z452 65),(R Z5071 u78 78),(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u102 Z1899 102),(R (R Z6123 u74 74) u92 92),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2727 113),(R Z6980 u92 92),(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3663,Z7764,Z3663,Z3663⟩⟩,⟨⟨(R u79 Z755 79),(R Z5260 u96 96),(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z2141,Z6335,Z2141,Z2141⟩,⟨(R u113 Z2953 113),(R Z7171 u74 74),(R u113 Z2953 113),(R u113 Z2953 113)⟩,Z3862⟩,⟨⟨Z1012,(R (R Z5649 u112 112) u126 126),Z1012,Z1012⟩,⟨Z2300,Z6566,Z2300,Z2300⟩,⟨Z3124,Z7324,Z3124,Z3124⟩,(R Z4326 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4454 u112 112),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u94 (R u86 Z1120 86) 94),(R Z5733 u96 96),(R u94 (R u86 Z1120 86) 94),(R u94 (R u86 Z1120 86) 94)⟩,⟨Z2349,Z6628,Z2349,Z2349⟩,⟨(R u63 Z3244 63),(R (R (R Z7489 u24 24) u88 88) u92 92),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),(R Z4753 u78 78),(R (R Z270 u22 22) u38 38),(R (R Z270 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5983 u92 92),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨Z2593,(R Z6824 u92 92),Z2593,Z2593⟩,⟨Z3496,Z7619,Z3496,Z3496⟩⟩,⟨⟨(R u76 Z600 76),(R (R Z5145 u78 78) u96 96),(R u76 Z600 76),(R u76 Z600 76)⟩,⟨(R u104 (R u102 Z1966 102) 104),(R (R Z6178 u24 24) u88 88),(R u104 (R u102 Z1966 102) 104),(R u104 (R u102 Z1966 102) 104)⟩,⟨(R u86 Z2792 86),(R Z7052 u74 74),(R u86 Z2792 86),(R u86 Z2792 86)⟩,Z3733⟩,⟨⟨(R (R Z885 u22 22) u26 26),(R Z5307 u112 112),(R (R Z885 u22 22) u26 26),(R (R Z885 u22 22) u26 26)⟩,⟨Z2168,(R (R Z6388 u24 24) u88 88),Z2168,Z2168⟩,⟨(R u90 Z3006 90),Z7221,(R u90 Z3006 90),(R u90 Z3006 90)⟩,(R Z3978 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4528 u96 96),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1256 u26 26),(R Z5750 u96 96),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6698,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨Z3264,(R (R (R Z7510 u24 24) u88 88) u92 92),Z3264,Z3264⟩⟩,⟨⟨(R u15 Z320 15),(R Z4809 u112 112),(R u15 Z320 15),(R u15 Z320 15)⟩,⟨Z1791,(R (R Z6047 u24 24) u88 88),Z1791,Z1791⟩,⟨Z2647,Z6901,Z2647,Z2647⟩,⟨Z3585,(R Z7662 u92 92),Z3585,Z3585⟩⟩,⟨⟨Z676,(R Z5185 u78 78),Z676,Z676⟩,⟨(R u104 (R u102 Z2072 102) 104),Z6215,(R u104 (R u102 Z2072 102) 104),(R u104 (R u102 Z2072 102) 104)⟩,⟨(R u127 Z2849 127),(R (R (R Z7094 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩,Z3763⟩,⟨⟨Z949,Z5489,Z949,Z949⟩,⟨Z2218,Z6438,Z2218,Z2218⟩,⟨(R u127 Z3051 127),Z7256,(R u127 Z3051 127),(R u127 Z3051 127)⟩,(R (R Z4146 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4548 u96 96),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1355,(R Z5846 u126 126),Z1355,Z1355⟩,⟨(R u113 Z2525 113),(R Z6738 u74 74),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3321,(R (R Z7538 u24 24) u88 88),Z3321,Z3321⟩⟩,⟨⟨(R u104 Z392 104),(R Z4885 u112 112),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u36 Z1838 36),Z6096,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R Z2694 u100 100),(R (R Z6950 u24 24) u88 88),(R Z2694 u100 100),(R Z2694 u100 100)⟩,⟨Z3639,Z7736,Z3639,Z3639⟩⟩,⟨⟨(R u79 Z743 79),Z5241,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨Z2119,Z6272,Z2119,Z2119⟩,⟨(R Z2907 u88 88),(R Z7139 u74 74),(R Z2907 u88 88),(R Z2907 u88 88)⟩,Z3829⟩,⟨⟨Z978,(R Z5605 u96 96),Z978,Z978⟩,⟨Z2248,(R Z6488 u92 92),Z2248,Z2248⟩,⟨Z3100,Z7292,Z3100,Z3100⟩,Z4224⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z4680 u112 112),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1464,(R (R Z5865 u112 112) u126 126),Z1464,Z1464⟩,⟨(R u49 Z2543 49),(R (R (R Z6794 u24 24) u88 88) u92 92),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3412,(R (R Z7561 u24 24) u88 88),Z3412,Z3412⟩⟩,⟨⟨(R Z481 u12 12),(R Z5095 u78 78),(R Z481 u12 12),(R Z481 u12 12)⟩,⟨(R u102 Z1906 102),(R Z6135 u74 74),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u113 Z2739 113),Z7004,(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3670,Z7768,Z3670,Z3670⟩⟩,⟨⟨(R u15 Z761 15),(R (R Z5264 u96 96) u112 112),(R u15 Z761 15),(R u15 Z761 15)⟩,⟨Z2145,(R (R Z6350 u24 24) u88 88),Z2145,Z2145⟩,⟨Z2961,Z7186,Z2961,Z2961⟩,Z3868⟩,⟨⟨(R (R Z1021 u88 88) u92 92),(R (R Z5658 u93 93) u96 96),(R (R Z1021 u88 88) u92 92),(R (R Z1021 u88 88) u92 92)⟩,⟨Z2319,Z6580,Z2319,Z2319⟩,⟨(R u127 Z3162 127),Z7356,(R u127 Z3162 127),(R u127 Z3162 127)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4472 u93 93) u96 96),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1151 u24 24),(R (R Z5737 u96 96) u126 126),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2355,Z6660,Z2355,Z2355⟩,⟨(R u127 Z3250 127),(R (R Z7496 u24 24) u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u86 Z276 86),Z4771,(R u86 Z276 86),(R u86 Z276 86)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6007,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u49 Z2609 49),Z6853,(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3515,Z7628,Z3515,Z3515⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R Z5168 u78 78) u112 112),(R (R u76 (R Z614 u74 74) 76) u92 92),(R (R u76 (R Z614 u74 74) 76) u92 92)⟩,⟨(R Z2001 u40 40),(R Z6188 u92 92),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u63 Z2808 63),(R Z7062 u74 74),(R u63 Z2808 63),(R u63 Z2808 63)⟩,Z3739⟩,⟨⟨(R (R Z889 u22 22) u26 26),(R Z5311 u126 126),(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨Z2176,(R (R Z6395 u24 24) u88 88),Z2176,Z2176⟩,⟨Z3018,(R Z7229 u92 92),Z3018,Z3018⟩,(R Z4007 u96 96)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4535 u96 96),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1271 90),(R Z5819 u112 112),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6712,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3268 63),(R (R Z7525 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u79 Z341 79),Z4831,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨(R Z1814 u100 100),Z6064,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u36 Z2664 36),Z6909,(R u36 Z2664 36),(R u36 Z2664 36)⟩,⟨Z3596,(R Z7673 u92 92),Z3596,Z3596⟩⟩,⟨⟨(R Z695 u30 30),(R (R (R Z5189 u78 78) u112 112) u126 126),(R Z695 u30 30),(R Z695 u30 30)⟩,⟨Z2089,Z6223,Z2089,Z2089⟩,⟨Z2859,(R (R Z7113 u74 74) u92 92),Z2859,Z2859⟩,Z3771⟩,⟨⟨Z960,(R Z5498 u126 126),Z960,Z960⟩,⟨Z2229,(R Z6455 u92 92),Z2229,Z2229⟩,⟨(R u127 Z3062 127),Z7268,(R u127 Z3062 127),(R u127 Z3062 127)⟩,(R (R Z4174 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4634 u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1388 u92 92),Z5850,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u113 Z2529 113),(R Z6746 u74 74),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3326,(R (R Z7543 u24 24) u88 88),Z3326,Z3326⟩⟩,⟨⟨(R u1 Z408 1),(R Z5058 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R (R u36 Z1843 36) u40 40),(R Z6104 u74 74),(R (R u36 Z1843 36) u40 40),(R (R u36 Z1843 36) u40 40)⟩,⟨(R Z2698 u100 100),(R (R Z6955 u24 24) u88 88),(R Z2698 u100 100),(R Z2698 u100 100)⟩,⟨Z3645,Z7747,Z3645,Z3645⟩⟩,⟨⟨(R u79 Z747 79),(R (R Z5247 u93 93) u96 96),(R u79 Z747 79),(R u79 Z747 79)⟩,⟨Z2133,Z6280,Z2133,Z2133⟩,⟨(R u49 Z2921 49),(R Z7158 u74 74),(R u49 Z2921 49),(R u49 Z2921 49)⟩,Z3842⟩,⟨⟨Z985,Z5630,Z985,Z985⟩,⟨(R u36 Z2256 36),Z6539,(R u36 Z2256 36),(R u36 Z2256 36)⟩,⟨Z3111,(R (R Z7310 u24 24) u88 88),Z3111,Z3111⟩,Z4232⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4708 u126 126),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1471 u30 30),(R (R Z5870 u112 112) u126 126),(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u49 Z2547 49),(R (R Z6800 u24 24) u88 88),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3420,(R (R Z7565 u24 24) u88 88),Z3420,Z3420⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z5099 u78 78),(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,⟨(R u104 (R u102 Z1952 102) 104),(R Z6147 u74 74),(R u104 (R u102 Z1952 102) 104),(R u104 (R u102 Z1952 102) 104)⟩,⟨Z2750,Z7014,Z2750,Z2750⟩,⟨Z3686,Z7789,Z3686,Z3686⟩⟩,⟨⟨(R u15 Z768 15),Z5285,(R u15 Z768 15),(R u15 Z768 15)⟩,⟨Z2149,(R (R Z6363 u24 24) u88 88),Z2149,Z2149⟩,⟨Z2976,(R (R Z7202 u24 24) u88 88),Z2976,Z2976⟩,Z3876⟩,⟨⟨(R Z1046 u22 22),(R (R Z5689 u93 93) u112 112),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2329,Z6595,Z2329,Z2329⟩,⟨Z3194,Z7387,Z3194,Z3194⟩,(R Z4356 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4366 u126 126),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1075 u93 93),(R Z5725 u96 96),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨Z2341,Z6611,Z2341,Z2341⟩,⟨(R u63 Z3232 63),(R (R Z7408 u24 24) u88 88),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4718 u112 112) u126 126),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5963,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2568 113),(R (R Z6805 u24 24) u88 88),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3460,(R Z7574 u92 92),Z3460,Z3460⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R (R Z5123 u78 78) u112 112),(R u79 (R u76 Z544 76) 79),(R u79 (R u76 Z544 76) 79)⟩,⟨(R u102 Z1957 102),(R Z6158 u74 74),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R Z2776 u22 22) u38 38),(R (R (R Z7039 u24 24) u74 74) u88 88),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩,⟨Z3704,Z7838,Z3704,Z3704⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5295,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨Z2154,(R (R Z6370 u24 24) u88 88),Z2154,Z2154⟩,⟨(R Z2989 u26 26),(R (R Z7209 u24 24) u88 88),(R Z2989 u26 26),(R Z2989 u26 26)⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4500 u93 93) u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1174,(R (R Z5743 u96 96) u112 112),Z1174,Z1174⟩,⟨Z2367,Z6675,Z2367,Z2367⟩,⟨(R u127 Z3256 127),(R (R (R Z7502 u24 24) u88 88) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z300,Z4778,Z300,Z300⟩,⟨(R Z1737 u38 38),Z6023,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2624 113),Z6878,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3536,(R Z7649 u92 92),Z3536,Z3536⟩⟩,⟨⟨(R u15 Z619 15),(R Z5176 u78 78),(R u15 Z619 15),(R u15 Z619 15)⟩,⟨(R u104 Z2009 104),Z6201,(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u63 Z2826 63),(R (R (R Z7086 u24 24) u74 74) u88 88),(R u63 Z2826 63),(R u63 Z2826 63)⟩,Z3749⟩,⟨⟨Z917,(R (R Z5453 u93 93) u126 126),Z917,Z917⟩,⟨(R Z2187 u74 74),(R Z6404 u92 92),(R Z2187 u74 74),(R Z2187 u74 74)⟩,⟨(R u63 Z3030 63),(R Z7235 u92 92),(R u63 Z3030 63),(R u63 Z3030 63)⟩,(R Z4046 u126 126)⟩⟩,⟨⟨⟨Z88,(R (R Z4540 u96 96) u112 112),Z88,Z88⟩,⟨(R u94 (R u90 Z1332 90) 94),(R Z5833 u112 112),(R u94 (R u90 Z1332 90) 94),(R u94 (R u90 Z1332 90) 94)⟩,⟨(R Z2479 u40 40),Z6722,(R Z2479 u40 40),(R Z2479 u40 40)⟩,⟨(R u63 Z3273 63),(R (R Z7530 u24 24) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z353,(R Z4852 u96 96),Z353,Z353⟩,⟨(R u36 Z1822 36),Z6078,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨Z2678,(R (R Z6918 u24 24) u88 88),Z2678,Z2678⟩,⟨Z3617,(R Z7680 u92 92),Z3617,Z3617⟩⟩,⟨⟨(R u15 Z732 15),(R Z5211 u96 96),(R u15 Z732 15),(R u15 Z732 15)⟩,⟨Z2104,Z6244,Z2104,Z2104⟩,⟨(R (R Z2883 u24 24) u40 40),(R Z7129 u74 74),(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩,Z3813⟩,⟨⟨Z966,(R (R Z5505 u112 112) u126 126),Z966,Z966⟩,⟨Z2238,(R Z6471 u92 92),Z2238,Z2238⟩,⟨Z3086,Z7283,Z3086,Z3086⟩,(R (R Z4188 u78 78) u126 126)⟩⟩,⟨⟨⟨(R u36 Z154 36),(R Z4657 u112 112),(R u36 Z154 36),(R u36 Z154 36)⟩,⟨Z1399,(R Z5856 u126 126),Z1399,Z1399⟩,⟨(R u113 Z2534 113),Z6762,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3378,(R (R Z7554 u24 24) u88 88),Z3378,Z3378⟩⟩,⟨⟨(R u65 Z447 65),(R Z5068 u78 78),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R Z1894 u38 38),(R (R (R Z6115 u24 24) u74 74) u88 88),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u49 Z2706 49),(R Z6977 u92 92),(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3658,Z7759,Z3658,Z3658⟩⟩,⟨⟨(R u79 Z752 79),(R (R Z5254 u93 93) u112 112),(R u79 Z752 79),(R u79 Z752 79)⟩,⟨Z2138,(R (R Z6294 u24 24) u88 88),Z2138,Z2138⟩,⟨(R u113 Z2946 113),(R Z7167 u74 74),(R u113 Z2946 113),(R u113 Z2946 113)⟩,Z3858⟩,⟨⟨Z999,Z5641,Z999,Z999⟩,⟨(R u76 Z2284 76),Z6555,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨(R Z3121 u92 92),(R (R Z7318 u24 24) u88 88),(R Z3121 u92 92),(R Z3121 u92 92)⟩,(R Z4252 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4426 u96 96),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u94 (R u86 Z1110 86) 94),(R Z5730 u96 96),(R u94 (R u86 Z1110 86) 94),(R u94 (R u86 Z1110 86) 94)⟩,⟨Z2345,Z6619,Z2345,Z2345⟩,⟨(R u63 Z3238 63),Z7467,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z247,(R Z4728 u126 126),Z247,Z247⟩,⟨Z1659,(R (R Z5974 u24 24) u88 88),Z1659,Z1659⟩,⟨(R u113 Z2572 113),Z6815,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3491,Z7601,Z3491,Z3491⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z5142 u78 78) u96 96),(R u79 Z555 79),(R u79 Z555 79)⟩,⟨(R u104 (R u102 Z1963 102) 104),(R Z6168 u74 74),(R u104 (R u102 Z1963 102) 104),(R u104 (R u102 Z1963 102) 104)⟩,⟨(R u102 Z2782 102),(R Z7048 u74 74),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3719,Z7846,Z3719,Z3719⟩⟩,⟨⟨(R u113 (R u65 Z856 65) 113),Z5301,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z2163,(R (R Z6383 u24 24) u88 88),Z2163,Z2163⟩,⟨(R u90 Z2995 90),(R (R Z7213 u24 24) u88 88),(R u90 Z2995 90),(R u90 Z2995 90)⟩,(R Z3930 u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4512 u93 93) u126 126),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1180 u88 88),(R (R Z5747 u96 96) u112 112),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R (R (R Z2397 u78 78) u112 112) u126 126),Z6690,(R (R (R Z2397 u78 78) u112 112) u126 126),(R (R (R Z2397 u78 78) u112 112) u126 126)⟩,⟨(R u127 Z3260 127),(R (R (R Z7507 u24 24) u88 88) u92 92),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨(R u15 Z309 15),(R Z4801 u93 93),(R u15 Z309 15),(R u15 Z309 15)⟩,⟨Z1765,Z6036,Z1765,Z1765⟩,⟨(R u113 Z2635 113),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3559,(R Z7656 u92 92),Z3559,Z3559⟩⟩,⟨⟨(R u79 Z657 79),(R (R Z5182 u78 78) u126 126),(R u79 Z657 79),(R u79 Z657 79)⟩,⟨(R u104 (R u102 Z2059 102) 104),Z6210,(R u104 (R u102 Z2059 102) 104),(R u104 (R u102 Z2059 102) 104)⟩,⟨(R u127 Z2841 127),(R (R (R Z7091 u24 24) u74 74) u88 88),(R u127 Z2841 127),(R u127 Z2841 127)⟩,Z3760⟩,⟨⟨Z941,(R Z5461 u96 96),Z941,Z941⟩,⟨Z2212,Z6428,Z2212,Z2212⟩,⟨(R u127 Z3045 127),Z7253,(R u127 Z3045 127),(R u127 Z3045 127)⟩,(R Z4130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4545 u96 96),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1349,(R Z5842 u126 126),Z1349,Z1349⟩,⟨(R u49 Z2515 49),Z6729,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3317,(R (R Z7535 u24 24) u88 88),Z3317,Z3317⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),(R Z4856 u96 96),(R (R Z378 u24 24) u40 40),(R (R Z378 u24 24) u40 40)⟩,⟨(R u36 Z1832 36),Z6087,(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2686,(R (R Z6946 u24 24) u88 88),Z2686,Z2686⟩,⟨Z3632,(R Z7685 u92 92),Z3632,Z3632⟩⟩,⟨⟨(R u15 Z739 15),(R Z5235 u93 93),(R u15 Z739 15),(R u15 Z739 15)⟩,⟨Z2112,Z6260,Z2112,Z2112⟩,⟨(R u104 Z2891 104),(R Z7134 u74 74),(R u104 Z2891 104),(R u104 Z2891 104)⟩,Z3823⟩,⟨⟨Z972,(R Z5600 u96 96),Z972,Z972⟩,⟨Z2243,(R Z6482 u92 92),Z2243,Z2243⟩,⟨Z3094,Z7289,Z3094,Z3094⟩,(R Z4210 u96 96)⟩⟩,⟨⟨⟨(R u76 Z178 76),Z4668,(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R Z1416 u26 26),(R Z5862 u126 126),(R Z1416 u26 26),(R Z1416 u26 26)⟩,⟨(R u113 Z2540 113),Z6775,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3395,(R (R Z7558 u24 24) u88 88),Z3395,Z3395⟩⟩,⟨⟨(R Z455 u74 74),(R (R Z5072 u78 78) u126 126),(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u102 Z1900 102),(R (R Z6124 u74 74) u92 92),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2731 113),Z6992,(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3665,Z7765,Z3665,Z3665⟩⟩,⟨⟨(R u79 Z757 79),(R Z5261 u96 96),(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z2142,Z6343,Z2142,Z2142⟩,⟨(R u113 Z2955 113),(R (R Z7174 u24 24) u88 88),(R u113 Z2955 113),(R u113 Z2955 113)⟩,Z3863⟩,⟨⟨(R (R Z1017 u88 88) u92 92),Z5650,(R (R Z1017 u88 88) u92 92),(R (R Z1017 u88 88) u92 92)⟩,⟨Z2316,Z6568,Z2316,Z2316⟩,⟨(R u63 Z3127 63),Z7329,(R u63 Z3127 63),(R u63 Z3127 63)⟩,(R Z4327 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4456 u112 112),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u94 (R u86 Z1122 86) 94),(R (R Z5734 u96 96) u112 112),(R u94 (R u86 Z1122 86) 94),(R u94 (R u86 Z1122 86) 94)⟩,⟨Z2351,Z6656,Z2351,Z2351⟩,⟨(R u63 Z3247 63),(R (R Z7491 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),(R (R Z4757 u78 78) u96 96),(R (R Z271 u22 22) u38 38),(R (R Z271 u22 22) u38 38)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5991,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2594,(R Z6826 u92 92),Z2594,Z2594⟩,⟨Z3498,Z7620,Z3498,Z3498⟩⟩,⟨⟨(R u76 Z609 76),(R (R Z5146 u78 78) u96 96),(R u76 Z609 76),(R u76 Z609 76)⟩,⟨(R u102 Z1969 102),(R (R Z6179 u24 24) u88 88),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u102 (R u86 Z2795 86) 102),(R (R (R Z7054 u24 24) u74 74) u88 88),(R u102 (R u86 Z2795 86) 102),(R u102 (R u86 Z2795 86) 102)⟩,Z3735⟩,⟨⟨(R (R Z886 u22 22) u26 26),(R Z5308 u112 112),(R (R Z886 u22 22) u26 26),(R (R Z886 u22 22) u26 26)⟩,⟨Z2170,(R (R Z6390 u24 24) u88 88),Z2170,Z2170⟩,⟨(R u90 Z3007 90),Z7223,(R u90 Z3007 90),(R u90 Z3007 90)⟩,Z3990⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4530 u96 96),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1259 u26 26),(R (R Z5751 u96 96) u126 126),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6700,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3265 63),(R (R (R Z7511 u24 24) u88 88) u92 92),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨(R u79 Z328 79),Z4810,(R u79 Z328 79),(R u79 Z328 79)⟩,⟨Z1808,Z6052,Z1808,Z1808⟩,⟨Z2652,(R (R Z6903 u24 24) u88 88),Z2652,Z2652⟩,⟨Z3589,(R Z7664 u92 92),Z3589,Z3589⟩⟩,⟨⟨Z689,(R (R Z5186 u78 78) u126 126),Z689,Z689⟩,⟨(R (R u104 (R Z2081 u100 100) 104) u112 112),Z6218,(R (R u104 (R Z2081 u100 100) 104) u112 112),(R (R u104 (R Z2081 u100 100) 104) u112 112)⟩,⟨(R u127 Z2850 127),(R (R Z7108 u74 74) u92 92),(R u127 Z2850 127),(R u127 Z2850 127)⟩,Z3764⟩,⟨⟨Z950,(R Z5490 u112 112),Z950,Z950⟩,⟨Z2219,Z6439,Z2219,Z2219⟩,⟨(R u127 Z3056 127),Z7261,(R u127 Z3056 127),(R u127 Z3056 127)⟩,(R (R Z4148 u78 78) u96 96)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4550 u96 96) u126 126),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1356,(R Z5847 u112 112),Z1356,Z1356⟩,⟨(R u113 Z2526 113),(R Z6739 u74 74),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3323,(R (R Z7540 u24 24) u88 88),Z3323,Z3323⟩⟩,⟨⟨(R u104 Z397 104),Z4886,(R u104 Z397 104),(R u104 Z397 104)⟩,⟨(R (R u36 Z1839 36) u40 40),Z6098,(R (R u36 Z1839 36) u40 40),(R (R u36 Z1839 36) u40 40)⟩,⟨Z2695,(R (R Z6951 u24 24) u88 88),Z2695,Z2695⟩,⟨Z3641,Z7737,Z3641,Z3641⟩⟩,⟨⟨(R u79 Z744 79),(R Z5243 u112 112),(R u79 Z744 79),(R u79 Z744 79)⟩,⟨Z2122,Z6275,Z2122,Z2122⟩,⟨Z2912,(R Z7140 u74 74),Z2912,Z2912⟩,Z3830⟩,⟨⟨Z979,(R Z5606 u96 96),Z979,Z979⟩,⟨(R u36 Z2250 36),(R Z6492 u92 92),(R u36 Z2250 36),(R u36 Z2250 36)⟩,⟨Z3105,Z7303,Z3105,Z3105⟩,Z4225⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4686,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1465,(R Z5867 u126 126),Z1465,Z1465⟩,⟨(R u49 Z2544 49),(R (R Z6796 u24 24) u88 88),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3415,(R (R Z7562 u24 24) u88 88),Z3415,Z3415⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z5096 u78 78),(R (R Z482 u12 12) u26 26),(R (R Z482 u12 12) u26 26)⟩,⟨Z1912,(R Z6136 u74 74),Z1912,Z1912⟩,⟨(R u113 Z2743 113),Z7006,(R u113 Z2743 113),(R u113 Z2743 113)⟩,⟨Z3680,Z7786,Z3680,Z3680⟩⟩,⟨⟨(R u15 Z762 15),(R Z5265 u96 96),(R u15 Z762 15),(R u15 Z762 15)⟩,⟨Z2146,(R (R (R Z6354 u24 24) u88 88) u92 92),Z2146,Z2146⟩,⟨Z2965,Z7187,Z2965,Z2965⟩,Z3873⟩,⟨⟨(R (R Z1022 u88 88) u92 92),(R (R (R Z5659 u93 93) u96 96) u112 112),(R (R Z1022 u88 88) u92 92),(R (R Z1022 u88 88) u92 92)⟩,⟨Z2326,Z6584,Z2326,Z2326⟩,⟨(R u127 Z3164 127),Z7361,(R u127 Z3164 127),(R u127 Z3164 127)⟩,(R Z4353 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4484 u93 93),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1153 u24 24),(R (R Z5739 u96 96) u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2358,Z6663,Z2358,Z2358⟩,⟨(R u127 Z3251 127),(R (R Z7497 u24 24) u88 88),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u102 Z277 102),(R Z4772 u93 93),(R u102 Z277 102),(R u102 Z277 102)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z6008,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2610 49),Z6859,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3517,(R Z7643 u92 92),Z3517,Z3517⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R Z5171 u78 78) u126 126),(R (R u76 (R Z615 u74 74) 76) u92 92),(R (R u76 (R Z615 u74 74) 76) u92 92)⟩,⟨(R Z2002 u40 40),Z6195,(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u63 Z2811 63),(R Z7067 u74 74),(R u63 Z2811 63),(R u63 Z2811 63)⟩,Z3742⟩,⟨⟨(R u90 (R u86 Z901 86) 90),(R Z5312 u126 126),(R u90 (R u86 Z901 86) 90),(R u90 (R u86 Z901 86) 90)⟩,⟨Z2179,(R (R Z6396 u24 24) u88 88),Z2179,Z2179⟩,⟨(R u63 Z3019 63),(R Z7230 u92 92),(R u63 Z3019 63),(R u63 Z3019 63)⟩,(R Z4008 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4536 u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1287 u93 93),(R Z5822 u126 126),(R Z1287 u93 93),(R Z1287 u93 93)⟩,⟨(R Z2475 u40 40),(R Z6713 u74 74),(R Z2475 u40 40),(R Z2475 u40 40)⟩,⟨(R u63 Z3269 63),(R (R Z7526 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u79 Z343 79),Z4832,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1815 u100 100),Z6066,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2665,Z6914,Z2665,Z2665⟩,⟨Z3613,(R Z7674 u92 92),Z3613,Z3613⟩⟩,⟨⟨(R u15 Z727 15),(R Z5190 u78 78),(R u15 Z727 15),(R u15 Z727 15)⟩,⟨Z2090,Z6227,Z2090,Z2090⟩,⟨Z2860,(R (R Z7114 u74 74) u92 92),Z2860,Z2860⟩,Z3773⟩,⟨⟨Z961,(R Z5499 u112 112),Z961,Z961⟩,⟨Z2230,(R Z6456 u92 92),Z2230,Z2230⟩,⟨(R u127 Z3063 127),Z7269,(R u127 Z3063 127),(R u127 Z3063 127)⟩,(R (R Z4176 u78 78) u112 112)⟩⟩,⟨⟨⟨Z139,(R Z4636 u112 112),Z139,Z139⟩,⟨(R Z1389 u92 92),(R Z5851 u126 126),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u113 Z2530 113),(R (R Z6750 u24 24) u88 88),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3328,(R (R Z7544 u24 24) u88 88),Z3328,Z3328⟩⟩,⟨⟨(R u1 Z414 1),(R Z5060 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R u36 Z1844 36) u40 40),(R Z6107 u74 74),(R (R u36 Z1844 36) u40 40),(R (R u36 Z1844 36) u40 40)⟩,⟨(R Z2699 u100 100),(R (R Z6956 u24 24) u88 88),(R Z2699 u100 100),(R Z2699 u100 100)⟩,⟨Z3652,Z7754,Z3652,Z3652⟩⟩,⟨⟨(R u79 Z748 79),(R Z5250 u93 93),(R u79 Z748 79),(R u79 Z748 79)⟩,⟨Z2134,Z6283,Z2134,Z2134⟩,⟨(R u49 Z2927 49),(R Z7159 u74 74),(R u49 Z2927 49),(R u49 Z2927 49)⟩,Z3847⟩,⟨⟨Z986,(R Z5634 u112 112),Z986,Z986⟩,⟨(R u36 Z2259 36),Z6547,(R u36 Z2259 36),(R u36 Z2259 36)⟩,⟨Z3114,(R (R Z7312 u24 24) u88 88),Z3114,Z3114⟩,(R Z4238 u112 112)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4710 u112 112),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u63 (R u15 Z1563 15) 63),(R (R Z5871 u112 112) u126 126),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u49 Z2548 49),(R (R Z6801 u24 24) u88 88),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3452,(R (R Z7566 u24 24) u88 88),Z3452,Z3452⟩⟩,⟨⟨Z512,(R Z5100 u78 78),Z512,Z512⟩,⟨(R u104 (R u102 Z1953 102) 104),(R Z6148 u74 74),(R u104 (R u102 Z1953 102) 104),(R u104 (R u102 Z1953 102) 104)⟩,⟨Z2753,Z7015,Z2753,Z2753⟩,⟨Z3697,Z7791,Z3697,Z3697⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5288 u112 112),(R u79 (R u76 Z789 76) 79),(R u79 (R u76 Z789 76) 79)⟩,⟨Z2150,(R (R Z6364 u24 24) u88 88),Z2150,Z2150⟩,⟨Z2977,(R (R (R Z7203 u24 24) u88 88) u92 92),Z2977,Z2977⟩,Z3877⟩,⟨⟨(R Z1048 u22 22),(R Z5691 u93 93),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2331,Z6596,Z2331,Z2331⟩,⟨Z3198,Z7395,Z3198,Z3198⟩,Z4357⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27300 ok27300)
