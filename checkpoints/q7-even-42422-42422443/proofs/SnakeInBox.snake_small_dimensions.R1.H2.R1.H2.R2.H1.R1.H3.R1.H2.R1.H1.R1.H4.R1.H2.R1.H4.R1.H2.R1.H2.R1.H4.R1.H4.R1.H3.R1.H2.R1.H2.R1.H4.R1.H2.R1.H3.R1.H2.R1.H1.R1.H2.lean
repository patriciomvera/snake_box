import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1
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
private def s33621 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522875) (lf 8560172053591711318066) (lf 57349)) (node (lf 8117414157133615890572) (lf 9150449830861283524624) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 141300197728417) (lf 8855446081551400173658) (lf 141300197728417) (lf 141300197728417)) (node (lf 1621361844068098148) (lf 7305541231908302716936) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 10268778631) (lf 3252619) (lf 1044938474622943292) (lf 10268778631)) (node (lf 127005875364007) (lf 7896134288639582126104) (lf 127005875364007) (lf 127005875364007)) (node (lf 13557596300) (lf 122605478903828) (lf 13557596300) (lf 13557596300)) (node (lf 7852679251) (lf 6936642381429482881036) (lf 7852679251) (lf 7852679251))) (node (node (lf 9346855575561) (lf 95668786282531) (lf 9346855575561) (lf 9346855575561)) (node (lf 16308953267) (lf 1135002774884286510) (lf 16308953267) (lf 16308953267)) (node (lf 999917328870719638) (lf 860290894061338662) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 8255135803) (lf 7305739396888977145876) (lf 8255135803) (lf 8255135803))) (node (node (lf 1253401) (lf 1135024766928781398) (lf 1253401) (lf 1253401)) (node (lf 12953526425) (lf 8855301946572114755638) (lf 12953526425) (lf 12953526425)) (node (lf 140752589668572) (lf 909835989198389318) (lf 140752589668572) (lf 140752589668572)) (node (lf 9482761497348356702400) (lf 101160438923300) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 1597575) (lf 3227975) (lf 846777892263657528) (lf 1597575)) (node (lf 1564823) (lf 9150593946049359642640) (lf 1564823) (lf 1564823)) (node (lf 1459221259480481796) (lf 1004393985495842824) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 8255283307) (lf 846751500763168776) (lf 8255283307) (lf 8255283307))) (node (node (lf 2885902347) (lf 878285499884830736) (lf 990899676335702084) (lf 2885902347)) (node (lf 1400875) (lf 9150666008041444212760) (lf 1400875) (lf 1400875)) (node (lf 62128917192783) (lf 1004411578487455764) (lf 62128917192783) (lf 62128917192783)) (node (lf 8389566579) (lf 1044912086343516172) (lf 8389566579) (lf 8389566579))) (node (node (lf 87970662170764) (lf 136350717116451) (lf 87970662170764) (lf 87970662170764)) (node (lf 16443187349) (lf 1008911880922333248) (lf 16443187349) (lf 16443187349)) (node (lf 51133398278219) (lf 882810541734133802) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658288700) (lf 882786896194338836) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 720660063086346376) (lf 6862873421732043227152) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 94905178124558541550665770) (lf 8043744288718243676218) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1925351) (lf 990902975072010314) (lf 1925351) (lf 1925351)) (node (lf 3244301) (lf 945863679390810148) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9463472261) (lf 3342673) (lf 8560199078488010473528) (lf 9463472261)) (node (lf 10805813401) (lf 837761899868667928) (lf 10805813401) (lf 10805813401)) (node (lf 13356277897) (lf 105012488142856) (lf 13356277897) (lf 13356277897)) (node (lf 1639378441399517284) (lf 8560117987306438590472) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1206980094371930122) (lf 1008895936393117712) (lf 8117513257211776352326) (lf 1206980094371930122)) (node (lf 1540266) (lf 8855256896282189807644) (lf 1540266) (lf 1540266)) (node (lf 133605092909203) (lf 1098959680724262932) (lf 133605092909203) (lf 133605092909203)) (node (lf 7986667575) (lf 7453367388276404027404) (lf 7986667575) (lf 7986667575))) (node (node (lf 14161436819) (lf 878304194132918326) (lf 14161436819) (lf 14161436819)) (node (lf 101717107957911) (lf 1117015864165466208) (lf 101717107957911) (lf 101717107957911)) (node (lf 6510321755) (lf 105015709139000) (lf 6510321755) (lf 6510321755)) (node (lf 2105567) (lf 8117513229723985657876) (lf 2105567) (lf 2105567))) (node (node (lf 12550627467) (lf 8855139796094808195088) (lf 12550627467) (lf 12550627467)) (node (lf 1423205656265465914) (lf 8855419045659984740416) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 7315693637) (lf 127558314950736) (lf 7315693637) (lf 7315693637)) (node (lf 3490079) (lf 120953527566372) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11208351879) (lf 3195235) (lf 7305793462074738245692) (lf 11208351879)) (node (lf 1400995) (lf 6863008534118911098904) (lf 1400995) (lf 1400995)) (node (lf 99740291233317385788735498) (lf 1004411577950584844) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8855513644349823500462) (lf 9002893888271801679880) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1171471) (lf 963877532842246168) (lf 1099005860212703312) (lf 1171471)) (node (lf 1071961176664227982) (lf 8265123215508996046876) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 761925) (lf 6375997476) (lf 761925) (lf 761925)) (node (lf 8121032761) (lf 1098955282677858316) (lf 8121032761) (lf 8121032761))) (node (node (lf 1237015) (lf 1080969474624847936) (lf 1237015) (lf 1237015)) (node (lf 66524816023577) (lf 8855364992568851546158) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101304989) (lf 122608700489796) (lf 15101304989) (lf 15101304989)) (node (lf 8658067521) (lf 882798990016725028) (lf 8658067521) (lf 8658067521))) (node (node (lf 103914386186389) (lf 8043564121643404345360) (lf 103914386186389) (lf 103914386186389)) (node (lf 2072765) (lf 8855446074954330406990) (lf 2072765) (lf 2072765)) (node (lf 16040927463) (lf 122610311331932) (lf 16040927463) (lf 16040927463)) (node (lf 3211569) (lf 990883183661285414) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 548869) (lf 3408193) (lf 9002920932959310135346) (lf 548869)) (node (lf 778267) (lf 8855364976076177129488) (lf 778267) (lf 778267)) (node (lf 1153027620231151776) (lf 9150666047623862812768) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 136904835915945) (lf 8559919828922833928200) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 10268778629) (lf 3375485) (lf 945859283089244220) (lf 10268778629)) (node (lf 8486322021408760414342) (lf 9150512885654113337368) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 44535523139655) (lf 1004396185324437524) (lf 44535523139655) (lf 44535523139655)) (node (lf 7718199347) (lf 8117234002149041668108) (lf 7718199347) (lf 7718199347))) (node (node (lf 1140957193) (lf 107214867333178) (lf 1140957193) (lf 1140957193)) (node (lf 102816619585683) (lf 1008906383364194358) (lf 102816619585683) (lf 102816619585683)) (node (lf 794711) (lf 909832139229970470) (lf 794711) (lf 794711)) (node (lf 16980598971) (lf 8117396136133673811988) (lf 16980598971) (lf 16980598971))) (node (node (lf 1677893641) (lf 1117012567442522202) (lf 1677893641) (lf 1677893641)) (node (lf 16711622809) (lf 8855364996966898057270) (lf 16711622809) (lf 16711622809)) (node (lf 140752589668512) (lf 1004418178912763974) (lf 140752589668512) (lf 140752589668512)) (node (lf 3227907) (lf 101162317971492) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7158066364012550996100) (lf 3195211) (lf 882806687403638840) (lf 7158066364012550996100)) (node (lf 8191210140627507527822) (lf 9298275985030361579536) (lf 8191210140627507527822) (lf 8191210140627507527822)) (node (lf 56630687883271) (lf 1004411577682149384) (lf 56630687883271) (lf 56630687883271)) (node (lf 16040943819) (lf 747672310303211528) (lf 16040943819) (lf 16040943819))) (node (node (lf 11476770955) (lf 783715955024183312) (lf 8117513256112264724548) (lf 11476770955)) (node (lf 12550791339) (lf 837761900137103388) (lf 12550791339) (lf 12550791339)) (node (lf 1513271053890756686) (lf 81370236452884) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16712114419) (lf 801717704855011340) (lf 16712114419) (lf 16712114419))) (node (node (lf 1543675923) (lf 138549740404771) (lf 1543675923) (lf 1543675923)) (node (lf 134152768077972) (lf 963883581229940814) (lf 134152768077972) (lf 134152768077972)) (node (lf 104576584825607806998102042) (lf 1044940128319766570) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139104664395965) (lf 882786898073387028) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 828750302635262088) (lf 8043465042451602014224) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 102816351084699) (lf 9150666026733141884986) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 1044957722653294666) (lf 1990891) (lf 1990891)) (node (lf 3490065) (lf 1098986069003108388) (lf 3490065) (lf 3490065)))) (node (node (node (lf 13221601413) (lf 3359067) (lf 990893079265935416) (lf 13221601413)) (node (lf 10805780625) (lf 981877087944785944) (lf 10805780625) (lf 10805780625)) (node (lf 13289160840) (lf 1098953083654496264) (lf 13289160840) (lf 13289160840)) (node (lf 7584210991) (lf 7453331357280361742344) (lf 7584210991) (lf 7584210991))) (node (node (lf 9731940491) (lf 1116999919636250640) (lf 1044946171204337738) (lf 9731940491)) (node (lf 1540236) (lf 9150422815860589019164) (lf 1540236) (lf 1540236)) (node (lf 1089988771729391762) (lf 105014769303588) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 16712130743) (lf 882782500026875916) (lf 16712130743) (lf 16712130743))) (node (node (lf 1946329107) (lf 1080963977066709046) (lf 1946329107) (lf 1946329107)) (node (lf 100617327796375) (lf 1135043456814514296) (lf 100617327796375) (lf 100617327796375)) (node (lf 68725718605853) (lf 1004418177973239864) (lf 68725718605853) (lf 68725718605853)) (node (lf 2056415) (lf 9003001981259928535060) (lf 2056415) (lf 2056415))) (node (node (lf 1286173) (lf 837761899331797008) (lf 1286173) (lf 1286173)) (node (lf 1548475) (lf 9150666030031676768320) (lf 1548475) (lf 1548475)) (node (lf 6778560549) (lf 134148203995216) (lf 6778560549) (lf 6778560549)) (node (lf 3227941) (lf 134148204101668) (lf 3227941) (lf 3227941)))) (node (node (node (lf 13356032135) (lf 3178857) (lf 8117450201319434911804) (lf 13356032135)) (node (lf 1315106069256880132) (lf 9297978751853001097240) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 15772377291) (lf 122604942393356) (lf 15772377291) (lf 15772377291)) (node (lf 62129722695761) (lf 1044909887320621064) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5301985295) (lf 1080971123154092056) (lf 1044956067077619804) (lf 5301985295)) (node (lf 7583686673) (lf 9298167905236374257692) (lf 7583686673) (lf 7583686673)) (node (lf 565269) (lf 120959097602084) (lf 565269) (lf 565269)) (node (lf 141303956283577) (lf 846758097832935444) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 5838675991) (lf 1135014321366990912) (lf 5838675991) (lf 5838675991)) (node (lf 11511308769138242404376) (lf 8855419035764380090414) (lf 11511308769138242404376) (lf 11511308769138242404376)) (node (lf 794719) (lf 990899676537126980) (lf 794719) (lf 794719)) (node (lf 8657969217) (lf 1044928579017981988) (lf 8657969217) (lf 8657969217))) (node (node (lf 103914654638229) (lf 9297942718657935556624) (lf 103914654638229) (lf 103914654638229)) (node (lf 516151) (lf 9298239990318203011150) (lf 516151) (lf 516151)) (node (lf 16040911047) (lf 127550597431391) (lf 16040911047) (lf 16040911047)) (node (lf 3227955) (lf 7453313361573549899818) (lf 3227955) (lf 3227955))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3547567) (lf 9003056040948131495986) (lf 77978150488493595035746308)) (node (lf 1319055) (lf 8265105194513416765456) (lf 1319055) (lf 1319055)) (node (lf 581699) (lf 107764958093380) (lf 581699) (lf 581699)) (node (lf 136904835899561) (lf 6789068426640514777096) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 11342585993) (lf 3539325) (lf 9003002003250161090620) (lf 11342585993)) (node (lf 128104447402121) (lf 8855401009271242670104) (lf 128104447402121) (lf 128104447402121)) (node (lf 100949364644899552838074382) (lf 828743701672427540) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16443662515) (lf 828739301008506892) (lf 16443662515) (lf 16443662515))) (node (node (lf 5435957257) (lf 107215269986368) (lf 5435957257) (lf 5435957257)) (node (lf 12685090995) (lf 864793394311331898) (lf 12685090995) (lf 12685090995)) (node (lf 6510272537) (lf 945860936248999974) (lf 6510272537) (lf 6510272537)) (node (lf 16846250171) (lf 7231970434992514236436) (lf 16846250171) (lf 16846250171))) (node (node (lf 84122774184073) (lf 1135030264486920288) (lf 84122774184073) (lf 84122774184073)) (node (lf 136901614182553) (lf 9150666024534118629430) (lf 136901614182553) (lf 136901614182553)) (node (lf 942183) (lf 108864469827654) (lf 942183) (lf 942183)) (node (lf 3318163) (lf 909830483788398628) (lf 3318163) (lf 3318163)))) (node (node (node (lf 2483101701) (lf 3359055) (lf 882806689282687032) (lf 2483101701)) (node (lf 4362346525) (lf 6862891440528599253016) (lf 4362346525) (lf 4362346525)) (node (lf 12027736550504384708614) (lf 122604673957896) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15772246187) (lf 801715505831755784) (lf 15772246187) (lf 15772246187))) (node (node (lf 11476885643) (lf 837759150552727568) (lf 8560280149878373056580) (lf 11476885643)) (node (lf 15772115115) (lf 1080956280015552540) (lf 15772115115) (lf 15772115115)) (node (lf 1728595) (lf 990873288258060308) (lf 1728595) (lf 1728595)) (node (lf 16712114405) (lf 7453313345080875483148) (lf 16712114405) (lf 16712114405))) (node (node (lf 10134659219) (lf 864786790463569966) (lf 10134659219) (lf 10134659219)) (node (lf 31339772796967) (lf 1117005968560816206) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510733373595) (lf 1004410480989077554) (lf 121510733373595) (lf 121510733373595)) (node (lf 1139548161054572732) (lf 909808493958610964) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 3959644179) (lf 9297843639466133225488) (lf 3959644179) (lf 3959644179)) (node (lf 9224227824150620029082) (lf 8043708263219759530048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1990819) (lf 1098989367538212938) (lf 1990819) (lf 1990819)) (node (lf 3375389) (lf 120952453726244) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1543577607) (lf 3318163) (lf 8117513249515194957880) (lf 1543577607)) (node (lf 15100813457) (lf 1134999475275661336) (lf 15100813457) (lf 15100813457)) (node (lf 15570862216) (lf 105012755988492) (lf 15570862216) (lf 15570862216)) (node (lf 16175194343) (lf 8560136001704948105224) (lf 16175194343) (lf 16175194343))) (node (node (lf 9731940485) (lf 107213659242520) (lf 9003056054142271029322) (lf 9731940485)) (node (lf 7449468967) (lf 9150449837458353291292) (lf 7449468967) (lf 7449468967)) (node (lf 680005) (lf 105015977410596) (lf 680005) (lf 680005)) (node (lf 16577781943) (lf 990868890010124300) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 981891933633462330) (lf 86321931657363) (lf 86321931657363)) (node (lf 9076653869361651925158) (lf 9150404811357684154414) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 8389369885) (lf 103360469008444) (lf 8389369885) (lf 8389369885)) (node (lf 2023615) (lf 828753594659684388) (lf 2023615) (lf 2023615))) (node (node (lf 51131384569869) (lf 981877087407915024) (lf 51131384569869) (lf 51131384569869)) (node (lf 16980091067) (lf 8265105228598277226574) (lf 16980091067) (lf 16980091067)) (node (lf 134155989721284) (lf 1044957723190165586) (lf 134155989721284) (lf 134155989721284)) (node (lf 3162407) (lf 828753598149492774) (lf 3162407) (lf 3162407)))) (node (node (node (lf 9739988966106397196292) (lf 3342697) (lf 891816085681651772) (lf 9739988966106397196292)) (node (lf 10847144907794593103878) (lf 9150422813661565763608) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 129207314768011) (lf 1044912086343999500) (lf 129207314768011) (lf 129207314768011)) (node (lf 8657969233) (lf 8560280116893024223240) (lf 8657969233) (lf 8657969233))) (node (node (lf 13892722831) (lf 1135014318682636312) (lf 13892722831) (lf 13892722831)) (node (lf 167133283991568) (lf 819750800967778350) (lf 167133283991568) (lf 167133283991568)) (node (lf 7852498965) (lf 12818677796) (lf 7852498965) (lf 7852498965)) (node (lf 9445854497302812360888) (lf 81369229459476) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 12282175639) (lf 1080977171206242382) (lf 12282175639) (lf 12282175639)) (node (lf 12416639129) (lf 9150666020136072118318) (lf 12416639129) (lf 12416639129)) (node (lf 1843423) (lf 1044942872669577284) (lf 1843423) (lf 1843423)) (node (lf 17249050849) (lf 97861903990820) (lf 17249050849) (lf 17249050849))) (node (node (lf 103914386137229) (lf 7084387473004291375120) (lf 103914386137229) (lf 103914386137229)) (node (lf 1564855) (lf 9150566962934502342742) (lf 1564855) (lf 1564855)) (node (lf 15503777959) (lf 134148204101727) (lf 15503777959) (lf 15503777959)) (node (lf 3424567) (lf 8560172049193664806954) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 1335429) (lf 3293509) (lf 7453331383668640809016) (lf 1335429)) (node (lf 1269903) (lf 8265123208911926280208) (lf 1269903) (lf 1269903)) (node (lf 1630403) (lf 666607518017028104) (lf 1630403) (lf 1630403)) (node (lf 16712016041) (lf 666607517010395144) (lf 16712016041) (lf 16712016041))) (node (node (lf 1006739467) (lf 3441023) (lf 909834882237677636) (lf 1006739467)) (node (lf 127554691580040) (lf 8855419023669752184856) (lf 127554691580040) (lf 127554691580040)) (node (lf 999912930287337614) (lf 882786897200971796) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 16846315699) (lf 909804095509135372) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520417976457) (lf 123158389915744) (lf 88520417976457) (lf 88520417976457)) (node (lf 16443220147) (lf 1135009371954053178) (lf 16443220147) (lf 16443220147)) (node (lf 991257) (lf 1044957720237375526) (lf 991257) (lf 991257)) (node (lf 68727329366109) (lf 8117414150532183326740) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 101715631349909) (lf 5756068777307456864272) (lf 101715631349909) (lf 101715631349909)) (node (lf 33539064487963) (lf 8265006138411358617658) (lf 33539064487963) (lf 33539064487963)) (node (lf 1925349) (lf 1099000917913403462) (lf 1925349) (lf 1925349)) (node (lf 3227913) (lf 103361341259812) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4630618117) (lf 3178833) (lf 8560181064089500958776) (lf 4630618117)) (node (lf 6509830169) (lf 9150287705672744402968) (lf 6509830169) (lf 6509830169)) (node (lf 15503909063) (lf 990866691188293640) (lf 15503909063) (lf 15503909063)) (node (lf 13429788193594314408036) (lf 7305739390291907379208) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 1155085) (lf 927831143100301328) (lf 9003056050843736145988) (lf 1155085)) (node (lf 129204361715851) (lf 8264925057125391384604) (lf 129204361715851) (lf 129204361715851)) (node (lf 63228026183699) (lf 105013293449236) (lf 63228026183699) (lf 63228026183699)) (node (lf 8121147479) (lf 8560117989505461846028) (lf 8121147479) (lf 8121147479))) (node (node (lf 12013723795) (lf 1080959579020197934) (lf 12013723795) (lf 12013723795)) (node (lf 30239992635415) (lf 1117010366607327318) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 882810542673657912) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 115457138689183988937637950) (lf 990873288056635412) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 12550643867) (lf 7084252365015470014480) (lf 12550643867) (lf 12550643867)) (node (lf 35738222026781) (lf 8043744292016778559552) (lf 35738222026781) (lf 35738222026781)) (node (lf 7852597349) (lf 120952655151184) (lf 7852597349) (lf 7852597349)) (node (lf 3490077) (lf 990907372917112868) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9597689991) (lf 3490145) (lf 990893080339775544) (lf 9597689991)) (node (lf 319523) (lf 8264925054926368129048) (lf 319523) (lf 319523)) (node (lf 12175328519692063694914) (lf 1004403881369075724) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943791) (lf 7748515291257270468616) (lf 16040943791) (lf 16040943791))) (node (node (lf 10537246853) (lf 864780748853870616) (lf 1044956066809086032) (lf 10537246853)) (node (lf 131403384971431) (lf 8855364982673246896156) (lf 131403384971431) (lf 131403384971431)) (node (lf 6241804309) (lf 108864469516324) (lf 6241804309) (lf 6241804309)) (node (lf 8121131113) (lf 9002956940865608237068) (lf 8121131113) (lf 8121131113))) (node (node (lf 10537345173) (lf 963877535526600768) (lf 10537345173) (lf 10537345173)) (node (lf 1515577) (lf 7896071250339426730030) (lf 1515577) (lf 1515577)) (node (lf 123709890977949) (lf 1004413780731969604) (lf 123709890977949) (lf 123709890977949)) (node (lf 2105473) (lf 990883183660941348) (lf 2105473) (lf 2105473))) (node (node (lf 85837127663781805736280076) (lf 1134999474738790416) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 16980123837) (lf 8265123242996786741326) (lf 16980123837) (lf 16980123837)) (node (lf 7047274567) (lf 1099000918718709842) (lf 7047274567) (lf 7047274567)) (node (lf 3162411) (lf 8560172046994641551398) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1188963496839159814) (lf 3309933) (lf 8560199080687033729084) (lf 1188963496839159814)) (node (lf 127005338443943) (lf 8265006119719660945432) (lf 127005338443943) (lf 127005338443943)) (node (lf 14832722061) (lf 122604942622732) (lf 14832722061) (lf 14832722061)) (node (lf 17181843694) (lf 9003056017858387312648) (lf 17181843694) (lf 17181843694))) (node (node (lf 13892706439) (lf 963877533110681628) (lf 13892706439) (lf 13892706439)) (node (lf 11289920813158002606098) (lf 963865989043896366) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 7986667591) (lf 134148203995172) (lf 7986667591) (lf 7986667591)) (node (lf 1153058410180968632) (lf 81371108507668) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 12282159239) (lf 1008923975214694486) (lf 12282159239) (lf 12282159239)) (node (lf 101717107875993) (lf 9150422830154240180278) (lf 101717107875993) (lf 101717107875993)) (node (lf 1843297) (lf 122608700719172) (lf 1843297) (lf 1843297)) (node (lf 17249018049) (lf 846777889042399268) (lf 17249018049) (lf 17249018049))) (node (node (lf 8117288054694580748428) (lf 7896071233846752313360) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 8657575997) (lf 9298167937122211463254) (lf 8657575997) (lf 8657575997)) (node (lf 13282196226605860044900) (lf 6124949611188743929864) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3309881) (lf 7231952437086679138354) (lf 3309881) (lf 3309881)))))) (node (node (node (node (node (lf 90117) (lf 3277117) (lf 9002893911361545863218) (lf 90117)) (node (lf 270363) (lf 9298023783451228373008) (lf 270363) (lf 270363)) (node (lf 869299194305118368) (lf 9150593986731289870426) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 136905372803303) (lf 7453115184498247565320) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11342520455) (lf 3449251) (lf 103361341423676) (lf 11342520455)) (node (lf 6715398561535624495238) (lf 8043708241229526974488) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 14765605004) (lf 860278798225293332) (lf 14765605004) (lf 14765605004)) (node (lf 7852679219) (lf 7231790286609372577804) (lf 7852679219) (lf 7852679219))) (node (node (lf 1140973581) (lf 95668787241006) (lf 1140973581) (lf 1140973581)) (node (lf 12550824083) (lf 837769597523804214) (lf 12550824083) (lf 12550824083)) (node (lf 1108007568553951382) (lf 882810541465698342) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16980599027) (lf 7453313349478921994260) (lf 16980599027) (lf 16980599027))) (node (node (lf 13745439023113) (lf 1008926174237950042) (lf 13745439023113) (lf 13745439023113)) (node (lf 16711688377) (lf 9298023804341949300790) (lf 16711688377) (lf 16711688377)) (node (lf 123709958095008) (lf 1004413780866187334) (lf 123709958095008) (lf 123709958095008)) (node (lf 3162371) (lf 945857082320945188) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1204363) (lf 3260743) (lf 9002857885863061717048) (lf 1204363)) (node (lf 1826967) (lf 9298167898639304491024) (lf 1826967) (lf 1826967)) (node (lf 1876165) (lf 860288693024784392) (lf 1876165) (lf 1876165)) (node (lf 7315742795) (lf 882780298319003656) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033517067) (lf 734172510832263184) (lf 1044942872669454404) (lf 5033517067)) (node (lf 10994736881380318601250) (lf 9298275989428408090648) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 53331750412305) (lf 909808494965243924) (lf 53331750412305) (lf 53331750412305)) (node (lf 8389599349) (lf 76973061996556) (lf 8389599349) (lf 8389599349))) (node (node (lf 87970662170760) (lf 136350717468792) (lf 87970662170760) (lf 87970662170760)) (node (lf 16443220117) (lf 1080969474960392256) (lf 16443220117) (lf 16443220117)) (node (lf 67626206978123) (lf 882798991828877354) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 7748515297854340235284) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 828750302635278484) (lf 7084234350616960499728) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 94905178124558541550665754) (lf 8265105217603160948794) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1990887) (lf 1004423676739420234) (lf 1990887) (lf 1990887)) (node (lf 3293453) (lf 990899676335603748) (lf 3293453) (lf 3293453)))) (node (node (node (lf 10000343173) (lf 3162451) (lf 909828287046959160) (lf 10000343173)) (node (lf 10805813393) (lf 864783497632940056) (lf 10805813393) (lf 10805813393)) (node (lf 15637995657) (lf 74774039224328) (lf 15637995657) (lf 15637995657)) (node (lf 1639378441600868452) (lf 828737105475076104) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 1206980094170578948) (lf 1008913528579162128) (lf 990900776921169990) (lf 1206980094170578948)) (node (lf 1392780) (lf 9150404801462079504412) (lf 1392780) (lf 1392780)) (node (lf 133605361344659) (lf 1099000914557960212) (lf 133605361344659) (lf 133605361344659)) (node (lf 16712130803) (lf 882782498147827724) (lf 16712130803) (lf 16712130803))) (node (node (lf 7748434236364146507923) (lf 878307492667850806) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 135802102669491) (lf 1135030262674980960) (lf 135802102669491) (lf 135802102669491)) (node (lf 53332555816989) (lf 101161445752888) (lf 53332555816989) (lf 53332555816989)) (node (lf 2105535) (lf 945837292856688660) (lf 2105535) (lf 2105535))) (node (node (lf 14698111115) (lf 9297861653864642740240) (lf 14698111115) (lf 14698111115)) (node (lf 1423205656064114716) (lf 8855446067257749012544) (lf 1423205656064114716) (lf 1423205656064114716)) (node (lf 7315693605) (lf 12818677840) (lf 7315693605) (lf 7315693605)) (node (lf 3522847) (lf 1098999263142838308) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13355835527) (lf 3228003) (lf 7453367414664683094076) (lf 13355835527)) (node (lf 1466531) (lf 8264961083723387158552) (lf 1466531) (lf 1466531)) (node (lf 14698537163) (lf 909832137485139980) (lf 14698537163) (lf 14698537163)) (node (lf 1974385) (lf 891787498379329544) (lf 1974385) (lf 1974385))) (node (node (lf 1140973575) (lf 981891931351760920) (lf 134148204101712) (lf 1140973575)) (node (lf 8781505959233624260750) (lf 8855419025868775440412) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 958557) (lf 14965932068) (lf 958557) (lf 958557)) (node (lf 136905775554793) (lf 747678904554389524) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 1677910035) (lf 1080971125838446656) (lf 1677910035) (lf 1677910035)) (node (lf 1405158271937331224) (lf 8265105211006091182126) (lf 1405158271937331224) (lf 1405158271937331224)) (node (lf 16980353181) (lf 945863686705791044) (lf 16980353181) (lf 16980353181)) (node (lf 8658034801) (lf 909820588183601188) (lf 8658034801) (lf 8658034801))) (node (node (lf 121506572230797) (lf 8264925050528321617936) (lf 121506572230797) (lf 121506572230797)) (node (lf 1564735) (lf 9150593980134220103758) (lf 1564735) (lf 1564735)) (node (lf 16577798375) (lf 1098999263142862940) (lf 16577798375) (lf 16577798375)) (node (lf 3244337) (lf 91266713518118) (lf 3244337) (lf 3244337))))) (node (node (node (node (lf 90119) (lf 3440961) (lf 990889780731052082) (lf 90119)) (node (lf 86441664369572614215221262) (lf 9150512881256066826256) (lf 86441664369572614215221262) (lf 86441664369572614215221262)) (node (lf 1153027620231119008) (lf 9298240000213807661152) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15638257833) (lf 630578721870413832) (lf 15638257833) (lf 15638257833))) (node (node (lf 11342520453) (lf 3391869) (lf 9002956967253887303740) (lf 11342520453)) (node (lf 8486322024707295297670) (lf 9298086838244058185752) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 100948774286038799349235726) (lf 860285395295158292) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16577896691) (lf 8559955859918876213260) (lf 16577896691) (lf 16577896691))) (node (node (lf 44531361882121) (lf 105564391079971) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 1080963977402253366) (lf 133602945163411) (lf 133602945163411)) (node (lf 991319) (lf 1004413778718703654) (lf 991319) (lf 991319)) (node (lf 16846315739) (lf 8560117993903508357140) (lf 16846315739) (lf 16846315739))) (node (node (lf 3825410069) (lf 1080987066810892384) (lf 3825410069) (lf 3825410069)) (node (lf 106115288604825) (lf 8043744286519220420662) (lf 106115288604825) (lf 106115288604825)) (node (lf 843877) (lf 990900776048754758) (lf 843877) (lf 843877)) (node (lf 3260675) (lf 1098979471933243428) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1089541) (lf 3244363) (lf 7748515317645549535288) (lf 1089541)) (node (lf 1318945) (lf 756690509505986584) (lf 1318945) (lf 1318945)) (node (lf 12027736550504854511682) (lf 1004413776705437704) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787))) (node (node (lf 13624254603) (lf 878297594512916496) (lf 8560235113882099269700) (lf 13624254603)) (node (lf 11745452171) (lf 864783497901375516) (lf 11745452171) (lf 11745452171)) (node (lf 1513262256791076880) (lf 122605479264276) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980549875) (lf 9002812825677532119052) (lf 16980549875) (lf 16980549875))) (node (node (lf 3422724115) (lf 138549740404803) (lf 3422724115) (lf 3422724115)) (node (lf 134153036513428) (lf 981897979739455566) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 1044957720505810986) (lf 121510733439179) (lf 121510733439179)) (node (lf 1153060609606975708) (lf 9002893894868871446548) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1269787) (lf 8264825971336519286800) (lf 1269787) (lf 1269787)) (node (lf 138001260044443) (lf 9298239979323086733370) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925315) (lf 111063493083210) (lf 1925315) (lf 1925315)) (node (lf 3277077) (lf 108857020432420) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13221666949) (lf 3391835) (lf 1044936275599687736) (lf 13221666949)) (node (lf 12953329817) (lf 1008898685709058072) (lf 12953329817) (lf 12953329817)) (node (lf 127556637982856) (lf 1099000913752653832) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449927727) (lf 846751502105542664) (lf 7449927727) (lf 7449927727))) (node (node (lf 10537246859) (lf 1134996725959720976) (lf 111057922818122) (lf 10537246859)) (node (lf 1433647) (lf 7600923335263932383260) (lf 1433647) (lf 1433647)) (node (lf 1089990970752647314) (lf 105015306240036) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 16577880279) (lf 9002893890470824935436) (lf 16577880279) (lf 16577880279))) (node (node (lf 15944596496389) (lf 1135014320695902262) (lf 15944596496389) (lf 15944596496389)) (node (lf 135801968418983) (lf 7084369475098456277038) (lf 135801968418983) (lf 135801968418983)) (node (lf 8389402717) (lf 122607895412792) (lf 8389402717) (lf 8389402717)) (node (lf 2056383) (lf 1044916484659019796) (lf 2056383) (lf 2056383))) (node (node (lf 33537319477269) (lf 864783497096069136) (lf 33537319477269) (lf 33537319477269)) (node (lf 12685107357) (lf 9298239982621621616704) (lf 12685107357) (lf 12685107357)) (node (lf 16443580645) (lf 134155384815696) (lf 16443580645) (lf 16443580645)) (node (lf 3260709) (lf 9002812839971183280166) (lf 3260709) (lf 3260709)))) (node (node (node (lf 7305658333200028598407) (lf 3211625) (lf 8560172059089269456956) (lf 7305658333200028598407)) (node (lf 1315106069256880132) (lf 7084387477402337886232) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 14698504331) (lf 945832893937762316) (lf 14698504331) (lf 14698504331)) (node (lf 7584194665) (lf 74774039101448) (lf 7584194665) (lf 7584194665))) (node (node (lf 9731956875) (lf 1116982327987077144) (lf 9003056064037875679324) (lf 9731956875)) (node (lf 7583834129) (lf 9150666010240467468316) (lf 7583834129) (lf 7583834129)) (node (lf 958485) (lf 122610311200804) (lf 958485) (lf 958485)) (node (lf 136905641238713) (lf 882786895388770324) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 5838921751) (lf 963883583041880142) (lf 5838921751) (lf 5838921751)) (node (lf 1405189058732695576) (lf 8855446057362144362542) (lf 1405189058732695576) (lf 1405189058732695576)) (node (lf 778331) (lf 1004423676336767044) (lf 778331) (lf 778331)) (node (lf 8657838145) (lf 93465736462372) (lf 8657838145) (lf 8657838145))) (node (node (lf 103914654638221) (lf 7084369458605781860368) (lf 103914654638221) (lf 103914654638221)) (node (lf 516143) (lf 9298276019115222040654) (lf 516143) (lf 516143)) (node (lf 16040911015) (lf 127558314983528) (lf 16040911015) (lf 16040911015)) (node (lf 3277107) (lf 846770193803214890) (lf 3277107) (lf 3277107))))) (node (node (node (node (lf 1106053) (lf 3178821) (lf 1098976173398786098) (lf 1106053)) (node (lf 1564833) (lf 8855401004873196158992) (lf 1564833) (lf 1564833)) (node (lf 614467) (lf 120959097626716) (lf 614467) (lf 614467)) (node (lf 15638241449) (lf 6936642379230459625480) (lf 15638241449) (lf 15638241449))) (node (node (lf 11342651529) (lf 3359103) (lf 1044938474891575356) (lf 11342651529)) (node (lf 128105521160329) (lf 9150548914451132366872) (lf 128105521160329) (lf 128105521160329)) (node (lf 113813078204559) (lf 1004403881905946644) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577880275) (lf 846753699786424332) (lf 16577880275) (lf 16577880275))) (node (node (lf 5436088337) (lf 113262785265742) (lf 5436088337) (lf 5436088337)) (node (lf 12416606357) (lf 1008908582387449914) (lf 12416606357) (lf 12416606357)) (node (lf 8120885273) (lf 1004418176765280294) (lf 8120885273) (lf 8120885273)) (node (lf 16846119099) (lf 7305757411287486660628) (lf 16846119099) (lf 16846119099))) (node (node (lf 101715094462613) (lf 1117024662070427760) (lf 101715094462613) (lf 101715094462613)) (node (lf 9150449853405433495704) (lf 9298239977124063477814) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 942187) (lf 108858899685446) (lf 942187) (lf 942187)) (node (lf 3326211) (lf 103359462211620) (lf 3326211) (lf 3326211)))) (node (node (node (lf 4630585349) (lf 3408207) (lf 9002893914660080746552) (lf 4630585349)) (node (lf 6509830173) (lf 7084252369413516525592) (lf 6509830173) (lf 6509830173)) (node (lf 14430101703) (lf 945860934235734024) (lf 14430101703) (lf 14430101703)) (node (lf 1126030764498567338) (lf 9002812823478508863496) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 13624369291) (lf 878304191582781456) (lf 990899677409542212) (lf 13624369291)) (node (lf 15771984011) (lf 1116985077034582044) (lf 15771984011) (lf 15771984011)) (node (lf 6107619411) (lf 1004423673115541524) (lf 6107619411) (lf 6107619411)) (node (lf 16980549861) (lf 828739302619283468) (lf 16980549861) (lf 16980549861))) (node (node (lf 10403094675) (lf 878307492130979886) (lf 10403094675) (lf 10403094675)) (node (lf 31339772796951) (lf 981902377785966678) (lf 31339772796951) (lf 31339772796951)) (node (lf 120410684874907) (lf 1004423675128807474) (lf 120410684874907) (lf 120410684874907)) (node (lf 1153060609204125884) (lf 8117477200926966628372) (lf 1153060609204125884) (lf 1153060609204125884))) (node (node (lf 6107389979) (lf 756690508969115664) (lf 6107389979) (lf 6107389979)) (node (lf 9224227824150619963546) (lf 8265069192104676802624) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8929278100447367282850) (lf 1099000918181838922) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3391773) (lf 127550328799268) (lf 3391773) (lf 3391773)))) (node (node (node (lf 2617319431) (lf 3375457) (lf 945857084065988664) (lf 2617319431)) (node (lf 15101075617) (lf 6715398552731947221016) (lf 15101075617) (lf 15101075617)) (node (lf 1663051) (lf 860278797688422412) (lf 1663051) (lf 1663051)) (node (lf 16175194319) (lf 846751503984590856) (lf 16175194319) (lf 16175194319))) (node (node (lf 10537279629) (lf 878297595049787416) (lf 990907372917112912) (lf 10537279629)) (node (lf 25841409253391) (lf 7896134290838605381660) (lf 25841409253391) (lf 25841409253391)) (node (lf 958547) (lf 107764957872164) (lf 958547) (lf 958547)) (node (lf 16577650871) (lf 1044912086343876620) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876947) (lf 1008913531397734458) (lf 10268876947) (lf 10268876947)) (node (lf 9076653869361651925142) (lf 7084387489496965791790) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 12839492374438441861148) (lf 1004411581708681284) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1958111) (lf 882796790993436708) (lf 1958111) (lf 1958111))) (node (node (lf 85835946946058649289785356) (lf 1008898685172187152) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 139100906021021) (lf 8855401038958056620110) (lf 139100906021021) (lf 139100906021021)) (node (lf 1892455) (lf 122609640243282) (lf 1892455) (lf 1892455)) (node (lf 3211559) (lf 7231970444888118886438) (lf 3211559) (lf 3211559)))) (node (node (node (lf 9739988966106397196292) (lf 3178861) (lf 891816087560699964) (lf 9739988966106397196292)) (node (lf 10847144912192639614982) (lf 9297996766251510611992) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 8634058124478159274122) (lf 1044957718492545036) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 140753663541480) (lf 990866692060708872) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 11745222795) (lf 107213659275292) (lf 11745222795) (lf 11745222795)) (node (lf 167133284139024) (lf 837765199477293102) (lf 167133284139024) (lf 167133284139024)) (node (lf 7852302357) (lf 7248535588) (lf 7852302357) (lf 7852302357)) (node (lf 1153058410315284664) (lf 945837291111481364) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 14429659287) (lf 1117005970372755534) (lf 14429659287) (lf 14429659287)) (node (lf 16711622839) (lf 9298239972726016966702) (lf 16711622839) (lf 16711622839)) (node (lf 1827035) (lf 1044957722250641476) (lf 1827035) (lf 1827035)) (node (lf 17249050817) (lf 945853783786012708) (lf 17249050817) (lf 17249050817))) (node (node (lf 121506572181645) (lf 8855274904083629555728) (lf 121506572181645) (lf 121506572181645)) (node (lf 1564847) (lf 9298140915524447191126) (lf 1564847) (lf 1564847)) (node (lf 9076870068535266164902) (lf 134155384815724) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3178809) (lf 882798992701292586) (lf 3178809) (lf 3178809))))) (node (node (node (node (lf 1597573) (lf 3342661) (lf 846777890384609336) (lf 1597573)) (node (lf 1564827) (lf 8855419019271705673744) (lf 1564827) (lf 1564827)) (node (lf 1663171) (lf 1004384089891045384) (lf 1663171) (lf 1663171)) (node (lf 9150666052579048063144) (lf 666607518889443336) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 1812045835) (lf 3506559) (lf 8560199085085080240196) (lf 1812045835)) (node (lf 1044936279962468488) (lf 9150566928849641881624) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071978770998050958) (lf 1004410478975811604) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 16309182643) (lf 76971182948364) (lf 16309182643) (lf 16309182643))) (node (node (lf 720655664502898824) (lf 131952670539811) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 16443138197) (lf 927847087629516864) (lf 16443138197) (lf 16443138197)) (node (lf 8120967193) (lf 105014501408806) (lf 8120967193) (lf 8120967193)) (node (lf 68727329366077) (lf 8560136008302017871892) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 101715094446217) (lf 756688309945827344) (lf 101715094446217) (lf 101715094446217)) (node (lf 67624059232307) (lf 8855301948771138011194) (lf 67624059232307) (lf 67624059232307)) (node (lf 1990885) (lf 111057050402890) (lf 1990885) (lf 1990885)) (node (lf 3293449) (lf 1098981670956531748) (lf 3293449) (lf 3293449)))) (node (node (node (lf 2483200005) (lf 3211601) (lf 891813888537444408) (lf 2483200005)) (node (lf 4362346513) (lf 9297861658262689251352) (lf 4362346513) (lf 4362346513)) (node (lf 14430036103) (lf 1004423672310235144) (lf 14430036103) (lf 14430036103)) (node (lf 13429788193594314408036) (lf 7453313342881852227592) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 15944059559947) (lf 927848735286345744) (lf 1098986069003436100) (lf 15944059559947)) (node (lf 8633913991695749628042) (lf 8855220867485170778140) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 102158438020456222074355730) (lf 81371108990996) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 8121147447) (lf 828739304498331660) (lf 8121147447) (lf 8121147447))) (node (node (lf 14161207443) (lf 1080959575597277230) (lf 14161207443) (lf 14161207443)) (node (lf 65424633258023) (lf 1008926174573494362) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 882806688410271800) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 2105595) (lf 1044916484390387732) (lf 2105595) (lf 2105595))) (node (node (lf 14698127515) (lf 7600761199080276983824) (lf 14698127515) (lf 14698127515)) (node (lf 68723839311931) (lf 8265105220901695832128) (lf 68723839311931) (lf 68723839311931)) (node (lf 7047258181) (lf 122610311200848) (lf 7047258181) (lf 7047258181)) (node (lf 3522845) (lf 1044950569250865188) (lf 3522845) (lf 3522845)))) (node (node (node (lf 10134560903) (lf 3514795) (lf 9003002001051137835064) (lf 10134560903)) (node (lf 352291) (lf 8855220865286147522584) (lf 352291) (lf 352291)) (node (lf 12175256455500754599946) (lf 882810539720867852) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 8117450172732132589576) (lf 16040911055) (lf 16040911055))) (node (node (lf 10537246853) (lf 878307490654584856) (lf 120953527566416) (lf 10537246853)) (node (lf 855780147877691534) (lf 9150512887853136592924) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 7852417093) (lf 122608834625572) (lf 7852417093) (lf 7852417093)) (node (lf 66528306077753) (lf 8560280119092047478796) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10268876933) (lf 981891934036115520) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558553) (lf 8265006131814288850990) (lf 35737953558553) (lf 35737953558553)) (node (lf 16980353243) (lf 107757508788287) (lf 16980353243) (lf 16980353243)) (node (lf 8658067577) (lf 1044926379994693668) (lf 8658067577) (lf 8658067577))) (node (node (lf 85837127663780156267462668) (lf 6715398548333900709904) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 12953559197) (lf 8855419053356566134862) (lf 12953559197) (lf 12953559197)) (node (lf 7047274535) (lf 1044956066809110620) (lf 7047274535) (lf 7047274535)) (node (lf 3195179) (lf 882796793678037030) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1188963496839159812) (lf 3342701) (lf 909830486070214716) (lf 1188963496839159812)) (node (lf 100616656707719) (lf 8855301930079440338968) (lf 100616656707719) (lf 100616656707719)) (node (lf 14832672909) (lf 1098955282677751820) (lf 14832672909) (lf 14832672909)) (node (lf 140753663541480) (lf 1098953083654602760) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892968591) (lf 1008895937198424092) (lf 13892968591) (lf 13892968591)) (node (lf 11289920815357025861650) (lf 1008901985317683246) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 135804116164807) (lf 134155384815652) (lf 135804116164807) (lf 135804116164807)) (node (lf 2056315) (lf 1098959680723779604) (lf 2056315) (lf 2056315))) (node (node (lf 14429642887) (lf 1008923977362178134) (lf 14429642887) (lf 14429642887)) (node (lf 136901614297257) (lf 9297996782744185028662) (lf 136901614297257) (lf 136901614297257)) (node (lf 6510321745) (lf 1098986074036666436) (lf 6510321745) (lf 6510321745)) (node (lf 17248952545) (lf 882806686598234148) (lf 17248952545) (lf 17248952545))) (node (node (lf 8117414157133615939732) (lf 8043645186436697161744) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8657575993) (lf 9150666042126304673878) (lf 8657575993) (lf 8657575993)) (node (lf 1621357445551800420) (lf 6789032397843495747592) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3359035) (lf 9002839868166017318962) (lf 3359035) (lf 3359035)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 891810588123512882) (lf 155653)) (node (lf 778273) (lf 7896134284241535614992) (lf 778273) (lf 778273)) (node (lf 1153027620231151800) (lf 9298167939321234718810) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 16175145191) (lf 630578719991365640) (lf 16175145191) (lf 16175145191))) (node (node (lf 9731907717) (lf 3187075) (lf 1098981670956695612) (lf 9731907717)) (node (lf 8486322024707362447522) (lf 8265069170114444247064) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 14765555852) (lf 1004393986301149204) (lf 14765555852) (lf 14765555852)) (node (lf 7986896947) (lf 7305577262904345001996) (lf 7986896947) (lf 7986896947))) (node (node (lf 1140973577) (lf 95668786454574) (lf 1140973577) (lf 1140973577)) (node (lf 16308986035) (lf 864791195288076342) (lf 16308986035) (lf 16308986035)) (node (lf 1108007568553853078) (lf 1004410480183771174) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 16980599019) (lf 828743700665794580) (lf 16980599019) (lf 16980599019))) (node (node (lf 31337759301641) (lf 1008926176385433690) (lf 31337759301641) (lf 31337759301641)) (node (lf 12416524441) (lf 7896134305132256542774) (lf 12416524441) (lf 12416524441)) (node (lf 1153045214564941984) (lf 108858027147334) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3187075) (lf 990893079265738788) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1335443) (lf 3293511) (lf 7305793459875714990136) (lf 1335443)) (node (lf 1564815) (lf 9150666003643397701648) (lf 1564815) (lf 1564815)) (node (lf 1613957) (lf 1004410478170505224) (lf 1613957) (lf 1613957)) (node (lf 7315742763) (lf 74772159692808) (lf 7315742763) (lf 7315742763))) (node (node (lf 9597722763) (lf 878287698908119056) (lf 107759387934788) (lf 9597722763)) (node (lf 10994736874783047434250) (lf 783718704608559132) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 62127843434513) (lf 1004413777510744084) (lf 62127843434513) (lf 62127843434513)) (node (lf 8389566565) (lf 1098955282677268492) (lf 8389566565) (lf 8389566565))) (node (node (lf 87970662154376) (lf 136350717116483) (lf 87970662154376) (lf 87970662154376)) (node (lf 103366442500244) (lf 1116998271979421760) (lf 103366442500244) (lf 103366442500244)) (node (lf 51133398212635) (lf 891817740988891178) (lf 51133398212635) (lf 51133398212635)) (node (lf 139105067245789) (lf 8117450179329202356244) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 828746454143238280) (lf 7600743184681767469072) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 94905178124558541550600218) (lf 9150548933142830039098) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1892547) (lf 1044946177043005514) (lf 1892547) (lf 1892547)) (node (lf 3326221) (lf 1044942872669356068) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13221568645) (lf 3227987) (lf 9002920936257845018680) (lf 13221568645)) (node (lf 12953329821) (lf 927833892416241688) (lf 12953329821) (lf 12953329821)) (node (lf 15637979273) (lf 122604674187272) (lf 15637979273) (lf 15637979273)) (node (lf 1957999) (lf 9002839845076273135624) (lf 1957999) (lf 1957999))) (node (node (lf 1206980094371930116) (lf 1080953530431176720) (lf 1098987168515063878) (lf 1206980094371930116)) (node (lf 12617859212) (lf 8264979100320919928860) (lf 12617859212) (lf 12617859212)) (node (lf 1089990970954113218) (lf 105014500835364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 16712130791) (lf 7748515293456293724172) (lf 16712130791) (lf 16712130791))) (node (node (lf 1220629) (lf 927848737836482614) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 1117024660258488432) (lf 101717107859607) (lf 101717107859607)) (node (lf 8389369947) (lf 122607895183416) (lf 8389369947) (lf 8389369947)) (node (lf 2056439) (lf 9002956945263654748180) (lf 2056439) (lf 2056439))) (node (node (lf 14698373275) (lf 783718703803252752) (lf 14698373275) (lf 14698373275)) (node (lf 12953559227) (lf 9150593972437638709312) (lf 12953559227) (lf 12953559227)) (node (lf 7852564549) (lf 7248535632) (lf 7852564549) (lf 7852564549)) (node (lf 3178789) (lf 127550597431332) (lf 3178789) (lf 3178789)))) (node (node (node (lf 11208417415) (lf 3309923) (lf 882808886426894396) (lf 11208417415)) (node (lf 160531180961796) (lf 8855256894083166552088) (lf 160531180961796) (lf 160531180961796)) (node (lf 15772278987) (lf 1004413776973873164) (lf 15772278987) (lf 15772278987)) (node (lf 7584211053) (lf 909801896888844296) (lf 7584211053) (lf 7584211053))) (node (node (lf 3154255887) (lf 1008913529116033048) (lf 9003002015344788996178) (lf 3154255887)) (node (lf 4362461201) (lf 9298140883638609985564) (lf 4362461201) (lf 4362461201)) (node (lf 761877) (lf 115461539381284) (lf 761877) (lf 761877)) (node (lf 136905775456441) (lf 765693303332306964) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 1677910023) (lf 1116998271643877440) (lf 1677910023) (lf 1677910023)) (node (lf 1405189058732695606) (lf 8855401021365870575662) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 1135030266232520860) (lf 945863680263340100) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 8658034753) (lf 93463857414180) (lf 8658034753) (lf 8658034753))) (node (node (lf 121508719730843) (lf 8855220860888101011472) (lf 121508719730843) (lf 121508719730843)) (node (lf 532543) (lf 9298167932724164952142) (lf 532543) (lf 532543)) (node (lf 15638257863) (lf 1099000919389798492) (lf 15638257863) (lf 15638257863)) (node (lf 3162419) (lf 1098969576328790054) (lf 3162419) (lf 3162419))))) (node (node (node (node (lf 155655) (lf 3506497) (lf 1098976173398556722) (lf 155655)) (node (lf 1319067) (lf 9298086833846011674640) (lf 1319067) (lf 1319067)) (node (lf 1597507) (lf 9298276037806919712880) (lf 1597507) (lf 1597507)) (node (lf 16175145189) (lf 9002641686692668473352) (lf 16175145189) (lf 16175145189))) (node (node (lf 92919001391241) (lf 3416479) (lf 8560280145480326545468) (lf 92919001391241)) (node (lf 101716168335497) (lf 8043744270026546003992) (lf 101716168335497) (lf 101716168335497)) (node (lf 100949364644900102929465358) (lf 1004400583371014164) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16846332147) (lf 9002677717688710758412) (lf 16846332147) (lf 16846332147))) (node (node (lf 5435957261) (lf 105564391891008) (lf 5435957261) (lf 5435957261)) (node (lf 133603213598867) (lf 1116992774421282870) (lf 133603213598867) (lf 133603213598867)) (node (lf 712729) (lf 105014501179430) (lf 712729) (lf 712729)) (node (lf 16846315707) (lf 828743702544842772) (lf 16846315707) (lf 16846315707))) (node (node (lf 3825410057) (lf 1080987068958376032) (lf 3825410057) (lf 3825410057)) (node (lf 136902151184553) (lf 8855446061760190873654) (lf 136902151184553) (lf 136902151184553)) (node (lf 876645) (lf 1004423676470984774) (lf 876645) (lf 876645)) (node (lf 3285391) (lf 882808885621522468) (lf 3285391) (lf 3285391)))) (node (node (node (lf 872488965) (lf 3293515) (lf 8117450199120411656248) (lf 872488965)) (node (lf 2214830105) (lf 6420169582758764707864) (lf 2214830105) (lf 2214830105)) (node (lf 12027664488512300269574) (lf 105012487913480) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 16846250187) (lf 765686708812726280) (lf 16846250187) (lf 16846250187))) (node (node (lf 11476787339) (lf 819744752043212816) (lf 945863681135755332) (lf 11476787339)) (node (lf 15772016811) (lf 963862689703706652) (lf 15772016811) (lf 15772016811)) (node (lf 1513271052884099088) (lf 945837291984273428) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 139104933028069) (lf 7231952416195958210572) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5570207763) (lf 864786790262095907) (lf 5570207763) (lf 5570207763)) (node (lf 134153036562580) (lf 1008919577503727694) (lf 134153036562580) (lf 134153036562580)) (node (lf 121510733439131) (lf 882810542271004722) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153060609606975676) (lf 891794097328144404) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 3959660571) (lf 8855121781696298680336) (lf 3959660571) (lf 3959660571)) (node (lf 7010609527555859234970) (lf 9298276008120105762874) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925283) (lf 111057922941002) (lf 1925283) (lf 1925283)) (node (lf 3293461) (lf 111056043720740) (lf 3293461) (lf 3293461)))) (node (node (node (lf 882786900221427845) (lf 3539291) (lf 101162318168120) (lf 882786900221427845)) (node (lf 15100813465) (lf 1080956279747117080) (lf 15100813465) (lf 15100813465)) (node (lf 127556637982856) (lf 860268902083624972) (lf 127556637982856) (lf 127556637982856)) (node (lf 7449731119) (lf 7748479262460251439112) (lf 7449731119) (lf 7449731119))) (node (node (lf 10537246859) (lf 1135014318145765392) (lf 1098989367538090058) (lf 10537246859)) (node (lf 3154468903) (lf 8265006121918684200988) (lf 3154468903) (lf 3154468903)) (node (lf 8929206034056095482002) (lf 105015708942372) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 16577880247) (lf 891789697402585100) (lf 16577880247) (lf 16577880247))) (node (node (lf 1946361877) (lf 878307492936286266) (lf 1946361877) (lf 1946361877)) (node (lf 135801968320663) (lf 8264961095818015064110) (lf 135801968320663) (lf 135801968320663)) (node (lf 6510321693) (lf 882810542942093372) (lf 6510321693) (lf 6510321693)) (node (lf 2023663) (lf 9003056024455457079316) (lf 2023663) (lf 2023663))) (node (node (lf 33537050976269) (lf 927833891879370768) (lf 33537050976269) (lf 33537050976269)) (node (lf 16980091067) (lf 9298276011418640646208) (lf 16980091067) (lf 16980091067)) (node (lf 15638241477) (lf 1004423677276291154) (lf 15638241477) (lf 15638241477)) (node (lf 3309861) (lf 7231952430489609371686) (lf 3309861) (lf 3309861)))) (node (node (node (lf 1122313) (lf 3228009) (lf 882808888305942588) (lf 1122313)) (node (lf 1368103) (lf 7896044216647034552344) (lf 1368103) (lf 1368103)) (node (lf 15772246155) (lf 1004418175020449804) (lf 15772246155) (lf 15772246155)) (node (lf 7584194641) (lf 1098953083654373384) (lf 7584194641) (lf 7584194641))) (node (node (lf 9731956871) (lf 1116976278525206552) (lf 1099005860212736104) (lf 9731956871)) (node (lf 167130062766096) (lf 9298239962830412316700) (lf 167130062766096) (lf 167130062766096)) (node (lf 7852499013) (lf 127556167467044) (lf 7852499013) (lf 7852499013)) (node (lf 141303956185273) (lf 891794094777729044) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 10268893331) (lf 1008919577168183374) (lf 10268893331) (lf 10268893331)) (node (lf 12953526455) (lf 9150593962542034059310) (lf 12953526455) (lf 12953526455)) (node (lf 778327) (lf 1044942872669356095) (lf 778327) (lf 778327)) (node (lf 17249050873) (lf 1098971775351734308) (lf 17249050873) (lf 17249050873))) (node (node (lf 121506840682637) (lf 8855256889685120040976) (lf 121506840682637) (lf 121506840682637)) (node (lf 1581247) (lf 8265123247394833252438) (lf 1581247) (lf 1581247)) (node (lf 16577781959) (lf 1099005860212703327) (lf 16577781959) (lf 16577781959)) (node (lf 3309875) (lf 7453367404769078444074) (lf 3309875) (lf 3309875))))) (node (node (node (node (lf 1138821) (lf 3195205) (lf 7231970454783723536440) (lf 1138821)) (node (lf 1826977) (lf 9150548910053085855760) (lf 1826977) (lf 1826977)) (node (lf 680003) (lf 1004379691844468744) (lf 680003) (lf 680003)) (node (lf 16712081641) (lf 7231790284410349322248) (lf 16712081641) (lf 16712081641))) (node (node (lf 6198790635083801870468) (lf 3383707) (lf 9003056046445689634876) (lf 6198790635083801870468)) (node (lf 101166412513416) (lf 9298122867041077215256) (lf 101166412513416) (lf 101166412513416)) (node (lf 131405532684431) (lf 860290892853379092) (lf 131405532684431) (lf 131405532684431)) (node (lf 16577880243) (lf 882782497342259212) (lf 16577880243) (lf 16577880243))) (node (node (lf 82209907356971112272592904) (lf 117660831776854) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443187379) (lf 1080966176425508922) (lf 16443187379) (lf 16443187379)) (node (lf 991329) (lf 990896932522786854) (lf 991329) (lf 991329)) (node (lf 2072701) (lf 7453331363877431509012) (lf 2072701) (lf 2072701))) (node (node (lf 101715094462601) (lf 1135039060579942512) (lf 101715094462601) (lf 101715094462601)) (node (lf 1531963) (lf 9298276005921082507318) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 122608834936902) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3178761) (lf 990895278289027108) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3457359) (lf 7453376419664914595896) (lf 1409392645)) (node (lf 2214797329) (lf 7600761203478323494936) (lf 2214797329) (lf 2214797329)) (node (lf 15503843527) (lf 945830694914506760) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930667) (lf 6936804508817045258248) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 13624500363) (lf 864780748316999696) (lf 9003002007648207601732) (lf 13624500363)) (node (lf 102816082649227) (lf 1134999475544096796) (lf 102816082649227) (lf 102816082649227)) (node (lf 7718232147) (lf 1044916484390510612) (lf 7718232147) (lf 7718232147)) (node (lf 1135043461982863588) (lf 7748461250260765179916) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 12013707411) (lf 1008913530592428078) (lf 12013707411) (lf 12013707411)) (node (lf 31339772698647) (lf 1008923975550238806) (lf 31339772698647) (lf 31339772698647)) (node (lf 9224371956933029675210) (lf 1044957721042681906) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1056863) (lf 8560199058696801173524) (lf 1056863) (lf 1056863))) (node (node (lf 10537361555) (lf 6420169578360718196752) (lf 10537361555) (lf 10537361555)) (node (lf 9224227823600260169882) (lf 8855365002464456196160) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1876069) (lf 115455096930384) (lf 1876069) (lf 1876069)) (node (lf 3440925) (lf 7248412708) (lf 3440925) (lf 3440925)))) (node (node (node (lf 4764803079) (lf 3408225) (lf 9002956965054864048184) (lf 4764803079)) (node (lf 8265006124671490523280) (lf 7084333434206809341976) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 50033081278475) (lf 1004393985764278284) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 7453367386077380771848) (lf 16175194287) (lf 16175194287))) (node (node (lf 10537279629) (lf 878301993096364056) (lf 1044950569250865232) (lf 10537279629)) (node (lf 61026049810471) (lf 8043708243428550230044) (lf 61026049810471) (lf 61026049810471)) (node (lf 679957) (lf 107758515421220) (lf 679957) (lf 679957)) (node (lf 9150697582724241866934) (lf 76973062357004) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 10537312403) (lf 1135014320964337722) (lf 10537312403) (lf 10537312403)) (node (lf 9076653869361651826838) (lf 8264979110216524578862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15101305051) (lf 909834889686761540) (lf 15101305051) (lf 15101305051)) (node (lf 1958079) (lf 91264834125860) (lf 1958079) (lf 1958079))) (node (node (lf 85837127537679366701088780) (lf 1080956279210246160) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 1581245) (lf 9150548944137946316878) (lf 1581245) (lf 1581245)) (node (lf 7449944167) (lf 1098993770618060882) (lf 7449944167) (lf 7449944167)) (node (lf 3260711) (lf 846767994779959334) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1188959098322862084) (lf 3195245) (lf 909830484191166524) (lf 1188959098322862084)) (node (lf 100617059377319) (lf 7600923333064909127704) (lf 100617059377319) (lf 100617059377319)) (node (lf 14832722117) (lf 105012756578316) (lf 14832722117) (lf 14832722117)) (node (lf 140753663541480) (lf 9003001974662858768392) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 13892706443) (lf 878301993364799516) (lf 13892706443) (lf 13892706443)) (node (lf 1466419) (lf 864786797241565230) (lf 1466419) (lf 1466419)) (node (lf 1761367) (lf 14966161444) (lf 1761367) (lf 1761367)) (node (lf 1121531563521933496) (lf 990873288056274964) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 12282159251) (lf 1135020368882270286) (lf 12282159251) (lf 12282159251)) (node (lf 106115288719529) (lf 7084387493895012302902) (lf 106115288719529) (lf 106115288719529)) (node (lf 1827031) (lf 107764958199876) (lf 1827031) (lf 1827031)) (node (lf 17249018097) (lf 1044932977064558628) (lf 17249018097) (lf 17249018097))) (node (node (lf 121508719730837) (lf 9297996761853464100880) (lf 121508719730837) (lf 121508719730837)) (node (lf 1581121) (lf 8855446079352376918102) (lf 1581121) (lf 1581121)) (node (lf 1908841) (lf 5460866824533992112136) (lf 1908841) (lf 1908841)) (node (lf 3211577) (lf 9002893906963499352106) (lf 3211577) (lf 3211577))))) (node (node (node (node (lf 1138823) (lf 3162439) (lf 8117414170323392626744) (lf 1138823)) (node (lf 1826971) (lf 9298140877041540218896) (lf 1826971) (lf 1826971)) (node (lf 1728707) (lf 122604673597448) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 9002677715489687502856) (lf 1925227) (lf 1925227))) (node (node (lf 2885787659) (lf 3539327) (lf 9002920942854914785348) (lf 2885787659)) (node (lf 1044936279962468488) (lf 8855446045267516456984) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 1071978770998018190) (lf 891817739512496148) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 9224480056519836713138) (lf 945832893064970252) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 720655664502898824) (lf 131952670957680) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12685090965) (lf 963875884648546368) (lf 12685090965) (lf 12685090965)) (node (lf 1549304248956272664) (lf 1098983323579875366) (lf 1549304248956272664) (lf 1549304248956272664)) (node (lf 68727329235005) (lf 846758101054357524) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 101715631349897) (lf 6420151563962208682000) (lf 101715631349897) (lf 101715631349897)) (node (lf 32439015923739) (lf 9150449853951027707962) (lf 32439015923739) (lf 32439015923739)) (node (lf 1876163) (lf 122609103142986) (lf 1876163) (lf 1876163)) (node (lf 3178765) (lf 909834881834975268) (lf 3178765) (lf 3178765)))) (node (node (node (lf 4630683653) (lf 3244369) (lf 909828285167910968) (lf 4630683653)) (node (lf 6509830161) (lf 783718704340123672) (lf 6509830161) (lf 6509830161)) (node (lf 8486466157489704943750) (lf 1044909887320743944) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1639371844329750628) (lf 828737103596027912) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 15944059559941) (lf 963877532305375248) (lf 990900775847329862) (lf 15944059559941)) (node (lf 12684976269) (lf 6863008536317934354460) (lf 12684976269) (lf 12684976269)) (node (lf 133605361377491) (lf 122605479493652) (lf 133605361377491) (lf 133605361377491)) (node (lf 7986896951) (lf 9002839847275296391180) (lf 7986896951) (lf 7986896951))) (node (node (lf 12013756563) (lf 1080971124630487086) (lf 12013756563) (lf 12013756563)) (node (lf 93696104730989123407757334) (lf 1080983768611553370) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9224371956382669815962) (lf 1004410481391730744) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 2105591) (lf 81371108868116) (lf 2105591) (lf 2105591))) (node (node (lf 12550627475) (lf 8043483056850111528976) (lf 12550627475) (lf 12550627475)) (node (lf 68723570860061) (lf 8855401031261475225664) (lf 68723570860061) (lf 68723570860061)) (node (lf 7047258149) (lf 127556167467088) (lf 7047258149) (lf 7047258149)) (node (lf 3359007) (lf 115455969345572) (lf 3359007) (lf 3359007)))) (node (node (node (lf 11208302727) (lf 3539297) (lf 1044936275868319800) (lf 11208302727)) (node (lf 417827) (lf 9150368770466037219352) (lf 417827) (lf 417827)) (node (lf 12175328513094792527882) (lf 882782499154460684) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911023) (lf 8560172030501967134728) (lf 16040911023) (lf 16040911023))) (node (node (lf 1155205) (lf 927848735823216664) (lf 1098999263142838352) (lf 1155205)) (node (lf 1071961176664260774) (lf 8043744272225569259548) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5570600981) (lf 111063492804644) (lf 5570600981) (lf 5570600981)) (node (lf 8121131065) (lf 9003001976861882023948) (lf 8121131065) (lf 8121131065))) (node (node (lf 10537312389) (lf 1008911880586788928) (lf 10537312389) (lf 10537312389)) (node (lf 66524816023607) (lf 9150449847353957941294) (lf 66524816023607) (lf 66524816023607)) (node (lf 14832853149) (lf 107764957970500) (lf 14832853149) (lf 14832853149)) (node (lf 8658067569) (lf 91266713174052) (lf 8658067569) (lf 8658067569))) (node (node (lf 85837127663781805736230924) (lf 6862972500923845558288) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 16980123837) (lf 9150566958536455831630) (lf 16980123837) (lf 16980123837)) (node (lf 7986798663) (lf 1044957723861254236) (lf 7986798663) (lf 7986798663)) (node (lf 3309867) (lf 9002893904764476096550) (lf 3309867) (lf 3309867)))) (node (node (node (lf 9731907719) (lf 3285391) (lf 945859281344397372) (lf 9731907719)) (node (lf 127005875314855) (lf 9150449835259330035736) (lf 127005875314855) (lf 127005875314855)) (node (lf 14765605060) (lf 1099000914021089292) (lf 14765605060) (lf 14765605060)) (node (lf 17181843688) (lf 666609713080860684) (lf 17181843688) (lf 17181843688))) (node (node (lf 7600842263877932630150) (lf 1008913529384468508) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 12550856883) (lf 1080959579355742254) (lf 12550856883) (lf 12550856883)) (node (lf 118211661586583) (lf 860280998456541222) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 7231871355800711905300) (lf 8389615707) (lf 8389615707))) (node (node (lf 14429905047) (lf 1080981569252753494) (lf 14429905047) (lf 14429905047)) (node (lf 136901614297241) (lf 7600923349557583544374) (lf 136901614297241) (lf 136901614297241)) (node (lf 106390194929471084095471648) (lf 1098986069003329604) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 17248952513) (lf 891813885987192868) (lf 17248952513) (lf 17248952513))) (node (node (lf 8117414157133615939724) (lf 8265006115321614434320) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 96718788228421268288241696) (lf 9298239994716249522262) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1621361843598311524) (lf 6936606350433440595976) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3391803) (lf 846774591849726002) (lf 3391803) (lf 3391803)))))) (node (node (node (node (node (lf 286725) (lf 3375425) (lf 9002902918560800620594) (lf 286725)) (node (lf 221207) (lf 8043708236831480463376) (lf 221207) (lf 221207)) (node (lf 9445602264933595545760) (lf 9150666044325327929434) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 16712016103) (lf 8117197971152999383048) (lf 16712016103) (lf 16712016103))) (node (node (lf 92919001325701) (lf 3219847) (lf 8117513251714218213436) (lf 92919001325701)) (node (lf 8486285992611741450374) (lf 8855364980474223640600) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1695823) (lf 860280997248581652) (lf 1695823) (lf 1695823)) (node (lf 8255332403) (lf 666609716033650700) (lf 8255332403) (lf 8255332403))) (node (node (lf 5435957263) (lf 107214598897718) (lf 5435957263) (lf 5435957263)) (node (lf 16308920467) (lf 963870387090407478) (lf 16308920467) (lf 16308920467)) (node (lf 9076798001593970114710) (lf 891817740720455718) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599003) (lf 7748461254658811691028) (lf 16980599003) (lf 16980599003))) (node (node (lf 31337759285257) (lf 1080983768276009050) (lf 31337759285257) (lf 31337759285257)) (node (lf 16711622825) (lf 8265069186607118663734) (lf 16711622825) (lf 16711622825)) (node (lf 1153045214564941984) (lf 122608834707526) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3219847) (lf 1044936275599491108) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1597587) (lf 3162443) (lf 7453367412465659838520) (lf 1597587)) (node (lf 1826959) (lf 9298239956233342550032) (lf 1826959) (lf 1826959)) (node (lf 1630279) (lf 891817738707189768) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 1044909887320260616) (lf 7181262891) (lf 7181262891))) (node (node (lf 10403029131) (lf 92369916657680) (lf 1098986069003206724) (lf 10403029131)) (node (lf 10994736881380117200906) (lf 819747501627588636) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 62128917192721) (lf 105013293219860) (lf 62128917192721) (lf 62128917192721)) (node (lf 139104933028083) (lf 6789167508031340363788) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1204243) (lf 136352529449080) (lf 1204243) (lf 1204243)) (node (lf 134153036562610) (lf 1135012670488936512) (lf 134153036562610) (lf 134153036562610)) (node (lf 104576584825608357357961242) (lf 1004423674591936554) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141304224719069) (lf 8560172037099036901396) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 828750302635278472) (lf 7895891089861657165840) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 103916399648939) (lf 9298167921729048674362) (lf 103916399648939) (lf 103916399648939)) (node (lf 1892515) (lf 1044946171204460618) (lf 1892515) (lf 1892515)) (node (lf 3457297) (lf 107759387836452) (lf 3457297) (lf 3457297)))) (node (node (node (lf 10000375941) (lf 3293529) (lf 945857082321141816) (lf 10000375941)) (node (lf 15100813469) (lf 963862689435271192) (lf 15100813469) (lf 15100813469)) (node (lf 15570878660) (lf 1098983321566609416) (lf 15570878660) (lf 15570878660)) (node (lf 7584211023) (lf 7231970428395444469768) (lf 7584211023) (lf 7584211023))) (node (node (lf 86321394720907) (lf 1080971122617221136) (lf 990902974870585418) (lf 86321394720907)) (node (lf 12617859212) (lf 8855274910680699322396) (lf 12617859212) (lf 12617859212)) (node (lf 981902380672499858) (lf 122606686879780) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 16712130775) (lf 8560172032700990390284) (lf 16712130775) (lf 16712130775))) (node (node (lf 15944596496403) (lf 1008913531129298998) (lf 15944596496403) (lf 15944596496403)) (node (lf 135802102669479) (lf 1135039058768003184) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241869853) (lf 945857083193573432) (lf 6241869853) (lf 6241869853)) (node (lf 2056431) (lf 8560280123490093989908) (lf 2056431) (lf 2056431))) (node (node (lf 8043618171440365453450) (lf 819747500822282256) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953559227) (lf 9298167925027583557696) (lf 12953559227) (lf 12953559227)) (node (lf 7852564517) (lf 14966161488) (lf 7852564517) (lf 7852564517)) (node (lf 3195173) (lf 1099005860212703268) (lf 3195173) (lf 3195173)))) (node (node (node (lf 13355901063) (lf 3342691) (lf 7748515319844572790844) (lf 13355901063)) (node (lf 160535408844834) (lf 9150404799263056248856) (lf 160535408844834) (lf 160535408844834)) (node (lf 13893197963) (lf 76972189941772) (lf 13893197963) (lf 13893197963)) (node (lf 70926084186217) (lf 990866690986868744) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 5301739535) (lf 1080953530968047640) (lf 1098993765584830546) (lf 5301739535)) (node (lf 7583834159) (lf 8855446047466539712540) (lf 7583834159) (lf 7583834159)) (node (lf 958533) (lf 122609640030244) (lf 958533) (lf 958533)) (node (lf 141303956283625) (lf 828743699055018004) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 3691192343) (lf 1116999922857476160) (lf 3691192343) (lf 3691192343)) (node (lf 1405189058262908952) (lf 9150548926545760272430) (lf 1405189058262908952) (lf 1405189058262908952)) (node (lf 1826911) (lf 1004418178778546244) (lf 1826911) (lf 1826911)) (node (lf 8657969249) (lf 990885382684229668) (lf 8657969249) (lf 8657969249))) (node (node (lf 88521223348365) (lf 9150368766067990708240) (lf 88521223348365) (lf 88521223348365)) (node (lf 516155) (lf 9150666037728258162766) (lf 516155) (lf 516155)) (node (lf 15638257831) (lf 127556167499880) (lf 15638257831) (lf 15638257831)) (node (lf 3195187) (lf 7231952432688632627242) (lf 3195187) (lf 3195187))))) (node (node (node (node (lf 155659) (lf 3522881) (lf 8560280139982768406578) (lf 155659)) (node (lf 1319063) (lf 8043744265628499492880) (lf 1319063) (lf 1319063)) (node (lf 565315) (lf 105013293342740) (lf 565315) (lf 565315)) (node (lf 16712016101) (lf 666607514057605128) (lf 16712016101) (lf 16712016101))) (node (node (lf 10268844169) (lf 3506557) (lf 990895279363031100) (lf 10268844169)) (node (lf 128105521160359) (lf 8265105198911463276568) (lf 128105521160359) (lf 128105521160359)) (node (lf 100949364644900102929432590) (lf 860288693830090772) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16443662547) (lf 747674506507878412) (lf 16443662547) (lf 16443662547))) (node (node (lf 2214731785) (lf 105564391104576) (lf 2214731785) (lf 2214731785)) (node (lf 8929061901273685835922) (lf 1135007172930797622) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 8120967255) (lf 122606687223846) (lf 8120967255) (lf 8120967255)) (node (lf 16846250203) (lf 9002839851673342902292) (lf 16846250203) (lf 16846250203))) (node (node (lf 84626873552489231146975240) (lf 1117015865977405536) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 136902151184537) (lf 9150593966940080570422) (lf 136902151184537) (lf 136902151184537)) (node (lf 876647) (lf 1044957722384859206) (lf 876647) (lf 876647)) (node (lf 3293443) (lf 891816085010481188) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1409359877) (lf 3342667) (lf 8560172056890246201400) (lf 1409359877)) (node (lf 2214830097) (lf 6715317487938654404632) (lf 2214830097) (lf 2214830097)) (node (lf 12027736546106338197510) (lf 74773166686216) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846250155) (lf 7231925392399170682888) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624270987) (lf 878301992559493136) (lf 9002956971651933814852) (lf 13624270987)) (node (lf 12550758539) (lf 1008898685977493532) (lf 12550758539) (lf 12550758539)) (node (lf 1513271053890756624) (lf 1004418175557320724) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16980582645) (lf 7305739392490930634764) (lf 16980582645) (lf 16980582645))) (node (node (lf 5570453523) (lf 864786796906020910) (lf 5570453523) (lf 5570453523)) (node (lf 1499191) (lf 1080977171541786702) (lf 1499191) (lf 1499191)) (node (lf 138003542139083) (lf 882803389875388466) (lf 138003542139083) (lf 138003542139083)) (node (lf 1153060609606779068) (lf 9002902902068126203924) (lf 1153060609606779068) (lf 1153060609606779068))) (node (node (lf 6107144219) (lf 9150269686876188377104) (lf 6107144219) (lf 6107144219)) (node (lf 9224227824150620029098) (lf 7896134310629814681664) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990851) (lf 122609103372362) (lf 1990851) (lf 1990851)) (node (lf 3424537) (lf 115454224498724) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1105927) (lf 3277149) (lf 1098979471933440056) (lf 1105927)) (node (lf 12953329809) (lf 1116985076766146584) (lf 12953329809) (lf 12953329809)) (node (lf 15570878600) (lf 1004384090159480844) (lf 15570878600) (lf 15570878600)) (node (lf 16175194347) (lf 8117414143935113560072) (lf 16175194347) (lf 16175194347))) (node (node (lf 1155211) (lf 878287699444989976) (lf 8560280153176907939914) (lf 1155211)) (node (lf 7449468971) (lf 8855301932278463594524) (lf 7449468971) (lf 7449468971)) (node (lf 761939) (lf 122607894986788) (lf 761939) (lf 761939)) (node (lf 16577781975) (lf 945832893065330700) (lf 16577781975) (lf 16577781975))) (node (node (lf 10182728842672787832836) (lf 927848738104918074) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 7010591510958326464662) (lf 8855256906177794457646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 68725987057693) (lf 1004410481660166204) (lf 68725987057693) (lf 68725987057693)) (node (lf 2023647) (lf 1098959680724369428) (lf 2023647) (lf 2023647))) (node (node (lf 51129237020685) (lf 963862688898400272) (lf 51129237020685) (lf 51129237020685)) (node (lf 12685107357) (lf 8043744299713359953998) (lf 12685107357) (lf 12685107357)) (node (lf 16443547845) (lf 1044950569250971730) (lf 16443547845) (lf 16443547845)) (node (lf 3326245) (lf 828753596270444582) (lf 3326245) (lf 3326245)))) (node (node (node (lf 13745036271623) (lf 3309929) (lf 9002893916859104002108) (lf 13745036271623)) (node (lf 10846928735012479320070) (lf 8855274908481676066840) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 129207314800843) (lf 1004423672578670604) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584161873) (lf 9002956938666584981512) (lf 7584161873) (lf 7584161873))) (node (node (lf 11745239183) (lf 1116999920173121560) (lf 11745239183) (lf 11745239183)) (node (lf 167133284139054) (lf 9298275991627431346204) (lf 167133284139054) (lf 167133284139054)) (node (lf 6241689621) (lf 127558314950692) (lf 6241689621) (lf 6241689621)) (node (lf 1153058410315284712) (lf 909808493555646484) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 10268893319) (lf 1008919579315667022) (lf 10268893319) (lf 10268893319)) (node (lf 12416639145) (lf 9298167915131978907694) (lf 12416639145) (lf 12416639145)) (node (lf 778319) (lf 1044942878508122180) (lf 778319) (lf 778319)) (node (lf 17249050865) (lf 828760191729549348) (lf 17249050865) (lf 17249050865))) (node (node (lf 121508719763613) (lf 9150404794865009737744) (lf 121508719763613) (lf 121508719763613)) (node (lf 1564859) (lf 8855419057754612645974) (lf 1564859) (lf 1564859)) (node (lf 16577781927) (lf 1099005867393450088) (lf 16577781927) (lf 16577781927)) (node (lf 3359031) (lf 882798990822244394) (lf 3359031) (lf 3359031))))) (node (node (node (node (lf 1204357) (lf 3227973) (lf 7305757431078695960632) (lf 1204357)) (node (lf 1269911) (lf 9298122862643030704144) (lf 1269911) (lf 1269911)) (node (lf 1614019) (lf 860268901815189512) (lf 1614019) (lf 1614019)) (node (lf 16175145129) (lf 7453151213295266594824) (lf 16175145129) (lf 16175145129))) (node (node (lf 1138699) (lf 3408255) (lf 891820483728162884) (lf 1138699)) (node (lf 127555698237606) (lf 8265123213309972791320) (lf 127555698237606) (lf 127555698237606)) (node (lf 1071978770998051014) (lf 882810540257738772) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 16846315731) (lf 891789696731217932) (lf 16846315731) (lf 16846315731))) (node (node (lf 79724190736521) (lf 123156577935456) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685041813) (lf 1116994973444538426) (lf 12685041813) (lf 12685041813)) (node (lf 794649) (lf 1004423674323501094) (lf 794649) (lf 794649)) (node (lf 68727732019261) (lf 846758099175309332) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 88520954912905) (lf 1135043458626453624) (lf 88520954912905) (lf 88520954912905)) (node (lf 33539064487979) (lf 8043645209526441345082) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892581) (lf 1098987168514957382) (lf 1892581) (lf 1892581)) (node (lf 3211529) (lf 1044938474622779428) (lf 3211529) (lf 3211529)))) (node (node (node (lf 2483134469) (lf 3490127) (lf 891813886658396216) (lf 2483134469)) (node (lf 4362346521) (lf 8855139800492854706200) (lf 4362346521) (lf 4362346521)) (node (lf 13893165191) (lf 1004418174752014344) (lf 13893165191) (lf 13893165191)) (node (lf 68727060930661) (lf 7231952413996934955016) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 7453250302387237781643) (lf 878307490117713936) (lf 1044942872938086468) (lf 7453250302387237781643)) (node (lf 129205167055019) (lf 7084333436405832597532) (lf 129205167055019) (lf 129205167055019)) (node (lf 7718264915) (lf 1044957719029415956) (lf 7718264915) (lf 7718264915)) (node (lf 2023543) (lf 8117396131735627300876) (lf 2023543) (lf 2023543))) (node (node (lf 14161191059) (lf 1080959575597105187) (lf 14161191059) (lf 14161191059)) (node (lf 65424767508519) (lf 1080981569588297814) (lf 65424767508519) (lf 65424767508519)) (node (lf 8191345281055680184474) (lf 1099000916571226162) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1007711) (lf 9002920916466635718676) (lf 1007711) (lf 1007711))) (node (node (lf 10537361547) (lf 6862891436130552741904) (lf 10537361547) (lf 10537361547)) (node (lf 1548349) (lf 9150512907644345892928) (lf 1548349) (lf 1548349)) (node (lf 7315726437) (lf 122609640030288) (lf 7315726437) (lf 7315726437)) (node (lf 3473693) (lf 134148203872292) (lf 3473693) (lf 3473693)))) (node (node (node (lf 4765048839) (lf 3473761) (lf 8560280143281303289912) (lf 4765048839)) (node (lf 303139) (lf 7895990173451506008088) (lf 303139) (lf 303139)) (node (lf 58829174300683) (lf 860280996711710732) (lf 58829174300683) (lf 58829174300683)) (node (lf 16040943823) (lf 882780299124572168) (lf 16040943823) (lf 16040943823))) (node (node (lf 1187981) (lf 878304192119652376) (lf 115455969345616) (lf 1187981)) (node (lf 96218744414351) (lf 8265069172313467502620) (lf 96218744414351) (lf 96218744414351)) (node (lf 6241804357) (lf 122608700391460) (lf 6241804357) (lf 6241804357)) (node (lf 2039929) (lf 1098955282677628940) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 927848738507571264) (lf 86321931657349) (lf 86321931657349)) (node (lf 9076653868811560468630) (lf 8855274920576303972398) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 139103322218715) (lf 909834883244310596) (lf 139103322218715) (lf 139103322218715)) (node (lf 9445859000902036996286) (lf 945847186716147748) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 85837127663781805736280084) (lf 1116985076229275664) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953559197) (lf 9298122896727891165262) (lf 12953559197) (lf 12953559197)) (node (lf 7986815079) (lf 1098993765584724050) (lf 7986815079) (lf 7986815079)) (node (lf 3309863) (lf 882796791798988838) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1188963496369373188) (lf 3244397) (lf 8117477222917199183932) (lf 1188963496369373188)) (node (lf 96218610196615) (lf 7896071238244798824472) (lf 96218610196615) (lf 96218610196615)) (node (lf 13624713357) (lf 76973062479884) (lf 13624713357) (lf 13624713357)) (node (lf 16175186152) (lf 1044909887589253128) (lf 16175186152) (lf 16175186152))) (node (node (lf 11745222791) (lf 878307490923020316) (lf 11745222791) (lf 11745222791)) (node (lf 11289668611578869858322) (lf 927837192024866862) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 5839151175) (lf 134153237332004) (lf 5839151175) (lf 5839151175)) (node (lf 1153058410315186360) (lf 1044916484390027284) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 14429642899) (lf 981902379597906006) (lf 14429642899) (lf 14429642899)) (node (lf 136902151184567) (lf 8855274924974350483510) (lf 136902151184567) (lf 136902151184567)) (node (lf 1827023) (lf 107759388057668) (lf 1827023) (lf 1827023)) (node (lf 17249018081) (lf 1098976173398310948) (lf 17249018081) (lf 17249018081))) (node (node (lf 6936696433977169445004) (lf 7600923328666862616592) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 4362575929) (lf 9150593984532266614870) (lf 4362575929) (lf 4362575929)) (node (lf 13282196226605860044900) (lf 630578717038575624) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3277113) (lf 909820588586516522) (lf 3277113) (lf 3277113))))) (node (node (node (node (lf 1204359) (lf 3211591) (lf 8560136028093227171896) (lf 1204359)) (node (lf 1237135) (lf 8855446040869469945872) (lf 1237135) (lf 1237135)) (node (lf 1613893) (lf 860278797419986952) (lf 1613893) (lf 1613893)) (node (lf 7449976939) (lf 828737101985251336) (lf 7449976939) (lf 7449976939))) (node (node (lf 5033271307) (lf 107215269134371) (lf 945863679390908484) (lf 5033271307)) (node (lf 127555698237576) (lf 9150593950447406153752) (lf 127555698237576) (lf 127555698237576)) (node (lf 8781650092016033906830) (lf 891794096455729172) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 2007157) (lf 990868890009763852) (lf 2007157) (lf 2007157))) (node (node (lf 79724123619464) (lf 131952670539843) (lf 79724123619464) (lf 79724123619464)) (node (lf 16443220153) (lf 981890283158061120) (lf 16443220153) (lf 16443220153)) (node (lf 1794139) (lf 1099000915765919782) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 7305793440084505690132) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 6789122479188201341064) (lf 6715299469142098378768) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 67623924949035) (lf 8265069188806141919290) (lf 67623924949035) (lf 67623924949035)) (node (lf 1876131) (lf 1004418179181199434) (lf 1876131) (lf 1876131)) (node (lf 3195149) (lf 107757508788260) (lf 3195149) (lf 3195149)))) (node (node (node (lf 4630814725) (lf 3293521) (lf 8117477220718175928376) (lf 4630814725)) (node (lf 6510092321) (lf 819747501359153176) (lf 6510092321) (lf 6510092321)) (node (lf 15637995717) (lf 1044957718224109576) (lf 15637995717) (lf 15637995717)) (node (lf 1639378441600868458) (lf 8117396129536604045320) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 1206973497100812292) (lf 981891930814890000) (lf 1098987168514834502) (lf 1206973497100812292)) (node (lf 12617859212) (lf 7084369465202851627036) (lf 12617859212) (lf 12617859212)) (node (lf 120410953375891) (lf 1098983322371915796) (lf 120410953375891) (lf 120410953375891)) (node (lf 7986798647) (lf 846753701128798220) (lf 7986798647) (lf 7986798647))) (node (node (lf 14161240211) (lf 1116999921649516590) (lf 14161240211) (lf 14161240211)) (node (lf 101717107957927) (lf 1080987067146436704) (lf 101717107957927) (lf 101717107957927)) (node (lf 1810525) (lf 1004413779926663224) (lf 1810525) (lf 1810525)) (node (lf 2105583) (lf 1098959680724140052) (lf 2105583) (lf 2105583))) (node (node (lf 14698111123) (lf 8264843985735028801552) (lf 14698111123) (lf 14698111123)) (node (lf 68723839311901) (lf 9150548936441364922432) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852630117) (lf 127550328922192) (lf 7852630117) (lf 7852630117)) (node (lf 3408159) (lf 1098993765584617508) (lf 3408159) (lf 3408159)))) (node (node (node (lf 13355786375) (lf 3162467) (lf 1098979471933669432) (lf 13355786375)) (node (lf 1368227) (lf 9297942723055982067736) (lf 1368227) (lf 1368227)) (node (lf 12175328519691862294538) (lf 1004410478438940684) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040714415) (lf 882780301003620360) (lf 16040714415) (lf 16040714415))) (node (node (lf 1286285) (lf 963859940656201752) (lf 127550597431376) (lf 1286285)) (node (lf 1071961176664260750) (lf 8265105201110486532124) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 7852417045) (lf 12818448420) (lf 7852417045) (lf 7852417045)) (node (lf 8658034745) (lf 9003056020057410568204) (lf 8658034745) (lf 8658034745))) (node (node (lf 702645114753925252) (lf 1008913531800387648) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 66524279136281) (lf 9298023799943902789678) (lf 66524279136281) (lf 66524279136281)) (node (lf 16980386013) (lf 107758515519556) (lf 16980386013) (lf 16980386013)) (node (lf 8658067553) (lf 828755793682972708) (lf 8658067553) (lf 8658067553))) (node (node (lf 86322065875085) (lf 7895990169053459496976) (lf 86322065875085) (lf 86322065875085)) (node (lf 1548445) (lf 9298140911126400680014) (lf 1548445) (lf 1548445)) (node (lf 6912794663) (lf 120953527591004) (lf 6912794663) (lf 6912794663)) (node (lf 3326251) (lf 891803991053746214) (lf 3326251) (lf 3326251)))) (node (node (node (lf 92919001325703) (lf 3482023) (lf 990895278289190972) (lf 92919001325703)) (node (lf 100617059360903) (lf 9298023787849274884120) (lf 100617059360903) (lf 100617059360903)) (node (lf 120959836651660) (lf 105013292859412) (lf 120959836651660) (lf 120959836651660)) (node (lf 1990771) (lf 6789068428839538032652) (lf 1990771) (lf 1990771))) (node (node (lf 1187857) (lf 1116999920441557020) (lf 1187857) (lf 1187857)) (node (lf 12282388627) (lf 1116988376374771758) (lf 12282388627) (lf 12282388627)) (node (lf 1108007568553951430) (lf 860285396503117862) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 8389615675) (lf 7231952420594004721684) (lf 8389615675) (lf 8389615675))) (node (node (lf 7896026202252887867526) (lf 1117010368419266646) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 12953526441) (lf 8265006136212335362102) (lf 12953526441) (lf 12953526441)) (node (lf 141302345474209) (lf 1099000917779185732) (lf 141302345474209) (lf 141302345474209)) (node (lf 17248821441) (lf 909828284765110308) (lf 17248821441) (lf 17248821441))) (node (node (lf 8117414155484147122316) (lf 8855301925681393827856) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115557171361) (lf 9298276023513268551766) (lf 106115557171361) (lf 106115557171361)) (node (lf 1621361844068098150) (lf 7231754255613330292744) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3506491) (lf 882803388868755506) (lf 3506491) (lf 3506491)))))))
set_option maxRecDepth 524288 in
private def p33621 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x97c144428584be0a12145c25f0515131e20e84c68507097c14145078aea141a282c5750a09140e2ba8502869f0fc41a7435387e20d4a882c0f322090c3e131830e8577098415d443d883210f2265c41d099513fe2ba84fe8a0315d4280440587da1012203c3ed080d100e1f68402a43b194c884453d8ae614f229cc5730a7114de2b985368a7715cc29d45838ae2160a2c0c5710b01161e2b88586a42f106490e51d586fa485a8a5c41d23a9209e2ba882691070fc48a5463f84be18fa3d7c8830f5d1efe3df820aa44f04dc89691af22e51fc644187f0a44b195433a522385520eb2910c2450811487e12681a68df3017437c521d80d217c421e521b81ee03cc01452198b4a0084143521787e21b240b88352a42b1944339521389a613ac2738f2289931074264521189d6139c77e520f82e647c2906c2310772482e0d681d6a41308cc42e81d70f7720443dd520783661c042598526a40b0adc1d752038a2a142c59a52018a3214542858a8e8ca3194432785b2a3ff0fc40b8834ea3fb47f4521835d147d47f61b0835f160947ee2f3861aa3f301740218094a3ef049440951f59e56135485744c98d361322586cb0d149d47ce3b7872ca3e315d436784390a0947be12681a28993050426451ed94fa0ee453851eb883618c42d945858ae209343b8858487630fbc1d851e9841a085c0cf51e7849a16128f2c625013a165415288670fbf20143ef4b0d964a0d6c5864c039526300c2598bf6a3c704dc26551e18036008404a51df8086057c8eec01f0129476e26784e11f4147661878029056a07041d951d780ba0a228eac5730aea13128e9c5ef0bd61d5a8e8c2a9075d0be612e82f8a39f09040cf51cd85d22d728e5c41d026e13228e4c709076145b63b7916ca38f1074264479b90a21e6a8e2c25f0bce0a128e1c3ed04960f6420343b387de0eca8e0c3ef0e120eca8dfc24301a60482170c3f305c146f61f68245080546ee16e91b98cba19642d945898ef616228dbc18d031239fa205c77f081546d608681111bf546ce3a2873b0ded46c63ae8720a35f05cc28151ad841a085c0d0481990a220628d5c20d042e069a3d6c8510f59442e2f8910aa3530fb43bf8253080d469e3bf8586a34b1dcc39751a38efe094c20451a181de04828cfc773081146763b083fca33715a43b384a70af9466620785c10841465e0188268a24b16fc89251958b86189412d809d04d60a9489587c4a32719b472b5191a2ee1db43ab518f883215dc2ba843ca3131dfc8c4518d831a062477f518b8dca1bb43ab47e581460a92092c8850fc9047e0928211023d46262b882530b11461e8c385c70b8642ea8c3cfa70b7e3ea20d4c1a9214a171487141a98b7e170485341a5834a083c0d444cd82821332039c033084201cc8c2c7971029460e0198420a2e7106403180fb0879343e20c857722e6343a8c0c33f22150c2e014910f06160d4a8bfc5690afa07548bec8550f6722343d9517b849645e60b981a6a2ef1c1438185b2850f097c143510b84be442a8bac3ed08151cce2bb80fb0e65126e20c82e1093645ce034843ca2e3203442cc85b10b145be1f7871122db193c3ab42018ae60fbc389875683ff07fc1068200a2d7177c02b8430a2d309a48b3c07522cb1f1c3cbc8870f2d458e32a86788df301a422646f58df21cf437a516190ee1f228afc7190c814576016810b017d099e12b826684d7095c135515b8cd24566311863ca2af189431e51558e3616328a9c241034545462108641229f205c43bc88110ed453633585faa2971b4c0be8352a293042405f426b806e09aa8a3c66b0c7945160cb81910451450e2e3826a904f1b4c0be85028f571f2c43e87aa8f3b209c442879ca2831b8c3738756a27f073c062513d8ca619e289dc211041e0b843a683548cfb195417046438ae2162231fc5e7051e0d1403282888b1b190c2c6863e8cef19dc39f867ca273188c32051378e220eba89ac58f0bf544ce0038005226544b6099813104511f4689687d08e67197c24d42df87e60b7a398c7310e761cca88fc0090006447a899c68305f144c62bb849aa2331f5c412c85110491f6688c87d8903b221441347858f0a2072897c0070002176c138512d910a21a27b1c6250c463d8a895c8850fb144a640f8828a24f001c00186250549449638d8640a24705cc11451218e3642727f6c6250c463fb2435c00900021fae2ec842e8f0f1e1c435478d8f1a1faa40fc787103d447e311845c908b20ac4408844a23b00c40168e9aa23719044139119910a21ca3e9c8870fa50b6e1f982da905b10fc76647918f2220b23edc7d3110e1f6a88bceeb1ef60c747c65115910a1f42889c8570f4f21fc3d3511182ee05ec014510f82f205d4014510d82de05b4014440987da1022885c069051144262b984630935441e3fd8895111144163a1873f05560b7a549c5170a2a142454951038cde19b482e5101841e085c0fe426984ae09a287fc7430e7606e41d848ab9156258c45b893d85d224ca455c8ab127a0b9446349dd85ce0bac4ee50fd8cda19bc84948ab85ce0bac45550fb80c2019411450f985ce0bac4f34c03980614542858bec9807300c2848bf0a1ef13442708f40a1eb43cc87a802d006239f287ad0f31c1e00dc6fa50f3805e00d401d8df6a1e316c42d78083011600a2877c23f07f9) (ReplayFast.packedGroup 6 0x129c2528be2941728842508a0aa5ff197c07d849ca5fb110421f8298a5f7110497cc43f053d4bde3fe8808a58b4b1421052f58ff60e92979c0f704fe0b82974c65f25d14b6616d821f06ad215e96c81d6906b20d442b52f182fa1412977c1730a094bb690d82e0a5d7107420d8536a5d303ec17052e788d6070c29d52e388c64b8a972c1bf04514b8e39d873f0a764b8610c9130a5bf0dd48ba92dd8e7a1cfc96552db9122076296cc7b90ffd497e0d686ff24be076296bc8910e41499e93381d8a5ab0aac16f52d382e646ea968c3e70ff61e4c1d1816105ea0d4a967c2190a754b363c38860a59309d416e82db0e9a4b22965c27505c24b2610f83548f170f1c3c547b781f61eda40dc0bf0f4a206a963c81b08411f763c787dca58b17f43c38814a5871d2c39752c18866127294fc3ef253d4afe021920700514af62198496a577481c04a52b9886e126295bc7b303b14ad60b881a2a56706ec2ac81fca56307141d852af829a0752956c7b910194aae3bd9162a5531dbc8b1478ba5160aa4204820d04224a220b2c74724d1058e0b2816305f21e343c55287835a0ef494352a7849e467a419c84b10654a9639e87450e5d4a8e3d2887aa5431b2c3ab529f8e1a0ec434ac6950ead4a763be8408a53717f494cc7870f8d4a5e0b3833ca52b1cfc17052938e220eca8e0c2a924d208648e05291835a0ee40ec528f845e4a3408dc3bd02354a362a7875f0af94a2e154873b0e7e0ecc10c9268a51349a43a383b2a50f1bfc1d251238aea448a942c77b244d4a0e391928190fa202293fc15702a200a2925c1bb249549f63c38874a4f709b414c52798ee2157c91b527784d21f3c40d5275855a18ca939d10f06a949c6389853c8c97092c1c5917481a3034406480288493443c1a7411b8dfe06b41f3854f0ebe08cc2b4885310aa1fec3d9887d074a0e8c0eb81d90e461c848b6809d0c4a1a0c095863d10e644ac092885f054a0be435f864b10c502360468249023549be0b88352a4db1c340de830d076949ae077926985520b7a933c8490f6149963d987bea4c7185c33b526188e6120292fc72311231eec448525d85760b0a92dc2a10585496607791bea4af084410f81a0a4ab05c41aa525380ba0a1a928c5e7050d493e2af8586a49b191c246524b88c614ea924c5c32452491e8b08640a47308cc91c524588c61cca913c247244d490e2319241838a1c4c29d523f8866126291ec14d03ad1ea63d4880ca47703bc16f5239a33645f40ec5171a2e215f291bc2510b0d48d60d786fd0966149a919c555098948c632a82de8f6f197c16f47a78f4e1eda917c6fd0a4d48b610f81a688170fb4205522b849a190a913c5610b0d1f7e3ef87c2a44709148ba520780b2016c11452058416219a8fac6530939479600e8094a3b310fc28251d18ca619ca8ddc4330a09469e170867d0cba186a8cec65505b9460e400885ca2ff195415e82dca2db1c842df8722a2d30fcc913515f84c6476224dc3f30935454612d91e486170fc4185440f881e4542601d2011805450e1f991baa27f08cc8bf4073881e01ca89dc03122d143be90991f49a1f00d489f4b0d8b7e457a44ec3ef2445226e2b5920691330fcc90247058e0a45b244bc3f323a122568fe8b0c911b15c48d3488b87ca4672443c5751a1d221620791828fcb189c3f248818efa19e243fc21322751fae20887ea90b700ec8a148518b8e09a241bc5bd04d10bde12e82f684cb095c13242a384b60a8a153c25b054d0a9612d82a488c3104c230457d8ad215f2215c411085510c62088430867b0fa419e427384b209ca138c25904e109be12c826e88bb104c22e43a187ce0e8217dc25d05f520461f290ee87fb0f941fe4421881e1082216c411085910be208842e8977105425d448d8ade12323dec8110f79203e408880e90032044400420b90b6082a3dcc85b0f71201642d88368f53216c3d44011900a00423e7c8050f9d1e9640287a48f1f21443c7484790a2211a41fc851107d1e8e42887a2906b21fc41a487d911a222a425c88d10951ff644687fc90c722544314793912a1e4a424c895109120c644a88308ff722543fd47ef912a1fba427c87d109d200e43e88028fef21f43fb483d910220f2415c88110551f8e44087e28f4322043d0483b910e20ea3fac8870fe91f8644387e090bf221442f4783910a1e0a421c88510851ce644e87389127225c39c486791361ce2432c8990e71218e44987388b2b218c2ca486190c2165242fc85f0b291f0e43385948f8321942ca420b8f82082a3dec7c304151e4e3de820a80231e4c008478f8f1e00423c5c78b00211e263c480108f071e0c00843a387ce0e8a1d2c3e7074914a62b585288a4f15ac293448b8ade122a248c56f0921123e2b7848e88b7104c22d445f8826117a22cc41308b143de27490f68b1315c42c4440b84a6102a8f3c57123cd475e12f91d6a35f15d48d751eb84c247aa8e4c3ef2391478e20e91e2a3870e048e151818be246028cdc23d2335468612791a0899b1a6c26652298b8609aa8b5c41122d519f61f9867ca26f0fbc89b42dd87e60b72171c3f305c5127e2bb849e8a6b15cc29a4473883611ca24cc5770931125e2bb8496893b15dc24e435187e20d421aac3f106a90d5e1f88356898b107426243b587de0ed21d7c3ef075d0eb61f783ac8513)) (q (ReplayFast.packedGroup 6 0xb026a0d37f0b520c5c6a08c5b1b020b026a0c31b26d235026d2c35d06c2294a6c8c2cd05dd36061f783f32235350627384d11ba934962de82670f8e1e1c63a4cd984ce315e8b0863c9867315c4384c278c7a305e43d87cf04d107366138c33182e16f40e68c1f19b209a46a087c910ee4d8431286231a4a34546c04d41982e176466c8c27186616f413487c70f0e4532694c5d919bb19a42fd4cd9839a307c6c88c271866305c2de82690f8e1e1c6e18c758bb2318e33785fa98af1f3c1334c27982e30cc2de8267186600dc01f8c170f9221dc6318c2718ae31d2631cc33182e16f46ba91470c4a188c9c04c278f8e1e1c3e28785182e30cc0e68031184e16f423b914d039a305c6198031184e000460f8d911b8636ac244842e982f30cc60b8de70b86336413387c910ee318c31e4cd98c4a188c6948d151b4930ce60b8ced19e230cc312862319b930ce0e68cf1183e33646198cde98af4d84312862318ad340e244911f225221aa631c66d1b791e7e3cf879700e9315e62b8d1518c517e633585f8993b16dc8a64c418bb217ea619c5b70bb219a42fd8c2da4fa18f2504c67b024219bc0868a0898470ba41758a54982f073460f822104260fc41f991c505220a3c9c2819f182e08843aa82250e86084c3a886170c32141424e8cdf0246190c9008a0a982f4e140e683f107e6179c145804f238a0a3c1488c3304ca1f34611879b182e34446474c23839a4e141f883f3238a30b461185c3052230cc2f3828b009e1f34620879b2535308e1f883f3238a0a3c1488c231a82311e8b29344985b0fc40e683f3238a0a449c28c33185a09a2619c03b1a06305a616cc2d270a07341f883f30bce0a2c00f91c50522307c1108751193a305c623850509aa30cc653c68f238d32760e693850f9a1e6c6a083f107e6340c2f3828b009e307c9bb8c9d0222329a6a0c3f107e6471468185e70516013c1478d4100e930b60e683f107e6179c145804f238a0a3c616803104d21f343cd807500ee06346a04c2d87e207341f991c505220a3c61186dd0e861d4434f86f3183e1d541128743042612740918643185a185c50553878e32103a9c2c3f1039a0fcc8e2828f0442084c14885e70516004c0d3801f270a037c0af538587e207341f991c50522084c14782210bce0a2c00981a7003e0b241ef815e99bb332468a8cdca70716a415d53819a4234546aa4d418222350264ec07500f601540c38c9ca6eb01549ba537f87de0fc49bec135061d4dee0f9815ea6f3015403b53778076061c9965375821201d29b8c68f23954a6e0c38076a23702a415d4d1d813a02fa613cc1f07e20fcc2e985d9051601746134d1b8b420a2a68ac3ef07e6343631880b50575342601888369a0f4a642fd4d03806200bc63f4d018b7a4a6c41b4cfd8a26146c5084cc5942a26bc2888a20990715bc074820a98a7267c1ae89a2983f0fc41f98b0d8be201a414541cd998a346c2e18cfd039a446c9b88d03198a2c3401b8c531a3633f423b8d090062307c0018d0d08ba12242208d06961b346c9b88d03198a2c3462984771a1207342e1826922c244e20e6d3751a2a073464187191a012c3667e8cc50b864dd468a81cd190648a43e488770c822c34680c71f1a020c8c68e53759a1a33149b88d0308ea11ec68d8d0918a6170c67e80372452027c9b9c7c50f9a1f2440e87a310ee117405f84a50c794dc6662936d8b924d7601f935c9a23063403b4cff8bb210aa3d6c6690c7907360e684eb1a3907369b88cff26e6331401d936d0f9a1eb40a787a30e861d4427484d51a06344423d85cf0d1e314c0e68d01063e1ca435a86f7088a307c23a8d091a1a027c8ae5373998a00ec0a684e509d23454681936d08f61f3462984750f46342404f80c2a6db331401d936d04d14dc62728d14a6df2d2c1af8a54a6db170c68d41fb83ee11ec0fd536b8d1e1ad267fc12d0256344467f936987de0fc49b3c1410d360c3a9afc0b924b533f6312935f19f94d9643b863a8f431e8405f536397920d7c5c053618b6e451a9afc3ef07e6187431182bb016a34223d0c7a10f914d7613487cd103210829adc7c70f0e1f2443b85bd0cd64d5a9acc66b04ce1f243e388770f0e4d5e31e93558b1e17e29a9c5d900aa10c29a8c22104264d3e04981a6a69b1a3c8f1534b87ce1bfc43147ef8fde201a9a4c26104be0b7234cc4c10a0d1a5634c86948e471bfc3915347860e050c3478328a5ab00a490d92d4a68b00ec13252378ef648da9a1c2df05c20ab413c85b2a6831cf4282533f8e7e190a99ec2510b114cee0b981a0a6731cf499bc74d0ce94cd605780a509014cce06a824303f94cc61258402a65f00c42e3932d80ee4cae8b28268a6531ddc37940ed81d603b401453258eee4c92927c24d0ee2493a446c1ad0dfe0e8a129c25311194c9e3688356a64b091c2c3532384a2190a990c3db08114c761c6931ca63f153c0ec47c38f9e1f0a98ec77922e9497e1de925ea6370f542015319a21e00a417f8352a62f0f54204531581ae468219ec35f02ce1aec19e5313a626417436e90eca6271b64370905ea62306b41de86ff25e94c3e1f386ff0c8e218a986c17d0a0d4c2e09f813b04514c269378171062e068a983c3d9254d4c1637e854523614c0e0dd930188d214ea5f3c73b0cf1282e5058c09144a128c5f34a0b9416) (ReplayFast.packedGroup 6 0x148c9024c958aea15dc68f92171b3131ce2ba85770bb6176461fcd17242e3632601c03901861e949634a978172120a26bc5bd04d501ce6e084d71ac6374403984cf1bb901ce03984d7266e35cc6b18dd1030215d42bb847b18e611d46d48a9703921e446c792170882346461f8053005a042c3cf8c948f2313dc2448790952f15c42ba85730aca1abc60147918ae215d42bb851717a110be02b85df085d1e262ba8573098e452c00f85a3231d135e6f7938109d632da214c82b18a101ce03993371ae501ce0398dd1152e4dfa039cd4d196e135c6d485750ae6131c8a5801f0b46463c6c78073270a2a5c6f78deb09ae36a46288c7308f64da2039c5730aea131c00f914b0b46463c6c78a971bde353465b8417099a34d4095868304ba37ac2df84d71b52188c20980730f2220ac3e084f10852377423d8c73013e00d43c44a97952e4c32677c03126564de254bca9700e6088c10a84f71b1e1f4e22081a10642069a23fc0b908fd135e2ba857309ae37442bb87d308e6008c26347d389ae37442d4914a89af01cc2bb857309ae31cc23b80ab08e616842ba85770fa644a2207c5c1081d135e9c780b919de0b1c54b84d5196e056401b8deb0b864e3c69584d727231e8c3e68268a71f15cc2bb938d816a18c423944d7806e347426b8d73271a30fc0858dc0a71b01cc27b84411b1d135e2b8857309ae136c6ee8def27171ca42b25389863e068a9c2c4891b814dce085848913492a5e9b9930d00e612cc2b885730a122a5a9b9c7410e9e4dcc3778cb7270a35346e853858ae215d42b98c02a70335346e8937f89a637ba9b9c4eb1bdd4da62788ddca53715d42b98d14a25313dc6c74073a2521d4c3a0867300e549f60ac856480e737042b885750aee491c0398bd117ea129406b8a10a48f15d42bb927d25362f4c92384a314254d562b885750aee2a0454784a115214cde9aa9337196d4d566a684d11ba14cde27984dd1bde4c366b18dd0a48f089c10a9246a537089c2ba82150aee12842539247140949f611385710aea08542bb8bd117ea12945089247811e0472039cdc10aea15dc2bd8ddd08f611e46f58d731b52170492384a1094e281404780730895491e2ba857717a6128c2448a131b1e023c039d217187e34640298072a39315c42ba85730aee2fb45f784a1179d45363a987410cf544a63a987410cf615dc2ba8a810ae22a3c54884a11b81379e01681091b034cac03d4d6f859a09c26a6c5750ae635326b1c68f2295353609b84c69a2b10742664c5598c2485c62a4cfd8e2607141d94cf7877e0ef45354cf184960e3c8ba4ced84be0a5a1e6c3cd239133a63ba86f699cb1b842fe4cc599fa331266fc05704e131362f38c4c99a3027c311937299931dd499b86ee997f1c1c29a4cb98b6e34a464bd29904d1325608580c4991f4d5431d4c8b85860b241e482ba990f027c05f4c7f837614f2628c09f18a1316e2ec8055085d3146311845c989b0cfc1444c118bb217f255ec6b30e59294e369930c8fa710f402f84508e9700dc0188dfe8d0f0abc0e083ac8d0b1f4c3e343978a56478a137c1a10526068a0e5c1cb04de0e5a2fcc5c70d0609a417c83e3824a1f121cbcc5b1a820e5c69643c38e9634821cbc2bd1a42325c0e6822104260fc41f984eb1af60c7c69c81a30662062c1668a5284df072c1b28d4104de13a4626426f84de13a464542f7a48e09a2137c2f709d209bc2738cbe84df172401f81cd063e09a46478cb90f8a0cc431282cd2256445413782a485ef0af42748c8685ab172401f82688397072c6a684e91929072e1b281cb26da316a0e5c3651a824db40e542a386620d9a0e5cc97007634b40e683250656072c6ba85c304d21f143e3912b0f0e0a8c6908d810b3216a435a86d70dd635bc2ed85f8854707341cb8625059a0a8a0e5cc970e2a35d401d8c110b8609a43e287cb0f9244ac092880310ee072c6768d2085a7062403b41cb825607341f183970c4a0a8c15382fb07820f0c17b863b05aa0b4c05086850d0e1da40e5833924091fa63e688190fcf172401f842086cb35046698365199a13a463f832115791d2e16681cc86cb31441b28de706462af21b2c7e919960734198835907de0fc41f68cd1064a0c9c1b28ce5083a04dc34784cb0e96358c664474b808e0d640e6826d0e96086c1f883ed04c23454054853b005207cc1fb815f160a01fc14a4365839a0cc4344812f05f21f9c3fa83f706c91fa636b8de71996073419887e9157b139c67b47e999e2337c6728689025e135c17c8ce90fd207cc43b91290646334455e8397199236045bdc5990b521ad255ec3ef07e20fb45ba8b7b077e2af2894c5c10e2a44a466486250c8144a62e08ced9b0218743204cdf99e21d2c3a1821b026e1a3c2658cdf19d214ec68a8cc919da0c8c3974ced87de0fc41918cd10e3e0e5c5bd4cdf8d1e04dc2658cf107de1d543a183f1064633442ad8cdf0d6a16642e58d8119da19cc6648669072e2dda6f3c4e918fd358e1cb83f716e935069b48d4119a633946f38cf70636358a6f3cd4119a64da426d8ce49bab44541384d6389ba31fa6a0d3691a8217242e38d631af60c6c26a8c969a834d746a04dc3a29e18f26dec053265909be005826e9a83350462d8c971b7a34846c08d750c3a33646aec66d1ab936f69b48d630542137c6bd8dab8632))) (q (q (ReplayFast.packedGroup 6 0x27431282a49b8f16c42d79111005210ec2824dc188ce03d424c4daf8da64bc26d4c5e10bc61d5a6cec245264136561548cfc9b1f02a405282de906b15f441a848e9b1306ec29c4d87848e160a6c1c74d0e8e1a7432841f9842e083c0fc46298c5211ca6bcc7550e9a15d40bd85051ae7018c1144d2b84f60d5268cc0e90c9a124268bce2d1c0a39ac8ca8e249a27176c13848e18aee03c411448df91be23842d94d07846208ec11b899899e308fc11b8a9e996715a42b68bf695272a4c54f8a930a1a2fda32bc6570b6532862aa846325c6161c10682110a761d1c8984c8d81ce1294323848e98c71a4435a4c5b8eda1bba62ac57325c930a63bc8cf0984309440904a0589aa13ac2748d7f1ac6359a42fcc4f09aa13ac6368d6318f91f060d785f48f2328142508a128beb08cc0ec452184624a4225ac35d06b62a7a22bc68305f1002622b8d630bea14843e0800908ae12d42fa84f710be05140038c6f229a11d46328c690f22491c9aa485f8bea105420947c1899e115c6b185f50a4331b420a800688af12d46b1800908f611dc3a987410aea15dc2fa867308ae36ec6e68da31bc21336334848909ee2f4a22bc7530e8217d433985710aee133465084cf1b3e115c6db44cd899e1d4c3a085f50ce615c42b98dd3191a36da25ac009084e17d422344578af619a42448be0882b13a422b8d63082a13546b34457896a00ec20a8145001214942ba85730aee13a46828d7f09be359c20e84cd098e452c69881270046168c33f85a908e6356422b8c250652218419785f888af16f412b841100aa09a43e287850f06217c22b8c5a896b105425a84e909d635fa25ac4b5082a358c2748d66896b105426e8cd6882b002420a847b08ea12d427584d50f82358c29047c18b7a31b46cf8db71b1e374a290cdb318fa36a46f944b589aa339c2758d6319f5105620a8d6309ca13ac6f2441589ca13546e64009801215d42bb87c08013318c2fa84130aea15dc6a68c291a0e485c00484d11aa500262fa800718aa104c6a68c290aee15d42de8d07242e10546598c210062095c292841f08ee00246ca8d83229a14846c386232392337425a92cc9a0f17d42098d4d1852001c62a8d0709a23412683c47b099e345a004cd531b1a11ec23a8c551b063654004826898c713ac26a8c62996732cc6c38cb319b619bc29285bd1a0e099a663c03b191132ce2bb8575242e110468285f5196613a42094cb38aee15d490b84411a0a35342688c28992b1f141334c898b7a325c2ca4c7382220bc2631cc951ac630a2292c5d90bb631cc64a8d6318c630a4268852498e717642ed85f509a613ac6148d4d0825318e2ec85db0bea358c61484d5099e001c639847b18a930a62ba85771a26485c6c44c218aea15dc6149217184131562ba857718a9218614691d68d0344543ca4413882632f22cac5bd18c5104e0398c810b7a001c6278c89198e330c2098ca508ee11e464d8cb3007e4e1a209cc8104ae331c03985bd1956322468c8cc30d02104c43087870cd216542fb4c898c461894652938f1911331e6638d63195d331e6408007189e01cc3a987410ae215cc31c8c9b08f632cc23b8ca50a4219cc6558c8d8cd215ec60046398b7a4d722cac59510ee1a8c31c46818aea15cc3408683195e34546464cb790d217da650cdaf0a42374a54bc10d1a3912e6029913a896f341c1344007800e4e3c12cc0b90585001e0398a97000e00dc26b87cd0f4609646d7809f017e04346e3425980e616f401b84d70f8e1e1c3358009196e17ea004c623013e35ca003c259198e01cc3a987410cea00b401c8d4d017232840038d9f1ace30dc2208d891a0636da003c4b90b6e00e40048003000e35642928623228e21cc40e885f096e117a25ccd9d042a089c05c81210b6e00b400085710aea188c6958c310cd611048a38d870bb213dc25c8bf49a5719a408685750ae634aa650cd4d1b5e374c6bc8c450882371c6ca8ca109ee491a67ac489085d331e67a87530e8219d403982591a9a331c6cf8d9d8cd602e41138575042a15cc6ce8121021a34aa663cd4d198d36a62db8dcb192a363e8ad8d1f891221cc40e8c50998f01cc2db87530e82338c339915b1a3e331c4398879103a206462884210912335c2208cda9ae715c42b987cd0f921e8c43b80c30c8234d60e487150ac934ae50d84b31425347e04f85b722b64a8c8ae4cc78b6e15c42ba8c2b186e30c404f86230cd2456c4398879103a1e8c628845f190e128c2598bf4994335346e985750aee11046ca8791091213dc5404c8583ea15c42b9938a94130cc468247c1998e485c66d4259994a09646558489195602e40398753044e1d0410a8577141112e643988750f0a1e1c218850f0bed096665280731942347c3e08c9b197a15dc2ba9217190a110460d8053005a1e246578259013e104c68c85b70c4612e44348cdd195512e63c184b910bd1f066528d1f0aee15d46509217190a096420980731a3216ec01c8421103232f431187c10cfe452c25b8cae9a3f328468f8c9b0882306c05c80730ea6089c3a082150ae632ac08e8cbd0ce6042c3348a1a9a3f01cc04f85bb00721084409881d08be188c65e4d198aea15dc2ed85d9190a485c6504d0b986e11046c44cb78aea15dc2ed85d91a16485c6c145258aea15dc2ed85d91a0a485c6a945238a4a) (ReplayFast.packedGroup 6 0x185c1bf85ac94d70b0420480a9041a52022d6c74d14d6509c0c0829329121d543a98255019e0374a3c8449086610ec2d6802901fa44449858502a8f31d3421f84770a0a505c10f84990b5929ae1498a6a96cf14445b353b78a36144c5b14cc583023312535c18106fe29ac30b93b694d751e414c8069089d28be519835d145d2986535835d14c1522604894668d0f0f2417e8686a8eb0f7c1645311a622201aa39c76907f951a61a9828d06ad5196058947a8cc319b487445ad8b4e16b43304bc78eca0ff25cccacd17320ef45e35463826e057a9dcd3b928c6519454e54638a36144c5fa53b7a8d24edca31947328cb143c54853b7a8d251949db9474a8d351a4a3194730a1e29dc1738a56a8c7146c2899462a8d35194a3a851128d1521e2f4843ca90b420c33590809cef39dc337866b1cd539de734866d1ced520e0788498a9031d1c15e83b128f52996532835d14f54d8e5c89362a2cf00c48b38264a8ff0194a2f433d97860cf45c6547d9a564c62a3dc62b057551d6a3a8aa0a8f30a6414f836f28bd51de5e58acf077a2e6aa3aca7d05ce2972a39ca9d14f20b9c52c547187c21aac8f9546f9a560c2aa0bd427282d50fe107943ea8db0984161546b8b863602a34cb6705ce2efaa31d46316c5519e06b811ea77f08cc9df51858b824612a2fc7550e8e1d4c39f945ea8cb30245e282e716d9518e5fa82e71775518605380a50451517e8e9828aa8974434a258028a8bb25a44ab895911ee25343ad86a30ade1ae4a1d545b842e0d4aa2cc17d284a0d5aa2bc02302bd510e1079442a8ab441c391545386fe1012a28c20f06a5513e1af836117014cae3a3873f0e590f2e1e5830526554b66130825f04c64b62a26c8051019512e0a9819ea83b0dc4a0e5449897a1a72a23c5550a7151161078502a5630c14958417986a60d440bc8286a887087c0905441841a10220ebc55103ad50fe10f8122a87b097c1318350a8774d2c37f83bd28732224390484b8ada472437e884b112550de2f0861aa86b22341de81ad10ad195e32d8656a8670c141d84f439e86134479454318eaa1d4c896815ea85f0e1c3549328a85b0dfc205542b84ee01aaa14c04702bd509e20e841909fd5096131841d0d3616ca96fc37525be21fe13a887ea847186437b542186fe45d21ecc37f07b21012a0fc30106a55076180926ea8371cfc3a686a906e61bcaa0cc26104be4c82a0bd1110a09505617a869ca82709342c45411870a0a7aa07c6a30e4150361c2940b81260a7aa04c0fd0451501e11989b8a80b156c29d5403811e047a9f3c50527ce13fa448c6fd035e075e390889103ad50061368296a7ff183433b53fd85fa220a9fdc17d06ad4fe639f874d0ddd4826904857c960f059c0b48b06a7ef09d414b53f5847208d44e953f38a222ce29f8c30f06514fbe02f84988faf1f5c66f53ed9b5e0e4a9f5c5550b014fa6106853897230d841ad8b90a7cf05dc26553e586de0a5a1e6c2fd079a085c1ab53e38a7614d40df91c6a2e31dac8b88810a7c3176468053d5a7aa31026c0c0311b014f7e887835327bb04f411453db8e3e1c6c82d53d9838a06f426553d78062342402a9166a7ab21a49e9d11519bd4f460be8354a79f1a1466f4dd59baa1f129e6c37f053d4f2e3118cd8a6cb4d943e453c98c4a18f4893c87310f644ac3e7912704d1444e889811499bf177c66f53c7841e14129e2c20f0c854f0e3f087c704d14f0611883bf11154e4642588089a3b00dc9c88d1c8407090c09041dd806e4e4406041db83b6080c0ee53bf8a9e451c8be81dca77b485c8b982daa777000421053b998122a849dbc51117f52c2e591835d16154ed605a8472a76714fc24253b193aa27349d7c4a113a5440e881904d0cd6412a9d6c06505114eae5268b2306b62c2a9d4ca4d168a144c59b53a7949a145c59f53a58ab61caa9d1d39d1542145c60453a194fa145c5e2539f80d20a1a1a2c06506891f463e885fa867b1d9411b833c976b2ed42518bc2a73b146428a8a9ca737438433590e2a73319ac8525397a72e19bc3368f4aa72f3cf43358f3aa72b1aec0b39204a72718fc114538780ba016c1ab53859d36042471253819ba23a6a9bfd10b08911f6e3ed82708faf1f5c412916a868b0d1414447ef8a2645aa19ec33d0fde0ff29a1cf890cd63e1a711c02f1c454c7e98f93431f894c7e335931ea6d3093c8ba40c58f46321a060c0c5000603029a1c66d1f6546160199184a66f04447c9518580ea4614442532b83720ec2990c0ef05b54c7e3378fb4a61b0b6433053098b1e4d82981c5db0bf621a44379115103244bc21052f18d0604ac17d52e58bb617ea96ac12b08ad2af63a3873f157906d60da8142893745cc24d52c58b764b1266cc5c319b14b369a492d4a58f46e49a14be78e8e2f9a185c5af0615371e3658dc6a2b7170c8ad52b3806e32e266ec5b719b94a4601c84208f5b16dc3d6528d84664c7a900c37126112a4e9008a928f83150c3e0524b807609a2694c5b71a5148d62db915a99070fac64151c98a8e48d28e1c77d22e934ae0bc8d2a8e9700fc3a546998d961a62446c3bd111946562ae9302a297091c959514784664a32894c24d22f138b62ae924a91331c4444c47e584b61f9242dc25710b520463b588109bdf1dcc8e14deb841a08640904ddd8476222c3d481149ba3)) (q (ReplayFast.packedGroup 6 0x4a1a9c9d3930cf9550634b86930ead54fe26b87c90fc60bbaa9dc7e72a7612a29e1d3c305dd54f62f38288a20f1d6c37f9287220e1c82a9dc83d102d54e6346868b0ead54de30a8672aa6b1dd48b155338d8a1b0c2d955318c320e1c14f52238ef20e0c911552f886646eca96c21f093954ae30a8ce88f3b321c3ce8c50aa53181c3079176aa4f10cc97f4c5b8d4e316a03dc6c70a0901e603d800100f154963bb8580aa471414a0b80cd22015486a8e8afd13aa0b94591551f8bda1d5aa8ed51d05d60b9c4e2551d95ea0ba44e541b78eee161a0abc15702a20fcc90d8229036e49faa8dd3490052486c02e82e0a8572c944eb82eb16891eae12f82e28f5301fca15414f807609a43d5814e822b08ec08a87a907f954662b08d8694370e0c20249fb8e8e1cec33a49e18c0a18348bb49d18e0e27844fd873b18a627424f0c70717ce278450d551787c21cc2004c00900e5545612695138eee190aa88c7750cf5543e311936095530eec554550d95562c9c1de8b1097330eec5764ac5958a2e62a7cc2d929f1542e3b3875f179554262a6854115c553de15794f6a61b18ac98654dd8b925372a69c1f329a5528e11a94a2a8e31c0ca3843d98ee60f62a0fc6cd283d4ac638992b0aa0f1ddc991541d8d9a50721e5c70d07954f4636993d0a73f17c49cf469982ee1a628cac70f2329148e2b5852282c7059c0b1550588360f3aa81c4752905540623d82c8a8b3516441354ff832a08a2a7ecb41166a144c52550ef886636ba7a2d0ef242613a42688f44a9f7010ca1854f980ba5362a7bc1c1291553d601e803f1de147ce1f091f28bd717ac14254f38552522aa78c50915211f7e31387df0fc952f6a5e8bc4a99b533459054ef949a290c1738a3ca7e74fcc527850f148d4fce28d93f2a9db143459a530d8bd64c327f4c6230c4a3fa2584cb2116120d745a054eb89aa13948724f4189d6138c2698f40a9d313447df54e1a9c20e4aa73ceff1e1e136c78354e5865a52e419354e3865a538619f832aa9bf16f487654dd8b8216ec7e254db8b7a170c2e490b6a9b317ac14354d789fa14f2a6ad4d509e6137482a54d5a066137c81554d3808e518aa68c3210341533e58a83b91561533659f82e715f5532e1ab8392a9934c2c0e354c78d66531a55ec7470e7e1cb455e94c78d561942a62d10d034d39be26884e71cdd439e87390bb09a642b2873c4d109ce439aa61c0d72935524634d9490a98300ec70a54bf8b8609a2a5dc3250e520ca2561c5c1230d28be5178ac2a7434e845bcc5192975298e98584c6945f0d8451744b5896a2de41b08a62a97b2eec2898a78a977145453c54b9826a057aa5bc22d255d52d635786f2a943106420b8448974f0aac06482c2958b2e9c1dd83bf15892e9e5d383b915d10f3e06b848083730aa40dc83cf0765523615483d10581149e37e81af0a92149a561cac306b628e2a3fc0d71841519615483c90581460e09b869c975b0f843a3873f0e5a523435591b897532bac1dc8ba8971f451c8c1928696f312d45c74aef94e20d6c5bc4ac995de0eec1df8ac895df2bbc1dc8baca7e34fc41964b9595460d6c5ca527b812649eaa2fc6170539280e4db8a0296bf1d543a9862b0576519405682288c9752841758b5e8b5b517c2d687550ea60e1416482c3079218ac15d9465015a192c126822902e251fc0498294a967185c14b464ba4c61cfca2f864b291252c687c8515142552be2838958a8bf498ca2f54ad9d66042471e47c38cfe1f0aa55c05704e552a668682c2a94f4b4442949e185ce278291ec5512479526e1f082c8936f26dc4dc83bd13e127e64fc90f8a8ab51549434b4ba3e216ca4edcb4b13b526de1dd83bf136d16b6a4d85aca94b19bc33690ec8b5b517ca44873f0c9616b49158a12a94708dc11689b8a9432d7c1728b72a8bf1cfc629873f291227e4a2f549da0961b64827548b87920ecaa2fcc5321f12e5e37e8b969847057c19245ada9365224a2f85ad29161cfc3258c22a9170e14a2f4bc39786280aa2fc73f18a65272611c74d29160a7c14b805d28bd2d2e5a582eb18455276a44949d293f146c4ce549d8e7e314ca4490f9293716b433b5113a22615f2a4cc74728e2523432847a78f4e04520f5c1eb04a9525e17389b4a92305042654b4b96962e022d6c73f0b5a314e1ea94528b5b16b4a488093052a314c90f817128fd314e2d6949101260a54a448617115617843a68a1318a643e43a6828b00d24bbc28789dea39f05648e75495828a0ca29f8c3c927e1524e1748ab6a8b70bf4a2d83b0a923522430b949121f14f1e9e3864296bf2f2c1748b5ea923185c4fc548f860a0c92a46c3e11579522e4558c53a87a033c06e947c93b727ac4ed89ec93df27bc629836106be27aa4f7ca01135e0d6c4f74b4b85d22d2aa3cc3dd234947363b2876313fd308e1728b4e93b70b9c4ed45ad81be16b25e1c9e905ce289a2d6c6170b5a4624a4490f9070a27e628c899c93bf308c4fc89de94272f0c5094c23a39a0ba41728bbc8b5b16b41bf94890c2e308a5e1cbc305d6523a8e6cb5905d62d92509d48b143d27e64fc82e714252f0e5e182e516d543e6a3c90f917920b945b850f9a1f24732a3cd4791449308e1c2899da91a308c4d182e71339523e1748b5aa91b29ec4d682e514b5522e4f182e713f951e687c8a008b5b) (q (ReplayFast.packedGroup 6 0x31c461c44598ade15a441c84ab165615b45e8896d12de326423887a509c61c3cab884bd0b66187461e843f0ad6369c6d08d8b00aa10b4410882b08b1369e59587a5187a31c62b4856f0ab655a45f24c3d8ade12ac3528c9908e21e9461e8da709c6376c23d8c711bd2042c016879caae314f410b8501087e55be2698dceaadb06fc014447199321a942b7856912de25b42b68bd1165612ac41c87a508e2113c269843b087211846e74471907215bc2b4896f12da15b45e88b2b08e212f4ab584690b6555ae2b4856f0c162cb2238c8391656326421f856f0ad225bc4b6856d17a213fc2348cb088c312fc25e852b0b6611c4014804b09c6118264ccb2b0f4a32646b4c4e709c6134c6b4852b1ac955961c481a4993315bc2b4896f0d4a112422885e512da20e42b68bd11656326425e85b30f4a5594ab4c56f0ad21a8cab055678c322cb2ab0cb2d0c322f8a64cc56f0ad21e9441c8b2b0d4a114422485e50ada2f444b6896f0e1e14d429e82170a061b1c5f186a32ad22f92352c7a5107212ac59595610ade15a44b7896d0ada2f442b3954d08863264352850109fe32b410b820f044205dc658853d08e24afa352c5690ade1a940458b2c8d4b1e9441c8b2b0ade15a42559561088e32642b68bd1097a25bc4b69567042e05cc8888a850d4a14ec23885b30c0e54b628c8be2993315bc2b4896f12da1c1c3878be50c0e54b2352c56d0ad215bc5e8956702e61e942558b2b2ac2111c6d784bf0a5655a45f286a30d4a2f8c3038619275a15742b78569150a1e942b68ad702be05349088c991946327c60c916aaad3156c59555678f4a20e42558b2b2ac2111c2b685690ade2f444b7896d0a0a01ec6588be30d4655965f2956388d2156c23e55618ade15a42b68bd10882111402284e309d6134c6ed8cb51b9e156c2ae946317ca05cc03d952d8d462f8a237c657092e1274237821f2a8616ca63bc219092614f2595c56f0ad615b42b48b2b18ee2fb45ec8cd5255b140427f821f0e9a127263bc56b0ada31dc9568bf10eee283a956c56d0ad6557463b8bf30d461e9263bd55d16561e94a969283086631da941d5130d8e511259dd28307f92cce95683fc965715ac2b68b3b16562cccaae8bf2966715b4595856b0f4a2cec50787770d462fc2507d1890ada15ac5dc9323141e0bac599926317dd2cae59d87a50ade15aca96843309f6558463b87770dde18645955561967655763b8855f0b012f6e1758bdaaa5b15bc2b5952d041e0844126850500f61d3424e8bdd0a322a0aa96d5130c861cf439f87710a0a54b463b55598086518aaa6c4e71ae12cee41c85690ad615bc5ec8cd50ada2fb44c1841d1b82515c09d91110996109422490f11675515eaa191bb0e9a1b2c24b92cf88ca16ca656d2cf1aca13cc65652cf89b64b3a9abc21f0a0d4b8624b84990e8e086429e52cf89be3262938c55b17f137c624b84990e8e4b3a6f6c5350a6e1d1c9704de399a248a26efc1c524e136c62ad85349b5b32845eb4c778ade15ac63b470f8e161c3c2d94d978522048a6c9c019004a057a67cc01528ad32c62f186cb0b6531de5ee86a317bd12ae3d284ab0cd216e42b785690db212a441d883f10ea21bc9ab4c438e321632255c7a50956139c6bb4c198ade15ac6cb44ab8f4a15bc2b484e31bbe11ec23a8c771b5a35f4414881f107633fc2558d9302161104621462789d63062230c4eb1961028e2b7856b0146189c2304cd58ade15ac2b6856917da10cc5ec420385962c32063c0c7040533063b88580996f007c0af4c5d8f0a32da41cc4231071210640e954c907336c467c856f0ad235dc4208c5d1072330262ec81d2aae11e46ab484199f235dc62e8cd5021a15bc2b484ab1082375e3e792289b6333e43d284e31ad1365e41087851056204c22d800308410a9e33782a69afb15bc2b5955899f3139c3d24cc18cda12a2470c11911c131ee0558028989302a401447a599f235f46eb8cc10ade15ac6cb8c491bda20e4420881d0f4a37c463d810b1bc655646d84de388ea343c6f14df19be2555c23b8db0aaaf15bc2b5862308b137b6aab95611bd9555e6cb8c490ade15a4aab8821107a044425555579b2e312467c8d7d0ade15b4aab4d9799f235f4aae956310721e1467c8d7d19fe11046cb4cff8ade15b467f556399f235f4ab0955d888a37b2aacc09f08b5375e6f88cf91afa55746f68dd71b6215bc2b5856d0c461164414881f088a5562aabc43f2aad55766eb8db12aba20e4ab0c56f0ad219bc254555d8ade15ac40e84590c4637c26ebccf91afa11d46eb53e9826e00a26ebcde319f235f402584170ade15b42b4955d08d611a423193e912da2f4488884cf1bae12f45a5c41708462d2aaafc78526a54fa667c8d7d00961604aa38d870b061ceca3193e8aabb378c67c8d7d00965574aa38d8728c6133c6eb555d9bc633e46be856f0ad615b42b48bed17b2119c02584cf1bae04dc6e391e2aab71dec2c05559887e3124aabcd972aab01542164cf9a6da33e2a9dc83d0f910a9e2b785692a7506c63cc883d0955028689580a1054e06c43c155538d120be2aa8c7730809553e29684cb098e1b2c977554d8c46117aa81c43f2a05552e3bb91e68fbf096c3ef5171847e45c2aa4c3f10d921d5aaa3c24d0b05551639f849ca1f743ec14555438d9e141242bc1ad10ae) (ReplayFast.packedGroup 6 0x2f644b7896d03f2111cab5870f089215b45e88daf170e11645428979141e1b1ca964a0f8ade15a45428ad70ada2f442b38505041e087c110814d0a322f8c375914129f632424bcc35f2ac1223ea968a8483f302342b7856b0ad22f642ae81f88dd309040d041f988b202342b7856b0ad22f642b68bd1054e1ba44b6896f111e2d8c8ca85b30d9e109421c85052a460c8c0fc488fa32a2d8c02480cd22222d2a374c0df09090a9e22c85cf0b961ba46f48d77054e33ca374c66d011a11642e5856f0ad219dc5f0447f8a322a12100d2db0e4102360468471040111860eb83b1158908064bc820108c2023439f873b08b21a7c39b8209040a1cd42b68569111e4b8c2318e2d0e4e44c423f8adf0d6a2fe4108821f26e21de437481a317762cac547488f92f2080404684590e6e0824102856d0ad2173c34f92e30e4e2fe44478bf524c62cd24bccca1040302342b5856d0ad208042388bec840315b4046877b0ad625e45f7866d08b2283c2e58200941f02343b88a0f0dae118435a8458941f02344bc856b0ada15a45f6877717e125e6238808c8eff09442c14461811a283c3bf87710eee25e422c86910e7a1a7c39b856b040a1cd42b6846117e62ee45f88a8d2a8e14fc56e8ba306b20d749378b8a95bb15ac2b683b7077e0eec56e90ff17412e8e3909281178d2a362b6856b17e214645464461811a1164347873f0e7a1182507c97908b21a3c046873f0e7a15ac2b6856917da1186219846092f31164347808d0e7e1cec231847f892e31dc8984461a6ae1272046ca0f011908063378de8811b080436b846108b215ac2b6856917da25e4046847f15be2d8c35a85cf08c611f25b1c68d0d1e362223fc56d0ad22fe42b38551182611fc329953916c61ad223fc56d0ad215ac5f68737041208145fa8bf90d3e118c9218ded17461a3c1de86b517ee173c23f408d88c215b42b4897917f215ac5f684590d3e1cdc1048205011a173c2e591d117ea223e29f84630aba120456f80b917ee0edc1de8ba3038a377c264888e97ef4b6c8d8408d8a7e080436b845912f211842b6856917f215ac5f6869f0e6e082410287350d6a1a3434784630aba14f46ef8adf04322e8c90e83bd17ea1a948d8808d151d25e62b585690ada11845f684590ab615ac2b4856d17da1c1c23193e30d1e37b2447c71307610e3e1c789788403283c2b684610ad22fdc56f8201151e32cc22c86af07122fe42a88c3d111e0efc5dd89798496101a447c461141e32cc2b4856d17ee2b7c22c86af17f215444bd86a912f21ac432b856b17da1a7c39b8209040a1cd4390888f0f72118c0ec913101e204345084c3d8ada15a422c86af17f21a7c39b8209040a1cd41db8721011b223c3dc81d9017215b42b4810d14222cd4078808c97ef283c2b484610ada32cc4bc897b0ad62fb45fb8458840311845078cb308b215b42b4820115be25e44bd856b17da2fde35886a90cae25e44bd84631c5a125c21a870e840315b42b4897912f615ac5f6869f0e6e082410287350d621abc3548bf90cae1a941db83bd1746080467e4a0f88c232845074201856254cc1004b2b877e1a923d2c6c7237511863d28461043e11642b58569165626144c1843328ae173c2e5844696c7172c3394b2b88c220e610886428f4b1e9423192bc8f4b118410f874d092a1412352c55125ae48f2261c5cb0d69118622c84612582130c347862788664ab2261c74d08664f9a255c41b259d1186230910888df54e4347868b0442140a230c74708c2085c23194d7093111863a691ba88b32cac22c93eb08de116459584ab10721e9439e873b284e130caa38d870b060834107853b0a7247c4282843b1ad2118421f8d931879130e595855508b111c639f873d2a5d11be22c8b2b0ade15b423784710eee32845ea447188b24fac595446f88b22cac3d2856f0ada11bc35184710b02190c2ab821122122f5a238c7a50d461164595856f0ada1dc46d6446f88b22cac39f93ea88b32cac25588390f4a15b42b4845908e255346b487330d4a1074261843316c6189c898865317ea31ac5fb86a317f2530c174846e98d710cc2b685691871189e313845901ea15b42b484c3086625e4352841d086e04dc01487a508e212acaa6815b151e14646598c398c322cd2313c83916561164352841d01e211bc26187a5095611c4aa684430222189a261c6a5083a11643d28b2b08e235a441c856d0ad2112424b84990e9a087c07a91bb12f2195c26190f116691a963d28b2b08e235a422c92e10f4a2cac2388d6908b237b429f8cad028a20e42b68569083210cc21a89790e1e31dc63f8adf24e215b42b48979040a377c8988ba30e9a195ca0a943488e312ac3d284710d4a1114ab744718f4a20e4595845908c611c42558c39187a10fc24b84990e9a087c07a80f92376116420b8b2b107215b42b489790cae130c2128028987b13ac65a4c3988c6105c2b68569009604dc61c8df1086610dc4bc80290e1e4b9a61cc137009615b42b4855b0aba518c61a91c717f21a4c3518cb307121bd4379843f0e7e125a61ac43325a61d3424b446f8ada15a44608a11086612f423746a58f4a2cac22c8463095615b42b48ded08f61a942698dcf186a10fca81810b255a2842352c4d318d511c622c8b2b086a196c231849688b330f4ab58b2b0f4a1a9461e84e308b2))))) (q (q (q (ReplayFast.packedGroup 6 0xf542024bdf8ef2286a5eec77d08092f6e251914697af1c34a194bcf87ba55425ddc3c506fe100a5dcc37717631b2437b4baf9e1a13748184b358b862cd25d0d4d529cd2e7e097955287c704bc1f19552971716f41334b878c1218442d94b858b9216f48174b6389a2139c76c4b35806e378a595c50b0a322a5256ec5a10b32186a56dc5a50b3a186a2cfc5a70b3e186a3d5c2610f552b56413910a95a736bc9cf93d0951f0fcc3bd86550ead2a361f8817527ba28d6364835288af0bfc1a743c38126069212cc259146a072c160831d1aea334c2e18a35058209640e58d411a5a348431283c3039a34e419882670f8a0c8c89581251af60a94007845684b328d412c4a818b86315c91440c5818a1f3251accd31aea0fcc1f78d0d1aaa188c6ae8cd88fb744bc41b479f9e8613a426a90ac8f2308dc11d89aa8f1f33ac6dd879f00e64db46b587911b1a110461d8d090f9221dc3c784771b4648d46f0479fa6da35ac21f8d8d0f234db46b5878f1b7611dc6d1879f0ae215d42bb84890fb62f445e984a701ae1e423edc78f26da35ac23b8da31b7612243cf85710aee1f6c2848be08fb736ec3368de08f3f1d4c3a086788f1f31bc3c78da31bc248a43e48877271e349c31285c30c7a19b46dd478f8f3e30ec51a8d6b0f1e16f4541478f98de027c3cf8c3b146a35ac2208d8d082200dc12b82690f9a2a043ed878f00ae1054541c44500e52a062228006946b139c6f28d6309a2373240dc81b11091e7e637803702122a046d1809f017e28d43cf4a81a71e349c68e85c31bc128d62ba857700a6015461f47db825a04ac699929b1b991cde0df81428e6b1f6c15245678b7a342494c8c108aaf3754134447f807612da230c20f22e9116e36384fe88b30c8c9c4420986fe46a20fcc319110502360fc845908b602342aa820588c2173c2c18581041a1ddc9b582a6811b116422d85cf03f2023439b856f0ad6082410287350ada2f3c23f918917621a7c2af856117be2b542ab8b2b0c86544c541873d0d6a1a3c8d7445b83f2462404684590d3e1cdc2b7856b0412081439a856d08b62f3c5d8847f0a7e159c5ef85572a262f742b08ad5077e2cac0eb8ba31506281e0a2835912f305cc8f745678abe07e22abc24d1506091c5958ad488ff15bc046856b03f246245d885830b0209443bd8bdb140d116e0fc845908b616742cf85cb0aae159c106820f049a25e42c082a70e7a1cec29d847f097e141424284510876283a4bcc55503f1159e2b381f88aaf07e42ab85678aaa160a2abc08d0ade07e42ac856d15a608341268a350aae4a0c28c8ada8aaf15b40fc8559011a15bc56984bf0aaa116422d85cb03f2111c228805f0b3e16742c0873b0a76283c242447f83f211848c4808d08b21a7c39b856f0412081439a856d175e2f5c5958a8088b707e42ac84612312023422c87370ade082410287350ada116c23f8baf0aae2b4a2acc5591b0d155e5eb869f0aa22cac1df8a812a2a2f54a0e8ba306ba2e1223fc4590d161a3c34681f90a06085ca23445b83f2116c230c7710aae160222dc45903f21ad43bb93ea854f14e439d858083f3023422c856f0ad615b42b48bd917a225b44b782a703f2116c21d843908c2110c21f8567150a11fc0e1815b235911fe2b78569011a116415381f90ada2f4422d843908c210fc2b38a8502e625e4281896d12de32c42b58bd90e1e11fa4bcc56d0ad215bc0468bd108b20a9c22d843908c210fc4b7896d0ad62f6434785b312f2558c35a49798ad215bc046956708c1159e2b7856915ae25bc4b6856b17b21a7c39b8209040a1cd454686eb0ace1a3c2d98add0d5e2f922b3c56d0ad215bc5e88827170e25e469d84d11a8d11fe234853c88c311fc22c86a90ade15a4046856d17a211fc363845b087207e456b82a712de25b42b58bd908b21a7c39b85670412081439a85b308c22a140a68a8f181e32d456e8be50e0a2f843348cba95bb1a941db83bd173e0ac467e4a8f950a2b5c34f86af06422f9437b86a50ef20efc5d944618ade15a4046856d17a211fc36382a70ad62f644b7896d08b610e4387843b03f22b5c22c869f0e6e08241028735151e051456e84510096070c357838906360c8c5f2917b08c12b760a28ad712de25b434f80430336070c37b86af06360c8c3bc846117c92a3e2b4856f011a11fcab28093165911fe22d856d0ad215bc0468bd1087625bc4b6856b17b211fc10681c3151a2a14044815b26752a362b785692a5911fe2b78569011a2f8c153856b17b225bc4b6856d17a2116c21c870f08b22a3429c855b0d6a1a2c8d7847e951b15bc2b4808d054e15ac5ec896f12da15b45e8845b08721c3c22c868f0b664c0422c82a70d1e1ad42b4856f011a15ac2ad8bd88387070cab64a0f808231ea22dc569011a15bc2b68bd108b2116c347868b09fd116e2b4808d0ade07e4153856d17a215ac5ec8459141e116c0b992ef00f61cf435a87450ab60f84397445b8ade15a4542952d0ad215bc2b68bd11b5e2e1c542897915ae25b42b58bd90d8e01ec0bb814d151a327c64886eb089e32d40228cff282e208404b846b1056116c6514a8d8096057a4bcc35906be0d6c4bc8be317661b1c3bc86f6941f15a4046856f054e15b45e88447089255ac507817325de024c03d873d0e9a19e430d4a0f854e02342b7856b0ad2) (ReplayFast.packedGroup 6 0x120424280b51a722bf40498a5b0a32143428b8b7116ca2dac3bb86c7250628e43774d399ed20b347ad4d279a4e03cc699c4430882017c20c8fa509a213a42738fbb1dee3f1c5fc82611a5b0c8c1604d278882110c02f841905b609847d284d109d23eec77b82ab17f1348602082c89a233c9c27590b899d70e0468e409b8b52026a65dc21105c131c66388ceb0112023c049805f19763444a908d1d87aa4cc2688cd110e7e14549158b3e9a231064966815302da47bc0d18b3f0422143c1708b37221633ce17f888299e30f5c8de4ceb9976328c638939c99a7106421c81770a0613042d94cbb888619da651c4430cee15643f08c711946134427484e126da3e147c194d31dcd32d69b68f8499673e1c36c8f8a995b1cf4a224ca388821b5c28c850b09a213a427084e7152210cc651955d195a166424084850aaa4ed41614cad98c61ad4345868f1e0e140c8288043064605dc2b08c2299473c3c82a905b00861584a3145598fc24db42ac4c9f819633e264cc3d517b931fe4e5835d138d31ee16480a905811566370855898ef205440b8b938f0e21dc5bcd3090bf515662ac84430dba2de418d8fc696f3110c77b84e90fc115662218f750fc2110c2ac8b7909d23bda5bcc6dd1f8e0c8c7cb4559876e15641934ac1821a12ba2accb9300860fdc1db87e118e2110c36b8ac118f6024c63b934d28c646f42ac8b7898f7110c885888326e231de2688fba95830fdc14b8f5b06622b049e8835123fe4ce49d44ac1876e2b045824b93876e0c923f0c44108862e4c7d284431726110481786dd217231c43f0906b06320c8c8008f2702564d143e287c9024a1f8c85b8c7705f2164c66c47e18882110c5c9902f0dba42e463883b707ee31ec80083250fc242ac63f8c9184c20b023f0c689025e1f8464887c5024a0be463bc33118ee3f6263fc4410886428c02f841917f24dc44418c7f0fc31f843e38c91a9b6099a63fc2ef05e60b2c0868b0d1d8e3f640548d911fe131ee1fb844308821b7485c90a300be1064131831b1e4e062c9a287cb0f921fdc3f184d506c60bcc8558c77021a05047ec8ec71b2201046248ff097271b842208f7b08862e165c2902904ce1f243e388770f0e16542c787ad20612b06aa88405080646f439d877d041a2b041d88b77077a2e4a63bc32f06ba2c3416582ee98e311042218c7118ee428c370902898ef31c463b86e126da3e0263bcc7108864db47d94c718cda19bc2208443216e110c9b6931e98df4e7c88587b71106485a543c4a3150d31ae1b6824b24024cc261fd5072a2a025261ec0ef05c12b560b986218d8e140a1fdc2330a8615f219bc3f3049a448c05992692a3230f219ac17127590b4636993fa81370ab48a14099a4521f243f187cd0f461f1488a85c3006e043433681dd017e0bc41798a810016026404d82d104620fec2c7862104e60cd419b9204953f06349bc4a9b80a63442544cad5242d29c614491c500c20b7a51cc68f0a56132a475c24d02e20de49a7438b87164cc23e0c1ad077a07621c7c779071d1af600a804124b917d64ec82eb164d14862e182cd0cda4f220fec0df03f9034e54f8aa10bea30fc3e085f511de23ac077852101a6293c35992c68a430f842fa40d38d7a03bc16f82a118d617d4953872d0e6229f437d87090e0e14fc5388a9b03660b2405c80d3147247b4544852098d72a7c5508c6b0be91f0654f8aa10bea1f04635c77314fa0baca6189ae8f8317d43818a9f15421af41f98c6b135e0bac53e83dd08121f043964c6b87e61af42fa8703153e03bc1708c6b07c21cb2635c26d0b3654e463582151b2e47ea635c0092a71315e2ba92a0953f4aa42fa4a89a5ea1ec23e0c2152a7117d62fa8a7d0f8226bc1758a679542498c52748ed81be51d23e0c7c124b228e23e0c7c111da2a823e0caa30bea29f41df87c1153e153c35e80ef05be0a843af926b18de29c4336945491db498c476820f154617d453e83bf0f822a7c35e80ef05be0a841708cf10ebe23bc475926b055a29c494387fb100e0ff41ac88950502507c9ff85b291db2a8c2fa8a7d077e1f0454f86bd01de0b7c15088ed055229c2476d287035a1ffc3dc812101724a322fac5f5262a26ba2facaa30f822a7c3c58a7114ce214c42a87fb0f6623b451c854f077a06b494385f5054202e41ea82c494cf1f0454f86bd14ce28e4476c3db11d9299e551854f2336220455048eda37a0dfc52747c18f8226bc35e88ed101e2a82476c2eb11d9203e3bd86788d7b1af454f880f11db462453e480f8caa2a8440786bd0f822a7a407c2eb135d1f06077947e8d7b1af462b8aa28d7b1954550873f0d7a26bc1758a7d18a6293a35eca4f0caa2a8432f8a89094231ac51c8c6f2642451c42e880f10aa21f43d988530a9e08cc3b3856f0c8a0b2c476827514ce1af4538878b14fa0efc44587c10d7f0f2415f46bd8ff6153c37f81ad250e0ef49a5872322da4a3435e86bf22a131be15082a9171e29c2635c65515421cfc6ce8a7d05d626bc069947498af195455094c3187f26bc1758a7d07b2293a61ec21d0436086410b820d0c86160c39e85552992140a3e0ca7d0172034c51785210f8229c454d8c3b87923652609c4772905303e9b18aa097f3010c9f44bf787d2059c3de4bf3842e0ec2180c6cd06020d5a5f8c38317b92f8e3bc838d17c3)) (q (ReplayFast.packedGroup 6 0xb2416182d707be18e2121c99b14860bac526415782ae35ac885939f08861bd4136800909fa017c04a80ef247621041218a8d1a7121066b5939f088613f402f8157012a03bc37a826d001246cc88595490eee21020abc4430dea35ac136800909fa46cc88595490eee4e7c2f8802500be1064044833523aa055c96681350346084431c4d6b804a110c02f841901320a5c00b8023187e35b46b5910d048205440d14d6b80be110c14b8099002e30fc6b68095237e110c20082970132005c02f8095187e19dc6b54d6d8132005c2218297080219dc02f88410422087c6b680951ad703bc6b594cc9adb31ac04c48418c72009612f8025013118e60df86391ada17c44204d6d888613f40df84010cee0b84a9094cd011e35ae28b94ee9083110c27e86f508324e7c16f86311ad518e622191b309fa06fc2008d6d0c7218cc42082ad273d21062218677088221026b6c4430cee11042f888408c73110c27e9131080219dc220863910830b841e795208c73017c21e84430dea442c54488830d62509227ec74d0e7e1bda0dfc4430dea0a5c13680090be2307c20080930122095467691b3088210640df84fd0eda1a9c37b846d0e9a1b24363849b161906fe2218ced0116024c8d986f50882017c20c80291aee187436b8bb90d5e18e49b6931f1ada1804434886f103a20642108003007a21042b2851f037e11a429e845f0902534c7774d6d9f8a370c94884e91d42134477b884129a63eea31ccbb91a8218e46b68d7b99b242da31ccbb91f4e18e47d24d7788860a5c2f88ced0dea10646b5c6a90d6216ca5dcd4db29ba3e9c2db8fa48d4f1a9c35685b289fb008c5dc80ab28c2029c23e85650a7a13f46534bb9890a120423585648803110c02f8401052e17c48c78d6b0dea4c743bc821117721bdc586874d0d8e1b0c6bac49b05be1ac48f54d7187aa0b226b6cc330c0135ae2218441231210040498d5d0cee4e8a6b4c73d18a5357698f8d55a9b64d746a0cd410cde4e626a0d0a30cda42da200cd4100be10642008099002e008c012809504964434635c15303451006200873d17c110065f0805f22163504200801518d60252200cd411aaa010498d84010591351e02180890886351c8814d5580be17c48c7910b273e097c20c80950052443c1259169034535068c483ed08320214048824f26d21cf439f87410ef2350412f939f221603bc8d0923b1b1e4f7c5074d418122023c2218677013235048818ce502ee140c09b8d47a72e062c6388a4e9a8302445a28515167d055e1208157034534ee10881a29a73283c0904d33a1fa5212672d3f329f9334604a8c978702548263bcaff05d2275a624c5150a122ce2616c1770a0509260128023002e0922421d02b09a640ca40acf2b09c63c923f0c4e909ce3d3a31ccc2d0c0109ce04c84410fc218e41398815252118e626884e91f5e04dc77842738fc218e4210803d108209cc77c84d1026e3ef2139c03d000213442738273026e3b8c73e85db0bf621b443b8842947302440478a4c908748d423c8eee84e73d5c7798fbf0bb604d42fd8f7310d24454139833106423e0a420c4d109c23ee409b8ef48fc3049c7d38f9f1ea6176c2fd886910de21b442187a3107e21dc4208e950fc23e8c27291db026e3baa420c10d095e03049b092350b1a15e42bd85090392164c7ce87151f46159428f852b09763e8240acd33102a3d743c392e48fc348d423c8f9c8c7320543c385fb0bb631dc7ae409981321f8462486391a6616ec9ae866f09c2210474f8f59141e4c0c1668f6690831f8427384e909a2312431c80990b7619bc9ae8d3318ee46640018c971d1e3a9474e8e7d0bb628e49a685fb1d32147c4208868992f1f8427384e909a2312431c80990b764d743378a0f192e18949b0887310ea44ac88a878719a218047ab8ee30dc2534c0cd8f50992f3b946968f6c8c730264624866f0fc216ec31c8f5d0bb617ec437881925223a8c5078f6b059a4c0a31cc0990c721f82624c0990fc216ec2218d391f6a3f8c01f85db192e17ec672910324ee312402084e909c23cf486d819b26f5325e7da803f0b76325a69cc5bb0cd618e47aa85db0bf621a4437912b222a20646688f65141e4a4474d44b78bb612da699c66b0b7631dc9484d27812a541c9d34d198bda1b1c21e4c498b764a4476a47e1813211043f08fdb214a176c6248ff3141e3b247d385958b2a4a6426b4c49813211043f08fdb0bb6429422182cd1f4e536c2ca8b9390d221c488a87cf225e09a2507c26100be10640208c488fc31f8404c866b0b6e110c33b84411726176c2fd886f10da20fc43b8d1904c23e7c50792351f39346604c866b0fc22e4c2db85db0bf621a4895911519a211047b04cd1859a1894689800b0549283e2208f9f00be10645078e9522ae04347b084af016a15e4014808901164e9a5c9c4411ea51f8604c866b0b6e1f840ee82688fc3026433585b7088200ec13387c70f0e18042fd87e10bb63bf436c83211fb907763e48b930f8d02662208443084e349ca6d8d3326ba428c7ec8d6d1ae242dc763810d0cda026401b922903ba1f343e48cd1107e1f8c43b84ad05e20bcc2c68d19289a4f02699c4410886349c02f8419008234e401482611a6534e60548d339a66428c7ec90b70a423fc2699d4db26b9349e22084431a4e34cc067931f0cee) (q (ReplayFast.packedGroup 6 0x4dc011814506b219dcaae83fd040e14fc1c3818f146e1464575418f831e076c3d98809178e3032103d2e908fa0a9c2c186291975063e445880b101a1ebc3dc81db03a614fc2a48207054e063c54c43fd94f62b3c5e583fd03b61ed43d7818f02d2059c5de817717010ff629f8549054e2f0219bc3b70592227419b955d068f51dc1a38ac7077e2eaa1a3c3b917310cde0f98d8684e703c4083819b00be010c04a80f10336110c33b838727450776318852b08e5041e08a84430cee03c40ee828d13aa041c089805f0be221840ab844104e612040208371012909ce2218677051a27542f88861011a110402f845304e6485c59784a3167e0cdc161804108f2551c04a433785560b5ca7c8631066e11cc04a855500821212139c4330cbe03ec9228b3724d22cf458a81b30e0209cc42684b30a5109ce58a83e70f7a05a41b88a4c83bb04540ab80f106b2110c2208bb9084e07741398ef709d23e920eec2cb26ba077479390b700764f0c13487cd0f9220fc3f1887705e218f42c68113021a041c311861f0ec23b1c84d8479216215ec38f84a907fa513424841dda6ba0d1c0ee8269000200ec77e85db0fa2344a1a3cfdb07fe3ca208ac0f10886110408a828d1aba0d1a1ffc5db08fd0d1e0ab82cb088611045dc834726ba3f5c85185db172617ea1a3c44308822ee41398fb2822b03c4220844300be0d1c00b809503360ffc24d811487ff03c402f8347002e156404a411580be0d1c00b809507fe15fc08a815701e20d6422186770882109c97489d5165e0b2407383b707022c8c11d8bc7101a20142458453090115fe078819b088619dc220849b16890ffe078805f068e005c04a819b022a0d642218677088230a461f82c9076e126c5918b3f276645c21a3c11502ae0fcc07880250886110402f8419013209b42f89181110e31c404a91f9002a0b0c1a382ad29f20b241ff83df063e09542e885b3090a15fcaa08f44868f21841a3834507e60b0c15682a905ae53e4114836d059219dc1b983df07c20c7c0e385d10e1e16cc3ab869d0f0214b42c14c7182ae009402f8419011200a460fc2ab05850456078805f0082025408a85598be20dc4430411581e2017c0208095033602e40ab8359088619dc220806d25d2126c4ea8b2f01ce04543c582a9291a2c8c1608b47076e377208ac4430cee01b41c48b2f01ce02e41ac8b4519d62c8c3b2811501be533a124cb2f09462cfa0abc44302ae4c7c2208d5482af03c40ab8099002e110c33b805f0492024c0478cd0849303c40ab8099002e110c33b805f0492156404a8c1f167e4624a838392983f03c40ab84430cee1564124805f0132005c60f8d270725307e5d4838316892ea628d8a4c8ab303c41bf8558943f27041728aba8ab3024422186770ab227e231cc20d0c8515661c380f086eb08dc11c8235143e46244ff424981e2055c04c84430cee05dc124809106ea0dec200c9df21f2144c4ce424981e2055c04c8177088619dc5268b3706e6144c5a2417785a205044134157851a4e7a078c4430cee10040ab8249012218e42218249052e024c13a80f11a72440a078c24908860a5c13a809302ae100433b855918e203c465181770492024c2218297183e0244219840108822ea4242802305860b5c156847318aa15742aa8254975331c412480930886055c33b847901be2ea415e93a31a8f160c2c082110e7e0b7a638c44109020b2c2218bb901be2ea415e8c7126ba409c8189029205e3f9c893923498e33e247af8f7f0fb3455c3ec87e49753055c200844308822ee433b82c105522ea47bc935d20292ea66388ba91791328e20c805f0492022c012802914730aac249c0cf05850926078843302ae100401284430cee017c20c8249273e2a248858883028231c4a15808506132e9c014424981e2055c20084430cee4f446b58677011e22548818b450a3228e2078c15708020094221867700be1064078874d290e197c2d6939f0132548400b8023011e49cc65140f182ae1004012844300be10642498099052e005c01180f11a8e023c65183f124e609240ba85ed061204f421e92e911c252a26a3c49308860a5c0ab84010cee35aa078c4930132008c00b8443052e055c20080250cee017c20c80f1087a17b49398d75194719dc546c89522064ea2078d2e9226203c4a904493a42e124c3998a8d273d124e90b8ca3273e1edc05a84931a8d35d60478d6b98e250aa6a3d10b00be17c48c78c1f02ae00942218677088210646b58d471a8200a488784e9272e44b409a819706a6339404a873d264535ae5a2850b166d328e2218093151a09d469c910302ae110c33b93b91946034c5fdc50d17f534e60ab84010886110433b8c711aba303a2acc559181d2a3604881570802110c33b863998e243e224dcd4109d24e5a0dfc777244d055e31c81570116110c37a8d6b04da00242f884fd004a34e40118a8d037e1ddc37b85810d8e11e424d41bf82ae18e406f81be9adb0ab41604a8d88322a3269cc63902ae022c22186f51ad609b400484fd2366009402f841900524b340658b0d037e1ddcaa44639a8ea18e2546cb0d0d9251f2420c51717e918e622186f502ae35ac13680090be2307c27e91b3037e544c3bb82110dee54e4aa486c71aea2c320abc4430dea35ac136800909fa46cc012939f221655243bb81570082) (ReplayFast.packedGroup 6 0x20c44578419083a4624162894b1322294c2888980858b127c162894525be244a162c8bb23120f54162894725be2462162c22f0946451c5c7885505421ecc16288bd81721f0245dc78b12824b7c48448af90621e2c1bb822f0a7e127c01085a50836107419783e902ce0f548c488af1176253c4a9856f01ce128c8a388530f2606ac0d789510a7a1cec3a38c5308120a2465d48bb8a7e127c45d896f0a3614444b98bab12d522ee0d6816707d208bc2b780e70f26082c3d887ff0f824a1c05c88b385420afa457c3d5045e25d44aa89910ade039c0d68bf710ba466c28d899517e2265a418c377093e20c40738ceb11b920c624f88af0f160ddc117853f106233ac47888d511ae1bfc1de81ad07aa462435f836d080a2394474873d294e466a418c49f115e1e2c41881ad19d6235a457c419083a15b42b788dd101625aa418c49f1062217467588dd11e246245ed88e490630fa4197878b045e16bc010859d0b56169420c841d10021ef40b0816b10620a244578ceb11ae237c943850705421d3416e48af91e2221c4c048a58832107428048318b5e16742d585a50832107467588df1ad2141a35cc24b0702470a2bec149101205243b983dd0812083c6f7878b0d42157c1bb853f093e16bc2ce85ab0b4a106420e888b0172156c41885690afa145c47188e911ae142438087670c8e466c1f386b8906308bc4b7895311ca15bc07383e7035a20c444fd265255d20c620c841d02ce05a44a38a5312f51ae646f88530a0e1adc431457d92de145c46e437786ee4624461437786ee2024463437790622294119849f117614fc3238767094215f442c86b911921de424f88bb0ade106420e878b11660f9c44f88670d6e0f541bb8409115e083c360850711791ae63b3853f10622294119849f117612842be88590c8e15bc20c841d0f1622cc1f3889f10ce1aec35c88af14a622f244fc41b083a1bec37f8701119a22fc3b983dd288214f244dc20d080d20c691188c90a362284287888711790916122837f07ae100a404c77d22c518de5f188fe8bbb33ac4674099877a026222ac41b083a32fa08dc11b228d10362a8854b11f906e676e81091ce9052620d8149082e11f20a4c6370caa258c45b87470e9a127c4ab80e70ade106420e853f0bba257c11e919b10a62174424814911ee15740dc895b129a0f9c0d9889b146e1ef20a4c49f12ae18dc32a8963116e1294073853f0bba257c8cd88531062493442a87b3047a19143b38835113e103440489690ab6256c22a81af293602e488992af03aa015401781490f071e0c3ca8076901322dc29f86370caa258c2ee895f233621543d9823d143517764b1849f12ae0b2c20688090ac2157c47b8969111602e42ee89bc97571b1ca134b998832107435d86b91727250c52989588c6f105c20d863708f929ee17e83268c6f238431b47df8eea54da31bc53f093e255c45b86372556257c251823d11ee458c954875912d22e4c2be46a1882e106c23e4637916e1a8453d45dd877a06b437f83e70eba191c25280e70ade15443e0925f04021ec431b85dc8d4320244b1849f12ae191c25280e70ade0b2c2068417083611f4240853f0aaa15842af80b912b623dc4b481af0dfa1d745cc863728ca25341f387c1077a1ec410085dd8ff620c443186a1250e493464685dd0fbd2e664b1875d24be26f253dc963116e244424f8957094a257c11e88e111ee29ec4b49147172721543d98a1a97034284563d36d1f61286e2a784170836286c2404a7b92c61d9c11e849f12ae129407385af004e105c20d847d090214fc2ad80b90afa256c8898855035e01b43d99239227e4abc1db814511b647041c294bb052a09d41874a3782c252ba50dc0b90f8226f6a32894c91c3037c445c41708361202443c419083a202e0b985008e470ef43914809845e546447b47d1883610743838db0893f197c24f47b5929a1bf46ef895a893f106420d80fb093d194e3298496837706ec975437786ee1012301c5970b46180c90a47af8dfa47243ad86a3109250e21bec37d25691afe1ea836d17b918c688592e88c3f4a1c97b93c08beb0dcc9fe457f8cda2e3a2acc9d30a530bac590449b877a5152248c6b10de9122eaa084ca88ff0d1459f43ff923a240c173890c87fb17d45a343758ef20f5450d434593a60ba457d4337921a229c172890286135184a0442a7947a0ba44cd42738d1e0caa103c20f043e4a5420441ff8da651620c7c4a7137905de15486be82af0f7c0ff41158e761a72078c76d0ded031e295856481331d7c2a79454804b017c20c802502ae0264042830902ae02640778091011e03c401284410886017c98a80c725d24c841709487055a1d340bb8cd30726044e35885d0818f03c42f8886106e6017c8c7809901220d148c08157262a031c07783f3004a110c33b84410832035c6f58121020e0b0c164814304a20ab418f83e10ba21e04aa085b2820f0b6416140c782ae02640778091010a023c1f980f1004a017c20c80c7026e04c40998155063a0b2408c88e128622a2417040c78052031c0af4099813211042218d5c813309cc07881070336017c0218095051a02640aa84430cee045407881070336044c220815700be010c04a828d01320dfc03681db0172063a089c375022626b20c7c677026a04cc19b818e83b70c74164418f8266)))) (q (q (ReplayFast.packedGroup 6 0x52400d81bb2a9606dc01380d51322103411b898d093e07543ae820d00424bac4c24237913e06ea06ac1b70292006c0dd954b004e23f406a8417083a11544c284b30a8e42a427386af21c907560a4801b0376552c0db849f004e23f406a841b083a1034324875d071200844c292eb0a6a085c0d98459115e13448434021836e052400d81bb2a96008401388fd01aa106420e84b3109613e486041bb80360524aa381b7119e03520dbc50901ab009c47c801b029216bc2ce841b083a236c4bd8253049a161c06a81b70eb21cec3b8823112fe14d44c086b512ee0efc2a886a329d62242013c01b0292105c20e81bb004e4c940ea897712f6150411b90f71e4a1354854423782b2006a0eac15902924c940dd8417083a142487b898509663c8c27290a8804f006c01381590a1205242d7859d082e10742858f45131e161435a402791e254644bd401b829216bc2ce85ab0b4a238c0ea88df12f6006c99288f48037238c0ea88f90b5616942ce85af11be05240138417003610740af814d21ee3c942678f2283ab05240ea95251199075645f814904a603540ea851310b222ac4c982eb119107560a4825301aa216445588e905d622820a4c88b03aa052411b898d0afa105c20c88ba8afb060436b857d10ce230a11bc8310a1208da0a4c831046e22940a485dc914b20c411b888b118d05260a488a4917f2394289898e8bbb143c28888ee83ab105c20c81d5082e10642238617111620c411b85dd12312166a0988589157105c20c84470892024456d488b9116545446e488b906208dc44580b90a7e22ac45f85552312157c4c480d5132e06bc11891c9077e499a455c8310a1608da418c419083a140410f820f284e1d3439e88871756222c20b88d1088e112441891e111ae498c9348409115520c6048883091af16ac06b91e105220b04170911a91a32eac20c841d07aa140410f94270e9a1cf420b8447089219e456d829101220b8445548318cf22b6a11bc23701aa20c44bd88d1046e0f5406a4831846e20c2468c8f1071e238a11bc8d7046e238c4684237846e260446d855f12f508de46b823711c625ea11bc8f9077e1d842d585a50b3a16bc46b88df046e14fc0138417003610740af814d242622442aa897691eb14644bf48439086139c268905491e7085c0d148e18a2e2382478c51512fd238e2bc85af0b3a16ac2d288cd0a2e237a469c391078519261db83bf071e0352010c3e507d6008449a449f8c8e19244b7849f1269219e17582e9004203544698c29127d0fee3b384a10c8e0fea42cc41708324cf422484470c2e47821fdc86710b20fea470c51511dd2376a8388a491b716bc2ce85ab0b4a145c46f88d7a942024c48a48d5a116134483748d18ac225ea467c50b131d233628488c78a1a239245fc56111fd22ee223844901262b6a45bc4d509d2419a457c4170832107483384f720c1229620b84190892111c30c91e0913f105c20c81d49063462406a47d18a021cf49e247b5843a1d5a39cc6c906a112ee2b6856b09751a8601886378b86309a2b1c0310a0f177c2ab43d78ef210121e9c2fd06a20d3c3a28bf286ef170444242c58b8218f48a7888483671d1439d86f283571db4a5a41698bbe52aa0b3c7450e5903561eb895f0ad20ddc0b48969004224cc1f584170836141c4ab80e903560b1406a88f7046606cc24089590172221c0b3889f11b5035620b856301aa1212162c16912d20ddc3e8895b07ae257c20b853f0a860b1424241b387ae257c31b851111b506ae0b489690fa2256c1bb81ab035e06cc47b894d0ac60f4c999463786ee15f604794a08a0f106420d948282cf106420e8a53110e059a1ebc37702d249e44b44377804222ac931891082d305a447088f6858b035447b41d58c2a111a0b4c417083605a411783cf116d05a631b81d512ce1d6c28383d7004224cc1f58b9906ee257c35088930ffa223417a8739035a0b1420d841d0f7a05842be895902d205ac46d89430f6a256c2aa85350e8a49bc1ab837924311ed6010893307d607544b38b990eb6141c1eb837712be1a8439c8637035a0b143de87b50afa0e540e487150a9251723dac37712be15f44ac8637077a07544b38ca112b61ebe2a487ae8d4315ac2b7895b1942255a31bc637045a236c350888712b11a860ea89670eb60f5c010893307d62e6420e841b129a377c425895a8c6f141c20e841b129a377c4ad81af03aa259c3ad8b99004224cc1f583d70ad61ce416287bd0afa212c4ac457d82c222920b3c94302ce236a283c41b083a1bfc3da437783aa0ddc4b343d7804224cc20c841b0c8a193424b895686ef143c28d8959110e236a162c0211266106420d80e501d222dca41895683ab07544af8509175625620eac1d512c60b14a8388b6858b008449e41d5804224cc1f584170832106c20e82c52a2a255c46d856f01d208b4350853f0aaa256c24081af017205340ea87b110921e4c8e4816717250b1620c841b0ca5081e2449082804300840a4c4172a0900860a482c50afa0ddc01088f306fe102c47e851b0c6d00861eb9223065e00842d28419083a468c8de922106fe1cf414482070a0e246448a85dd8a1e249a1bbc5dd07ae0ddc8de837f11a115f616281490afa4b7c1b68cf111e515f647a83d7237a0dfc483437787ae0e048de42c582921a841bb853f0afa) (ReplayFast.packedGroup 6 0x7f43c7847b08ea089c10a85770dd61e246d98dcb023a4dca4b3c4130dd6330a4b2c1fd0f1e259c26984eb08ea11ec4b58965189e32ac6528b35197925ae6738d4d190125a650289671afe330c2688d4d1bb1259e50284e709a6326c6a68d6692cb35346db8dd31b3e2cd4636495f842a088c4af8145033e258c26a8d4892c71d042b885750e9e358c49c495f92be324a4b0c0311b79256e039800912b634224afcd4d1a92333c4af84d11a79257e0fe878f08ea11ec69f8d4b18b22cd46a2495d81be15924add16512b1255e02e895692b300c4029807692af0a3c62649559356269c28789ae92a715c42ba8951a40631245a0494f9a7a088c3a783531a6215f45048b9e929b04945cf494b822227ba4a4c35f26f1251e1988b9e928b179421e494380aa24fa4a0c4f722d524fe088913a8e57182c2d941fd899e1cac6b181fd09ca1d243a0853f0e5e0c8c657472b8e821d2429f872b03fb07f42b8857308aa24fc2a0854515d124fe2b9857108aa2b942a58ae08f1337643c48d988f0701443c1412d8aea15cc093812d098e376249ec081005124e63798a9283fb0f7c29f8215043a07f249ac54b1439169667b8a31077628ca0fcc31f03f10ce61b685a528b60d4c39d83389267005400e80b1012a0674a7f492f80824aea493c6b10d5216ca48ec5150a2e297248bc9171233145428b8a4e922f292c28c8b40922b0b9457d439da73e36ba19bc33719220f54931839c922705640d2433799220f5419b49118e0e4e9247fc54911fd0cde07082cb066d243645781a080cf019c6b949098c1e181c2d9490781f200a2481c371256923fe0d7922f27224f0247ec4a5275d03160848031018a48a22d3c5a70bce179403580288c031c1c39645ff8bce097c2e586e7228254e431785b28b1718042c585fe85a700bc16945e98bd2547a47cd11919bd1a9e04995308037006c35346038036180a47bc01b25d923d600d8bac8137006c04d48f180362fe2477c01b170d1c3e00d870e91d3006c65841c38036070a473c01b2a35239600d952891c7006ca9948e1803649ca46fc01b13c1237600d94c491b7006ca6348d980362af246bc01b2931234600d947c919f006ca2546578036195a466c01b1b05232e00d92cc81db006c07648c980364b1a463c01b2631231600d927e9187006c8dc48c180364afa068c01b01a1194600d8650917f006c8af48bb8036450a45cc01b232122d600d91769163006c88748af80364432456c01b222100a600d80288b67006c2d945dd8eea17723dac26304be0dcc39c47a984c6097c1b891fe873f0e7c240421b84361ed224fc4e3093d11be2ba846e81ef03dc3d448ab81525202291c5b10a450c2e2d8830a91531c1ca024791847e1e42453c571151d115e0ba84568d871b0c62d476b8ed6542a046c08d195122960468d5e9147023461748a1811a36fa44fc08d1b71226e0468d4291230234670488b811a319a443c08d1b89219e0468d9a90b302346da484b811a3722408c08d1b09201600d82cb01c2486a3fac3e927290cf6a27833c8d8308cc90446458a9222420b1c25d02c516be1fa8a2e8b5708b491e45238d9a51ba247c5c3224d0c2e366830a891b13aca7543ff8d8650ba1d1c7b727790e7e242855d08e50e761ce80e105ca0b9c462439d81c222d41748960871b02346a8433b81c20b2c1ff4339841e101a199c38d07ad05ae0b9807a81c316ac19d80e12832212c1ce84a310ce2312070c33b0b5605ac131825f04c250649a4919d05b6229c3a686450e7e1d1c46280e10432084496c83b528421d9c45a823f116222b42b4839f06720f84465833307be228a199c6ff047e0fa42b481ad228e153c42991710ff61e4c19983a286730fa4131825f04c23ff47f583391fa90e7e1db85af10b105ae0b585ab04be09849a482db0e7e08441cf931712190e7e2d5833b02d60e7c246825f052a33b404988d90a3618644b2448d870a0e1c46c851b12c90e7e9a4826104be0b6c108873f284105ae19d85ab05d609841ce8867123a05ac1db82c082d7039c11e825f04c24d2416d874d0c8a1d1c10c821f25b225240b5835906b60a5404988e682d71dac1f2881122e2203429f8805091e123421384530a0a14ec4be89870d8205ac291439d8f56097c130919d12e10cee3fa85ab122e219c4c5825f04c250649a482db11821cfc10882eb2842257219cc39d073e0ce419d920490cf097c130919c90971fd42d587ab10ce212c46048678fea16ac3d584a7094a25b242cc8b511620ee4451484b894222e2418c55508e51eae07d865f0f551fd62d5934904be098416d864984224cfa2d5c5ab24c6240a2eec61523a116ae2d5892f12720bac4819489115116be13080df058d16ae1ea8c9088c30d441a7873d08c116963a2873d078a226c1d8459d87be0cb22c2c9d7139e143c4e9457d8bce0a448eb453580361dd430a921489f3176c2de85fc893f139c26990a888b3138c27084cf215d11562a385510a9a301220ec233046208bc4fe441b8eea489220cc77917c1105e13a93e4881b1fd43e342378d9207563bb942283a71e4c3d881d2837701b4a3341b7878a0e2a0a4c76f0cf103561e482fd0649009e1de920a8043037c0ab401b8042006c4438bab11c1008620c841d003614041078149284e1cf42c388871756239428c898e8037)) (q (ReplayFast.packedGroup 6 0x137c82846d18da21b342d94955998a25525e5c70f1783070c29d42b7856e16ca0bfc1fd18ae05fa5dec6d90312034a19eca9d067a30225dbc14310092eb61af8a78833f084410f895d033d0896109822502452eae05680fc970f2e1c37086dd21292d465a8835b14b92e6620184051727084494a4b87a0461b6480f40f196fa1d140784b8397060d7c53f4b7d8d5e2cce3b6872c95b7007c47341ed964a143c58e41e383da078c0fe4abd897e159254ac28f23f50c3618685b2951f3e442448f8e950706740ca81fc94eb0dbc5864a6d976e2df41af8a7494cb04d40144a6380b24fba529d0d9146f19ac86d4a318432087c0a140b788da02da517c3ef06061d040144a1d915e454a50dc1c30a7104861098225024128260678483140b02d416149e18e7a1d3433c49bd813616ca4cbc13902fd26569b18a65181d264e38f871d21c52646336810d245254ec257498fa2c2310a4c6c5c30b8e3d3a4c5c66d279526264568500930f00dc64349858ea21d0c37949818c462a02057c0b3015e15d24bfc64f0cf125f61728af88c5b18b4239497b8e3e16324bbd04920361c7c82649759f6a3ec438f8f9292e71c3c29d43ab87560aea0d5c09f035503b60908deb028603b24b8c311059107060e081bd005125be3c3858a92db00b48a4496b8b061604107934092d340a40c58f2092cb05d40a1496387e205c40fe495f99fa52424aec15302b620124adc8e9282d0ce617e83c50671254e8f58480856b0ad40e09288825b1544096494f900a0b8a49cc06500c207f2499c4a1135524be24484a891a31b1c37948c181f647d245cc0b103f920961c881a48fdb0dbc46847ad85b251ea3d0c6c70ded1e3e3c7818d03123b9a3c7ce1f0316383a033c5c304cd001e00380668f13001c95d4757800e24ba2ffc0070bfd17a600385e88ea7001c4994309800e0c22245c00709151d3e0038a628e93001c9c94741800e5182382c0072a811a5600395388d27001c87d4577800e55222bac007228915ce0038da88ae3001c34a44f9800e4c2a266c007118110a6003929e882b001c9034413800e1c12203c00723a50976003918a8453001c45c4227800e4502111c00722dd0876003912c8403001c3ab41fd800e08a2096c75b281d04760d686ff040102fe11883b916664832039c0730a2e53b2039ca470a12292a007c66d0d4100160078005017d00462d1869306ae51a4929400780224db400340118022001c268896a802313a4003400980ba0a4492840078022134c008821d001207f43c78475023a110400387530e8215d42bb8d991be636cc27b8489088a01cc339866917a5004610e800903fa1e3c23a847b023a110400382231b3237cc63e8db31bb21044244809f1a9a4a6c6288cc31a6e1114096882f006a0974039801100ae1052111c009023a088c6a6844509d6104a111c21d001207f43c7847508f604740368dd31b3e342c63684890c46314440e88730f5a2a0a10ec0071b96088c10e8db68447001c2698dca843b35342758caa842b45848ac41fb894e2cb20d5d229006e1e82004c969000f047411185710aea08542bb8d630012359c0038c5f0f1235640d581fb044e110c6a984f7034635842448bd1043a14545ea4227835607ec08e87410e9e1bdc049895283f706ac004811d0336281464d41ab8ae215d45498009000e317c0fe878f0ae215cc357895c800f02e46b180091ace047411185710aea1d3c0d58c9b000e110c6a981fb15260c6c0cd894f06a61fb42be8825128234120fdc00903fa1e3c6b18d67023a110c6a984f7190a353c37581fb0e9e54ac9238d60843b07f43c785710ae61abc93e41fb8e8208540fe878f190a1bac20387490aea08740fd8a7706361abc1d88a95077629b20fdc5710aea145c61c41ab940a00260fe878f1ac60474220847b08ea11140398009229a06ac0fd811d00da342c6cf8db71ba633d42448429104107ee08e81fd0f1e11146b1844108f611d4039914d0356135400341ab8aea15dc63c8c6518d231b42668c60823b07f43c7811d03f630940d5847b182907ee27c8359044608540d387410ae215d43a78939023a358c2688c36835704744b181fd12be1e3a08ec74f09f20d643a0811d0de6088c10a81a712c9047608e896309f20d641118215034e07f43c78d630ae215d410e874f0ae62a4c0d5856526da089c1ef81fa844f359c26a8c9a823b258c27c818d12b60d6410a81fd0f1e1d04642840709f20d641118215034e07f43c785730ae21d3c2ba8a93035615940f98753044e1f7c08e86190485258e27c83590ea6088c3a085710aea08543a78c1d034e06344b1896b15261bdc2688cd7087e1f7c66d8ce309ee4d524b1c4f906b2088c10a81a712c61354673495f88ea30ac6228b3518611e260fe84790f1d14963e38787188113e64af878912de312c4b88c1d0dae1bac03980090a4a13e46808871007e1f3c4b68c2492e3088c2b88575042a5344549496f92de13ac60d496f9a9a134c61b496d983a07f43c7847b182a48a4622478992be1e242b8857515260e144a949678892179430d49658ae215d4549485f8b36186a3c4c9650f1233ec6b186eb0642339c26a84128f1307f43c78789064225a423a847b1b9636cc63e8b351be51e261c481fd0f1e1d043a7896703121354502847b10be1e244ad86ee8f13) (q (ReplayFast.packedGroup 6 0xc440ee8bf1050251b46aa839d2886011454982510efe03b4008923297e3031c5d3c3c912cb34c4161428187aa5482063cd53063a0774063807d010a03bc98a839312ca510c61083e105862e9c15687810052108c3688c37020e0a045f885b292cb009406393150726021403e8d53063a0c446f592ff05862e9c0148965181b12046068484818f0c4406380451b063552063c025063a0c7c1ef83e105864bfc24084851902031c7a24d839ac2353404a88e70e9a4e1a63bcc930909217e2d1885e95cf548446188159a9a3584473952089df13bc40a4ad984c205049b382af00510d16153851b068923f656c89c109462b9a124cc77168907ee9d88249276223f40fd4b7f8d6a4dac5bf4d7f8cae12726bbc8c305c135d697988ca9ae7293428c8b449ad7090c28c942a81d74c8c610873d01d6231a6b4d10b088d359e14085b28d9b0d4436686b49ac7209ca48839c9ac3005c8ee4d5fa73e17c41d14d5d888232ea6acd33911c135561ea839280231a6c00848f7a69223da47acd5311e9026e2cc809a9193354c46448bb9aa622ea69bc70d1a6d0ad607982b481ef05bc07b4cfb99f60cda6a9d419066d206e045808301220cdc014440784da101a352c22d0d490fee019881a84b715ac1fd40a184b602823a4c3f30e911f662e087d89aa304fcaa74d4f877a441a42bc3bd10ad231ea1e88c691b3324446c4d4d802a47926a5c20f25392f6e05482bd223600a4186c1bd061920565ed88148d7f1afc77f84d5205535269b382b12849077633b84430c2a0774a098d4593c24bbc4a844efa6da13bc2708ef49a871d0c33c4633879e0cdc3194ced864a318c1964ce5888a350a3a9c0ad0ea520c61b892548f3f15f435ec67d03d7257460a41dd8cee18341e7833719da0774440864f0ca20f5494e82c9058208345eb911a83bb07ac33b8445088618544f083cf066e0e4c44a81dd0082025400e801f282e1af43bd92272ab611e42aa91df098e1e7c35f90291ef6262c81346bf89a213a478346bd8cee110c30a83cf066e077402089e1012a0074a0b8ce483bb19dc22282c303ba1decaad913d0cf2193c24080b51061077633b861519ca19dc222844313c20f3c28284ff042e083c10f82210f1247d400a848103ba12120f5c6bf0cee33b40048445088618344f083cf066e1af40f5877b0b1219e410783010ca107ae6d781eb1a8a010415e8095270e0c541898cd083d70fc416082c303d630dc02082170f1135161648d43879234c668684808d7b19dc1f88009088a183430289e1079e0d441aa8217041e1d5c3c482c3074e254c35e4ced8cee110c30a89e117ce229c676867d043e14145494ced997615f2239c473090118a63488cec879f19dca33844501ae34c491b877b227a203c61080eb079e15543144d3f86a650f44584ca99952097c1a743a785860e9c1644ba38eb62e8a470d43d11c134c69318d309a7b1c142814b7f8d9613fa534c36106ba29a225ac4b516fd34ee1f08b7c87670acc161430d99220c341d94d39827a07f2698c0d71a6134de18283ae9a6334c4a334c87990e4a8c8ac4d318cee500c30a844313c2510c2828ce4956b00942234aa9956a2aa2581cb1116060d7458b4ab5aa1a0efc1dc8b1895532ad45548aaa9a4f0c0c1d64b3b8ec22cea186c2b1061a0ec2689c5a90c5e1b541004d0b915a140a319c6510c65341605882ba99f7035ca364bf1824237ac5f84cf78c2a19da367c6cf040133d63b7872e99db1a3c0a14ce78c1a16ca671c707040133863a3872e82bb05540ae802899b7388466bd36d1c8d31663a28c589993056c0a98028880f073420346ad99921ab429a439d873a0b4221cc43908762f2a669c1c30a6d33461958ccf89923d123f8c7f1252d331610e815e998715342a58ab4997f00f473e4aa795662a9c1ae8aaa95cb15045724cbd916222bc1c94cbb9b5e2a4a658c5970b461ad2239c4730a621212657c0b3038611ca561cac311b91bc68fb8b9e8ceb22bc014821d0345180e3ba8603267219d4378864f124d2c3e5878b2706ba2d2236ac5e30da928ee2d28a3a9957185c14f4ca98da20d4a60ac21f1a752fe660a8bf897e315c45f84ca5843e18fc1704ca38c7e068264dc0251b5e15f2649c55524c132162408485190315549c646338c6616ca63ec693052931e66e38cd30d3131c6388870d121131b652c93b716d931a658986ff16852b0e02381a48b8b17142e48ac31f91319e48e8a590a322db2349c5e70d25319616c829498c31d3439f86f28da71b4c3f64c5f8e1a1c444774bad8bca550a111c2231759316e3a882210a09316631988e8876b1c341da4c578e8a18cc3684c4f890212142348564989b1b141454c4b88ce44c2624c939050531163688200987f0fcc16e82df00c2309261cc06105112b6e00e8ada986f0d5418883569863249c9fc4c2f82de01aa613cc27133530ae1b8926e984f0d6c4e34c25880e0a225e2cf811efa12247bf44ef89de13cc7e14bad8e1a16ca56dc01315b51b3e62b86cf0b652e0e5c18bcc96ff2dfc5d68bc4926b150449a4c1d8472268a60dc7110b6517a61f985e922e530568db818b1be9303e387944892a716a44a94c0d8a564e32604d38d0ab61212602c4f9238d2fe68db8dfa97ef1b6475c4bf3818e12025f8c70502852f6e27484eb09ca42d25e9cf0920b6) (ReplayFast.packedGroup 6 0x144c4bec97d16390d5624992ab1812124c20585892826083c4f0889517520d52604c60d09261dec40789e1282625fc89e9285079e0cdc3288449181233e463b8047285231e400f89449813124c40783cf066e194435f868f18112eb65d685b311d234f2382c705098936d634a84c29593275c4cd8513139d28866d98a111c6a044480d4a11959228442858a209b5b19546ba44938c2a124a6a2c2b129150ed61da82bd0761124e6d68493087e35126d9cac50a2a079246bcc7b0051124e6d681a502b2054c0ad83cf066e124c3a688d712a2183422491af0876194401484bd0aca033c24244939b5a06940a9815b079e0cdc4a886790e7a11c497791af087600a463d8493057a30326d8c32726fa0cb26d6c615122d367e6cf8a429b532c941728afe809b03740264ae79b5e2b9a6d3c0231195368e32a88f69b43290c4cd8d9f85ca28f24c7c5c3131e09a26cec4630ac92f5625185150a122f52564c5150a12285253fd36504d129ce80a936d1ef128ee07e821c8b4b169451d8a7f077229ca0f2cac903c9366e82086d92089366671e81891e0910361b5840d04d1365e19186f49b23012c46e4d8d849623726c5c1731b5e550c1444d89842608840d34d6b842248b263fcc7f13ad359e21d806a816f054ca0e8029016e16ca6aed1b5295930266048eff09d640ca6acc6690b1535561308c3099a317348fd4c938da20d5262bc99b13ae0d844e54c45a52616ca538c5e714e130f6368835098631b9c3548c31044e15cc3158926986309843178908984305e48e24c0989ce13a47874bf78b96186a5f4c90917cb18ac3178226950f36bc5434bcd82720c3a5d4d39f08912b9e9d6850495cb11dc24b4ad397ee3af2546c20f23e12a1e88593ad00f517be413910b09fe14042f793ac94fb2b4c141939f050a05ecaa1477f8cae125a316c4550a962b920f2c1e5173a0ef45e6452f8d5e1dfc69d439f890a1204297862c818f0e7c0634a7789e63eda25bc5bd096d283626984eb1de5239e15686d0917f2fa445f8a23094a2f9245fc4a1094e283240ac8150a16143453e4815977e146453b47898a32291a377c6ef0e0a24223abc5c721d914ce9b68faf09b63eda23ec47d1f5112ae2698ec488fb134c7d0440989ce134c8334281827222fa0f7cee909d23e320f2cac915a10776604848082330b8c32f9486822f29dc2878a7c819310d4255407d83de07940fe405f88f6161a008c05f0022077406b83f307da548202fc01100be035c19b405f8022035c03e805f0b9600440ee804101920dd43548ae681930044020809500b2017402f85cb03ba217c6bb8ae703ba045a03ec0110192046414080110192046402f844300fa083c03d82110022010404a805d00be077422283752a420b6c15e8cd08193004406b80110eae017c221807d0022010404a805b00f61e246b084451e8a131c299852d08f901f6008807d02320324140c1e723bd0326008807d0232358402f81dd10be111406491c71e89032600880410232358402f81dd0192110ca0b874d102a239c08bd189050101f600881170812087403e87579926477a204c01101ae00440208d61022e017c0ee885f088611142048c051e8903260648d4c8cbb070c29e40d19266129c543407d80fa0342204cdaf27e230f46aa840906561cf439d830f29ee505a32ccc9103e2364a08bc219022e1d5a02fca8d00bd106632c892680bf197402f84190cba0e0c02f465d83ba017c19b801100822054a90865d0cb230c202fc05f151b035c008405f80be462448b405f802201046a6833700be1104622941703ba30845d48a8c98430044020805f03ba108c6104c0b8e9a315a5f4ca271816128c5f44d39857a0c9202fc01101ae017a671c029027304e469c42818502092202fc0110082025402f8446992701040ef81e70f112ea60088041012a017402d8d4d06aa35645d44c45802201043a6933910292ec63bb8bb087bb0f7416442a7854e29323b9c77319c530969c682c2934b14ac26345778aee3092499c9ad126626925afc499092e4bfc108821f16bd30f61c993f09843025402e805b066e0e4c1808ae697e300fc5f84be187e231125d4c74d10290d169f38a9285030d1414046318c624bfa4a9c3a90ab34e0c187433b855a359a075c6c9118d02162d0859912a5004600880eb083202140088441088a03ac27e804503ba0cec5d4881481d715640ee8085088a00446b580eb112a440c6b94a918a162a422acc0110816245a077cd4d282d03ae03e8085008a00440758d5c810b0044042873f17c200440428ab5004a1d3407794430a0a1cfc99185e128da0b0c3158a93124e3182077c1dd1a9a548432f8659090a324c2ac40859ae23624012944300fa0214223801105922e9c0778c3d119630842be8c9b05fe28d45494d89804a111c0ee9521102a0fcc97f949b058612142408043181a4e342978f45044e217c26140118022361618f82c88023076c00883831b0a11149fc81dd008a2054012833b1753541c5d4807290832104a788a9c908314344204d859e8a2ad400883730afa0b241618ba725d230322acc2430a2e15649d34d83a1a211d48754cbf807232fa5f8c03700763a0a5d4c6c700f6505ca218d4c8eff1d1439d86ee85032ea459f401180220b22076c74d0e8e1a7432b40c797e61212008c0c7063a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x28c65188450966723945994227844e36d27c6cc61286d32fe5f88cbe9cb3171c2e49032859b177c1664ce18e7e33826c8c1a5049a3642723c28d1fb103f6018932c80b3016407e4b6384323fca57cc51315f111f65b1847d1d95045639e811498d7162c437879b107e01e428b84ae8ee311ec39847359f1a3f4c25c8e46835706ac769472d9c4e062477b41ab9f6606ac86f42b5856a00a2384c66b05e119863378660859b0b3402b87348c5f05b463544ab8e121dc4396447d96c612aa1d5cf9d08f9086e2698e58816302c410d862f075506ae0d590c8a0033c1481484dd208d31f663e829e980f151c60345c58b8a461a7fec25f00d200a260ed13718393fae3a192c29a6f3d941668f54983b34dc2d9475784d252fc3ab47918f2230724fec7911fd608d44fe4ff3843e050c4834ff185620b025d4c00917513fae3c88c1d14f12ed623485b2950b10cc3bf44a189422ed42538a849fc7121c2544c1d847a30727eecdd308a117a62f482e09fb3066c0084d07814a03f2519cd07146529b64ca89ef05d612945364fd597861a8c87c4dc5835a075a661ccc31b8a2d0a486c0811219101e203828a8c5b008c18682ba88ab11543164fc58d5224227e1c4d11de5381e04582948be71cf42f94aed851a29d4147844e95c72b8c2a28aec986704247434a579c0e295a5d5c2d7175528c64a28448929f1ddc37b42e385c628c44a745fd8b7a30cc2fe4d778c321bd251dccf91476057a1dac70d0769254e058895281d70dcc0754d459aa635da07cc0f92571344e3bb87a08e231c446a2477387da1dca04dcd53013531e6048946692bf0dbc4af4a6584c629925edc26117b531662cd8c7895d31d3462c462b8c56344a517c263145d18b63168ae89f7f1dfc24c8307120d312e32f8437886e312a792c6a3117d2d465a88b5c886f10dc7924dcf8efe126434c890693771e2c12448fd82821a6c7b9454191fa373c25388fd1376373a0c7d5090a9a15040c74fbd989610f23ebcfe10fae42f27ddc4b513de129c4ca4fb9a0ca4db47c94e07822204347034fa59f024db48144f9d89ce53a27c7c18b031a386265ac23919693dd613a93d09ee720147b6c8c305bd2386979827f0e9a23827b5c2e913e13da6044893c9b9b1cf46e64f6794065272636d1fb10be22ea59cc6a32855280e36e86e121c1259e4b3845093eb08f4a0349c3861e0ad414547898f122ce42868a4e8f13142c3c449b7940626dc4fa83b91385283624b84990e7e31b232dca0d1f7e135477d4435886a196c24b4f6185d6524a7afcaaf1566143c5564de38e664e7c6f14f5d8cae44c27adc4d509d6422a3e8c7d109fd3d5e7ab8f59806a00ec74d4f579de200dc7434dbd9b7a3b5a73ac2771ce9286613b88ca926b24d450c4f5391960a2a7a8c13713112e4e2c08b930b053d0e67580109ba70e1c6e94f25920e1272791c1c31b8d3c3e045881b1deb0aac7474ee384c2312c9c64edd99f2518c6854c4b8052241c62544a1894227fa46ac8d512aa0ba49dc42af855e0c0c40d40918122023e047801080e300c40384ed98ade4c3a5e1c64b17853b2645d926d1d1d3b1e1b9910a836306c403c4c6d8422161a474c8e925dd2fee088810d1bfd2d9e28c8bfa94bb142c4d348d598da2d9c46a8a5c96cf31b49db8b6696bf34345af44a1894227f2031c06301f93b16170895d24ad3af6509949f21f122e645c80289d3f39840848eca9d1f201416d4e7585b2232a716cb491682153c5594a199446151450c44c5898a3d1252bced10212399a46ac50f0a36295a204c40911a9383e87c850b13bd37d68b982e09be730dc1c94ded9a0e2f1a6f5c033007a383a1fdc00b07f5338e13681cd04c20b5c13b82ab19c537a606580d90051379606580d91bc929d653a939e9bcb0904462890c9bc7126424b80f929b1378613a8298976f0b6c10c821f176d319e9d093a305ce319a6eec2dd11760b6c3a68747100a04d48c14ddb900a0b7a5d9c299161a1132250c4a1094e27da542c4a5176524ce4998a85094a2a72483c0f5120d17ce39f85f2937712844dd4dd99b9a140a0f2c5a50a32079224fc8b106ad116622c849e99fb3e549b690688d9f05cc28186978e7a1b3a1d7ccfd29220eba24fc49f216a134487243af875e0eb434b93d895d32ba42a28ae0996f004c65b46cf8e8a1d343674dd5a6da400a6e9c389002100e601c8e9a9b9f23f44df84a515ad37363a2874d0ea21b3a4afc3710021132e4af936684e7524413984ca9ad3129c2848517134d34f62be8d688c7b34f431e4dcb878a0e3a6e4c2e51549371e387853c9b8b15445574dc38dba1b8476f467b8e8619ea6dfc77b23cd1e76084879c8e274d9c3899490916b22d43964dbd821239b246cc76f11b219e245cc8af00d51b463689254815b02b445c4c45885231126ddc58d22c2019a6cec4851b3a120206dc0db019a22ba6dcc35f16e936de9ed905f0e3a4162613cc271395367e312863691f30374463442f91f210ba568c9cb13660efc4ec4abfa6da3e222d7c5af157e28cc1af8ad09a7b453c2104cb5847a08cc4cc4baf975e414a616c033007e387a604ccb520590d56a2f835495e30b941ae8af086ab0d5433b4ac9861e4d9c6164493879e0cdc45a91f286ab18541aa843f09261624a09820f13c214143bd916308160f3c5648d9f1b52) (ReplayFast.packedGroup 6 0x8b4a518a3280bf316c109825900be073413682210ea20fcc1f681cb05324bf40488505133a14344ef421384260f3c30b83f08427017c22282210e86084c3a883f307da10fc28282250c86277c2848a1284b31d0c1f983ed18f209642c4839107de48aca5843ef8b12185c1f7458987de31e41f8c3f307da548402f8213087e18542c443ef98f20fcc1f683ef24f607321f7c67b2a41096663c83f307da4d44a90867b00be11146c441cb8eaa1d0c1f983ed18f219e4a9041218392300a02fc05f059202e47fd405f80be072c05c83ef07e62592043c07f010e00a202fc31d00be048418b81cd0eaa1d0c1f883f307da09646658ccd066219e44ed4ffb80be072a610c5e718411bde2b986f6920f241c24c4fbf9b9a342a7b9c10902223b527b6c5ef1abd3d3e33b89d49e9b044403c4f3f80aa177c6b74f37a0da11ec8474f2fa0d611ec8464c878212321a795d08d21d61c6c8744e19829a1692693c5b71e6d025604880948b9319b42c6402f8b923bc40178e24997f07ac1704c598b4650741444c0f870e1bd259ccb3907f92eae2d48c588f6b1ed470c49fd8b8245622d8c5b1181d05b63bd913c82a305b40a849f5883e32fa0dec1bd1a4d1e464fe85790f21254e0308baa8b2f04f44a942838512168c12f85971eda0a0a11fc23f18f227d205bc15b016d031e63b80c685030fcc14049c3803a270a76ec2631f7d364e6c98edc988b32446224c598b62316247ec26311f9354e6a98f72981f168c607433b84c20cea77dcc3525a611946e6860d26713a36748936d1d5938762af87308c6716cc23486329c331b243f64c4d8eee1bdc5d88c4c9af31b743904c018a9e22f68a38b8f10aa0a843d988bd058526361b780d4926b2784977472b8c261caa116c22d045e08c44d145c9806200ec70c45bb8b923ecc2dd8f9e8b9316f42e490a28a9722fc2a58545126a2f642528c00903f257c194450f9df635e4287843f1e5e3cfc7958e1d1df601544c6893e8a1f207c7468f4d0a1e387477d85bd08823cbc79f8f4f1e6e3fea7a4c8690f0a21aa79bc669091248d42158874903f3d3c7a68f3f0a1e387477d92b308823cba287cf4d0a1e3a347a78f3f1df634243e48877246a3fea287cf4d1e9e19ac2db8109005a321c79b8f3f08ea3d242bd89911df510ae2ec881f0f0e20ec21585f70a1e12a22b3c055006203f413485670f8a144caaf500d831a03f2803c5bd0cd2400e89a8a809ff711dc79b4f2b9df611146bcd36d1e55303e3658c0e9873087c1a98c3886a3485c1a84cad880632b4202448b8052001c4568d79091530f68fd8add18793fce06783371fd7020466447758eea1bca6a1c0cf14c93386605926e930b4a94670822886cb2b3c7b089b880bf02e402f836500be09669b6825888df31e450989df0a1e43e214ec2930021017e63c8c5b07e60fb4a90805f070a084c3a18643053a073413682210ea22a4c97e8504853b0e1c02fc46f130a0a743a1821300bd0a7614e809304421d4454984410a090a760e6826d053a08843a182130ea2190c0d391d91525316e3aa8d4288df0fcc1f6846f01ae548462d867b8eaa19ea62dc0d718b611bc1f983ed0c2a548262dc46f1fd6110c62d87430426190c4a84feb88de0c840e6826d07e60fb47e5c3552a41379663c952088df379430c8323064237949a882210eaa1d0c3a88fcb08de140c26194d31fd53f2e3a182131eef190c5494de5864250040e64db79b6e408c80e87192041346e68d82ba9bbf31e419b8de4983f0e24065c8d3034a31e419b8241034602244578c292a42032c60f4437866e10dc0fd4d358016013c15282cb050d05960b288968b130fb462d95210b1225425bec0b90591147e3578b3301e1117e5be852e818746cc27e8576813f48a43e687a30f8a207401b8623013e117c92480c30a3e34d2682cdc704320b846ef8d048d2f1a5c27f406f801a01bc0a74eab93ae274c2c2851b25de266a719c28d002137564af88609973404c7198f771baa40442de8cb91f96176c80686690bf621b443b8f77006e3aac01f90031baa404480692351fe538ce65c8fcb1baa40442ed8f771912403265cd0131ff63ddc6ea9011202a38cc803900d021a32e47558d031fe538ce80a900d1ff604442208e32a0134c2464e4ffb9eee375480890091ff638cc14f8d0927ae1f2480387e3201a19bc178905b859629d27fdd00920b637548088091051a40347fd8d770cde1b845125009a0b63754808905f1c66024480489d4a0bf3ddc6ea90111a124f5c3e490070fc64e7c80682cb0cde0bc282dcdd50ced415616582f09bab37547198445202b41548014dd59baa401c02a90131eee170c80a913a9bab3ddc21f8dd4a0ab4db47bb45258b7a149468450518b7a33ba822c373146940b63d1915ca02b044480650098cde403231ec5c10c793fce23b9008927324e4a9e48b598f6206a26ecee71ef613747c1461185ae0b02304cc910eda182430888b4836b00a413d830e82a305440da41678e7a059a599cc9116651c9639387250d5e15cc30d4b7d992223945be4fd3855a30fa7e3d3e7098929fe2e18a7e9f870a5c008448b8a0a140439e87450a76122a659ccb30dc21b747e34fa19f4213a47e14fa19f42135477548399fa620e24a7c94f0922238a41cc43308e220e424e4fd388663e7639f874d278d)) (q (ReplayFast.packedGroup 6 0x10fc45188a1005a2244425856d0ad20c8441b889b0f9a1b840c688470a390746408884b114a0e3445081d119fd0e364258445114620f40e8c8231042213c4158d7d110e219c23a889f03a20c8c1c641d18ad615a40e8871f0aa504be344812f097524564159556814702ac05480a29097212c50e8915111611ec5394a8388f62292539c89f09c6212a48ac84b122a138c44f49159096221c48a8a1d89ce229248ac47510ce22442b78c511bae20ba051cd230146355a462c915164120f62b7856d2aa91e6637f8b9687f7022404088c5143901d608f8d5d07f610fc5398f811c3e3df47488f890cda01540168a2500ea14543cc883d095d29ce5398e431c7a37ec4c8866d0a2a2892539ca73207601548b34a738062170c89d8269001601543e69037205a3aba1fdce8d14760fec9b690312052170c33689911b02146c51243fb9ef63e242e083fb230928ee71b8a33a6da387a517cf5b001d2436009801d12191b0e79d90df1f66170c0a741f798f20cdc40282ab115e07f20b7c1590dd205bc8d6824107be377c0fb438387062f3a356c6150d861ab250dc093089d28660a2853f017d277e05788f0931b1acc35588c88eaf301c57542f78b860bda246c48d1e82143a37bc8370ead157e2af951683a704246874187853229d414f4185830a061c0e9405f80be1bda4c2c05f1505259602f8bcc8917017c245494b80be331249ec05f130902be02f80ae815b017c056472580be1c9234bc05f0d2d030e02f80c29273017c49c422780be089a497c05f18f923be02f8a3a8d9f017c367475380be2eb2382c05f0e091d3e02f8db483c7017c0f1474180be2f9209cc05f027101f602f807c8ddf017c602457780be15da34ac05f0ddd18ae02f862a82ff017c0bf467580be19d2349c05f0d251a3602f8c48800f017c003460380be1d4a184c05f061115d602f874e8ae7017c3a0457180be1a52291c05f18a913e602f9122899b017c2ba442980be15ca209c05f0ae10c3602f84f884bb017c266425180be104a114c05f04b9087602f82288403017c10e41fd80be07f20bcc05f03be05740f3800681ab0a7c06a80a904c2172c0bc8201009210fc30c8b7b12b60af412891a9152509462e5820108ee05e4305847b0c324dac05480490986148c3468c630c2e035415e80df18460c340f2824f085209442ffc4cf20f910a6267908884a319b44ca8f7913164062127d07f20ee423c4c58f94840305e430c805f09861a2c34685cb26d6318c5bd8cb102f2035405482610c2e0af414a8ced008e037c69f8c23196e04c409983f3061a319416b820103fa093c8d489650a7211542148b810cda4e8a127c24f03ca29cc66d894b1f71093e128824f0f010a16354898c82f3017c15e82851aaa03540548b7b098605e41e5911a850b037c142430380be0c0a142c2ad057a0354054828502f10c0e16c85fe850b09847e241798b9632c467684c30c36011c65b830b2a7a0d5206ac0a904c2035402388af060633243018081243e05e4261868b0d1e46bc4a8417984c202a406a8047115e0af406f8c791992180c0bc82a90102487c027933103022aa449e8cc308f642347ca8e4f0b7a03f20bcc60301aa0984054830319920af40408047063622bc9988cb118f20a146588c79283e05e426193392a41180e06a826101520c0c6648b7b063601fca088295098609dc88d91ab07690c0e181940b0837017c1308be50d5223ba181c05f04c230c41818c79057a4cc413086032a410c0e06f80d5057a0aa420d8145266231e405c8aa9060611e439995151a6607ec5588b3f277e2d1a181c6d72a96330c8468f95211e16f49ac40d5834a02a41308041115e47bc15e8325008202a406a82610d220204014898d060624ba4c6c05f04c22fa2497c0a9008209840408029028203544698c7901be1b5c15e9331236613f43ef9521055a249c2e98aa9125e25962b284790cb924be50d90f708aa3cbc2fe8f9481ab24bc06f8cb116f60af467685cf0b96093455a82bd266231e4a08893d22360354142c2851f9524f666182bd05522aa467e8565248a19dc0fd8fb8925f03740548261115e068a20ac05f082910a6859936d1f8108ce2a78233228e45f43e042238e8a088a15bc6550852183430282b718891d5600a80230d611c3600a870c8ea31aec76c47438d561acc2d9470d80463bd2358ca1911ed1a1e4c6868719910f461c383c907a11a0623a9546882b0ea420a8a2e8cf703247ae462d89ce13a428743ef866e24f21f6cb0d104e485a007c3ef1e360fb47888f171e3a18b478a86231dd211140078e128c5b0fb4788847707de3c6c1f68f111d0218b42228e128c5b3ba478e92291e3a3ba42e187cd0f463c5c2c4c10b22ba002c89d43ef9e2e3ba41f78e131a120fbc78e8e131dd219a43e3878719ba163c35044aba00e4a6491443ef9dd20fb47888f1d1e2e12ac23a847b1e2a3a048ad8873103a11041f78c5089573c5c78c83ed1e2215ec2208f131e3a19a477492b31a523a044378477107e24bc78a43f3992216cc15d870d0c590fc66d48af103d90fbe2448f1287db4db477443d3a6a64de42898c1087a3324436483d314f6516c13e86b10d52306a1d6c2a91d9109662aa9546845b0f44255416585520eb410c8164844b09dc74742218d0205a2109c5c3201907362868bfe8397) (ReplayFast.packedGroup 6 0xaf419b804908f6033c2f583852a8e0f0c0a98cc9044a52c22f5c5cd009210fc19b82bd08ee033c432847b0342186430b83d51526351c20041a187be11dc1ea82bd066e0684222843f0092173423d80cf0bd621943de95652a4a01ca3dec5cd009210fc19b82bd08ee033c432847b0f7a551c4a847bd8b9a012421f8337057a11dc067886507aa11ec5498d470f79219657494168fa711eca9287d28bd70cdc18e831710ca219c65b8ce114e217ac32a8f8c90cf54f4605812e90cb0cdc6ee806b003e054c683894b04aa1ef6aad952080d700a40af88af1ad601aa34cd53d24a235d46d68d53283650da0d0c7bd066e111421f80490b9a11dc24b8edd120e12643bf873f01da1a64108821f026e190c0d08a930c3201ca3dfd2ff16bd1ef621f8c128f3f1c6483f45ef9dae00dc87088370f8e1e1c871866b0b86400a0a4c6550c2e004456d81490f79141e02b850682930c2c1e783370c1a18140a48957060e26f20a4c617088619541858ca5029223040088605004617bc222819b1baa0b848ce809b04320af406381428bdf185c32a8d210c0a18341e7833706160b0415685b315b6232c008819b0bde1af6183832a8bdf185c32a86050c1a0f3c19b85b30022066c65286290432375433e430b874a458c39e86550d7a179c2f792f3061649ba2f7c61722c61cf43be83a50bde1af42f383350ede1deca9a865516121e7c538910b239e08fc0d282a105524bbc55381450a2a14242a68ba510ae2ffa2f7c3a522c61dbc3be877b0e7a185ca9a8655079e17bc3cf8d6b235619f491892691272442c12092ef14420af46ae8a108f3f1e7c1d245ef874a458c39e865525e649bc92a85e7061717bc3df8c1524620aac15680890caa4bcc1e783370616339a3dfc0430f7d17be32a92f3079e0cdc1d28d6b034a48c41558cc88a573ff422443a58c2e458c3be877b0e7a54d432a83cf074a10fc29584250bde00746d345ef80220cdca0b89551aba225497988c68a57458ca9a83a5087e1dec39e8655079e0cdc6c7804907d3505c54943a58c2e00448b1873d06aa11248858069074a0aac47c861700220d541d2953522c61dec2248069221619542428481152617bc67988830d360e5c295804d1dc50e9630b801106aa11247b68c6f0c1a23f406e82c2841706b410587ff07490f961f483e507ce2dd2431cc2900211ff63358b7883773c143fe8eff10c639fc0dd84771e0506ee3fe8eff037617344318e7f0092114c4328f09088a3c340d2843f0af63c042448867110e223caae888b0e32143c9b584cf1e0d222e545851917d5221e30c95251659219ea4180f91b82125c5068499066e00a432b8219043e1a643148c61152521963fe8eff10c611ec73f41bb8ffa06ec77f48638ffa3bfc0dd88631c221ff42228efe90c73b9c0858f0c8ffb4db477341bb837638447828f0b08823c04786866f1a52349c4378f03107e11d423b8f091cfe15ec56041bb8cee3c2c782811100da19bc0dd81a518d614644d641798ffa05e242cc1111b0117b61b68bce8403011c1008ffc8217042c2e1826b22761f34005902c86a3220c21e85ed06a1213e53083611b71212e5778b9c908f436c38d90dc908b5464549483d96a236949b7442da56e10b2415cc5f2365208e10688f290430f8446c4811918a274a382cd1f2469131e2638d150e0a007c0ba94d906ad1fd65fe854517dd1f4eaad861b089d1efe09a88ca8f7b02244654793820e16b222dc45b0d1e4f9a374c3c9060a0caa13fc27f01d50ece06783b28d1300c4a604659a43a15922b7d0831f263afc04f90748adb04446194215842a492a2b5c24d12c515a62e180fc87c70f8c0334561990a0b0a2aecf61292d154ea9082a9058114de32b80588a3b11943bf4407879e0cdc32840e1859603844614185852e0a7c02e8406822f52f408b85110a362efa046c08d030913e6046920489b302343fa44bb811a50ea231c08d25a110e60468864885b02343df420b811a082a1c6c08d0f25074604687bc82f302344494157811a218a097ca651a7d03c62be8ca281b70e1c07840a7a09241643349056814b036c37440a38b9615c42d9408d811a13a4452808d02ae11ec272889e811b02340e880a3085a055c0f38047014a518c452847b113e133c42c40a582ae08341c6804718f2065c1268199066e02940538029026e229423b8438814f013c45188871122084c44d40a383a205e463c833702ae011c05188af071a22943e9884a814b2a0c0ab40a382ae212c05280ab014e13e418d937108c611ec0518d65025e34ba231c56b0ada15a429b858317d905e60ab8c9f071a055c023817928c6229423d84770b06335432c8cb719a505e61c6815703e232440bc44398a6e33521c6c38d102110b60678156871b0e340ab88a5110e10b4433847909c2227a216c56f0ada1704aab8c19103a10b440993ba871b055c21c844511420e3467f443982ae228c41e838d88ee2084443891510cd04be422812e82af055c0e8d36d1121055e0e8888b114a02340ab838d113e073c42585cf0ade15ac2b68569084a12ec56b88fb15c22b7c23184391be112ee44f884b0b9e5494aae936b09b221621c6c47510ce35f441787cf110e48a4448415782ae212c2e7856f0ad615b42b484750aba1584212898317b22fb466a8dce83a3222c0e888a50882))) (q (q (ReplayFast.packedGroup 6 0xb0c30c8cab00ea0a5416483d5090a021463b8481191620e44d28275132a27bc1d5847d21ce4db4084919282ff0a7c63c86190f260b0c3098cab04aa1e040428d9d08e60e7c395895317c205fa143c0470d26004c00c801502ba3324021814518f20b241f083d507920b0c150875706aa19dca9e860d050e0cec928475783960ff435e872f15562ac417589b28e5f154442b46bd93922c441758b148d3309d414a4693808e076a339c28305b5197e21184468a6b181467344318fc23ca427590ba807300e401f80371d8500e601c8f9e815f520c19b8906806b02bc664400193ea197c39790f5088a1bd42e787570d26110433985d91eae024419b80010dae1af434c85b70cd2340c34785f70a6a21a43c2886b0862121c27a877f08ea3bbc01a8e988eff549442088d303f51d5e01d803713ea197c87a86d7088211147428e8b0bb217f234cc0010d261a6435e867309ee16dc33485d918ba10c2397cdd321e91bc62e78691080d1af675180351df11a6677980351d391a4e77b80351d4119ce74b80351dd9197e5f88e95006a3baa320d25129b219ca059d335016607f2304d10b1aea4e7a06dc6af0c12036a31fc73f14d518ae10895448be7142455644ff92de21d2103c62b09fe110422282c908ee34cc2f986e10b1621a4438886d0f0a1f3c43b863f1f3241cc83d85bd04d2081c435463f8b6e45645c58f908c570b24222909321023e5c23b898b20f118a622286768be7406c810901f202e349c80c45478efe1264347869116c513fe6e984ff0a8e0044a8095468a8f13fc2228d330cee11046488093051a5574164847708f6108ca8c85830b0225ac127820d0be625cc3fa8ae30eae144c2a38a9889ff111427f809324c618aa27fc4450cee13fc7ec832b0022110404885cf1922254440592ef26d61a3c39e87451b9a147439781fb08f611d42b74603894a2fd227fc313062a0114048895f09fe024c0408a2f1922132c0a08603005113fe4af8441088a2a4c008862909fe4ce4315cd33274518a69b382af099517ae05682c68b6b15040a680d08a6f063436e833106ce1fcc3fc81250f3644cc54d44dd8c8245845c5448b9f1e36620e0c0810112070220cc23f083a2b321d2c219100a18a435e4349866e230c29b4335866a487a19dd41f067503460688932827304e41a4817d074a05045d0847b17a50e9609c83288693007ca9e86170afa01d400f86192a7904e600f953d0afa0fb400f953d0bce0a2c2be813902eb0b5c4c680d48273007ca9e82c1027218641f084c28273179c00f828b2a7a1edc12f802b0afa172c00b85a90d1e18a410c91e9195e0b7c39f813908f6351c30c8dd9152504e626e8baf1fd233643369000819b19b466c402b869215f4a1f820f02ea00ac31f821f019a04e419440cd80ca0d24a9e848b02ea18fc01583a50376033419493f10d3653521d2c065069254f42be863f07d90d261a48175005618fc194428780ca18fc30b85b482fb13940dd417582ea111431f848b00ca179c12f83a502fa0a1a1d2c48b0c7e087c2f3825f0bd60e945fb830308320b7a2f5c175088a122c31f825f02fb0fb4107847b009228242c18619115a2a4a0bac63f0056019412f817502fa54f42be83ed019e013445641758c7e00ac2458065043e083c10b81752a7a15f434989970bd60b7c69c83ec8bd7083c0328175042e1a4c32f857d146105d60ba8ca70c7e00ac35f45b5861649421a6c291002100ae03285eb24a2122c31f83a50c7e019424581310bd618ac2f3828906920d340be925104be1a640158047058616d461e8303265201ca2dac59b0b6a0a2419791cb0f7a3dec7c18f6f0de210823dec26926da1f147fc894d20551a6612f813100ca00a42f58a3924a118ae928825f0b9a012c01482ab0d3117ae148813100ca18fc12f83ed008e033c01445278cda0bc2245c5e7066a0a4431f83ed0c7e179c19a820f0522097c0678ac287db185c30c807483d3038416f41e183c207a40fe43e98a4e20cc6464341807e37aa187c03d0076388a0f3c4c927a24d9a0efc03b188e01da0d0c32d065604e41a0830e833f485c27d83ec82ab067c170406b81ae01aa052c84f109501ae0ef81a1066e10fc2e6847700d6202c0b592ef241e36bc5748d4913c20c9c1c2861a80d7111419b81df0b9a029423d954703421dc423b806b0c160e148d5832712e6115430c86170716093c3c08db317ae0bf40aa862b0e5501ae222833703be1734052847b2a8e06843b88477030210fc02480cf115e079c0358371034a35ac8d581531992169c4b98a7b009e115455483e880d70cdc0f388af0302122c0d28d6b2356054c66485a712e601ac0278455238a0fa4a328aa889170e244a840a582b202921f4ce4f21224cbc7ca41e7870236320efc5cd019e037c0d080cd066e10fc02482c129ca077c0f3807312b6505c3728adc83cf18544f083e883bf173423d8445087e012412987d32a4a160c1c98cbd0b42168c2f38211264e0bf46a2911a82ab2f5c949872a822f045c9dc82eb12a9033630c81a1066e10fc024847708f60334195848d0282524434d84c9248236bc18740cd819a53941bf828f0bd5033623d8477009221140f3815503be033424545eb88f6186430b8337087e012467c946313122a4c2c085830e7e08441708e0e8343068430c861707aa) (ReplayFast.packedGroup 6 0x21604282c284bb1b248e2420b98e246ca0e3c573015a0b0a09ec1ad04164d7c21640e78c32124206bc06b07920f7c1f083d5057a02e404880410022110c19b81c70a7e035c18e831708f2054c0cb81910ae61b14664825d14c63a3c8ff8d511086548409e80e718fd035e06b81c780d619f4277413d93c21dd206bc0dd019e035c19b80110d8a110c03583c907be0f841ea82bd017211e409e86d5233a0b6c16e83fd0e9a1cfc9158c1525de374c35e82591ebe161417582331641039ea90806d038e039c5938cf707de1d6c15b40e785ca08ec6e48af715e62c043e080e70f4d0fbe1f28aab164e33dc57a8b1b160a2c4411787c1056e193437f87b10d76055a0e3d5210022071c1728b1b2826128c40841c780222bdc251941315f504f622195210ca6016419b80110d8a27844188be7115e071c194936707de110c19b801f027a4d1c32e8fc6838f54840ce89852826148c0e3852d1e89148e29185648dab00443db919d05ba1cfc91581fa8d8b017466485e70afa01746ea88c70696207a066cfed019919f60488ff30021180e28586028cdf26cc4e9854f13b1125604984948c7f0f8422f45f587121eaa077c0cf0905023e047804125de03ba24ac159104910f60038495087917ae337858a8abb2ba460586d48997218ca904463a1c63b5c7db89812199096612c8a4d0996118c5588259149a145c0df8b3e88c7157412c8a4d08c60efc591851906ea0ada231c25908c646249d3446388c60964526814d001e072463c85eb162a548400c94b902c917ae2ae8259149a2c8c28c82b70ec2072467c8cb70aa2053405f93ab003203aa231c55d18f2275412c8a4d046a0edc1ea83df07922c8c5588b150ec205342a88519035a1bfc3978027017e0adc15087b106b24eaca9087b70d922cbc07384628abb2d1c1f08259274e2d1c2ae86af1c39157612c8d728997146415b425984b22ac4a8c8b3f0996145415b44cb84b21b14558425984b22cdc265850b056d132e12c8b372a2a142459f42598996545415b8c7913aa08bc2659189164615745a385510d4617ac12c8b3c8bd70efc3b086fd0c8a281c5d1455da49e132e2658b47167e145415b83891121132e59f875f0a9a05cc63c89d5045e247c48d8515056e1e9456a816b165e07ec21380e7106a4a3c3268b1515fa0f242fa82a909960592065c15901950e960408197032233242b985ea86cb4bbc39e922a84c309841b2430197160b549a28f2684c3157450f424f93ba2d5c17289f284034b2c47392c883c7319496440f1859218fc44040d9a8c61162051c2c901be0b24010806b079e0cdc16082ad0a6a31ec16481490c0a202401086550892028c00c85b122e637d4100819904a9028e32a8ca52a6a185c05192570cfa01a462c40a387265384180402185820b244108655194a0c8406c8021104254d432a8ca5062a0f3c19b860501461df416482c10642036415685350d1e05940788db31f2a4db48348477049d03c63be873b10420c5432a8ca52a6a185c22a80dd0a721cdc1068dad1b4603c41c940d9879e0cdc15685350d1e052430285cb0caa185c23d80d90aca11e492282611512112206cc0d9074a078a051cd6d0145180e63c8a1117aa180c5e848a38112020463c8337115e23c40d148a19f9222842208445218a43b469290e291434db485d489fa626226e37a82b6912b170ca6f4893865e442a33dc67b1afd22463b686af11a1222e7da936d214915ae8d58d6b0ad5221e6b08d4d008a017401445a1855615cc163453b98f20cdc45489730a7632c42d08389121246ca435c20d1089219e224806b089d05fe737817e90cb008c7a8484f8dc20ada425c08902dd211663c8337121920ce16081f10585194690b86511619209e2338480900b00a413b88f68f530e446bb479d80262382362c159183d00b6016879c8d13170c8ab42238e76088a0bdc17b1acd0896009822480bf1b1402f45b18d962eaa01fc03f0d11166e2cd85b0816f1ea405b426184c23412319ccfb0c651fe665b88ee836b098c0da47e18046270a3d5c3e10a3d1dfe6488c1c8ca31eac62543dd98b21ad215bc2b7168246243de83cf13ae0adc5a092ab1b510ade4768ab307ba2d242bc8e2d056e2c5c32887e1168a1dfc0d683bd2472129c05c8b8f07aa22ca3f0c65111da2acc15b8b1707ba2d2449289210cc61df43fc811a8ca30adc58b8b250f7a0f3c4eb8da90a2e293c3f083590fe50ade15b86510f7a0f3c6d489d68ca30f1c15b8aff18f2275c1748b45253a083449193ff11022f5c32842b78f161ef41e782b687bb20141ee8827137650aa413c3dd100a2d149838b2505ce523457f43dd900a31e4a1588ed1566153458b8805168a31e44eb919b10aa1ecc0d68def149e52dc05c83dc8fc323b4559854d079e275c2bc8923077245c44a884a30fc1201648c86b9079e275c3b791631b5107060e091aa8ff30f3c4eb84a3227a2cc22adc7070ab651e21edc3db0feb037c16447f3861619da3f0cefb16610adea158923055248c410c83c929e64a2c15b89fa8f7b2d1459282eb0eff31e44eb4693865a0064a72439f8b8e170c871433b991231d42448f48850f13a40dd421b9fae05a484b417f843639820aec82714610066021804b008e006400b8015002633240ae869305920c8c1ea83e1050e0a5463c817f053e)) (q (ReplayFast.packedGroup 6 0x187431d82e9097102862e1803104d21f343cd8a9f212d01c633b80399a820962001d0971f3e01c400181810072428c82880931cad00e60388f9f0596425c362803920520a3c1498fd71cae014c2b140399f3e01c4362800301ee060401c909706b202846778e56811b0b2c15580ab011902867cf86c5059631e419b804105223f5c38685df00ae22bc2ab85810076065c790408d9fde1f9484c400380e23e7c1659097214a170c0019029011a38cc1498fd7214635049ea408da12e395c2259197051e1f149e98fd680073e7c85285c300e20b2c84b800320ca0fdc13387c50f9244543f18cdf05de3f5c6a082910891000e1ac8f9f214a170c03880390596425c15e8fef25921894247808d1cae02841488fd70bbe015c16680030aad028685282bd1fde18949b090a2811b429415e8fef0c4a0edc1ac8f9f0b8602e484b84111ab601b40188055232e4ddc07e913b053e1f147908235020a186405081f1011a0f542d740718b4a0bb403881490ced01c67cf803905da01c4165909718f20cdc12c8d41019e3fac0208c79066e22bc0c090291e424d143e287cb222a1fdc66f8fd70afa47bc1978c9b24060d9a176d0a50302425c7cf8e5700aa15a2038c07108910776197833f25aa3ffa038cf9f214a170c16590971fb23c8401d80710a0e3f5a038c01106e234f201ccf9f25fe3b0c01c8071090a1204161938d0a62429497f82cb212e31e491487c50f9a44543cd8cdf1fae254c0ee828f051a428c6a085251cad077684b81dd26ea395a0eec985002101c67cf8ec3212e01c472b805502121b1489d407183ba01c415b92ff0022121424082c319023034405920280e307747cf902900723b0c84b8071214616ec41b82578f8e1e1c6a08c4080e30b2c63c86c504d21f143e687c9222a1e6c3f18cdf1fae0a4413a8e5700aa042403882ed03020fd44f741dd9f3e00e497f90970dae18c463c833706ea077430382c90c1e177c24082c3010a30347eb938d23d6238c84f83030e16429c34e84df062e3c820eecf9f1d86095c2088c790c32181ca9a860f214a120416181dd07fa09642e1922923d618d43e146c58b864292318d09727c2428a315c18d1b0116061658c79066e3e7c7eb9029052a110c84b8cdf0faa44543c687c5268a3c8400c86c511e23ffc4a3909e875f1604315858284c716042c1873d28a10716549838512a103367a2863112be03343899367062205044b88ccf29220714a7b83af0e22098a318c5e1082a18b43188e150a1e17142c687c90fc610c4336894302223c7c25c82f120b64842318c4150c5a17142758e610bc2062442c44158c5a3bac2758fa8819b0cac1e48f4512be033415e8481181a3434974828d0c61033619583b7086218b427783590586105488b8479019a178220ac4eb1f523fd401d8d9f0cda429a131c2630082283c4569417082a37340ce829d0ba1093e1278b531ed6093c5cd43d787ae4cc446a46cd8dea3d9c87c46c5826a29940568e8e812b010c65b80948d174dc426483268bc318b485384eb1e41163601f8268879b122c4ce439d94ba26ba1b6c50d0a3228521a2c02107de09be0c481ba82a3185c010835506163082091c8df19e900860a885cb0dd6008409183850e4a217c35a41518642048c0a8838502461bac2e58021152a31e442f8d45192d054637585cb0042048c63c83370422087c92b826f08862b742c188e912a10086302812302a236fc1a28321063e1bac2e582c1059231ec0108be701ba2dec35a82bb17b621ac5eb41518246504c0a88345063e1bac2e58b7b0d6a15941608c7b00424ac415d4151868a0c8418a831f024631e419b86eb0b9609049b581511096211446b434598f20cdc3b788db0cf1088e9b5850282470e7418a85cb063e088c305837f0526185c1b686eb024622645bd955d18cd048e64885b30d1e1a2c5eb820d042e08642818a930c86048c39f82e10801088e1b6839d0dd6088c5fb85e3068a0f3465843458dd6088c18f8add072646241a2422386da0e7418a831f19221bac2e5860504460ec4106821713c24a74a65436d873a0c5418f85cb0bce0db4154877e873b1bac2e5858d051e47ec1b68655063e1bac010955d0ef61d3a1b6c28f0dd6172c8fd836d0726179c6ea8315063e2ea453a839d15261f4c164436d851e0db440491c48b1b1bac2c685e10b1a0dfc8c4831f0dd60d122d2c01108910d1664885cb1526373436287430d560d122c6c58d06420c7c47686eb0b960a7436685a526d60794007818909aa3932366c315063e1bac36a458d862a0c7c375858d0d9a1b565bd955d15260b441c9861718f235b4a5846cd8b1a1bac2f0c37f15ba193c440458d8dd616348c48a9306fe0c7c64886eb0b9637342f086c58b961ad49b5885f1a96140a2f0cc910e862a348cf43458bca17843b983448b1b0c8418f88ed0dd616342d2c31f19221bac3a1955d0c1617949f68a928b1b172c9b585a5001e22dc16484e509aa11ec843452d96ce2a44069430f861e3baa291cc630d9910b663c833715850fbe1f7843f14750fbe7218e3d1c720fbc71b842d1c7e15ec2918e350e3e38f4336858d10f220fc25784a91aba122423b8e3a8a47148c19181ba8a4710b42728e3e885b0fbc71b8e391c8638f423a847b1c7637ec2448c51105e1f3c23d8dfb2452387a1f7c41f0891) (q (ReplayFast.packedGroup 6 0x24404987cf15421bd415b83d504ce1b345e48f8127ee2e42093ce470d3e111437a82b700ba097c271812711e206a42ec85fd1f6906a60b48441217905a60fa809319f1049e26990d6821f1f1c3c38c11088240da07ec00301fa0c8c18e86f51ece0a5c15b410789a64352082c5b71f6903f618e8323062e01ac22280fd087e041471e8e291c62398c7128e05066200dc0b4868510a10416082911d020e3e047aa85371ee1041e2e382690f9a1e6c0838fcf153e3f7a083c5c704d21f2c3fb87cd0f361f143c28107031a2a7c1519004820f171c81b89610a1a45aa082c6dd1f9e38f481b8f81223a21442e387c512c21e143f740fd888a413c7368fe519724474198843f217e088454f40f78042027603582c8811b1b8c3548303187207a2043c353195241149528b7a80a3053c2de86c2807302743ee8dd0800700e404380030616008495580a3063a0332001c039000601440128e570bca03dc5fb8f9f03520adc0468fd70a322582046c039000601442f280f717ee429c0128e571f3e0adc36e9029035200c413487c5024a44ac04380692216460419781dd1ffe3c842fc8019024e232c7fe808d020d03de04380f7020a4ba207bc6d70072000c0438c79066e03dc4a280fd00320414386809b0b622422082c6d71f3e01440018259020a3b1c8144105800601440128e57214a170c01882690f961fdc3e6879b031a18ac54d82eb1fae224c1b440fd8072000c8528051004a395c79081891f3e170c925946b04b225843e582eb1fae1fdc885832f0bc20da4010902881ef013c01c8003214a009472b80f7214e008481482131f3d03de0018051004a395c03480870026007c74780390c1e0eb402790a50d3e16fc7cf913b02123b0c15e80df20ca2f7c5998aa88157006453240518156000c01c80870886395c0289029004206a47cf91970f9a1e6c147809b0e1a3f5c63c83370e5625642d8818900323c82055c087059600e40289029051e3f5c01081a91f3e000c2218e570062014c2ab858f232e1f2443b90a7214a17941d1913b02123b0c15e912520c901460018039010e110c72b82cb18f20cdc6ad8f9f0d8a00c48cb87c50f9604943fb80ab0f6e0ab4315872b214a042408781050cfe06348068ec3001a014415e906507ee0d8c1b593c30d761b7436f8665214e1a447ff82fb07360e6427c40ab800600e404384431cae0d640558f9f0d8a465c3e2912b242e184c3158109201a3b0c005808d01ee16c400c8f2109aa427c34785e081ef000c01c80870886395c7cf86c5232e1f1489582cb0bca31e419b88c90b660b5c30e82a51fdd02ae001803908860a52043c0030072110c7cf803918f2000c0438359015603dc3628e57232e1f2c3fb8295161a0cbc30b80fd133a0d9c36b88eb296103f6043818d1cad03de012939f1f9502ae67583d5010e0d646788693010e0d641ea8403041e101439e83751932102c5e7803918f2172c11183d6810f3e7c8148039004206a404382931cae465c3e6879b051e3f5c0298617214e429463c861912c212e416981811e4202ac75e955d0c961c6c18e9064815740a41bf8087a05200e401081a91f3e000c63c8025273e395c7eb80870302062479080190972042476180df015654848c4851708fd02ae4f086151b261e22043cf9f007200840d48003004a395c9cf89611fad00e633b8d41010e3b0c01c90a30b7609647cf82cb09ae54fc3e487c707ea1f8c3c382f125ca17ec2c581091fae174c36b8e5704ea218481480931329021e01c82cb214642946a0808704b23e7c055828d1fae176c64e886910e244543e787da815702ac15e90651f3e00e415490a31a82096404390a50b6e0b2c6ad8e5705323784018919704da4f0c3e383f90f0e17ec1ac858f0bae175453f8717077610e41c28a6f0fe22dda055c0391a8242941658fef1f3e123c34440879f3e428c5c58f9f214640a4370935b214900e6851800318f20cdc01c90a50b6e3e7c04382c1059231ec055829f052e099c0208a0f161a1f1417f832f0da604947ff8327064a2e7c9b8909e81573e7c6a090a3000602ac790803b14ea12dc7eb40ab810e41947cf8d41214a36ec190871b214d021e0438ba681430f246864087a14a0af47f786251f3e350466c4003810e01c4224800318f2021c0508f432a41028604380a1004202ac72b8fd90bc102ae0368448814340a4001844900122784043801124aa1ae463c92ef28262044a9583f11d55021e93190971f3e02ac7cf80f701fa40a40508003212e00243628fd704ce177c02b87c5222a086c6b783311fde3ffc0f88087079208b615e8d30810f3c8463c833718f625a426a899d213e050404341f18142000c0048fd701fa40a47cf86c504ce1f1488a821b06623ffc18b8135116903f60509097052635047cf90a30b76310443887cf171503de07b837f205103de001835907aa514c201873d041e14142058c7907ad02ae85185bb04ae2e2a050d0a5212e395c02a8f9f0b860284084913a814342947cf85c31cae00c413487cd0f361f1488a844b212e3b0c05082bd1fde3cfc7eb828f153e40a2050d0a51f3e170c72b803104d21f2443b87cb10061f1488a844b0c2e425c02a800318f241941608c7b014240a414780211fae429c2ef82710e3602ac15d839507820fd45e18387070a08b475e40ab8b86) (ReplayFast.packedGroup 6 0x3b3c092878726d61b5c68093e10b1616442ea85d71d9a199c17d8441097638140c48050801b1c5474d85bd1d86173c0778e871eb20c6475f800d18c60c5436b8eb3031610341df814e81db3b5474d8ed3059216f476185cf01de3a1c7ac883709aa13943e487c71d9e3b4443b87870e524dac36b80ec81df0184164400d9eb200340958ea901de38140c481de81df3b0c22084451d9a3b4c18a93e10dc23aca065c6ff0259016e2a78d78803731e419b86868003016c1088c79066e032c2e786a90cf60c8c0cb85f502a6090418d81990496083400080ef02d2548444e801a82d3552c0de40ef8096000430c8a1b053646cc7fe921725ce478c56a401b883e013c00d40cb80b6066400086f5087e31e4aa5820d1aee06cc1088c61093a05ac20f80cb0a721a2c0fd80608197016c0cc819700021bd421f821118c212744338c250905016e1c4803580b600d40d28045108a000463c8337182a03bc33a405b806a0694022884518f20cdc60a867508ee281201acc79066e012c065847700b61bd40b48081006905a663c833711ba02d419182c680b731e4065804b00b60cdc2e68607088a35ac8bc88dd08d611b42ba88e31212249c08a86f28197012c0008c79066e032c22280ef11b9032e37a804b064631e419b806518f62372032cc79066e0e9202dc05b062e0c6c1c4809d0de9016e1c480650d220df463c83370346069460a805b008a259418c8dcb04160a04469952080cb0e2403281a4813f171c44a40018712000200ac023002a23da000cc79066e000430a85cd087e181c22280cb2a2a05ac0d291ab08f611d40b48c61013d05a69b882c91b8e4e2a04fc001087e11140d285cd009611d48d58c790c2a1864303816b2a2a032c20f833702a61eac2b2870f0a7a1a2c21b806080372aa400d4001a8161bd4000818109fa1f7c23a847b06360564a8a91b3083e31e404f80612a4215bc44b863f1551027e27e87df08ea545404f816883031bd4191838e82d331e46b5913103f5027e00086f5009611d40ac9515236631e419b8081088205ac9b8865d02d100060d2818108ea46cc411853d078611040b584c923aa13f4a88847b0002305424e951518f21b5c0d491d70ba6077404f82591a024c7a0eec4fd2a2254540decc7903f506a617084ca830313f437a9511019654540b4d38b0a3e159204fced321be432404f8fb2827b0f84308898c8207040c0e7813c813315fc04c412f87720d64161947305424c42093c01f00fe1ac46328224823f0aa41e481bd044a0ad2083c62d1cc213ac70a40ff8c5a344207ec4e509c6143a03dc4eb1f9101ce039807b122d03ce363845a81b74ba4645405580060184a8087308037324402a80db0b9a181c599893d003611ec3a082be81b7036c64886ad01e5015602a8f93040e392c36b9081210600c4680858f1a6629fa079cd3304b101568418f930b86081c725843f0c3218545ef907100aa0ff407f913a812331e41fe404f81e61c54030800301fa02442e781070e3e047c631936b2016434c190897712ea170c133804f07c61f34370879b21b2111421f8e67217a00c44a4411f81e6000c03080fd020e024436b8321009f25dc38f89750b86099c3e38787009e399c222844121b2304485e404f8b86099c3e587f70f9a1e6c38f818d006240344b0937906ce013c7f090bd065e17c497d8288820f03f41038e4b020e1b5c08f897712ea170c018900d04d20154838843f26b6420208fc3210121041e83f80fd0122173c38a936b0bfd0246048879f210903f684180910642420c04885cf21b61c54648804b01fa4d349b8868f040a041ca318cc3012646ac29d920f1769041e64880df232a44045a540fda1b6133c86b40f380060184a8040ed8cd6323a048c993108d018600180fd01220184076832302e631e436b825f00960c740a98f670b9a111421f921f22f6202c47492ef0b521cf43a691e308d215744bf94b119a20ae440240ed812231e4030825f00960c7419181531ece179c222806b01da36442b5922b003a0a2c39f88ca81db1b5c5088d5d016f1b746de40918646018436b831d1ece10fc222804b18f201ac0489189016e518c3e88789102a185c03a89f90dba0d741b082751b7a267a048c25f009603b45494065888a1bd2030c31d0122018415b832300ca03cc5499189102a041c22788670c2e01d408f840104ea14b417589ee820f4bec15b40f3a5f2097c02580ed90ca23b40af40b783ea361a032c09100c20adc03285cd282101960a9804b062e0c8c03280ed2396507432880b681db012c0a98c7922f644a497d92ef089e1d3430b86b12961019603292fb101501960a9804b00ca02de4338d71016d01962f88064816f054c63c825f0096113c43386170f26383c3aa880480cb097c034921701da3ef2030c32304be012c0a286f518c206cc2e685e70c3210fc30a8a87016e013c00e806500c2078418b8cb7146a060463c95151b1a237403583c907c2471411582cb01e60a841fe86bd0e5e17cc55740f39a2e447403b87950f2e44ac3e382651f6a4e047b240b78bce15dc928953d0e7a1ddc097807301e60aac06791ab016d02460488323088a43847db85fd0bb2110485f409180ba391c12f869f088a1bd415b8091020e23c4271816921b10246723869f088a1bd415b85b9024e19ac33b858b10e2))))) (q (q (q (ReplayFast.packedGroup 6 0x14ee67d8bc08a7331e44a9453798f23eea200cc790801149663c8bc28a3f31e4a58450799f623a227ccc7911a913ce67d8f22854f31e4153447f98f211fa068cc7901a1137e63c8dec89af31e46b444cb99f61b3a25dccfb1bb112de67d8dcc893b31e4707448f98f232d2236ccfb0ea5032667d80c888d731e463f446998f2309a231cc791b41116e67d86d0887331e4568443799f632ba08acc790229107663c8c56882331e44db440598f222fa201ccfb0d290ff663c854087f333ec57443f199f6342a124cc7904910f8e67d8bca87af33ec63843cf99f6256a1e0ccfb124d0eee67d8908875b31e420e43a598f21612184cc790611090e63c8242874733ec478439f99f62d2a1ceccfb0e1d070e67d81c2873731e44e8439999f623921cbcc792a390e3e67d88dc86fb31e44ed436d98f247321b4cc7913dd0d9e63c899c86c731e4509435399f6505a19bccfb0fd90cc667d88ce861b31e487c430399f6195a17dcc7927e90bbe67d88cc85db31e4505421d99f6087216accfb11610b3667d88ae84ab31e412a42c598f226b2014ccfb00510afe63c89ce857731e44e242b998f2271a15acc7913650a9663c89ca854731e44f9429b98f227c2144cc7913910a0663c89a084e333ec2d9426b98f226d212fcc7913d1097663c89e284af31e44e6424b98f227da11acc791361089663c8a10844731e44ff422198f2274a10dcc791335084e63c89e6841731e44d5420598f2269a0fdcc79135d07d663c89d883e731e451441f198f227aa0f4cc791371078663c89c083bf31e44cc41dd98f226fa0e7cc791449073663c89ec836731e451341b198f227920d4cc791345068e63c8a00830331e4511416b98f2285a0b4cc79135105461868ca6829f1a8c352412da08219a4821412b8b3e2b748fd8c9282472cac0e68aa2822b0db41ce409d813a3882046c1150bce023208ac25d1841041634d8396813b335c04e8e5281f719dc12c409d9c42392c04e8e4f0af6262c4c88e4908ee37f204ec47b08ea0272076c58f19b1031e23a8e3a805b3e64164847b005a03047c986691f2a031c2bd84af107621d423b950f1f21031e10393371c4100b621f80c71f2a11ec7c982071c423a4c23a8f91151e00b2063c2c91f2615ec21f82071c4211dc54784e31f3600847bc818d022206c2060cf97018e081c06040c7a126031c7288f971a661a84164862308ee41e2063cf9701834db483540a1970e226a04ecdfd166a392203ec76f122101dea09803da4c6004201bc8a70145002603b80370012027433b40378cee498c222803700120f3c010803c80ef000c9b68003006e01462748ef0806f00241648051000600dc9b68fb4806f014400185c1006e07cc23c80090cc601f44fe887910f620643e782d500ee31ec050407780ee000a050c0030cee498c1e784431fb2194c185805909a202547d78d51099901f69b68fac806f01440018037158d01461e78037001219dc9318337083e1114027847b2ab6185421f81231f62436c7338b43056e42f42e1851b19dd00f65ee830b025500de00480370a7e498c5f3955b19ea037c66140378592002633b8663001200f400680c700a201f47da8fb11c4a3edc62188790f4613b40e9803680fb19dc01e8051018e00349b6839f04d61f343d1807d006e073c06084f11b7901f601e800d0cee01441cf826b0f9221dc004866321b64564863803d00fa0284161403d807a4db401e800909c23ec203bc8851c4900f615e80090cee498c1e7866300060184222802f007a3ed47128ef11f62062423b8fad00ee310c7db802101da1bc41858881025501de7da8f650c4a498c33b887310f244ac3cd87e51a6e179c69a8076807b002433b8003088a018401782bd08ee00f479e84e521b500f633185c3182e045201bc67700061114030802f0012198c79c8ef11e7a263c2874009806e002423d80fa806f002401e86770cc60034028936d006e0e7c001806104d23cf43e4887722b211d47984009807a3bc4030841f001201f45d34009807a3bc40308fb500120af47b286250cc60b1471240098cee198c0638445057a000c0828fb51eca11e40a48fad001234dc3ec4105820a19da01ec677025a031c22282bd00064db433b84451eca3ed43128003007a198c31e412d828a198c09682bd005e11ec23c800301f63ed47b1863c825b19dc0068051025a39ac7da90e326da216c00187cd08ea1e8c8658f73130d04b633b805100fa0034331812d000611d4231814f150248a430e86230f9a39943d1896d012e322a0a7c5bf21e600343318e25190e3eb2096c67700a24db453b4115a2b21a247fb40c78cee031c082c44501f74db400140c78cee014430a8fb7018e3e0430b86dd056d031e33b8617088a01447db80030022066c2798ef0810b16f4082407d8caa54d433b861700fa10fc955830b13c23294282895080fb4aa433b80510caa0f3c19b8be713c2458c1618085090a229c15582c90a6a0c2c65280c701f601f432c40c7810a031c4b88114825706942458da080a30b24028831901db27840a8405185920b0c010830b19c9003674d936d01de3a1c00684eb1dad003676180ef1d0e3d6474d800d00423acc9a287cd0f3611147028a9f105900367698e9b1d86173c34f80ef1d0e3d6476a80ed0e2a0034754812b106e135427287c50f8e) (ReplayFast.packedGroup 6 0x320c097851302c21adc0078c37273e179c57341438ef6000433b8be7282619e4214864f1f3a1834159939f03fe0e4a09fc75b029d032e44480ca825f1bfc1f587fb02ae0b3c94340eb954a2aac17282b480e72c9c58082e503e900d65888af305ca0a22007c97d057d000667b81d111da00041ba803519ee003c1c49465058603ac121400fa93600060978073000233dc1ba80350712090c6e9800f03120272000c0351ba60dcc0008311057a0374224910b01362edc74782db05ba114430383bb098204fc108843c80e700d4a328373025e0dd400083b715521db4357852f1a76059c99586010e0632940398fc6825f0dd4000803519ee00641c4946506420c74121946308122aa42af816480e7442c2f2809b1bea100c3104001806a0dcc0398cf702aa00d40d3800101c20dd412c80210aba5194035949b28ea171c1618091060a04bc1508b8f164101ce0aa807319ee1d1c01a81a700421bb43219189037e083412194f300d6526c16180eb854203aa039ccf7006a05540d385cd0dca08a40a185e714e208741eb82a100e646240df824301d703ac12c407382aa00d40008ca5034e01ca0a1c03502aa1bb404d8cf7083e000401092ff194a0b8410886430776104c372840304520e6410c842511ee050c0de8cf7009e0dd404841a7871200d20aac03507120004008844e811b2c7417582be80030dd467b843f006a02340a280010a5e519418e82c105920a8406f85ba811b10fc0128cf704b200d473b939703120e241214035811a13f40aa80350eee2ec47e98568806b33dc1ba80350486059628b8103167d055604691b281d716ec0a6830480bf0c1412c403581d6023427e91b3006a1ddc5d8805f187e0ab41e040c3834a00042264035811a33dc01a8025034a00042284035811a13f46148cf7088e000401a81a5182a08ac1208adb05c249a416f80c305421d643b68aa9012209642e38cc306820c12075c08d0de9038697f81bc81330c9c055832c811b023404c83170582023404c8317026a0c6c00c82ab055202ac3ce8db10b460b24035826d23ae0b6430484488133026407082bd050a0cb2070c08d1b5602646308d8f05ba29c406e827e8133496c67b80eb2a2a0dd4070832d07c202442ce817704b2171c1828099020714a411040eb81c216741ba8cf7065a0f8404883b702ee023412c830524b60dd467b85c7035a1bfc12182f507421ffc3dc85aa81c3023418c82c8811b0dd467b833d01d60ca419285cb0dce1aa404683b707920f7c0708d451176026c39c8cbf044e087c15082bd07ca00440e582430df611b41a28bf904b2171c2dd8b0708d2040c17740eb867a0dd467b815501d6172c3548323011a038445d8165197e037c15081a681d70cf40aa8019064e0af4075815318c2376a075c33d02aa0c9c15e83df00320d54011801f01d654f43078ddc86ab00640af433d8d5e0f8419341a7828a16ea0aac2c30556055400881530bf50556164832305860a84a3a8177028a0dd467b81a702aa16ea136cc6111ed05566308154834f0b0c15582a128ea05dc00c837519ee179c13f93ad04da069c0a2822b049a024412c85c71986215c182c2b505df0bac555426d996e54f2004c0091bc90146222800326da01420e8c3751bc904e6237838b09f100ae30b83630c2618640158021051e0a4c161870d05b622ec06e8ddd24ae16c408b402b8c2e0d8c96486130c32074413684b5022e0bbc1828277052204e401580750b4a09542b980dd00510c1638688bb1c0e16c2177c6170c32045c30980191bba09dc148802b00ea20cc12a85730052178409b843f108509b60e8861706c6184c30c8093034a35ac00c88c905b60b7c13b874d0e8e1e4c136869d026e033c014426d8032350a0e8c1d1012634b40d241d18c2e0d8c96486130c3212d408b81d1043e34b40dd82ef0d1e22ec136829105820fbc1db8189067a29e4175820a85df140421f86be83a3232416d82df0b521a3c015873f097503961f580e503a10ace30b82b30022185c1858a7d06a90ace3068617061629f417783550102110c0cb880b25de141c45185b305660fe2177c1a5088624d20f9c1f30b0a498ca0985dd12a107ce89e877b0bba11c454941818c9e195420382ef060a0c44164911b058105ae0b582350a3207ca0b5c16b030214540f9416b83e609340fa8385012645e4285816a86831bfc943872f0ff613aca1c430f8ede489432042d785ae23220eec23b03b900fe1a0803f061d18461468f0e8bff52949cd45fd8cee28dc12c45fb99f63da208fccfb023d16d663c85b4831f31e40c7424f98f2093a08bcc79022d17e663c89f8879b31e41e6406398f2018a047ccfb011d070667d81c08beb33ec6c645f398f219ba2f0ccfb10c9176e63c8a6c8baf31e47ea45d599f622e2100ccfb0401174e63c8cfb110d171e63c86bc8b7731e43ab454799f6151a29accfb0a69147667d851c8b7333ec415441998f210621a4cc79069116ce67d89de8aa731e42a945a599f637a22cfcc7910210fee67d83fa839731e40e5459199f62a122c2ccfb1df5160663c8f4e8aff33ec395457d98f22ce22bbccfb1f7d098663c82608a9731e42a5457599f6332224fccfb093d15be67d86968ad333ec4a7405998f201622b1cc791e49157663c87908a8331e43fc44a198f2128229eccfb0da5)) (q (ReplayFast.packedGroup 6 0x23e222808f0882029c7bf904109563ac2053c10f166a3e1c3828f7c811f111433b808f08f6005436b8045088a1104049842315264e74334812d014e40e42bd8489111e02bc2c884c10c4d023e36b847b00ee4624aa38d871982160c220820d12d6108c091808f057a081c6db81e50d6a318c1da408f92d646246a3849c802b005423d8629011e551c008408fa40611dc220808f0e9a125c0de40158c52005400880cb240605cc22085050d960e7c23281bc81971a0400840158022032c0be82492456093439f862f0bf6005400742498c52480c61a81bc82fb378c2e9805d0882362c36b844502fa557418786028197111465980cb166a366a0bec5cf07b9002e0e080c7088a002c0be8441049209fc7bf9041206a3ac42ec859484ff09fc222933919d20ada13fc27f002211d4aa3800105d909fe22092ff001d092623b800b088a04b4314825882fb031c0e0800b088a05f4124904109563ac404180930cee1104222812d008a09fc37a86af09fa46cc23d84970a7640fca92854a84ff1104550847b274625ac5b34249818e070423b824884db11d4a9242498cda05f423a808304523564255886d1d6e090643b86891d4e02d427284cf03760e8c75a4229888a3ae482b857b132105f60058f7f088a3e1c6ac886f107e11dc077c4452686024c7488677021a12bc28b82c48017111431180ef26863e1c2db844108a62f147be85d9085617dc414886908ba1e1400587ea821f3ae46938eae81df03bc2e1810f0cda4562087c5c3088a21cc43d881d0f9e09a488f8441091240e2077c66909fe48d201dc44501de40f4311803b009e3e0482585b709b900ee81e86231f0211140dd803b021e1b5c7b3817d09aa411a0bec1a70e2a0bda087cf810376111482585b7021e492a077c475209203bc0be410f888a043c82540ef88ee03ba0e0c0c7209a111482e81c120863e24220903b0bb2165423b8eba8383031c222905d209a07047c485bd25f640ec2ec833a8383031c82684412076122422981c104523f4421782318596003a114c445113e110481d805d0ba6362c6f19371165213dc82941c1888a4134220903b20ba17647c48cc70375031e71e8e43018e390433480fb853e03ea063c0c71c7e07042718e44818f28cc71b847b1c3e37ec5198e371c862cd40634227902e21dc9b0421d8022027210cc45100423d120b1c47b0019039646980008073153c8cd885510fa1ecc42987fb10ba129c3af83e70e4622340d687c10dfe2e3c05d87210d06058c0728039071907fe357876d2749038e009801d196e09341c7403981c600e20f7c3870001077601681ee80c70f2403141d186f608da0e0c02107dd005e00b85e0834f173c9b540f98b3203e20d0c01d0f39063e00087bc82db228473d41678b5a003a0b2c3ed053d04761de811c8047008c1f94161873a18ca0abc1c91c3105561b78698829f43bc5494143800215f207cc5a90a3903c61d6823f03ba1062065cdc315a502c6176836101a102ae63d80aa80e71b1c1a94035884a0132007c0350cee003a031cbd70e2209c201ac035001f3794000800f19d6468c065824880b710ec1f88abd005100d6039800f05820b2401a831300b61dec40786391155016e00082b7001e01cc01a831301e2018a01ac073001e31ec1608021065600d4106859707524a741a1947b00b602c43bd80638a2a167a01ac00f00e6008416482c1006a446c374853480b7000415b4035801e01cc01080f918f6016c01a864f1fe2220403140f9a9c64712031c64f0cf21dec4f081f30b52008419580f9028601640318448828706840fe40f984aa20c45648cce80b7003c3fa403580e6003c16480eb0cee003c16480df006a003c16484772a02016c8d1804904b211fc0de8661086a108c07c83e3031d00d6007950100b6468c01a812f04b211fc17485f3056a46942a1839a825f17f486c405b80e6003c164805b01d700840354073806a01cc17482590cee03a601a807305d2096400780e91fe207cc29a83cb17ae523c10681c100321502074c00f058231eca3d803500e60b9400782e904b22f740f98b1b0012203c251859e80e7003c00082b700e6468c5ee80e880e701cc6f2800101d6504c15983a481d7000415b851908c501ce00082b700e6003c33b82a5234603a699880cb819611fa039c3f500b719dc6f24035806a2bec00082b700b601cc67580cb8a360a9a039c6b90a3628f202dc03515f60aec6f2805b001100d600082b7001e468c0398de4801f003c1ea8de5006a2bec00082b700e7504c51e814315f100d600783d507c201cc1cb8de5120a240415d80cb006a4a3c02dc4a303e62bda007c3d5006a032c02d800f05ca0f8459340cb87aa0f7c075403587aa0f2401a405b801e0ba412c82e500b61ae4487890b0196167c94784a303e62c6a065c00f05d20964a09805b87aa06b437f800f00020adc17283b7027e290a007c001056e0edc1ea83df07920f8407582a5006a01cc3b286ff001e088402d80e90a36086a02dc2310eca201c444805b178d003e1ef83d501d60a9400082b70eca0f8403983c9006a0edc00780cb01d3000415b87fb025e223435b86bb05ea30ac15c400f87aa37940b6825701d219341cb858107be03ac1e48035035a0f8403986ff054a08c400082b70eca0edc10d841d09be136440688070572) (q (ReplayFast.packedGroup 6 0x534c7c1409780da002c2e0936d008601b40058f831d220e8ca318097024104662238d3d023102160b78c52808332040de403380663bc402084410661010601980511de2111c23d84e51f6100ce7da80df0066000c0278445088211dc7d98fab1f5a021489c88750f0e4c7c6204033860a00cc1908f8080673ed42e080330842204c3c280411f661b8411340418082110c33e8fab01260a44a318f5512823eba019c67d0066389404194f5019e0e8c2688fae869f033c2ba434989fe4d82113c0851f6a4b142c7822708410cc62748002860b0c142738fb6860b3edc00184e308f63ec207dd10301f508568668fb721c6085428743039e56030438e871f21d90a0e18281f2816302c4177422f911a009c17a949484230a541c3816a83fb16e4a7b407f8026007403f838e83db0f7c8a541eb8576154415f416f8e7a0cda07ac35902de06940ad91ab122635ac12680e3066203d4346416f99d6000415b85151611028e175825880530d640d2815302b635ac675816f00022a9c05182cd0052487c0bdc17b12a1028e1ac81a5014605146758c7b076e0f8412c8001161e11ac15b8b030eba1bfc351822f1b89028e1e48c7a804b33ac00781eb0002022404080f50ce60fec166857505420aa401b91ef004a32fc97481ed161206f447a80a283db01b401e40258102022400781eb01ea15d416691ef19d600940368d8b007a063c000846b03fa2c2417581ec81eb1c341558282815f02bc39386b30d5603d43578303226208447bb40f5a47e10cc31380f5088e112424b868f0b960d22057c4792935001e00380ae8273001c09c40b1800e02c2061c0070185038600380e08257001c0954347800e16d21a2c0070a590d0e0038a94849f001c1274117800e045a1a0c0070bf10cf600383cc84b3001c12c433b800e176a187c0070bad0c3600385c68617001c5fb4309800e154a03ac00700e9050e003814284c3001c1304091800e0242182c0070ac50bde0038c6685df001c25042ed800e31b2172c00712cd0b86003853685bf001c20042dd800e149216cc0070a3d034600380d0859f001c24e42c5800e334215fc00708090aee00383fc856b001c42f41bd800e06f2159c0071329063e003818e8487001c12142a7800e2b72151c0070ed50a1600393a284ff001c9864255800e2102128c00706f90926003836c8483001c9b14229800e0d9a111c00706c508660038346842f001c1864207800e50da0fec007161507ce00382ec83c3001c8fd41cf800e186a0e6c0070f01071600382c48387001c15141c1800e296a0d9c007171106c60038b60833b001c5c64181800e2a720bec00716c90586003822282bb001c0f04149800e2b3a096c00716e1048e00381ce821f001c0e640ef800e06ca075c007036103760038b6a81af001c55d40b3800e2d3a056c0071275029e003893680fb001c5b9405f800e2da202dc2d5069d01660038347158a129c2084037800e017a01acdd30de9001e33b8035014e001c4f0843f25de504c30a81c4800f001c29a89e104a200d4a0988ed006e313a003c0a7006a07cc01b85a9000e111404081950112067424084370166052402c4007a4c6001c3068035087e504c30a85a90a0e2542003c0a70042016c03e85a9006a504c30688ed03e600dc240848508922fcc29884cb1462001c0cc821880b707cc01b8c25006a504c4768037090651c42b2403580b61854306926301ae00841c980350ef6556c95585551ac6203c4f084c7030100d647682550c0a183406b802124c618542498011072600dc16182c912e20c741e48035015a085c10f8749001d02b64f081f3006e0d5c05685390f5a07f406e8483271a343497981c281bb23b4931856503864bcc00740d78c2a03bc09140a3961e2e3c581405980b2261201ec287001500de33b80a70cee00dc931802101ae008401b81f324c6257c01e8fd902920b04040819d032a0cac2cb8308806f00dc02dd2631012003a01bc10f01d6028c10c80a301d611240878677004207cc01b9217099204b4195403781be208401b94130cee03ac0ae85650892181430684fb097a058405480dd00b5057605180eb021e19dc01084ee8147043c33b803728260c74051403781be043c33b80eb0c2a07cc9318393006e011ca318cb702b900de08792630cee18541c9802102fa0cac1a18be7006e003a0bec10f24c619dc30a831101d611241c980df004207cc41089e1019e037415e849f1ffa2a246af939f097e4aac2b284ee81d719dc075810e825b498c8bf800e8147498c051800e82470acc549410fa4c61fcc00740efa4c64aac00740cb87aa2f3c67640778c32000201dc0f112261572005c0c7001600ec03b808f811e40c41a680112966032c00886192745032e3368002811f023c053c6170616003a047c0930006110c070800e80ef002c063803b000601dc7bd840b011e0a447e680a7206214847f3809301964ba45c9898b1902409a065c41b0bf1029e819808f081601dc0538619015f157c2eb40a79ef639641488fcd0596110c8128cdf222a3252047c40b00ee0044000924f10be050c26190328077002c8178b851ef5005625b83528017031c0e0803b0016023c23b808f002a1114220808308ea029c7c38f7d1a5221bc41f80ee814f11140538eb91d5e3adc3348d29048221b2053c4ab0451) (ReplayFast.packedGroup 6 0xa4020400d91da01dc15e80a9001a15d403280e31ad605ea006c2bd003223b403b801129ca00242e582e4801300341ea8008805f078c1004009805e18640068009087e173422283e100d60c8c0d381a5012e055405c82c300ea0ab415983690ade034e175881481731114017809702aa002414a8277087e4bfc006806b064606941f08619034e0f7c1e4860b0b9a02e402482bd08ee11ec2798d4708aa034c05880a5037a16bc11984b481a7002422281a503760d1c824409780121114006806b0646069418c802f0c3210fc2e6833d012e0b0c024847708f6151c05b80c703b208a205bc0b104c60cea04bc00d00d60c8c0048445034a0cf4017829507c20f7c1e48619087e0a8415e87bf012e01d2035c009088a00bc14a800d07c20f7c1e48619087e107c03582c300ea0a843df827f01a602dc1e181530096018414186b103e60aec15f81eb1a9e093a05bc2c3052a0f241f083df016d034e161829507920f841ef80b7078646ac0a9824d0ad6012c0fb892e816f1efc150841f012e0184245833d028e02dc069409783960cec13a822905ba09841278057829a1cba017c5cd005e0004176800e805f000400682bd0012173422282a703c201d4017845b005100be2e684450012003415b82bd00ea0784017812b043e025a017c3d523f9003603b82c900d60b040048445001a03540b9400d801211142e6843f009201ac23d800d064a31ecaae92a506a62a4c6b58575185e0b1409e8138801b31ec18d8c63034a557495283531525002621f84450042070c010843f088a002443381fa801300240e280f7001a085c1c285190451003600485cd038a0d0c07b8057004210fc222841f0292219c1658061005e0b0c15082a928ea526c1b783e5001a068c125829b02c207a40b581f10492191c94386ff0d7605e2006c00d270a04241328e29279e398a0a4c009070a00242e681c50686026c2bf80f700ae008421f8149041e087c65282db0e7e0af41888643059651d4a4d81cf09ea166c22a85650fad073e3218116829317340e28343013610fc02a8115822a0bac1a24055896e1412004c5cd038a0d0c07b80570042111420f8009039e04a42f1805503fe052410f92571be5015612c804f00aa0bac0fa41ff804207fc19541c581ee1b5c30c818e81ef0f5407b41c390ce0b220a4c343234d015e2e680770686008421f8445038a01ac87a82c905860f240a48111021a38047068df91bee382c2df85df00ae262c2ab8e0302bb0b2c686414986b200840358d7128ea526c16483c905860a840778445087e173403b83430f7e0edc338866d03860524108809082930d6437f815d006e0aec0a48261070a2e4c0e5853f1675070e21f85cd049e0ab41558289084a0e141e7811482bb154424d40ef82ba070c077861f02c107fe010806b12e107ee16183c90f7d05265658149094a07a20f6c3af08ea077e24c8649092d07660c6826e839b04240a341c580d6076a0d7c575034901060208fa4835343b42b390c483070aa410c4177831e14641214173856a130a094c1a91642546455581a916425574593818f054a09640c18b1f02522c6c0d78b1d0a32290c1b2922b02e6109c39e81770a0506be285818e825306a4590818f107204a20c1c1a91642060c15282591942155458d84a5158e06a459085552a8e290c12c82a519422c6c25281832aba2c9c027814d1e71060e0d48b212aba2c9c0c185511555060e0d48b212aba2c9c06f854503da2c7a094c50b16390406080838d030604a43c141a98a2a063a0bbc4b107d100e60d6875d094e153c01c4169aa4e29120a5c5710d5207320a3c14703f6557411a81ff0352071447681cb0436052c0b481df035e0efc91788ff109a21241ac87bb100222240ec9305017208a434f8177045e0a020a3c1fb028e052c0b484b109664a0c10241fb83fe0714105822903f60344a9384d683f707fc114820b028e23b40e5821b03be18fca328235117a0a020a3c1fb03fe051c11a955d04a5051e47681df03520efc0a581690dfa07ec0e5821b0d461ebc5d182050452051c12141ff83fe462410541ff87aa14540ff421b829605a447681df0a861524105955d046907fe5ef81fa8297052c1ea81ff0416086c28a81fa84370dd40a541ff8412086a013d14710aa21f43d988530ff6153c37f83bd111a009c8d882f5028a1a7c1ea832a829708a40a582350e0e55740ff81fb04a71454105414b8296082c47681df0aaa094ca9281a906624f041ac841d06d221fc96e85868663201c3fd814b0416155447681df18760a0494382a11a8d052e2bc814b248a03420a5c8ed091e077c61d8c010501051e1ac8f7506d100e601c81470d8100e68cd88550f6608f401c814b004d0c1600580c684831e9410f923e844f033c413416f859605ba0decb8314d22e520b7c369107a0ba41594085810a0f5463d4121824232cc37a800b263e0adc049816e824304849cb84eb0bfd03fe07f866b0861048600586f504b2024c090816f82de0cb2090c09f0016099c3e38787262606f407f86db024106f6501898b0dba1b8407e8d8282df299c1ea824127ee085a090c06d02da19ac370858a812f00048d3800e807b0c8c032400b80da002c273803d1f1601b49b6800a807b01b400584d109c200f419180650022020c55f806d0016107c04b8c0926da)))) (q (q (ReplayFast.packedGroup 6 0x94220804506fe0a346e9834101361c3400a808f822a2052044d36d004e0094476806b06021f2443b87cd107e0dfc1468dd31a82000c04485792aba12a42438561068251945c98479043214fc066831f0182418c91a8f36811301ac012936d1a82374c1424071888e044c0ea83ff1a320324399402580d6048403885cf008a0094aae8089049a25e41e18081104630549159515001e18bc1ee81510e7e318c0fb82e2811301c4220802500d604842e7840b2aba01b4182802701063f0c0398b7f01120da406982b2811301cc205802727ee0b7a039c56904da13f48d99275189901c6012806b00e209344bc83c3011202044118c150c5e240c00781f7023101c603583010f8e1e1c3e6883f004a01b41828121004e020c0458fc3004e102c2bc936d015a111c0018d41056612a49fb8487033e485c46381f918f50096038844100e6024c0008025012636bc4a8407380e2108c220806d060a01cc0658cbb06d20acc17593a080e7009c476806b1f8601c4220804500da0c1409086d70c7e2f8c27e91b3016602d405d80bd04aa1e84079807325ce07f4882853f011d02f69cb934503161f2c0a387f705d60daa05dc0d105de0d1c1ad9397033a043c25181b2816b4bfc6e080f915ca322a038d36d00d602d40498070816b01ac9b680b50173350414240b580d63f0c18087c70f0e02b409040b38f6a09f41d983c0815b1b5c9b684470be235041e0858b0c3a35ea054c06d060a02c4170822708ae206a053c2d71a35023e078822305ba098445e824e80d701ac0138293011e0cb41948293052200241e481e71e89023e03580a7011e01dc0138291052601440548457088602b40588dc1103502b6148829308ae118418c88b48153014403580a7011e172c03b80270526032c170408f804e0a4c0048287011d029e03580270b9601dc148829300da102c0288443060a01d419d81df075e370407c807d88f2036a03ad55d0a4501ae049800900a2110c03b800f056a0384aae954706ca155426184c480730d64a4d947501dd009e0bb8375004e0adc01c807502ee0f6c035403980ea00e40e48cc300ea00e403e8b4303ea09640538b1901520edc0d684a70ece02b45be913e815b053401340a9807201d40e4817719860f5401c807d014e2c640d683e704b207d403a8b43094e1d9c494892b004e0bec8cd92390d82214c05d80bd02020872053c1770f16003a03ec02700ea05dc01c8001056e1454007878b00020adc5898c69035a0ef409f407582ee468c1ea817680d7146c5574041a91a0c3201cd55d0c7e245a013c06b14960964121807d1456051c01c878b14820104253802714a20f9c03a82b70ab617b45248a3f0a121c0435d8a4704b605a203ec3db048501d61ba824280d701ac8d1824280d70f54121405f87c2545c50c832a807333ac0078039028e0ba400d4039a31206045f1851514cd006e0078039003601ac1e28208803700e400d805f16b2142c2868b5d2a2a295202fc01b0072003c02f8a550a322d7430c83871a25017e01c800f01260e14894403980be01d401c807c80bf017c03a407d80ea003c05c8333003601d403e851714a901f603a800f0d4e02e203ac00f00362d6c03583c70666029c16082b1036e29641bf833917762d34106835f00162f5c05a401b80ea01f41fa800f00360e14126809322f20b3a00dc01b07ea08a203ac07d017201d412e401b80360bac03e85190425029e05c8b6c80fb006c17580a704ba003c03e849501ed01f603e845f04be003c30c801b04d60efc69940a7801e07443bb8619070e46cc0c2407d801e186400d8769076e18fc03a825f00fa0f7c1e48c0f064609ac09c88d3035a1bfc352814680fb1a7c607407585d6006a01cc3c90071006e00d807d2aba037402fc3e10255006e00d81c100be145c06e405f8036070403a80b30a32017c096407580360704007807500da54c428c812c80eb01d406e801b0382003c1b7800f060a0d8411b812c80eb1c54007803907a202e200dc00f00ea02cc00d80b911d6037200dc07501661b2400783790e2a545406e80391a56006a03ac00f065e024c03a800f012602e409680dd070a44a4285817c80eb18641c880c3161a0a5a02fc7770ec203ac11d81bf24564fac06b81c100be0efc0a6835b11fe134c322403980d60b7405c806b054604e400788ed047e00e407580a7015a035c08d854f00ea1864054810d02fa0474288869f0f52070201cc06b047e04e437f800f01c6129c175892d12622adc1de80390a9e451c52a885310aa0e443fd87b310fa08bc34f91b081c7038c07bc517028d038e353800e80d704e40718ceb01ee297c03580b902922962035c00f0382051c8c4931d24462964115806b145903deaae8def14b20e0c05c40e381c6055407b814916dd05560aa80b881c7038c0a4800f02e6058455c41738272052437f81ad077a055405c813f16d905563bc815482c32f8c05c415598a6003a09cc24f027202e45aa8149a85a003a09cc375049d04ae22f80b881ef0f6400740e3848a003a05cc0b90af20b6205ccceb123902d62bf829e80eb129c03a40a98482119c219844701f2197c2128014812f11ec2234075894606c2035c4a7004d010611e8239028d00360068077054e002416483c9062e006424284811a1a02d4974805b18ee11cc48b895d099a) (ReplayFast.packedGroup 6 0x1b642f5404b8012001c14c804d063a0c84025809f04ce018c47682c9070a11ec23b8c7b0f8e1e1c3e6879b0f8a1e1401883d301122bb4211873328c635b42bb921680c700240268321013e099c3e48877063a018c23d847700d6023418185c880d71f1c3c387c910ee4d6ca8786d9004a4332031c1db009b001c026806b1c36018c23d84e51ce5018e026806b05920c7c031406b809a002400385c300d601bc04d847b018211dc0508e708137001c004831f1cf211ec2718e7080df001c0048e0906fe0d64164947529360b0c1e482a11cee39a408680ee80d7019c3e387870f9221dc2e187fc809b0024026806b00de3d2c272847b21d101be035804d009200c413287c70f0e1f343cd87c50f0a00240038299083e0e141bf80130b7a0f4c04d832b014e06241698229028e04f408f806f09ca055c79b40a7806209943e487e30012001c796818705963cf49cb8c72813701ac01882650f8e1e1c3e6879b0b7a0134004831f015611dc0c484eb0bfe3d3410a406b809a00c413287c910ee0024053806b08f6030423b809b219e262c86c406b809a029c004831f08f611dc046806b13164342053c03104ca1f1c3c387c910ee4022026c009009a0b2418f80a71e9613ac87640a78b7a013401882650f8e1e1c18f80a70157143c36c85eb1e79029e27581891bce3b82026c2c90012029c055804d08ea058c08481aa8157029c1bf83590cd651d4a4d82c307920a8407781090222058a053c31f006209943e2812500120dfc00980a70156403c76d90eb1e8e4bc4084839505860a8401c866d14a502ae18f80a7006209943e687a3001202ac00481d309e23b7a055c31f070e3a2c28781090e32526c0b540a7863e00c413287c90fc60e141c3837f000e029c07e834101560b2c5de81b90e1102ae74480c51e65029e00382c307923434165803104ca1f243f180a714ae1c22053c31f070e526c053831f006209943e38787004a13c400485ee814f143c38c856d02d5028603387c910ee001c38f913909ca385a04dc5c30e3e44e42728f34811b436427190e0811316f486184e3035101ae27584e31e8d018e003816d09d6386a026c31f00120c7400390f50dee1f1c3c387cd0f46027c01285891d1613ac76f40258cd203b466e4013804a004c675802680830e040134013804a004c004800727990096012804106360c5402240418082004c01281290012003c0c79465009a23b45c3830d077200da026c013009a00940079465062600749b3847b091901361648041804a001c1888317008101160038041834a009a012c0130012001c14f831506260e141c3802505320cfca80804128ca0d02020d367091900960098009000e0c4414f4013804a0114013801306260c541b88381061201aa009c045004e01040098025000e069418d80770156519415a81a11b610116022831500260dbc189946500d501160208013004a001c14a8279008a1a442e58d6d04e10116012832d004a004c003829504ee02aa020c04504b20104189831501fd010602280270026009400381a52662244c18d8129014200dc05183b9008210e2022c00700260a7c18a85d105320c4c01282c105ae0c1c0268e74803f05041398d9526cd004e009800e803b0dc4013401380260c54189802506de0074160860b0c2635247a2401d800e2eca009c00f000e007414f82950bce1a442e58271004a011414587e10026007c7f881b4808b001c00e831b008a0a5200ec025065a04d4003829f052a179c044828b003a009416086130b2e018c2ac4089804a0cb4003829504f602aa022c2fd004a001c0268045019e34c41634025862e0092040c0770569009618c802480db172c03b81e0804b0c442e280070b1a1f3440c8025020e0ddc2184025800e06940128061004e0af41e483d500d64b24114406ba6ce3d12030d18d018e062c70a404586960cda012c31126da001c0d28025231a051c0848e9f09d63a0a012c5c5000e00fc13480071cbe37fc3e487e30f9a1e8c001848123262a5c5fd8e2b05e20e9c0ae40158dc219ac1a44007802a001c00bc19702a606440e385fa800f009c00a804326da23b400b918928c6001c14983211c8e0c746e982c9004a54040224025813e099c3e488771a821164873840908f245648908dba800f0054021802711da020c00b815f026252e48c4955d26da01b4182806b0012110421181ed052e01cc00384170049001eaae80070d26540465880870515001e0e5955d028a0edc19183c900c202dc11482dd049e085c00382610aaa0d843cc81ad0eb6075a035c06d060a0054021802711da020c00b94b902be46242bc936d00060154035834d0886115c038c33b25fe0d02035d36d00062ee42238d4104ce0acc3e68351107e3f8a02ac07700e2313414b4017804e4db400a8055063a374c1bf88b5004e0a4c05c8441002e045a02ac0150086009c041804f11da057c02a8441002e2a4a02ac0150086009c476808328c6013c9b6800300aa0f546568a9280ab005402180270106013c03683050162053c170404f91da01dc31f8be31aee039c27e91b3052e057c67c94b90646052c059813305820ec40534025837a0cec0274015a6da009400a83851ba6003c04082b704b20e040ca806b1a82110421180550a16023202acd8b01360152022cb93068100560448423004e)) (q (ReplayFast.packedGroup 6 0xabc0398059000900760f780068037001c0f78001001e0f7c37a84fd09221aa400f80272a62020c04592fb016a01cc05980bb000a019c161818b002702740794001800e004c37a801b007a0a7c000401b81ca001a009c389000f001c1ac8013003a006c04e809b06be035c050831b0063220c061401d800e004c00d809d0136062c370804a8037004ca0682308027001c00d8013000e0d64a068129031e0fdc06b83230081004e00380130037009c05580910565004e0038359281a04a40c780a308d605c48f785150441001e003801e801f0a5c013400781fa001c00c8321063a0b2416080df28c6033401687710122006a003c0fd001e03f4003831f1b0a0b04aae80df0122004c00dc0e1011d001e07e8007003a0dbc077832b05820b2407e804900360a640418ad901d9006e1648049005a0cac16095012a2e038400d80a70172091c0f2401b8656031c00d80ec800f03bc07e80e1000e0af423d80c9001f0244142400781fa05dc07082c300f601e4003808b01e203b409d80330b620e7a003c2c305420f2407e8007006200e4007401d803a0e4a01cc66b00a600e2018c05f00620732029c0c502220434029404589d2139402240fda81a03ee0488258803f002c07d401b803e006a047c183003500ce047801a805f00bc00d4005800a00ca07bc2cb045903a616580e881e70b5c00d40f18c22006a016c005005903be002841481db001432d40eb827a006a073c1270035038e165824e81c30b2c1a040dd8b42006a06dc2cb061d03660d0801a81af001465940238596008a069ccbf003503461658260819f0b2c68d40cd800a0eaa065c5e9003503266a3801a818f0b2c17b40c5800a4e12061c2cb05bd030616582dc817f0b2c16c40bd9cea006a05ccce3003502de0028fa08163257400d40af9732006a056c0050f1d02ae20b801a814f519400d40a18596094204fc2cb02cd0276165822881370b2c10b4091800a4c7a046c7b700350226399801a810f00147bd407f800a3e1203dc2ad003501e6155801a80df00147bc406b800a3e0a033c0051de1018e0028f8880c30014772405f800a389a029c0051bed01360028f8a8097001477b4047800a3dfa022c0051f45010642780c0806f00147d384e91df100c6002872c804b0dfc0204013800a0772007c00500f63be2003c0051cfa13ac7524005800a001c009800f00020adc01382590ec600940a2801902b200c4067842d0bea093409480370206028c0d7946503420c342a6846b017d00c60038025000a004c013801904b2000415b800f05860aac2fa838f049a14540814025800a0114009c359000a004c013825900620b2416080df05420e040948769008e0c841848037004a017c1864047800a009c01882c906e20e0416082a101be0d64009800706560084023800f06121134012910b11ea3b12023c00504b211ec9cb84e50cc204ba018c005004e0d6401880df057a0f841ea83c906e20e2415b825902521da40078091006e0c3405187b727820ae412b8751100d00c6002835905860a84a4d947507aa0f24012c129012200dc30f830c800b0094003829f00120014018936d1cbe170c03387c910ee012c023809c8097464c8ac809a808f002415e8e2b2326455a002c00700a600243a582650f921f8c3e688190f461f1409280250062031c00980770fce000c72f8e2f1bfe19b45fd8637000a048c179859306ba0be201fc1530ad6093403f8f52806300fc0188025000e0a7c13280090f9a1e6c9b69031031a018403c403f809a018c012800700260c9c14a82c102ea0094025803f009a018c029800700260c9c14a82c118f6172c023806b00d22c341a8857505aa0354057808680d700fc003844880c70b24026c04d059600fc01894bf0f921f8c9b680030222149a026c04d00960c8c01f936d000600940038295006252fc3e6883f0026219c0348b0d06a2121c088866d095901360258323007e0094003829500320b0c0318e75026e4db4026847c80c70b0c1e48d0d00960c8c01f936d009a006c01894bf0f9221dc2e180251d963ab476086dd031a4564173840c80970094003804b007e06940ec814700c304444454053804a001c14f404ba6da170c01f8025000e0184037403f804a001c004829e804b4db4025803f000600840258007004a397c1478fdb00a6171449f403f804a012c0038e5f006201ac1324025804a001c031832100960e1401f804701be518c0bf406380c600c40444063806252fc3e48877004a0c8418e85c30096000c01f804701be018c147808d08f2027c336898b22aa427204fc00702221cd2046c0250642012c1c280d880c7012c0038450807f076c012c007009600fca5f87cd10321f9c0128063000e012c01f94bf0f9221dc001808d00420c7c72e809d0cd248d404dce5508f225ec72d408d809600940038e1500c639842788e5b08f2262c72a40898fd252fa012c025000e012c01f94bf0f9a20642e18884804b012c01281890b8601be42c800280d71f243f1804b000e112c0018d41030e044482a40258b860094025828f1dfa12e40888002804b012c0128f2680c70b2418f804b019901360858002804b001c01f94bf0f8e1e1c012800280970024026831d0642018c164847b009643b427190e880970024003804d0642027c13380630f8e1e1c025816d1cd6) (q (ReplayFast.packedGroup 5 0x26c04e835f014214f4061401d852a03ac06a4013800e006c000800d0b96009c14a800300260b02006c0010006001c160832d003a0a54006401d8006001c63d8099059201a443340158002000c00382c10036002404380150b96009c14a8013003223b4a3184d100d5004e19280ad0d22004a00ac087185a005200dc0070006000403b8009034a054c0ad8c7b035e0b346b585a7003614ac14a401b810203a4184830b01b236c200ac06f00c60134193832d0e3613b4207807f0c46011c26d810500d5000e00a8007062e000c00d801d052a47fc014400387c20f241ef800100ee072c00f802700420af401285af037a0294001802b05c23002012c001004e184c00a8317000e01dc018802e8007008415e801f002a0c8c0008077001205bc04680c90676534c29980028043007c000807700420b0c00080270c260f24003800901ee00ba010c05306d1007e00a8323000e0004004808709ce013200ec0010bce005418b8019000e01dc00d801d003e008404f803f017d008600380150032039c1a7401f800e000403b801507c20c5c2f3801b003a054c1e483df003205141618793054202f401f80d101c6030401d872e803b04a419a80f50146220c112401b800e005419183e10032000403b804d01b6050c073834f02c90056000807700120f8400785cb26d602da007c00f0001001e0128001000e0a740108009033603ba003c00100ee005400d80010592037c00c80210012001c1c294630199001e118800700020ad400a8313003631ec00c8009003a0e4c168849f0e7a1d143a680cb0891001e0038176803b00040108009032606640a9815b016203742ea857508761bbc066401b863a00560008021001f00240774007800200241b8937e80030004007800719e1003e00d800f002a00045f18c290129006e00a800f008600041ea80650036102c04a8c530e7a364c549401b86fe3f6200ac00700020f5400781211a3a0c945e7837505823f0c690801119da017404285cf15b202da007c007053e03ea003c02500030004003801b002a00647ee800f0df2009c02a804e802b000400e800f002a0b0400d800718f60cb41928113004e1aa4a9888b501060abc07982ff019d0056003801d0002003c1ef83c9003618fc00f8113004e54c404580350d5200dc01682bd006602cc00a804508f2025c00280bb0406022200ac04b00c2189400a4033800e000401395310106006c02a402d83960b0c15080f3013a0344060805701c5006e000800700360064016801d059223b423d8027196e5494027402d863a365a00dc01b003a001c000800f058218fc164802d064a009c06f95310106) (ReplayFast.packedGroup 3 0x8009000a0044309860b01060d340038003179e01dc1ea88b5058202bc63d802316f60262004c0090006001c0058bcf07aa35c406a82c08013000400585cb00ee0024172400b800e000c1ea8ceb19e21a4a002cceb0007000c007804300020034003800b088601dc00b831b06460d341648c7b000a016c038400f80060004028800d0b96001c005844300ee00240078093052202a403a833b075e03e4113807d03bd003e0018001001a172c003807700da0044103823101a50036001800f0002002400b88ed2ab20332001c0030582006c000800700ee0b2463d8015001a009c0098019003a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33621 : (runProg 6 (evenMask 217) (s33621,get4 s33621 0) p33621).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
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
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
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
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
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
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1454 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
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
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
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
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2355 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2372 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2397 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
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
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2496 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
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
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2982 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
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
  have Z3177 := (m.sepC 61 (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3930 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4115 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [19, 22] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4209 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [19, 55] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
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
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [31, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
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
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5883 := (m.poolC false [9] [30, 46] 1 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 18] [30] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6004 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 40] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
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
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6147 := (m.poolC false [9, 40] [46] 0 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 53] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6167 := (m.poolC false [9, 57] [46] 0 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6206 := (m.poolC false [17, 39] [30] 1 0 (by decide))
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6242 := (m.poolC false [18, 24] [30] 1 0 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [18, 34] [30] 1 0 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6268 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [18, 40] [30] 1 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [18, 45] [30] 1 0 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6411 := (m.poolC false [24, 33] [46] 0 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [27, 39] [30] 1 0 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6468 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6471 := (m.poolC false [27, 40] [46] 0 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 39] [30] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 51] [30] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 53] [30] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6575 := (m.poolC false [34, 39] [46] 0 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 53] [30] 1 0 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [39, 53] [30] 1 0 (by decide))
  have Z6647 := (m.poolC false [39, 53] [46] 0 0 (by decide))
  have Z6648 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6671 := (m.poolC false [40, 57] [46] 0 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6699 := (m.poolC false [45, 57] [46] 0 0 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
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
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 36, 45] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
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
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [17, 36, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [17, 39, 40] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [24, 34, 39] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [24, 39, 45] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [24, 45, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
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
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 39, 40] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 40, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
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
  have Z7778 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 40, 45] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 39, 45] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 39, 53] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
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
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h20 h24 h42 h44 h82 h86 h88 h90 h100 h102 h104 h108 h118
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := posOk (f:=f) (i:=86) ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mpr h86)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u22 := (R u86 Z1076 86)
  have u26 := (R u90 Z1288 90)
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u106 := (R u42 Z2136 42)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s33621 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3596,Z7594,(R u1 Z3 1)⟩,⟨Z723,Z4857,Z723,Z723⟩,⟨Z1648,Z5863,Z1648,Z1648⟩,⟨(R (R Z2673 u20 20) u36 36),Z6722,(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩⟩,⟨⟨(R u100 Z176 100),Z3854,(R Z7715 u104 104),(R u100 Z176 100)⟩,⟨Z961,Z5030,Z961,Z961⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),(R Z6104 u82 82),(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,⟨(R u49 Z2920 49),Z6890,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z354,(R Z4193 u20 20),Z354,Z354⟩,⟨(R u90 Z1265 90),(R Z5221 u20 20),(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨(R Z2237 u108 108),Z6250,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨(R u63 Z3140 63),Z7109,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨Z565,Z4692,Z565,Z565⟩,⟨(R u90 Z1432 90),Z5605,(R u90 Z1432 90),(R u90 Z1432 90)⟩,⟨(R (R Z2501 u104 104) u108 108),Z6570,(R (R Z2501 u104 104) u108 108),(R (R Z2501 u104 104) u108 108)⟩,⟨Z3316,(R (R Z7231 u82 82) u104 104),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3645,(R Z7641 u118 118),(R u65 Z27 65)⟩,⟨(R u79 Z752 79),Z4899,(R u79 Z752 79),(R u79 Z752 79)⟩,⟨(R (R Z1735 u36 36) u38 38),Z5968,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2705 49),(R Z6753 u82 82),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3976,(R Z7750 u104 104),(R u1 Z211 1)⟩,⟨Z1023,Z5054,Z1023,Z1023⟩,⟨Z2038,Z6136,Z2038,Z2038⟩,⟨(R u42 Z2971 42),(R Z6914 u82 82),(R u42 Z2971 42),(R u42 Z2971 42)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),(R Z4245 u20 20),(R (R Z403 u88 88) u104 104),(R (R Z403 u88 88) u104 104)⟩,⟨(R u90 Z1330 90),(R Z5264 u20 20),(R u90 Z1330 90),(R u90 Z1330 90)⟩,⟨Z2300,Z6310,Z2300,Z2300⟩,⟨Z3200,(R Z7130 u104 104),Z3200,Z3200⟩⟩,⟨⟨(R Z613 u108 108),Z4739,(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1469,Z5693,Z1469,Z1469⟩,⟨(R u113 Z2530 113),Z6615,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨Z3375,(R Z7251 u82 82),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3696,Z7664,(R u65 Z62 65)⟩,⟨(R u79 Z785 79),(R Z4925 u20 20),(R u79 Z785 79),(R u79 Z785 79)⟩,⟨(R u100 Z1848 100),(R Z6022 u118 118),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6826,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z271 u22 22) u38 38),Z4034,Z7783,(R (R Z271 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),Z5124,(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1124 u82 82) 86) u88 88) u118 118)⟩,⟨Z2125,Z6167,Z2125,Z2125⟩,⟨(R u63 Z3037 63),Z6993,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u65 Z452 65),Z4424,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨Z1370,(R Z5308 u20 20),Z1370,Z1370⟩,⟨(R u42 Z2349 42),(R Z6466 u104 104),(R u42 Z2349 42),(R u42 Z2349 42)⟩,⟨(R u127 Z3251 127),Z7159,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨(R u79 Z658 79),Z4765,(R u79 Z658 79),(R u79 Z658 79)⟩,⟨(R (R Z1522 u22 22) u26 26),Z5744,(R (R Z1522 u22 22) u26 26),(R (R Z1522 u22 22) u26 26)⟩,⟨(R u49 Z2547 49),(R Z6644 u104 104),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3465,(R (R Z7288 u82 82) u118 118),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3767,Z7688,(R u65 Z126 65)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4979,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1897,Z6068,Z1897,Z1897⟩,⟨Z2855,Z6847,Z2855,Z2855⟩⟩,⟨⟨Z300,Z4100,(R Z7831 u104 104),Z300⟩,⟨(R Z1180 u88 88),Z5183,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R u44 (R u42 Z2147 42) 44),(R (R Z6207 u82 82) u104 104),(R u44 (R u42 Z2147 42) 44),(R u44 (R u42 Z2147 42) 44)⟩,⟨(R u44 Z3091 44),(R Z7036 u118 118),(R u44 Z3091 44),(R u44 Z3091 44)⟩⟩,⟨⟨Z512,Z4542,Z512,Z512⟩,⟨Z1413,Z5485,Z1413,Z1413⟩,⟨(R u102 Z2389 102),(R Z6544 u104 104),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨(R u63 Z3268 63),(R Z7192 u82 82),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨Z703,Z4808,Z703,Z703⟩,⟨(R u90 (R u86 Z1544 86) 90),Z5832,(R u90 (R u86 Z1544 86) 90),(R u90 (R u86 Z1544 86) 90)⟩,⟨(R u113 Z2621 113),(R Z6696 u118 118),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3546,(R Z7379 u104 104),Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3615,Z7611,(R u1 Z7 1)⟩,⟨(R u15 Z734 15),Z4880,(R u15 Z734 15),(R u15 Z734 15)⟩,⟨(R Z1656 u88 88),Z5869,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨Z2682,Z6728,Z2682,Z2682⟩⟩,⟨⟨(R u100 Z182 100),Z3873,(R Z7721 u118 118),(R u100 Z182 100)⟩,⟨Z967,Z5034,Z967,Z967⟩,⟨Z1978,Z6112,Z1978,Z1978⟩,⟨(R u49 Z2932 49),Z6897,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u24 Z365 24),(R Z4208 u20 20),(R u24 Z365 24),(R u24 Z365 24)⟩,⟨Z1273,(R Z5243 u20 20),Z1273,Z1273⟩,⟨(R u44 (R u42 Z2243 42) 44),Z6262,(R u44 (R u42 Z2243 42) 44),(R u44 (R u42 Z2243 42) 44)⟩,⟨(R u127 Z3154 127),Z7114,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u44 Z580 44),Z4704,(R u44 Z580 44),(R u44 Z580 44)⟩,⟨(R u90 Z1436 90),Z5629,(R u90 Z1436 90),(R u90 Z1436 90)⟩,⟨(R (R Z2505 u104 104) u108 108),Z6580,(R (R Z2505 u104 104) u108 108),(R (R Z2505 u104 104) u108 108)⟩,⟨Z3321,(R (R Z7236 u82 82) u118 118),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3663,(R Z7645 u104 104),(R u65 Z34 65)⟩,⟨(R u79 Z757 79),Z4903,(R u79 Z757 79),(R u79 Z757 79)⟩,⟨Z1785,Z5996,Z1785,Z1785⟩,⟨(R u113 Z2738 113),(R Z6772 u104 104),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3990,Z7755,(R u65 Z226 65)⟩,⟨(R u86 Z1051 86),(R Z5061 u20 20),(R u86 Z1051 86),(R u86 Z1051 86)⟩,⟨(R (R Z2051 u36 36) u38 38),(R Z6143 u104 104),(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u90 Z2995 90),(R Z6964 u104 104),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4249 u20 20),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨(R u90 (R Z1338 u82 82) 90),(R Z5286 u20 20),(R u90 (R Z1338 u82 82) 90),(R u90 (R Z1338 u82 82) 90)⟩,⟨Z2321,Z6338,Z2321,Z2321⟩,⟨Z3222,(R Z7135 u118 118),Z3222,Z3222⟩⟩,⟨⟨(R Z617 u108 108),Z4746,(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1490,Z5705,Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z6620,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨Z3397,(R Z7256 u82 82),Z3397,Z3397⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3733,(R Z7669 u104 104),(R u65 Z68 65)⟩,⟨(R u79 Z789 79),(R Z4932 u20 20),(R u79 Z789 79),(R u79 Z789 79)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z6027,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨(R u63 Z2815 63),Z6831,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u86 Z276 86),Z4044,(R Z7800 u104 104),(R u86 Z276 86)⟩,⟨(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),Z5136,(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1128 u82 82) 86) u88 88) u118 118)⟩,⟨(R Z2133 u106 106),(R Z6174 u82 82),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u127 Z3051 127),(R Z6999 u118 118),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u42 Z466 42),Z4458,(R u42 Z466 42),(R u42 Z466 42)⟩,⟨Z1381,(R Z5312 u20 20),Z1381,Z1381⟩,⟨Z2358,Z6472,Z2358,Z2358⟩,⟨(R u127 Z3255 127),Z7169,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z671,(R Z4772 u20 20),Z671,Z671⟩,⟨(R u90 (R u86 Z1531 86) 90),Z5750,(R u90 (R u86 Z1531 86) 90),(R u90 (R u86 Z1531 86) 90)⟩,⟨(R u49 Z2551 49),(R Z6651 u104 104),(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3491,(R (R Z7292 u82 82) u118 118),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3793,Z7693,(R u65 Z130 65)⟩,⟨(R (R Z887 u20 20) u22 22),Z4990,(R (R Z887 u20 20) u22 22),(R (R Z887 u20 20) u22 22)⟩,⟨(R u102 Z1905 102),(R Z6076 u104 104),(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2871,(R Z6866 u104 104),Z2871,Z2871⟩⟩,⟨⟨(R u15 Z320 15),Z4112,(R Z7849 u118 118),(R u15 Z320 15)⟩,⟨(R u24 Z1192 24),Z5189,(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨(R u44 (R u42 Z2151 42) 44),(R Z6218 u82 82),(R u44 (R u42 Z2151 42) 44),(R u44 (R u42 Z2151 42) 44)⟩,⟨Z3110,(R Z7042 u82 82),Z3110,Z3110⟩⟩,⟨⟨(R u15 Z519 15),Z4552,(R u15 Z519 15),(R u15 Z519 15)⟩,⟨(R Z1419 u20 20),Z5500,(R Z1419 u20 20),(R Z1419 u20 20)⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6555,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3273 63),(R Z7199 u82 82),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨Z709,Z4812,Z709,Z709⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5836,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2632 113),(R Z6703 u118 118),(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3557,Z7426,Z3557,Z3557⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3620,Z7631,(R u1 Z18 1)⟩,⟨(R u79 Z744 79),Z4890,(R u79 Z744 79),(R u79 Z744 79)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5915,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2688,Z6736,Z2688,Z2688⟩⟩,⟨⟨(R u100 Z186 100),Z3879,Z7729,(R u100 Z186 100)⟩,⟨Z1006,Z5044,Z1006,Z1006⟩,⟨Z2003,Z6123,Z2003,Z2003⟩,⟨(R u113 Z2947 113),(R Z6905 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u24 Z372 24),(R Z4212 u20 20),(R u24 Z372 24),(R u24 Z372 24)⟩,⟨(R u90 Z1315 90),(R Z5247 u20 20),(R u90 Z1315 90),(R u90 Z1315 90)⟩,⟨(R u44 Z2249 44),Z6270,(R u44 Z2249 44),(R u44 Z2249 44)⟩,⟨(R u127 Z3165 127),Z7118,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z593,Z4720,Z593,Z593⟩,⟨Z1440,Z5650,Z1440,Z1440⟩,⟨(R u49 Z2515 49),(R Z6594 u118 118),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3326,(R Z7240 u82 82),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3680,(R Z7650 u118 118),(R u1 Z38 1)⟩,⟨(R u15 Z761 15),Z4909,(R u15 Z761 15),(R u15 Z761 15)⟩,⟨(R Z1789 u36 36),(R Z6004 u104 104),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2745 113),(R Z6811 u104 104),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R u65 Z237 65),Z4002,Z7763,(R u65 Z237 65)⟩,⟨(R u86 Z1058 86),(R Z5070 u20 20),(R u86 Z1058 86),(R u86 Z1058 86)⟩,⟨Z2083,Z6155,Z2083,Z2083⟩,⟨(R u90 Z3006 90),Z6974,(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u65 Z434 65),Z4327,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1343,(R Z5290 u20 20),Z1343,Z1343⟩,⟨Z2330,Z6412,Z2330,Z2330⟩,⟨(R Z3228 u118 118),(R Z7145 u104 104),(R Z3228 u118 118),(R Z3228 u118 118)⟩⟩,⟨⟨(R u15 Z630 15),Z4750,(R u15 Z630 15),(R u15 Z630 15)⟩,⟨Z1496,Z5727,Z1496,Z1496⟩,⟨(R u113 Z2538 113),Z6627,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3451,(R (R Z7274 u82 82) u104 104),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3756,Z7674,(R u1 Z90 1)⟩,⟨(R u79 Z793 79),(R Z4936 u20 20),(R u79 Z793 79),(R u79 Z793 79)⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),(R Z6034 u82 82),(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R u127 Z2837 127),Z6836,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R u86 Z285 86),(R Z4056 u20 20),Z7816,(R u86 Z285 86)⟩,⟨(R u24 Z1136 24),Z5146,(R u24 Z1136 24),(R u24 Z1136 24)⟩,⟨(R u44 (R u42 Z2138 42) 44),(R Z6190 u82 82),(R u44 (R u42 Z2138 42) 44),(R u44 (R u42 Z2138 42) 44)⟩,⟨(R u127 Z3062 127),(R Z7018 u104 104),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z486,Z4496,Z486,Z486⟩,⟨Z1389,Z5441,Z1389,Z1389⟩,⟨(R u42 Z2367 42),(R Z6507 u104 104),(R u42 Z2367 42),(R u42 Z2367 42)⟩,⟨(R u127 Z3259 127),(R Z7176 u82 82),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z691,(R Z4779 u20 20),Z691,Z691⟩,⟨(R u86 Z1535 86),Z5824,(R u86 Z1535 86),(R u86 Z1535 86)⟩,⟨(R (R Z2593 u82 82) u118 118),Z6664,(R (R Z2593 u82 82) u118 118),(R (R Z2593 u82 82) u118 118)⟩,⟨Z3498,(R Z7341 u118 118),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3800,(R Z7698 u104 104),(R Z162 u20 20)⟩,⟨(R Z940 u20 20),Z5000,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1917,Z6091,Z1917,Z1917⟩,⟨(R u24 Z2879 24),Z6878,(R u24 Z2879 24),(R u24 Z2879 24)⟩⟩,⟨⟨(R u79 Z335 79),Z4120,(R u79 Z335 79),(R u79 Z335 79)⟩,⟨(R u24 (R (R Z1205 u20 20) u22 22) 24),(R Z5209 u20 20),(R u24 (R (R Z1205 u20 20) u22 22) 24),(R u24 (R (R Z1205 u20 20) u22 22) 24)⟩,⟨(R u42 Z2155 42),(R (R Z6226 u82 82) u118 118),(R u42 Z2155 42),(R u42 Z2155 42)⟩,⟨Z3119,(R (R Z7046 u82 82) u104 104),Z3119,Z3119⟩⟩,⟨⟨(R u79 Z544 79),Z4638,(R u79 Z544 79),(R u79 Z544 79)⟩,⟨(R u90 Z1423 90),Z5506,(R u90 Z1423 90),(R u90 Z1423 90)⟩,⟨(R u127 (R u79 Z2437 79) 127),Z6559,(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3293 127),(R (R Z7220 u82 82) u104 104),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩,⟨⟨Z714,Z4838,Z714,Z714⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5855,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2636 113),(R Z6711 u118 118),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3575,Z7450,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3639,Z7635,(R u65 Z22 65)⟩,⟨(R u79 Z748 79),Z4894,(R u79 Z748 79),(R u79 Z748 79)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5959,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2693 100),(R Z6741 u104 104),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R u1 Z195 1),Z3883,(R Z7741 u104 104),(R u1 Z195 1)⟩,⟨(R (R Z1019 u82 82) u88 88),Z5048,(R (R Z1019 u82 82) u88 88),(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z2025 u104 104),Z6131,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨(R u113 Z2956 113),(R Z6909 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z390,(R Z4240 u20 20),Z390,Z390⟩,⟨(R u90 Z1321 90),(R Z5257 u20 20),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨(R u44 (R u42 Z2258 42) 44),Z6284,(R u44 (R u42 Z2258 42) 44),(R u44 (R u42 Z2258 42) 44)⟩,⟨Z3194,Z7124,Z3194,Z3194⟩⟩,⟨⟨Z603,Z4733,Z603,Z603⟩,⟨Z1453,Z5659,Z1453,Z1453⟩,⟨(R u113 Z2526 113),Z6600,(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨Z3353,(R (R Z7246 u82 82) u118 118),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3689,Z7657,(R u1 Z42 1)⟩,⟨(R u15 Z765 15),Z4919,(R u15 Z765 15),(R u15 Z765 15)⟩,⟨(R u100 Z1799 100),Z6015,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R Z2774 u38 38),Z6820,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨Z247,Z4018,Z7767,Z247⟩,⟨Z1065,Z5098,Z1065,Z1065⟩,⟨Z2102,(R Z6162 u118 118),Z2102,Z2102⟩,⟨(R u63 Z3024 63),Z6979,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u65 Z446 65),Z4358,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1355,(R Z5301 u20 20),Z1355,Z1355⟩,⟨Z2344,Z6454,Z2344,Z2344⟩,⟨(R u63 Z3247 63),(R Z7154 u104 104),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨(R u79 Z647 79),Z4757,(R u79 Z647 79),(R u79 Z647 79)⟩,⟨Z1503,Z5738,Z1503,Z1503⟩,⟨(R u49 Z2543 49),(R Z6639 u104 104),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3456,(R Z7279 u82 82),Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3762,(R Z7683 u118 118),(R u65 Z115 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4962,(R u49 (R u1 Z827 1) 49),(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1892 u38 38),Z6056,(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2847 127),Z6842,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R u86 Z290 86),Z4078,(R Z7827 u104 104),(R u86 Z290 86)⟩,⟨Z1168,Z5169,Z1168,Z1168⟩,⟨(R u42 Z2143 42),(R Z6198 u82 82),(R u42 Z2143 42),(R u42 Z2143 42)⟩,⟨(R u44 Z3085 44),Z7026,(R u44 Z3085 44),(R u44 Z3085 44)⟩⟩,⟨⟨(R u90 Z497 90),Z4532,(R u90 Z497 90),(R u90 Z497 90)⟩,⟨Z1394,Z5458,Z1394,Z1394⟩,⟨Z2378,Z6540,Z2378,Z2378⟩,⟨Z3264,(R Z7184 u82 82),Z3264,Z3264⟩⟩,⟨⟨Z695,(R Z4783 u20 20),Z695,Z695⟩,⟨(R u90 Z1539 90),Z5828,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2597 49),Z6672,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3517,Z7359,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3816,Z7709,(R (R Z166 u20 20) u36 36)⟩,⟨Z950,Z5008,Z950,Z950⟩,⟨(R u102 Z1959 102),(R Z6096 u118 118),(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R (R (R Z2909 u88 88) u104 104) u118 118),Z6882,(R (R (R Z2909 u88 88) u104 104) u118 118),(R (R (R Z2909 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z344 79),Z4168,(R u79 Z344 79),(R u79 Z344 79)⟩,⟨(R Z1259 u26 26),(R Z5216 u20 20),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨(R u44 Z2197 44),(R Z6231 u82 82),(R u44 Z2197 44),(R u44 Z2197 44)⟩,⟨(R Z3123 u108 108),(R (R Z7051 u82 82) u118 118),(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z555 79),Z4678,(R u79 Z555 79),(R u79 Z555 79)⟩,⟨Z1428,Z5596,Z1428,Z1428⟩,⟨Z2454,(R Z6564 u118 118),Z2454,Z2454⟩,⟨(R u127 Z3297 127),(R Z7227 u82 82),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨Z719,Z4853,Z719,Z719⟩,⟨(R u24 Z1621 24),Z5859,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R Z2669 u20 20),Z6715,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3586,Z7568,Z3586,Z3586⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3602,Z7596,(R u1 Z4 1)⟩,⟨(R u15 Z726 15),Z4858,(R u15 Z726 15),(R u15 Z726 15)⟩,⟨(R Z1653 u88 88),Z5864,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨Z2678,Z6723,Z2678,Z2678⟩⟩,⟨⟨(R u100 Z177 100),Z3861,(R (R Z7716 u104 104) u118 118),(R u100 Z177 100)⟩,⟨Z964,Z5031,Z964,Z964⟩,⟨(R (R (R u102 Z1974 102) u104 104) u118 118),Z6106,(R (R (R u102 Z1974 102) u104 104) u118 118),(R (R (R u102 Z1974 102) u104 104) u118 118)⟩,⟨(R u49 Z2921 49),Z6891,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u24 Z356 24),(R Z4194 u20 20),(R u24 Z356 24),(R u24 Z356 24)⟩,⟨(R u90 Z1267 90),(R Z5235 u20 20),(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨(R Z2238 u108 108),Z6254,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u127 Z3151 127),Z7110,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z567,Z4694,Z567,Z567⟩,⟨(R u90 Z1433 90),Z5607,(R u90 Z1433 90),(R u90 Z1433 90)⟩,⟨(R (R Z2502 u104 104) u108 108),Z6572,(R (R Z2502 u104 104) u108 108),(R (R Z2502 u104 104) u108 108)⟩,⟨Z3317,(R Z7232 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3647,Z7642,(R u65 Z28 65)⟩,⟨(R u79 Z753 79),Z4900,(R u79 Z753 79),(R u79 Z753 79)⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5982,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2706 49),(R Z6754 u82 82),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3978,(R Z7751 u104 104),(R u1 Z213 1)⟩,⟨(R Z1045 u22 22),Z5056,(R Z1045 u22 22),(R Z1045 u22 22)⟩,⟨Z2039,Z6139,Z2039,Z2039⟩,⟨(R u42 Z2977 42),(R (R Z6915 u82 82) u118 118),(R u42 Z2977 42),(R u42 Z2977 42)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),(R Z4246 u20 20),(R (R Z404 u88 88) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u90 Z1333 90),(R Z5265 u20 20),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2303,Z6311,Z2303,Z2303⟩,⟨Z3201,Z7131,Z3201,Z3201⟩⟩,⟨⟨(R Z614 u108 108),Z4740,(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1470,Z5694,Z1470,Z1470⟩,⟨(R u113 Z2531 113),Z6616,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨Z3378,(R Z7253 u82 82),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3697,(R Z7665 u118 118),(R u65 Z63 65)⟩,⟨(R u79 Z786 79),(R Z4926 u20 20),(R u79 Z786 79),(R u79 Z786 79)⟩,⟨(R u100 Z1854 100),(R Z6023 u118 118),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z6827 u118 118),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z272 u22 22) u38 38),Z4036,(R Z7792 u118 118),(R (R Z272 u22 22) u38 38)⟩,⟨(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),Z5125,(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118),(R (R (R u86 (R Z1125 u82 82) 86) u88 88) u118 118)⟩,⟨Z2128,Z6168,Z2128,Z2128⟩,⟨(R u127 Z3045 127),(R Z6994 u104 104),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z455,Z4428,Z455,Z455⟩,⟨Z1371,(R Z5309 u20 20),Z1371,Z1371⟩,⟨Z2352,(R Z6467 u104 104),Z2352,Z2352⟩,⟨(R u127 Z3252 127),(R Z7161 u118 118),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨(R u79 Z659 79),Z4767,(R u79 Z659 79),(R u79 Z659 79)⟩,⟨(R (R Z1525 u22 22) u26 26),Z5747,(R (R Z1525 u22 22) u26 26),(R (R Z1525 u22 22) u26 26)⟩,⟨(R u49 Z2548 49),(R (R Z6646 u104 104) u118 118),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3467,(R Z7289 u82 82),Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3769,Z7689,(R u65 Z127 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4987,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1899 102),Z6070,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨Z2859,(R Z6849 u104 104),Z2859,Z2859⟩⟩,⟨⟨(R u15 Z305 15),Z4104,(R (R Z7832 u104 104) u118 118),(R u15 Z305 15)⟩,⟨Z1181,Z5184,Z1181,Z1181⟩,⟨(R u44 (R u42 Z2148 42) 44),(R (R Z6208 u82 82) u104 104),(R u44 (R u42 Z2148 42) 44),(R u44 (R u42 Z2148 42) 44)⟩,⟨Z3099,(R Z7037 u82 82),Z3099,Z3099⟩⟩,⟨⟨(R u15 Z513 15),Z4544,(R u15 Z513 15),(R u15 Z513 15)⟩,⟨(R (R Z1415 u20 20) u26 26),Z5495,(R (R Z1415 u20 20) u26 26),(R (R Z1415 u20 20) u26 26)⟩,⟨(R u102 Z2394 102),Z6546,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3269 63),(R Z7194 u82 82),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨Z706,Z4809,Z706,Z706⟩,⟨Z1553,Z5833,Z1553,Z1553⟩,⟨(R u113 Z2622 113),Z6699,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3547,(R (R Z7381 u104 104) u118 118),Z3547,Z3547⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3616,(R Z7614 u104 104),(R u1 Z8 1)⟩,⟨(R u15 Z741 15),Z4881,(R u15 Z741 15),(R u15 Z741 15)⟩,⟨(R Z1657 u88 88),Z5870,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R u100 Z2683 100),(R Z6729 u118 118),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨(R u100 Z183 100),Z3874,Z7722,(R u100 Z183 100)⟩,⟨Z969,Z5035,Z969,Z969⟩,⟨Z1999,Z6118,Z1999,Z1999⟩,⟨(R u113 Z2940 113),Z6898,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨Z366,(R Z4209 u20 20),Z366,Z366⟩,⟨Z1277,(R Z5244 u20 20),Z1277,Z1277⟩,⟨(R u44 (R u42 Z2245 42) 44),Z6264,(R u44 (R u42 Z2245 42) 44),(R u44 (R u42 Z2245 42) 44)⟩,⟨(R u127 Z3162 127),Z7115,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u44 Z581 44),Z4710,(R u44 Z581 44),(R u44 Z581 44)⟩,⟨Z1437,Z5638,Z1437,Z1437⟩,⟨(R u49 Z2509 49),Z6587,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨Z3323,(R Z7237 u82 82),Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z35,Z3665,Z7646,Z35⟩,⟨Z758,(R Z4904 u20 20),Z758,Z758⟩,⟨(R Z1786 u36 36),Z6000,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2739 113),Z6783,(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3992,Z7756,(R u65 Z227 65)⟩,⟨(R u86 Z1052 86),(R Z5062 u20 20),(R u86 Z1052 86),(R u86 Z1052 86)⟩,⟨(R (R Z2052 u36 36) u38 38),(R Z6144 u104 104),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u90 Z2998 90),Z6970,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u1 Z414 1),(R Z4251 u20 20),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u90 (R Z1339 u82 82) 90),(R Z5287 u20 20),(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2326,Z6340,Z2326,Z2326⟩,⟨(R Z3224 u118 118),Z7136,(R Z3224 u118 118),(R Z3224 u118 118)⟩⟩,⟨⟨Z618,Z4747,Z618,Z618⟩,⟨Z1493,Z5706,Z1493,Z1493⟩,⟨(R u113 Z2535 113),(R Z6622 u118 118),(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨Z3417,(R (R Z7258 u82 82) u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3735,(R Z7670 u104 104),(R u65 Z70 65)⟩,⟨(R u79 Z790 79),(R Z4933 u20 20),(R u79 Z790 79),(R u79 Z790 79)⟩,⟨(R (R u100 Z1867 100) u104 104),Z6028,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨(R u63 Z2824 63),(R Z6832 u104 104),(R u63 Z2824 63),(R u63 Z2824 63)⟩⟩,⟨⟨(R u86 Z281 86),Z4046,(R (R Z7801 u104 104) u118 118),(R u86 Z281 86)⟩,⟨Z1129,Z5140,Z1129,Z1129⟩,⟨(R Z2134 u106 106),(R Z6182 u82 82),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u127 Z3056 127),Z7000,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z470,Z4468,Z470,Z470⟩,⟨Z1382,Z5432,Z1382,Z1382⟩,⟨(R u42 Z2360 42),(R Z6488 u118 118),(R u42 Z2360 42),(R u42 Z2360 42)⟩,⟨(R u127 Z3256 127),(R Z7170 u118 118),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z683,(R Z4773 u20 20),Z683,Z683⟩,⟨(R u90 Z1532 90),Z5751,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u113 Z2569 113),(R Z6652 u104 104),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3493,Z7331,Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z139,Z3794,Z7694,Z139⟩,⟨(R (R Z889 u22 22) u26 26),Z4991,(R (R Z889 u22 22) u26 26),(R (R Z889 u22 22) u26 26)⟩,⟨(R u102 Z1906 102),Z6079,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u24 Z2872 24),(R (R Z6867 u104 104) u118 118),(R u24 Z2872 24),(R u24 Z2872 24)⟩⟩,⟨⟨(R u79 Z328 79),Z4114,Z7850,(R u79 Z328 79)⟩,⟨(R u24 Z1202 24),Z5190,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u44 (R u42 Z2152 42) 44),(R Z6220 u82 82),(R u44 (R u42 Z2152 42) 44),(R u44 (R u42 Z2152 42) 44)⟩,⟨Z3112,(R Z7043 u82 82),Z3112,Z3112⟩⟩,⟨⟨(R u15 Z531 15),Z4628,(R u15 Z531 15),(R u15 Z531 15)⟩,⟨(R (R Z1420 u20 20) u26 26),Z5503,(R (R Z1420 u20 20) u26 26),(R (R Z1420 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6556,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3274 63),(R (R Z7200 u82 82) u118 118),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨Z711,Z4827,Z711,Z711⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5837,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2633 113),(R Z6704 u118 118),(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3559,(R Z7437 u104 104),Z3559,Z3559⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3632,(R Z7632 u118 118),(R u65 Z19 65)⟩,⟨(R u79 Z745 79),Z4891,(R u79 Z745 79),(R u79 Z745 79)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5939,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2689 100),Z6737,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨(R u100 Z187 100),Z3880,(R Z7730 u118 118),(R u100 Z187 100)⟩,⟨Z1016,Z5045,Z1016,Z1016⟩,⟨Z2016,Z6124,Z2016,Z2016⟩,⟨(R u113 Z2952 113),(R Z6906 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u24 Z373 24),(R Z4224 u20 20),(R u24 Z373 24),(R u24 Z373 24)⟩,⟨(R u90 Z1317 90),(R Z5254 u20 20),(R u90 Z1317 90),(R u90 Z1317 90)⟩,⟨(R u44 Z2252 44),Z6272,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨(R u127 Z3166 127),Z7119,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨Z594,Z4724,Z594,Z594⟩,⟨Z1445,Z5651,Z1445,Z1445⟩,⟨(R u49 Z2518 49),(R Z6595 u118 118),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3327,(R (R Z7241 u82 82) u104 104),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3682,Z7651,(R u1 Z39 1)⟩,⟨(R u15 Z762 15),Z4910,(R u15 Z762 15),(R u15 Z762 15)⟩,⟨(R u100 Z1796 100),Z6006,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R Z2750 u118 118),Z6817,(R Z2750 u118 118),(R Z2750 u118 118)⟩⟩,⟨⟨(R u65 Z238 65),Z4004,(R Z7764 u118 118),(R u65 Z238 65)⟩,⟨(R u86 Z1059 86),(R Z5071 u20 20),(R u86 Z1059 86),(R u86 Z1059 86)⟩,⟨(R u42 Z2084 42),Z6156,(R u42 Z2084 42),(R u42 Z2084 42)⟩,⟨(R u90 Z3009 90),(R Z6975 u104 104),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u65 Z437 65),Z4328,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1344,(R Z5298 u20 20),Z1344,Z1344⟩,⟨Z2339,Z6436,Z2339,Z2339⟩,⟨(R Z3229 u118 118),Z7148,(R Z3229 u118 118),(R Z3229 u118 118)⟩⟩,⟨⟨(R u15 Z634 15),(R Z4751 u20 20),(R u15 Z634 15),(R u15 Z634 15)⟩,⟨Z1497,Z5728,Z1497,Z1497⟩,⟨(R u113 Z2540 113),Z6628,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3452,(R (R Z7275 u82 82) u104 104),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3758,(R Z7676 u118 118),(R u1 Z91 1)⟩,⟨(R u79 Z794 79),Z4953,(R u79 Z794 79),(R u79 Z794 79)⟩,⟨Z1871,Z6038,Z1871,Z1871⟩,⟨(R u127 Z2840 127),(R Z6837 u118 118),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R u86 Z287 86),Z4064,(R Z7819 u104 104),(R u86 Z287 86)⟩,⟨Z1141,Z5166,Z1141,Z1141⟩,⟨(R u44 (R u42 Z2139 42) 44),(R Z6194 u82 82),(R u44 (R u42 Z2139 42) 44),(R u44 (R u42 Z2139 42) 44)⟩,⟨(R u127 Z3063 127),(R Z7019 u104 104),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u90 Z488 90),Z4500,(R u90 Z488 90),(R u90 Z488 90)⟩,⟨Z1390,Z5443,Z1390,Z1390⟩,⟨(R Z2372 u38 38),Z6536,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u127 Z3260 127),(R Z7178 u82 82),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z692,(R Z4780 u20 20),Z692,Z692⟩,⟨Z1536,Z5825,Z1536,Z1536⟩,⟨Z2594,(R Z6668 u118 118),Z2594,Z2594⟩,⟨Z3500,Z7343,Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3810,(R Z7703 u118 118),(R Z163 u36 36)⟩,⟨(R Z941 u20 20),Z5001,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1923,Z6092,Z1923,Z1923⟩,⟨(R (R Z2906 u104 104) u118 118),(R Z6879 u118 118),(R (R Z2906 u104 104) u118 118),(R (R Z2906 u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z340 79),(R Z4124 u20 20),(R u79 Z340 79),(R u79 Z340 79)⟩,⟨(R u24 (R (R Z1208 u20 20) u22 22) 24),(R Z5210 u20 20),(R u24 (R (R Z1208 u20 20) u22 22) 24),(R u24 (R (R Z1208 u20 20) u22 22) 24)⟩,⟨(R u42 Z2156 42),(R (R Z6227 u82 82) u118 118),(R u42 Z2156 42),(R u42 Z2156 42)⟩,⟨(R Z3120 u108 108),(R Z7047 u82 82),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z545 79),Z4644,(R u79 Z545 79),(R u79 Z545 79)⟩,⟨(R u90 Z1424 90),Z5507,(R u90 Z1424 90),(R u90 Z1424 90)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6560,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3294 127),(R Z7221 u82 82),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨Z715,Z4846,Z715,Z715⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5856,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨Z2645,(R Z6712 u118 118),Z2645,Z2645⟩,⟨Z3581,(R Z7451 u118 118),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3641,(R Z7636 u104 104),(R u65 Z23 65)⟩,⟨(R u79 Z749 79),Z4895,(R u79 Z749 79),(R u79 Z749 79)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5960,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2695,(R Z6746 u118 118),Z2695,Z2695⟩⟩,⟨⟨(R u1 Z199 1),Z3885,Z7745,(R u1 Z199 1)⟩,⟨(R Z1020 u82 82),Z5049,(R Z1020 u82 82),(R Z1020 u82 82)⟩,⟨(R Z2027 u104 104),Z6132,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u113 Z2958 113),(R (R Z6910 u82 82) u104 104),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z400 u88 88),(R Z4241 u20 20),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u90 Z1324 90),(R Z5260 u20 20),(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨(R u44 Z2261 44),(R Z6286 u118 118),(R u44 Z2261 44),(R u44 Z2261 44)⟩,⟨Z3195,Z7125,Z3195,Z3195⟩⟩,⟨⟨Z605,(R Z4734 u20 20),Z605,Z605⟩,⟨Z1454,Z5660,Z1454,Z1454⟩,⟨(R u113 Z2527 113),(R Z6603 u104 104),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨Z3357,(R Z7247 u82 82),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3690,(R Z7658 u118 118),(R u1 Z43 1)⟩,⟨(R u15 Z766 15),Z4920,(R u15 Z766 15),(R u15 Z766 15)⟩,⟨(R u100 Z1800 100),Z6016,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R Z2775 u22 22),Z6821,(R Z2775 u22 22),(R Z2775 u22 22)⟩⟩,⟨⟨Z249,Z4020,(R Z7768 u118 118),Z249⟩,⟨Z1075,Z5099,Z1075,Z1075⟩,⟨Z2109,(R Z6163 u118 118),Z2109,Z2109⟩,⟨(R u63 Z3025 63),(R Z6980 u118 118),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u65 Z447 65),Z4359,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1356,(R Z5303 u20 20),Z1356,Z1356⟩,⟨Z2345,Z6455,Z2345,Z2345⟩,⟨(R u127 Z3248 127),(R Z7155 u104 104),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4760,(R u79 Z648 79),(R u79 Z648 79)⟩,⟨Z1504,Z5739,Z1504,Z1504⟩,⟨(R u49 Z2544 49),(R Z6640 u104 104),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3458,(R Z7280 u82 82),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3763,Z7684,(R u65 Z116 65)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4963,(R u49 (R u1 Z830 1) 49),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1893 u38 38),Z6062,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2849 127),Z6844,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R u102 Z291 102),Z4080,(R (R Z7828 u104 104) u118 118),(R u102 Z291 102)⟩,⟨(R Z1176 u88 88),Z5170,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨(R u42 Z2144 42),(R Z6200 u82 82),(R u42 Z2144 42),(R u42 Z2144 42)⟩,⟨Z3086,Z7031,Z3086,Z3086⟩⟩,⟨⟨(R u90 Z499 90),Z4536,(R u90 Z499 90),(R u90 Z499 90)⟩,⟨Z1400,Z5460,Z1400,Z1400⟩,⟨(R u102 Z2382 102),(R Z6541 u104 104),(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3265 63),(R Z7185 u82 82),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z696,Z4800,Z696,Z696⟩,⟨(R u86 Z1540 86),Z5829,(R u86 Z1540 86),(R u86 Z1540 86)⟩,⟨(R u49 Z2598 49),Z6691,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3519,(R Z7360 u118 118),Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R (R Z167 u20 20) u36 36),Z3817,(R Z7710 u118 118),(R (R Z167 u20 20) u36 36)⟩,⟨Z951,Z5009,Z951,Z951⟩,⟨(R u102 Z1968 102),Z6099,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R (R Z2910 u88 88) u104 104),(R Z6883 u118 118),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R u79 Z346 79),Z4174,(R u79 Z346 79),(R u79 Z346 79)⟩,⟨(R Z1260 u26 26),(R Z5218 u20 20),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨Z2229,(R Z6232 u82 82),Z2229,Z2229⟩,⟨Z3124,(R Z7052 u82 82),Z3124,Z3124⟩⟩,⟨⟨(R u79 Z556 79),Z4680,(R u79 Z556 79),(R u79 Z556 79)⟩,⟨Z1429,Z5597,Z1429,Z1429⟩,⟨(R u44 Z2465 44),Z6566,(R u44 Z2465 44),(R u44 Z2465 44)⟩,⟨(R u127 Z3298 127),(R Z7228 u82 82),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩,⟨⟨Z720,Z4854,Z720,Z720⟩,⟨(R u24 Z1624 24),Z5860,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6719,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3589,Z7577,Z3589,Z3589⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3613,(R Z7598 u104 104),(R u1 Z5 1)⟩,⟨(R u15 Z730 15),Z4877,(R u15 Z730 15),(R u15 Z730 15)⟩,⟨(R Z1654 u88 88),Z5865,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R u100 Z2679 100),(R Z6724 u104 104),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u100 Z180 100),Z3866,(R Z7717 u104 104),(R u100 Z180 100)⟩,⟨Z965,Z5032,Z965,Z965⟩,⟨(R (R (R u102 Z1976 102) u104 104) u118 118),Z6108,(R (R (R u102 Z1976 102) u104 104) u118 118),(R (R (R u102 Z1976 102) u104 104) u118 118)⟩,⟨(R u49 Z2927 49),Z6892,(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u24 Z359 24),(R Z4195 u20 20),(R u24 Z359 24),(R u24 Z359 24)⟩,⟨(R u90 Z1268 90),(R Z5236 u20 20),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R Z2240 u108 108),Z6256,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨(R u127 Z3152 127),(R Z7111 u104 104),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨Z573,Z4696,Z573,Z573⟩,⟨(R u90 Z1434 90),Z5626,(R u90 Z1434 90),(R u90 Z1434 90)⟩,⟨(R Z2503 u108 108),(R Z6575 u104 104),(R Z2503 u108 108),(R Z2503 u108 108)⟩,⟨Z3318,(R Z7234 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3649,Z7643,(R u65 Z31 65)⟩,⟨(R u79 Z754 79),Z4901,(R u79 Z754 79),(R u79 Z754 79)⟩,⟨(R u102 (R u100 Z1751 100) 102),Z5992,(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2707 49),(R (R Z6757 u82 82) u104 104),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3980,(R (R Z7752 u104 104) u118 118),(R u65 Z221 65)⟩,⟨(R Z1046 u22 22),(R Z5058 u20 20),(R Z1046 u22 22),(R Z1046 u22 22)⟩,⟨Z2040,Z6140,Z2040,Z2040⟩,⟨(R u42 Z2982 42),(R Z6916 u82 82),(R u42 Z2982 42),(R u42 Z2982 42)⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),(R Z4247 u20 20),(R (R Z405 u88 88) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u90 (R Z1335 u82 82) 90),(R Z5266 u20 20),(R u90 (R Z1335 u82 82) 90),(R u90 (R Z1335 u82 82) 90)⟩,⟨Z2304,Z6314,Z2304,Z2304⟩,⟨Z3209,Z7133,Z3209,Z3209⟩⟩,⟨⟨(R Z615 u108 108),Z4743,(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1471,Z5696,Z1471,Z1471⟩,⟨(R u113 Z2532 113),Z6618,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨Z3380,(R Z7254 u82 82),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3701,Z7666,(R u65 Z65 65)⟩,⟨(R u79 Z787 79),(R Z4929 u20 20),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨(R u100 Z1860 100),(R Z6024 u118 118),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2806,Z6828,Z2806,Z2806⟩⟩,⟨⟨(R (R Z273 u22 22) u38 38),Z4038,(R Z7796 u118 118),(R (R Z273 u22 22) u38 38)⟩,⟨(R (R (R u86 Z1126 86) u88 88) u118 118),Z5134,(R (R (R u86 Z1126 86) u88 88) u118 118),(R (R (R u86 Z1126 86) u88 88) u118 118)⟩,⟨(R Z2130 u106 106),(R Z6170 u82 82),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u127 Z3049 127),Z6995,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z459,Z4440,Z459,Z459⟩,⟨Z1375,(R Z5310 u20 20),Z1375,Z1375⟩,⟨(R u42 Z2354 42),(R Z6468 u104 104),(R u42 Z2354 42),(R u42 Z2354 42)⟩,⟨(R u127 Z3253 127),Z7162,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨(R u79 Z660 79),(R Z4769 u20 20),(R u79 Z660 79),(R u79 Z660 79)⟩,⟨(R u90 Z1527 90),Z5748,(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2549 49),(R (R Z6647 u104 104) u118 118),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3488,(R (R Z7290 u82 82) u118 118),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3773,(R Z7690 u104 104),(R u65 Z128 65)⟩,⟨(R (R (R Z885 u20 20) u22 22) u26 26),Z4988,(R (R (R Z885 u20 20) u22 22) u26 26),(R (R (R Z885 u20 20) u22 22) u26 26)⟩,⟨(R u102 Z1900 102),Z6072,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u24 Z2863 24),(R Z6856 u104 104),(R u24 Z2863 24),(R u24 Z2863 24)⟩⟩,⟨⟨(R u15 Z308 15),Z4108,Z7839,(R u15 Z308 15)⟩,⟨(R u24 Z1190 24),Z5186,(R u24 Z1190 24),(R u24 Z1190 24)⟩,⟨(R u44 (R u42 Z2149 42) 44),(R Z6210 u82 82),(R u44 (R u42 Z2149 42) 44),(R u44 (R u42 Z2149 42) 44)⟩,⟨Z3106,(R Z7038 u82 82),Z3106,Z3106⟩⟩,⟨⟨(R u15 Z517 15),Z4546,(R u15 Z517 15),(R u15 Z517 15)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5496,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R Z2397 u106 106),Z6547,(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u63 Z3271 63),(R (R Z7195 u82 82) u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨Z707,Z4810,Z707,Z707⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5834,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2623 113),Z6700,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3553,(R Z7382 u104 104),Z3553,Z3553⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3618,(R Z7617 u104 104),(R u1 Z9 1)⟩,⟨(R u79 Z742 79),Z4882,(R u79 Z742 79),(R u79 Z742 79)⟩,⟨Z1659,Z5872,Z1659,Z1659⟩,⟨(R u100 Z2685 100),Z6730,(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z184,Z3875,Z7727,Z184⟩,⟨Z1004,Z5042,Z1004,Z1004⟩,⟨Z2001,Z6120,Z2001,Z2001⟩,⟨(R u113 Z2943 113),Z6900,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u24 Z369 24),(R Z4210 u20 20),(R u24 Z369 24),(R u24 Z369 24)⟩,⟨Z1280,(R Z5245 u20 20),Z1280,Z1280⟩,⟨(R u44 (R u42 Z2246 42) 44),(R Z6266 u104 104),(R u44 (R u42 Z2246 42) 44),(R u44 (R u42 Z2246 42) 44)⟩,⟨(R u127 Z3163 127),(R Z7116 u118 118),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u44 Z585 44),Z4712,(R u44 Z585 44),(R u44 Z585 44)⟩,⟨Z1438,Z5647,Z1438,Z1438⟩,⟨(R u49 Z2510 49),Z6588,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨Z3324,(R Z7238 u82 82),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3668,Z7648,(R u1 Z36 1)⟩,⟨(R u15 Z759 15),Z4906,(R u15 Z759 15),(R u15 Z759 15)⟩,⟨(R Z1787 u36 36),(R Z6002 u104 104),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u113 Z2743 113),(R Z6786 u104 104),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3998,(R Z7757 u118 118),(R u65 Z232 65)⟩,⟨(R u86 Z1053 86),(R Z5067 u20 20),(R u86 Z1053 86),(R u86 Z1053 86)⟩,⟨(R (R Z2053 u36 36) u38 38),Z6147,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨Z3002,Z6972,Z3002,Z3002⟩⟩,⟨⟨(R u1 Z415 1),Z4325,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u90 (R Z1340 u82 82) 90),(R Z5288 u20 20),(R u90 (R Z1340 u82 82) 90),(R u90 (R Z1340 u82 82) 90)⟩,⟨Z2328,Z6410,Z2328,Z2328⟩,⟨(R Z3225 u118 118),(R Z7143 u118 118),(R Z3225 u118 118),(R Z3225 u118 118)⟩⟩,⟨⟨(R u15 Z621 15),Z4748,(R u15 Z621 15),(R u15 Z621 15)⟩,⟨Z1494,Z5707,Z1494,Z1494⟩,⟨(R u113 Z2536 113),(R Z6623 u118 118),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨Z3418,(R (R Z7265 u82 82) u104 104),Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3741,(R (R Z7671 u104 104) u118 118),(R Z87 u82 82)⟩,⟨(R u79 Z791 79),(R Z4934 u20 20),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R (R u100 Z1868 100) u108 108),Z6030,(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R u63 Z2826 63),Z6833,(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u102 Z282 102),Z4048,(R Z7802 u104 104),(R u102 Z282 102)⟩,⟨(R u24 Z1130 24),Z5144,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2135,(R Z6186 u82 82),Z2135,Z2135⟩,⟨(R u127 Z3057 127),(R Z7002 u104 104),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u42 Z472 42),Z4472,(R u42 Z472 42),(R u42 Z472 42)⟩,⟨Z1387,Z5439,Z1387,Z1387⟩,⟨(R u42 Z2361 42),Z6494,(R u42 Z2361 42),(R u42 Z2361 42)⟩,⟨(R u127 Z3257 127),Z7171,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z688,(R Z4776 u20 20),Z688,Z688⟩,⟨(R u90 Z1533 90),Z5752,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u113 Z2570 113),Z6660,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3495,Z7333,Z3495,Z3495⟩⟩⟩,⟨⟨⟨Z141,Z3795,(R Z7695 u118 118),Z141⟩,⟨Z917,Z4996,Z917,Z917⟩,⟨(R u102 Z1907 102),Z6080,(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨(R u24 Z2875 24),(R Z6868 u104 104),(R u24 Z2875 24),(R u24 Z2875 24)⟩⟩,⟨⟨(R u79 Z331 79),Z4115,(R Z7852 u118 118),(R u79 Z331 79)⟩,⟨(R u24 (R (R Z1203 u20 20) u22 22) 24),Z5191,(R u24 (R (R Z1203 u20 20) u22 22) 24),(R u24 (R (R Z1203 u20 20) u22 22) 24)⟩,⟨(R u42 Z2153 42),(R Z6222 u82 82),(R u42 Z2153 42),(R u42 Z2153 42)⟩,⟨Z3115,(R Z7044 u82 82),Z3115,Z3115⟩⟩,⟨⟨(R u79 Z539 79),Z4634,(R u79 Z539 79),(R u79 Z539 79)⟩,⟨(R u90 Z1421 90),Z5504,(R u90 Z1421 90),(R u90 Z1421 90)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6557,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3291 127),(R Z7201 u82 82),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨Z712,Z4835,Z712,Z712⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5853,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2634 113),Z6707,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3560,Z7445,Z3560,Z3560⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3633,Z7633,(R u65 Z20 65)⟩,⟨(R u79 Z746 79),Z4892,(R u79 Z746 79),(R u79 Z746 79)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5956,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u100 Z2690 100),Z6738,(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨Z188,Z3881,Z7731,Z188⟩,⟨(R (R Z1017 u82 82) u88 88),Z5046,(R (R Z1017 u82 82) u88 88),(R (R Z1017 u82 82) u88 88)⟩,⟨Z2022,Z6126,Z2022,Z2022⟩,⟨(R u113 Z2953 113),(R Z6907 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z375,(R Z4232 u20 20),Z375,Z375⟩,⟨(R u90 Z1318 90),(R Z5255 u20 20),(R u90 Z1318 90),(R u90 Z1318 90)⟩,⟨(R u44 (R u42 Z2254 42) 44),Z6278,(R u44 (R u42 Z2254 42) 44),(R u44 (R u42 Z2254 42) 44)⟩,⟨Z3177,Z7120,Z3177,Z3177⟩⟩,⟨⟨Z599,Z4728,Z599,Z599⟩,⟨Z1447,Z5652,Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z6596 u118 118),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,(R Z7244 u82 82),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3684,Z7652,(R u1 Z40 1)⟩,⟨(R u15 Z763 15),Z4913,(R u15 Z763 15),(R u15 Z763 15)⟩,⟨(R u100 Z1797 100),Z6007,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2755,Z6818,Z2755,Z2755⟩⟩,⟨⟨(R u65 Z239 65),Z4006,Z7765,(R u65 Z239 65)⟩,⟨Z1063,(R Z5072 u20 20),Z1063,Z1063⟩,⟨(R u42 Z2086 42),Z6159,(R u42 Z2086 42),(R u42 Z2086 42)⟩,⟨(R Z3012 u106 106),Z6976,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u65 Z440 65),Z4356,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1349,(R Z5299 u20 20),Z1349,Z1349⟩,⟨Z2342,Z6440,Z2342,Z2342⟩,⟨(R u63 Z3235 63),Z7149,(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨(R u79 Z645 79),Z4753,(R u79 Z645 79),(R u79 Z645 79)⟩,⟨Z1499,Z5729,Z1499,Z1499⟩,⟨Z2541,(R Z6631 u104 104),Z2541,Z2541⟩,⟨Z3454,(R (R (R Z7276 u82 82) u104 104) u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3759,Z7677,(R u1 Z92 1)⟩,⟨Z810,Z4955,Z810,Z810⟩,⟨Z1886,Z6040,Z1886,Z1886⟩,⟨(R u127 Z2841 127),Z6840,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R u102 Z288 102),Z4072,(R Z7820 u104 104),(R u102 Z288 102)⟩,⟨Z1142,Z5167,Z1142,Z1142⟩,⟨(R u44 (R u42 Z2140 42) 44),(R Z6195 u82 82),(R u44 (R u42 Z2140 42) 44),(R u44 (R u42 Z2140 42) 44)⟩,⟨Z3068,(R (R Z7020 u104 104) u118 118),Z3068,Z3068⟩⟩,⟨⟨(R u90 Z491 90),Z4512,(R u90 Z491 90),(R u90 Z491 90)⟩,⟨Z1392,Z5450,Z1392,Z1392⟩,⟨(R u102 Z2376 102),Z6538,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨(R u127 Z3261 127),(R (R Z7181 u82 82) u104 104),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z693,(R Z4781 u20 20),Z693,Z693⟩,⟨(R u90 (R u86 Z1537 86) 90),Z5826,(R u90 (R u86 Z1537 86) 90),(R u90 (R u86 Z1537 86) 90)⟩,⟨(R u49 Z2595 49),Z6670,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨Z3503,(R Z7346 u104 104),Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3811,(R Z7705 u104 104),(R (R Z164 u20 20) u36 36)⟩,⟨Z948,Z5004,Z948,Z948⟩,⟨(R u102 Z1955 102),(R Z6094 u118 118),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R (R Z2907 u88 88) u118 118),Z6880,(R (R Z2907 u88 88) u118 118),(R (R Z2907 u88 88) u118 118)⟩⟩,⟨⟨(R u79 Z341 79),Z4140,(R u79 Z341 79),(R u79 Z341 79)⟩,⟨Z1235,(R Z5211 u20 20),Z1235,Z1235⟩,⟨Z2189,(R (R Z6228 u82 82) u118 118),Z2189,Z2189⟩,⟨(R Z3121 u108 108),(R Z7049 u82 82),(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z550 79),Z4648,(R u79 Z550 79),(R u79 Z550 79)⟩,⟨Z1425,Z5587,Z1425,Z1425⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z6562 u118 118),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3295 127),(R Z7224 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨Z716,Z4848,Z716,Z716⟩,⟨Z1606,Z5857,Z1606,Z1606⟩,⟨Z2647,Z6713,Z2647,Z2647⟩,⟨Z3582,Z7452,Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3642,Z7639,(R u65 Z24 65)⟩,⟨(R u79 Z750 79),Z4897,(R u79 Z750 79),(R u79 Z750 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5964 u82 82),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2700,Z6747,Z2700,Z2700⟩⟩,⟨⟨(R u1 Z200 1),Z3886,Z7747,(R u1 Z200 1)⟩,⟨(R Z1021 u88 88),Z5051,(R Z1021 u88 88),(R Z1021 u88 88)⟩,⟨(R Z2028 u104 104),Z6134,(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨Z2961,(R Z6911 u82 82),Z2961,Z2961⟩⟩,⟨⟨(R Z401 u104 104),(R Z4242 u20 20),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R u90 Z1326 90),(R Z5262 u20 20),(R u90 Z1326 90),(R u90 Z1326 90)⟩,⟨(R u44 (R Z2267 u36 36) 44),Z6290,(R u44 (R Z2267 u36 36) 44),(R u44 (R Z2267 u36 36) 44)⟩,⟨Z3196,(R Z7126 u118 118),Z3196,Z3196⟩⟩,⟨⟨Z608,Z4736,Z608,Z608⟩,⟨Z1464,Z5661,Z1464,Z1464⟩,⟨(R u113 Z2528 113),(R Z6604 u104 104),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3372,(R Z7249 u82 82),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3691,(R Z7660 u104 104),(R u1 Z44 1)⟩,⟨(R u15 Z767 15),(R Z4922 u20 20),(R u15 Z767 15),(R u15 Z767 15)⟩,⟨Z1817,Z6019,Z1817,Z1817⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z6822 u104 104),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨Z258,Z4028,(R Z7778 u104 104),Z258⟩,⟨(R u86 Z1110 86),Z5115,(R u86 Z1110 86),(R u86 Z1110 86)⟩,⟨Z2121,(R Z6164 u118 118),Z2121,Z2121⟩,⟨(R u63 Z3031 63),Z6981,(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨(R u65 Z449 65),Z4360,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1366,(R Z5304 u20 20),Z1366,Z1366⟩,⟨Z2347,Z6456,Z2347,Z2347⟩,⟨(R u127 Z3249 127),(R (R Z7156 u104 104) u118 118),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4763,(R u79 Z656 79),(R u79 Z656 79)⟩,⟨Z1510,Z5740,Z1510,Z1510⟩,⟨(R u49 Z2545 49),(R Z6642 u104 104),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3460,(R (R Z7281 u82 82) u118 118),Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3764,(R Z7685 u118 118),(R u65 Z117 65)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4964,(R u49 (R u1 Z831 1) 49),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1894 u38 38),Z6063,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2850 127),Z6845,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R u102 (R u86 Z292 86) 102),Z4092,(R Z7829 u104 104),(R u102 (R u86 Z292 86) 102)⟩,⟨(R Z1177 u88 88),Z5178,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u42 Z2145 42),(R Z6202 u82 82),(R u42 Z2145 42),(R u42 Z2145 42)⟩,⟨(R u44 Z3087 44),Z7033,(R u44 Z3087 44),(R u44 Z3087 44)⟩⟩,⟨⟨(R u90 Z502 90),Z4538,(R u90 Z502 90),(R u90 Z502 90)⟩,⟨Z1401,Z5462,Z1401,Z1401⟩,⟨(R u102 Z2383 102),(R Z6542 u104 104),(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3266 63),(R (R Z7186 u82 82) u118 118),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨Z697,Z4801,Z697,Z697⟩,⟨(R u86 Z1541 86),Z5830,(R u86 Z1541 86),(R u86 Z1541 86)⟩,⟨(R u49 Z2608 49),Z6692,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3524,Z7361,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3823,(R Z7712 u104 104),(R u100 Z174 100)⟩,⟨Z952,Z5010,Z952,Z952⟩,⟨(R (R (R u102 Z1971 102) u104 104) u118 118),Z6100,(R (R (R u102 Z1971 102) u104 104) u118 118),(R (R (R u102 Z1971 102) u104 104) u118 118)⟩,⟨(R (R (R Z2911 u88 88) u104 104) u118 118),(R Z6884 u82 82),(R (R (R Z2911 u88 88) u104 104) u118 118),(R (R (R Z2911 u88 88) u104 104) u118 118)⟩⟩,⟨⟨Z349,Z4176,Z349,Z349⟩,⟨(R u90 Z1262 90),(R Z5219 u20 20),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2230,Z6234,Z2230,Z2230⟩,⟨(R u63 Z3127 63),Z7058,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z557 79),Z4682,(R u79 Z557 79),(R u79 Z557 79)⟩,⟨Z1430,Z5600,Z1430,Z1430⟩,⟨Z2478,Z6567,Z2478,Z2478⟩,⟨(R u127 Z3299 127),(R Z7229 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨Z721,Z4855,Z721,Z721⟩,⟨Z1629,Z5861,Z1629,Z1629⟩,⟨(R (R Z2671 u20 20) u36 36),Z6720,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3591,(R Z7581 u104 104),Z3591,Z3591⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3614,Z7604,(R u1 Z6 1)⟩,⟨(R u15 Z731 15),Z4878,(R u15 Z731 15),(R u15 Z731 15)⟩,⟨Z1655,Z5866,Z1655,Z1655⟩,⟨(R u100 Z2681 100),Z6727,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨Z181,Z3868,Z7719,Z181⟩,⟨Z966,Z5033,Z966,Z966⟩,⟨Z1977,Z6110,Z1977,Z1977⟩,⟨(R u49 Z2930 49),(R Z6894 u104 104),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u24 Z363 24),(R Z4204 u20 20),(R u24 Z363 24),(R u24 Z363 24)⟩,⟨(R u90 Z1271 90),(R Z5241 u20 20),(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨Z2241,Z6258,Z2241,Z2241⟩,⟨(R u127 Z3153 127),Z7112,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z579,Z4698,Z579,Z579⟩,⟨(R u90 Z1435 90),Z5628,(R u90 Z1435 90),(R u90 Z1435 90)⟩,⟨(R Z2504 u104 104),(R Z6576 u104 104),(R Z2504 u104 104),(R Z2504 u104 104)⟩,⟨Z3320,(R Z7235 u82 82),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3661,Z7644,(R u65 Z32 65)⟩,⟨(R u79 Z755 79),Z4902,(R u79 Z755 79),(R u79 Z755 79)⟩,⟨Z1765,Z5994,Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R Z6761 u82 82),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u65 Z225 65),(R Z3982 u20 20),(R Z7753 u104 104),(R u65 Z225 65)⟩,⟨(R Z1048 u22 22),(R Z5060 u20 20),(R Z1048 u22 22),(R Z1048 u22 22)⟩,⟨Z2050,(R Z6142 u104 104),Z2050,Z2050⟩,⟨Z2992,Z6934,Z2992,Z2992⟩⟩,⟨⟨Z406,(R Z4248 u20 20),Z406,Z406⟩,⟨(R u90 (R Z1336 u82 82) 90),(R Z5267 u20 20),(R u90 (R Z1336 u82 82) 90),(R u90 (R Z1336 u82 82) 90)⟩,⟨Z2318,Z6336,Z2318,Z2318⟩,⟨Z3215,Z7134,Z3215,Z3215⟩⟩,⟨⟨(R Z616 u108 108),Z4745,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1478,Z5704,Z1478,Z1478⟩,⟨(R u113 Z2533 113),Z6619,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3395,(R (R Z7255 u82 82) u118 118),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3730,(R Z7667 u104 104),(R u65 Z66 65)⟩,⟨(R u79 Z788 79),(R Z4931 u20 20),(R u79 Z788 79),(R u79 Z788 79)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),Z6026,(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨(R u63 Z2814 63),Z6829,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z275,Z4040,(R Z7799 u104 104),Z275⟩,⟨(R (R u86 (R Z1127 u82 82) 86) u118 118),Z5135,(R (R u86 (R Z1127 u82 82) 86) u118 118),(R (R u86 (R Z1127 u82 82) 86) u118 118)⟩,⟨(R Z2131 u106 106),(R Z6172 u82 82),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u127 Z3050 127),Z6998,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z460,Z4456,Z460,Z460⟩,⟨Z1376,(R Z5311 u20 20),Z1376,Z1376⟩,⟨(R u42 Z2355 42),Z6471,(R u42 Z2355 42),(R u42 Z2355 42)⟩,⟨(R u127 Z3254 127),Z7167,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z669,(R Z4771 u20 20),Z669,Z669⟩,⟨(R u86 Z1528 86),Z5749,(R u86 Z1528 86),(R u86 Z1528 86)⟩,⟨(R u49 Z2550 49),(R (R Z6648 u104 104) u118 118),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3489,(R Z7291 u82 82),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3774,Z7691,(R u65 Z129 65)⟩,⟨(R (R (R Z886 u20 20) u22 22) u26 26),Z4989,(R (R (R Z886 u20 20) u22 22) u26 26),(R (R (R Z886 u20 20) u22 22) u26 26)⟩,⟨(R u102 Z1901 102),(R Z6075 u104 104),(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2870,(R Z6865 u104 104),Z2870,Z2870⟩⟩,⟨⟨(R u15 Z309 15),Z4110,(R Z7842 u118 118),(R u15 Z309 15)⟩,⟨(R u24 Z1191 24),Z5187,(R u24 Z1191 24),(R u24 Z1191 24)⟩,⟨(R u44 (R u42 Z2150 42) 44),(R Z6212 u82 82),(R u44 (R u42 Z2150 42) 44),(R u44 (R u42 Z2150 42) 44)⟩,⟨Z3108,(R Z7041 u82 82),Z3108,Z3108⟩⟩,⟨⟨(R u15 Z518 15),Z4548,(R u15 Z518 15),(R u15 Z518 15)⟩,⟨(R (R Z1418 u20 20) u26 26),Z5497,(R (R Z1418 u20 20) u26 26),(R (R Z1418 u20 20) u26 26)⟩,⟨Z2401,Z6548,Z2401,Z2401⟩,⟨(R u63 Z3272 63),(R Z7198 u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨Z708,Z4811,Z708,Z708⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5835,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2624 113),(R Z6702 u118 118),(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3555,Z7424,Z3555,Z3555⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3619,Z7627,(R u1 Z12 1)⟩,⟨(R u79 Z743 79),Z4889,(R u79 Z743 79),(R u79 Z743 79)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5883,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2687 100),(R Z6731 u82 82),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨(R u100 Z185 100),Z3878,(R Z7728 u118 118),(R u100 Z185 100)⟩,⟨Z1005,Z5043,Z1005,Z1005⟩,⟨Z2002,Z6122,Z2002,Z2002⟩,⟨(R u113 Z2946 113),(R Z6901 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u24 Z370 24),(R Z4211 u20 20),(R u24 Z370 24),(R u24 Z370 24)⟩,⟨Z1287,(R Z5246 u20 20),Z1287,Z1287⟩,⟨(R u44 Z2248 44),(R Z6268 u104 104),(R u44 Z2248 44),(R u44 Z2248 44)⟩,⟨(R u127 Z3164 127),Z7117,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨Z586,Z4716,Z586,Z586⟩,⟨Z1439,Z5648,Z1439,Z1439⟩,⟨(R u49 Z2514 49),Z6592,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3325,(R Z7239 u82 82),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3670,Z7649,(R u1 Z37 1)⟩,⟨(R u15 Z760 15),Z4908,(R u15 Z760 15),(R u15 Z760 15)⟩,⟨(R Z1788 u36 36),(R Z6003 u104 104),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2744 113),Z6808,(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z233 65),Z4000,Z7758,(R u65 Z233 65)⟩,⟨(R u86 Z1057 86),(R Z5069 u20 20),(R u86 Z1057 86),(R u86 Z1057 86)⟩,⟨(R (R Z2056 u36 36) u38 38),Z6148,(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u90 Z3004 90),Z6973,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u1 Z426 1),Z4326,(R u1 Z426 1),(R u1 Z426 1)⟩,⟨Z1341,(R Z5289 u20 20),Z1341,Z1341⟩,⟨Z2329,Z6411,Z2329,Z2329⟩,⟨(R Z3227 u118 118),Z7144,(R Z3227 u118 118),(R Z3227 u118 118)⟩⟩,⟨⟨(R u15 Z622 15),Z4749,(R u15 Z622 15),(R u15 Z622 15)⟩,⟨Z1495,Z5726,Z1495,Z1495⟩,⟨(R u113 Z2537 113),(R Z6624 u118 118),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨Z3434,(R (R Z7272 u82 82) u104 104),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z88,Z3746,(R Z7672 u104 104),Z88⟩,⟨(R u79 Z792 79),(R Z4935 u20 20),(R u79 Z792 79),(R u79 Z792 79)⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),Z6032,(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R u127 Z2834 127),Z6835,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u102 (R u86 Z283 86) 102),Z4052,Z7812,(R u102 (R u86 Z283 86) 102)⟩,⟨(R u24 Z1133 24),Z5145,(R u24 Z1133 24),(R u24 Z1133 24)⟩,⟨(R u44 (R u42 Z2137 42) 44),(R Z6188 u82 82),(R u44 (R u42 Z2137 42) 44),(R u44 (R u42 Z2137 42) 44)⟩,⟨(R u127 Z3061 127),(R Z7016 u104 104),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R Z480 u26 26),Z4484,(R Z480 u26 26),(R Z480 u26 26)⟩,⟨Z1388,Z5440,Z1388,Z1388⟩,⟨Z2364,Z6496,Z2364,Z2364⟩,⟨(R u127 Z3258 127),(R Z7172 u118 118),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z689,(R Z4778 u20 20),Z689,Z689⟩,⟨(R u86 Z1534 86),Z5823,(R u86 Z1534 86),(R u86 Z1534 86)⟩,⟨(R u113 Z2575 113),Z6663,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3496,(R Z7336 u104 104),Z3496,Z3496⟩⟩⟩,⟨⟨⟨Z146,Z3799,Z7696,Z146⟩,⟨(R Z938 u20 20),Z4999,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1911,Z6088,Z1911,Z1911⟩,⟨(R u24 Z2878 24),Z6873,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u79 Z334 79),Z4116,(R u79 Z334 79),(R u79 Z334 79)⟩,⟨(R u24 (R (R Z1204 u20 20) u22 22) 24),Z5192,(R u24 (R (R Z1204 u20 20) u22 22) 24),(R u24 (R (R Z1204 u20 20) u22 22) 24)⟩,⟨(R u42 Z2154 42),(R Z6224 u82 82),(R u42 Z2154 42),(R u42 Z2154 42)⟩,⟨(R Z3118 u108 108),(R Z7045 u82 82),(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u79 Z543 79),Z4636,(R u79 Z543 79),(R u79 Z543 79)⟩,⟨(R u90 Z1422 90),Z5505,(R u90 Z1422 90),(R u90 Z1422 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6558,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3292 127),(R Z7215 u82 82),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨Z713,Z4836,Z713,Z713⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5854,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2635 113),Z6708,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3572,(R Z7446 u104 104),Z3572,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3635,Z7634,(R u65 Z21 65)⟩,⟨(R u79 Z747 79),Z4893,(R u79 Z747 79),(R u79 Z747 79)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5958,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2692 100),Z6740,(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨Z194,Z3882,(R Z7734 u104 104),Z194⟩,⟨(R (R Z1018 u82 82) u88 88),Z5047,(R (R Z1018 u82 82) u88 88),(R (R Z1018 u82 82) u88 88)⟩,⟨(R Z2024 u104 104),Z6130,(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R u113 Z2955 113),(R Z6908 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z380,(R Z4238 u20 20),Z380,Z380⟩,⟨(R u90 Z1320 90),(R Z5256 u20 20),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R u44 (R u42 Z2255 42) 44),Z6280,(R u44 (R u42 Z2255 42) 44),(R u44 (R u42 Z2255 42) 44)⟩,⟨Z3186,(R Z7121 u104 104),Z3186,Z3186⟩⟩,⟨⟨Z602,Z4732,Z602,Z602⟩,⟨Z1452,Z5658,Z1452,Z1452⟩,⟨(R u113 Z2525 113),Z6599,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨Z3352,(R Z7245 u82 82),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3686,(R Z7653 u104 104),(R u1 Z41 1)⟩,⟨(R u15 Z764 15),Z4918,(R u15 Z764 15),(R u15 Z764 15)⟩,⟨(R u100 Z1798 100),Z6008,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨Z2764,Z6819,Z2764,Z2764⟩⟩,⟨⟨Z244,Z4008,(R Z7766 u118 118),Z244⟩,⟨Z1064,Z5091,Z1064,Z1064⟩,⟨(R u42 Z2089 42),Z6160,(R u42 Z2089 42),(R u42 Z2089 42)⟩,⟨Z3018,Z6978,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z441 65),Z4357,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1350,(R Z5300 u20 20),Z1350,Z1350⟩,⟨Z2343,Z6448,Z2343,Z2343⟩,⟨(R u63 Z3239 63),Z7151,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨(R u79 Z646 79),Z4756,(R u79 Z646 79),(R u79 Z646 79)⟩,⟨Z1500,Z5730,Z1500,Z1500⟩,⟨(R u49 Z2542 49),(R Z6632 u104 104),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3455,(R (R Z7277 u82 82) u104 104),Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3761,Z7682,(R u1 Z104 1)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4960,(R u49 (R u1 Z821 1) 49),(R u49 (R u1 Z821 1) 49)⟩,⟨Z1887,Z6042,Z1887,Z1887⟩,⟨(R u127 Z2846 127),(R Z6841 u104 104),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R u102 (R u86 Z289 86) 102),Z4076,(R (R Z7821 u104 104) u118 118),(R u102 (R u86 Z289 86) 102)⟩,⟨Z1167,Z5168,Z1167,Z1167⟩,⟨(R u42 Z2141 42),(R Z6196 u82 82),(R u42 Z2141 42),(R u42 Z2141 42)⟩,⟨Z3071,(R Z7021 u104 104),Z3071,Z3071⟩⟩,⟨⟨Z496,Z4524,Z496,Z496⟩,⟨Z1393,Z5451,Z1393,Z1393⟩,⟨Z2377,Z6539,Z2377,Z2377⟩,⟨(R u127 Z3263 127),(R Z7182 u82 82),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z694,(R Z4782 u20 20),Z694,Z694⟩,⟨(R u90 Z1538 90),Z5827,(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2596 49),Z6671,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3505,(R Z7355 u104 104),Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3813,Z7708,(R (R Z165 u20 20) u36 36)⟩,⟨Z949,Z5006,Z949,Z949⟩,⟨(R u102 Z1957 102),(R Z6095 u118 118),(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R (R (R Z2908 u88 88) u104 104) u118 118),(R Z6881 u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118),(R (R (R Z2908 u88 88) u104 104) u118 118)⟩⟩,⟨⟨(R u79 Z343 79),Z4148,(R u79 Z343 79),(R u79 Z343 79)⟩,⟨(R Z1256 u26 26),(R Z5214 u20 20),(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨(R u44 Z2191 44),(R Z6230 u82 82),(R u44 Z2191 44),(R u44 Z2191 44)⟩,⟨(R Z3122 u108 108),(R Z7050 u82 82),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z551 79),Z4676,(R u79 Z551 79),(R u79 Z551 79)⟩,⟨Z1427,Z5595,Z1427,Z1427⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z6563 u118 118),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3296 127),(R Z7226 u82 82),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩,⟨⟨Z718,Z4851,Z718,Z718⟩,⟨(R u24 Z1617 24),Z5858,(R u24 Z1617 24),(R u24 Z1617 24)⟩,⟨(R Z2668 u36 36),(R Z6714 u82 82),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3585,(R Z7461 u104 104),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3644,Z7640,(R u65 Z25 65)⟩,⟨(R u79 Z751 79),Z4898,(R u79 Z751 79),(R u79 Z751 79)⟩,⟨Z1712,Z5966,Z1712,Z1712⟩,⟨(R u49 Z2701 49),(R Z6752 u82 82),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3930,(R Z7748 u104 104),(R u1 Z201 1)⟩,⟨(R (R Z1022 u82 82) u88 88),Z5052,(R (R Z1022 u82 82) u88 88),(R (R Z1022 u82 82) u88 88)⟩,⟨Z2029,Z6135,Z2029,Z2029⟩,⟨Z2965,(R Z6913 u82 82),Z2965,Z2965⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R Z4243 u20 20),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,⟨(R u90 Z1327 90),(R Z5263 u20 20),(R u90 Z1327 90),(R u90 Z1327 90)⟩,⟨Z2295,Z6292,Z2295,Z2295⟩,⟨Z3197,Z7128,Z3197,Z3197⟩⟩,⟨⟨Z612,Z4738,Z612,Z612⟩,⟨Z1465,Z5683,Z1465,Z1465⟩,⟨(R u113 Z2529 113),Z6608,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨Z3373,(R (R Z7250 u82 82) u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3694,Z7663,(R u1 Z45 1)⟩,⟨(R u15 Z768 15),(R Z4924 u20 20),(R u15 Z768 15),(R u15 Z768 15)⟩,⟨(R u100 Z1847 100),Z6020,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R (R Z2777 u22 22) u38 38),Z6825,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R (R Z270 u22 22) u38 38),Z4032,(R Z7781 u104 104),(R (R Z270 u22 22) u38 38)⟩,⟨(R (R u86 (R Z1123 u82 82) 86) u88 88),Z5116,(R (R u86 (R Z1123 u82 82) 86) u88 88),(R (R u86 (R Z1123 u82 82) 86) u88 88)⟩,⟨Z2122,Z6166,Z2122,Z2122⟩,⟨(R u63 Z3036 63),(R Z6985 u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u65 Z450 65),Z4364,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1369,(R Z5307 u20 20),Z1369,Z1369⟩,⟨Z2348,Z6464,Z2348,Z2348⟩,⟨(R u127 Z3250 127),(R Z7157 u104 104),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4764,(R u79 Z657 79),(R u79 Z657 79)⟩,⟨Z1516,Z5741,Z1516,Z1516⟩,⟨(R u49 Z2546 49),(R Z6643 u104 104),(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3462,(R Z7282 u82 82),Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3765,(R Z7687 u118 118),(R u65 Z118 65)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4965,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R Z1896 u38 38),Z6064,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2852 127),(R Z6846 u118 118),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R u102 (R u86 Z293 86) 102),Z4098,(R (R Z7830 u104 104) u118 118),(R u102 (R u86 Z293 86) 102)⟩,⟨(R Z1179 u88 88),Z5179,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨(R u42 Z2146 42),(R (R Z6206 u82 82) u104 104),(R u42 Z2146 42),(R u42 Z2146 42)⟩,⟨(R u44 Z3090 44),Z7035,(R u44 Z3090 44),(R u44 Z3090 44)⟩⟩,⟨⟨(R Z507 u106 106),Z4540,(R Z507 u106 106),(R Z507 u106 106)⟩,⟨Z1404,Z5463,Z1404,Z1404⟩,⟨(R u102 Z2388 102),(R Z6543 u104 104),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R u63 Z3267 63),(R Z7190 u82 82),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨Z702,Z4807,Z702,Z702⟩,⟨(R u90 (R u86 Z1543 86) 90),Z5831,(R u90 (R u86 Z1543 86) 90),(R u90 (R u86 Z1543 86) 90)⟩,⟨(R u49 Z2610 49),(R Z6695 u118 118),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3525,(R Z7363 u104 104),Z3525,Z3525⟩⟩⟩,⟨⟨⟨Z175,Z3830,(R Z7714 u104 104),Z175⟩,⟨Z960,Z5011,Z960,Z960⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z6102 u82 82),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2912,Z6889,Z2912,Z2912⟩⟩,⟨⟨Z353,Z4184,Z353,Z353⟩,⟨(R u90 Z1264 90),(R Z5220 u20 20),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨(R Z2236 u108 108),Z6242,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨(R u63 Z3128 63),Z7108,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z562,Z4688,Z562,Z562⟩,⟨(R u90 Z1431 90),Z5604,(R u90 Z1431 90),(R u90 Z1431 90)⟩,⟨Z2496,Z6568,Z2496,Z2496⟩,⟨(R u127 Z3300 127),(R Z7230 u82 82),(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩,⟨⟨Z722,Z4856,Z722,Z722⟩,⟨Z1644,Z5862,Z1644,Z1644⟩,⟨(R (R Z2672 u20 20) u36 36),Z6721,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3595,(R Z7590 u104 104),Z3595,Z3595⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33621 ok33621)
