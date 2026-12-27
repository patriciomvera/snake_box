import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1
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
private def s34834 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3293449) (lf 8707773004689676255240) (lf 155653)) (node (lf 1319055) (lf 1135014318951071772) (lf 1062970470687408220) (lf 1319055)) (node (lf 15369543813) (lf 9150548914451132366872) (lf 15369543813) (lf 15369543813)) (node (lf 66528037642341) (lf 91265840758796) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 40133852209157) (lf 3522871) (lf 909835981346619404) (lf 40133852209157)) (node (lf 100617059360903) (lf 864791194952532022) (lf 100617059360903) (lf 100617059360903)) (node (lf 13893165199) (lf 98960878764072) (lf 13893165199) (lf 13893165199)) (node (lf 16040911023) (lf 1004413778584485924) (lf 16040911023) (lf 16040911023))) (node (node (lf 1224996691971784712) (lf 3260771) (lf 6567806592340562624548) (lf 1224996691971784712)) (node (lf 102816619602099) (lf 981902379597906006) (lf 102816619602099) (lf 102816619602099)) (node (lf 16711950489) (lf 1135002771931070510) (lf 16711950489) (lf 16711950489)) (node (lf 8121147507) (lf 945863680263340100) (lf 8121147507) (lf 8121147507))) (node (node (lf 1253401) (lf 878304191582781456) (lf 8560235097389424853030) (lf 1253401)) (node (lf 9150449853405433594008) (lf 963849490866438160) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 942181) (lf 1117005965339246664) (lf 942181) (lf 942181)) (node (lf 16980599005) (lf 6051198663690790535176) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1597587) (lf 3490073) (lf 909808493555515404) (lf 1597587)) (node (lf 6509830173) (lf 117653516083240) (lf 9003002007648207601732) (lf 6509830173)) (node (lf 1035941177349128326) (lf 1008892084880736284) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 136355549880548) (lf 122609103093772) (lf 136355549880548) (lf 136355549880548))) (node (node (lf 83572548509828) (lf 3260741) (lf 1099005860212703244) (lf 83572548509828)) (node (lf 3154468875) (lf 107214866546746) (lf 3154468875) (lf 3154468875)) (node (lf 63227757748243) (lf 981886979388424232) (lf 63227757748243) (lf 63227757748243)) (node (lf 16175177961) (lf 1004400584578973734) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013723795) (lf 3178869) (lf 9002812838871671652388) (lf 12013723795)) (node (lf 101716973740181) (lf 1117015865977405536) (lf 101716973740181) (lf 101716973740181)) (node (lf 138003407790235) (lf 1116991671688036404) (lf 138003407790235) (lf 138003407790235)) (node (lf 70926621122665) (lf 1004418178912763974) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 12416458905) (lf 1116999919636250640) (lf 990893084500525098) (lf 12416458905)) (node (lf 138001260044443) (lf 8043483061248158040088) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925283) (lf 8855446079352376918102) (lf 1925283) (lf 1925283)) (node (lf 2105595) (lf 7453223270889304653832) (lf 2105595) (lf 2105595)))) (node (node (node (lf 11074183301) (lf 3309861) (lf 765703198936973324) (lf 11074183301)) (node (lf 15101075617) (lf 837765199141748782) (lf 9003056054142271029322) (lf 15101075617)) (node (lf 50033081278475) (lf 8855274910680699322396) (lf 50033081278475) (lf 50033081278475)) (node (lf 1941613) (lf 738671709124853780) (lf 1941613) (lf 1941613))) (node (node (lf 1140957195) (lf 3359055) (lf 7231925398996240449556) (lf 1140957195)) (node (lf 164929563033612) (lf 981890282822516800) (lf 164929563033612) (lf 164929563033612)) (node (lf 14161584277) (lf 131948912115752) (lf 14161584277) (lf 14161584277)) (node (lf 16577880275) (lf 1004410480452206634) (lf 16577880275) (lf 16577880275))) (node (node (lf 10182836931263069331460) (lf 3441021) (lf 8707755005684329529380) (lf 10182836931263069331460)) (node (lf 9002839869819446395028) (lf 702640709391581200) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 8389369885) (lf 8264979114614571089974) (lf 8389369885) (lf 8389369885)) (node (lf 9445854497302812360888) (lf 990907373118521426) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 14698111123) (lf 963859940656201752) (lf 882806693980307506) (lf 14698111123)) (node (lf 138550948823196) (lf 783709902878392344) (lf 138550948823196) (lf 138550948823196)) (node (lf 15906709733) (lf 1004392885984198664) (lf 15906709733) (lf 15906709733)) (node (lf 8658067553) (lf 7305676339897124077576) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 11208351879) (lf 3359023) (lf 1062947375842476044) (lf 11208351879)) (node (lf 6778429477) (lf 1135002774548742190) (lf 6778429477) (lf 6778429477)) (node (lf 7315431437) (lf 8855446047466539712540) (lf 7315431437) (lf 7315431437)) (node (lf 138554371817700) (lf 1099000914557960212) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 5301985295) (lf 3359067) (lf 8117459186528457113620) (lf 5301985295)) (node (lf 16174817455) (lf 123151745351747) (lf 16174817455) (lf 16174817455)) (node (lf 12618104422856248573974) (lf 1117012562409111592) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 13724936103172250566708) (lf 1062972119552196658) (lf 13724936103172250566708) (lf 13724936103172250566708))) (node (node (lf 1677910035) (lf 123156241842243) (lf 8560090982201348735014) (lf 1677910035)) (node (lf 9076653869361651925158) (lf 6862999522521609830416) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 778319) (lf 981890277923422272) (lf 778319) (lf 778319)) (node (lf 16846250203) (lf 1099008064269221996) (lf 16846250203) (lf 16846250203))) (node (node (lf 10537361557) (lf 878301993364799516) (lf 990899682509815876) (lf 10537361557)) (node (lf 17248559289) (lf 8264979098121896673304) (lf 17248559289) (lf 17248559289)) (node (lf 7986798663) (lf 1004418174752014344) (lf 7986798663) (lf 7986798663)) (node (lf 17248952513) (lf 1062950676256882696) (lf 17248952513) (lf 17248952513))))) (node (node (node (node (lf 1138821) (lf 3440913) (lf 8707809033486695284744) (lf 1138821)) (node (lf 1269903) (lf 98966985670696) (lf 1099008063799459948) (lf 1269903)) (node (lf 56630151028807) (lf 9298167903037351002136) (lf 56630151028807) (lf 56630151028807)) (node (lf 62129453998121) (lf 105015306240012) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 40134926016521) (lf 3506491) (lf 945866977925742604) (lf 40134926016521)) (node (lf 1035923583015338118) (lf 963877534855512118) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 15101190289) (lf 1008905279020367912) (lf 15101190289) (lf 15101190289)) (node (lf 62129856946281) (lf 990882084351082532) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10805715081) (lf 3211625) (lf 7453250307880231714852) (lf 10805715081)) (node (lf 8929043885775664726162) (lf 1117010368419266646) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 51133398278171) (lf 9150422829054728552500) (lf 51133398278171) (lf 51133398278171)) (node (lf 7986667575) (lf 1044942878508122180) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685140) (lf 79169669324816) (lf 8707908129171172032550) (lf 1261025489527685140)) (node (lf 1531963) (lf 1116971880478736400) (lf 1531963) (lf 1531963)) (node (lf 106994141370981130044981282) (lf 1008926169741606984) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 17249050845) (lf 7231790284410349322248) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1098959680723648524) (lf 1409359877)) (node (lf 4362346513) (lf 123156241842216) (lf 8117477228414757322822) (lf 4362346513)) (node (lf 40136939708425) (lf 783712101901647900) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742763) (lf 120952655151116) (lf 7315742763) (lf 7315742763))) (node (node (lf 2885804043) (lf 3211591) (lf 7231862348601457147924) (lf 2885804043)) (node (lf 58827026554891) (lf 1008908582051905594) (lf 58827026554891) (lf 58827026554891)) (node (lf 12470512453668770955282) (lf 105557948629032) (lf 12470512453668770955282) (lf 12470512453668770955282)) (node (lf 1974505) (lf 1004411579695415334) (lf 1974505) (lf 1974505))) (node (node (lf 14161436819) (lf 3375481) (lf 945857087824085028) (lf 14161436819)) (node (lf 16443154611) (lf 1117024662070427760) (lf 16443154611) (lf 16443154611)) (node (lf 9224371956933029609626) (lf 8855401024664405458996) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 1693419988264583272) (lf 1062958370959122502) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 3959660571) (lf 89620398538776) (lf 7305793452179133595690) (lf 3959660571)) (node (lf 16980123835) (lf 9297861658262689251352) (lf 16980123835) (lf 16980123835)) (node (lf 8929278100447367282850) (lf 9150666044325327929434) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 2105535) (lf 9002749773083725561864) (lf 2105535) (lf 2105535)))) (node (node (node (lf 1105927) (lf 3309863) (lf 101166478606348) (lf 1105927)) (node (lf 319523) (lf 95668450951214) (lf 8707908158857985982556) (lf 319523)) (node (lf 981897982089117834) (lf 8265006121918684200988) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 8389533805) (lf 1004396185324437524) (lf 8389533805) (lf 8389533805))) (node (node (lf 1140957189) (lf 3490127) (lf 882806691967041556) (lf 1140957189)) (node (lf 1433647) (lf 1008913531800387648) (lf 1433647) (lf 1433647)) (node (lf 2007237) (lf 981897974504865832) (lf 2007237) (lf 2007237)) (node (lf 16309182643) (lf 1044940128319766570) (lf 16309182643) (lf 16309182643))) (node (node (lf 99516339626131) (lf 3383707) (lf 8707773020082839044132) (lf 99516339626131)) (node (lf 11437512784544503480342) (lf 8264843985735028801552) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 16980353243) (lf 1008906378532159542) (lf 16980353243) (lf 16980353243)) (node (lf 8389615707) (lf 1098993765584724050) (lf 8389615707) (lf 8389615707))) (node (node (lf 8043618171440365453450) (lf 1008913529116033048) (lf 7453367409167124955186) (lf 8043618171440365453450)) (node (lf 516151) (lf 8855220865286147522584) (lf 516151) (lf 516151)) (node (lf 16443613413) (lf 1004400582565707784) (lf 16443613413) (lf 16443613413)) (node (lf 8658034753) (lf 8707628889501600137224) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 13356032135) (lf 3506479) (lf 111063023042572) (lf 13356032135)) (node (lf 125356406513826) (lf 864790095440904244) (lf 125356406513826) (lf 125356406513826)) (node (lf 1495254454881517580) (lf 810743593928343592) (lf 1495254454881517580) (lf 1495254454881517580)) (node (lf 7584210991) (lf 1004396186398179364) (lf 7584210991) (lf 7584210991))) (node (node (lf 13892722831) (lf 3490139) (lf 8707773011286746021908) (lf 13892722831)) (node (lf 16107700398) (lf 131954482479176) (lf 16107700398) (lf 16107700398)) (node (lf 16577650839) (lf 1135030259721961512) (lf 16577650839) (lf 16577650839)) (node (lf 16980549875) (lf 122608701341764) (lf 16980549875) (lf 16980549875))) (node (node (lf 3691175955) (lf 878285499884830736) (lf 1062950678270148646) (lf 3691175955)) (node (lf 106115288719541) (lf 8855247882485865283600) (lf 106115288719541) (lf 106115288719541)) (node (lf 1827023) (lf 1135012667535720512) (lf 1827023) (lf 1827023)) (node (lf 2072701) (lf 738665108095467528) (lf 2072701) (lf 2072701))) (node (node (lf 14832345237) (lf 878307490923020316) (lf 909835988728627270) (lf 14832345237)) (node (lf 565315) (lf 8043645190834743672856) (lf 565315) (lf 565315)) (node (lf 15638257831) (lf 1062954524547579912) (lf 15638257831) (lf 15638257831)) (node (lf 3187075) (lf 8560172030501967134728) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1138823) (lf 3178773) (lf 8707908112678497615880) (lf 1138823)) (node (lf 1564823) (lf 107214597963816) (lf 8707755023276515573828) (lf 1564823)) (node (lf 56630687948871) (lf 810733698323644444) (lf 56630687948871) (lf 56630687948871)) (node (lf 108807751456828358694338600) (lf 107764957872140) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 79791760605864921497911300) (lf 3408193) (lf 1098989367538040844) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 1008913531129298998) (lf 57727112241189) (lf 57727112241189)) (node (lf 15034073232) (lf 864791188308672552) (lf 15034073232) (lf 15034073232)) (node (lf 1657395039200723052) (lf 1062954526426628132) (lf 1657395039200723052) (lf 1657395039200723052))) (node (node (lf 1543675923) (lf 3285391) (lf 9002776810074652622884) (lf 1543675923)) (node (lf 29140480991253) (lf 1080983768276009050) (lf 29140480991253) (lf 29140480991253)) (node (lf 104576584825608357357895706) (lf 8265006135112823734324) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 16712130743) (lf 1062957271447494724) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 927848735286345744) (lf 7453286339975785627690) (lf 84122774184073)) (node (lf 12550824107) (lf 9298140877041540218896) (lf 12550824107) (lf 12550824107)) (node (lf 1876163) (lf 1117015860944044104) (lf 1876163) (lf 1876163)) (node (lf 9445872513900345131228) (lf 8707529810309797806088) (lf 9445872513900345131228) (lf 9445872513900345131228)))) (node (node (node (lf 2483134469) (lf 3359007) (lf 101166075904012) (lf 2483134469)) (node (lf 10805813393) (lf 131954482479144) (lf 9003002008747719229510) (lf 10805813393)) (node (lf 1477237857281687560) (lf 7084360458003596869660) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 15906726091) (lf 127558314950668) (lf 15906726091) (lf 15906726091))) (node (node (lf 5033517067) (lf 3424585) (lf 8707601874500905631764) (lf 5033517067)) (node (lf 1053944579064422562) (lf 1135009371618508858) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8929206034056095482002) (lf 1008911876090232872) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7852679219) (lf 1044957720237375526) (lf 7852679219) (lf 7852679219))) (node (node (lf 15944596496389) (lf 3473785) (lf 1098979475154960420) (lf 15944596496389)) (node (lf 12416622757) (lf 5756068777307456864272) (lf 12416622757) (lf 12416622757)) (node (lf 68725987057755) (lf 8855419039062914973748) (lf 68725987057755) (lf 68725987057755)) (node (lf 16712130793) (lf 945866978798223434) (lf 16712130793) (lf 16712130793))) (node (node (lf 6107127819) (lf 878300893584719896) (lf 8707755008982864412714) (lf 6107127819)) (node (lf 12953493661) (lf 83567715876888) (lf 12953493661) (lf 12953493661)) (node (lf 7047258181) (lf 9298276037806919712880) (lf 7047258181) (lf 7047258181)) (node (lf 2023663) (lf 7231871349203642138632) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4764803079) (lf 3506473) (lf 990885382684229644) (lf 4764803079)) (node (lf 1368227) (lf 981880387217866798) (lf 1368227) (lf 1368227)) (node (lf 6241738821) (lf 963856087936204828) (lf 6241738821) (lf 6241738821)) (node (lf 893029) (lf 1004410478975811604) (lf 893029) (lf 893029))) (node (node (lf 237581) (lf 3277139) (lf 7305793440084505690132) (lf 237581)) (node (lf 11745452199) (lf 1135012670153392192) (lf 11745452199) (lf 11745452199)) (node (lf 14832672917) (lf 1135020364117164072) (lf 14832672917) (lf 14832672917)) (node (lf 66528306159669) (lf 1098971775352168490) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 99516071190661) (lf 3539327) (lf 8707854084876131860516) (lf 99516071190661)) (node (lf 101717107859607) (lf 79169669365776) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101304989) (lf 8265006138411358617658) (lf 15101304989) (lf 15101304989)) (node (lf 8255266907) (lf 1062970465587028060) (lf 8255266907) (lf 8255266907))) (node (node (lf 51129505521685) (lf 1116999920173121560) (lf 8117459203021131530290) (lf 51129505521685)) (node (lf 1564855) (lf 810731500642664472) (lf 1564855) (lf 1564855)) (node (lf 16443547813) (lf 1004410478170505224) (lf 16443547813) (lf 16443547813)) (node (lf 17249050873) (lf 8560090965708674318344) (lf 17249050873) (lf 17249050873)))) (node (node (node (lf 22541129293831) (lf 3309875) (lf 129754720993292) (lf 22541129293831)) (node (lf 1368103) (lf 927848737702264884) (lf 1368103) (lf 1368103)) (node (lf 12322920488879339946054) (lf 963865983540641832) (lf 12322920488879339946054) (lf 12322920488879339946054)) (node (lf 110620845065368920025317422) (lf 122607895871524) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892706439) (lf 3408225) (lf 9003074038853966594068) (lf 13892706439)) (node (lf 16107700368) (lf 981897981551394894) (lf 16107700368) (lf 16107700368)) (node (lf 2040023) (lf 810743595270570030) (lf 2040023) (lf 2040023)) (node (lf 16712114405) (lf 129754720993343) (lf 16712114405) (lf 16712114405))) (node (node (lf 10268893331) (lf 107212047712272) (lf 8560172046994641551398) (lf 10268893331)) (node (lf 136902151184567) (lf 8264961079325340647440) (lf 136902151184567) (lf 136902151184567)) (node (lf 12987084341976450695200) (lf 9150593972437638709312) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020102025499227619436) (lf 882780298318807048) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 270351) (lf 981874339434151964) (lf 1062958376059502662) (lf 270351)) (node (lf 1614019) (lf 1008889885857742872) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 1099000913752653832) (lf 16577781927) (lf 16577781927)) (node (lf 3260675) (lf 7748524298456525225992) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204363) (lf 3375385) (lf 765693303332175884) (lf 1204363)) (node (lf 8191210140627507527822) (lf 10939334696) (lf 9002920942854914785348) (lf 8191210140627507527822)) (node (lf 98531217821732469624815622) (lf 85766739132444) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664621465828) (lf 108858027065356) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 684626317392527492) (lf 3522881) (lf 1044956066809085964) (lf 684626317392527492)) (node (lf 1333122667058085896) (lf 1135007172595253302) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 16107962512) (lf 1080963973643681832) (lf 16107962512) (lf 16107962512)) (node (lf 16175194349) (lf 1098968476817285156) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570453523) (lf 3457393) (lf 7453286336677250744356) (lf 5570453523)) (node (lf 1387172460461703188) (lf 1135026965952036954) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 138003542139035) (lf 927840484519903284) (lf 138003542139035) (lf 138003542139035)) (node (lf 16577781943) (lf 1099000917779185732) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780629) (lf 1008895936393117712) (lf 9002812842170206535722) (lf 10805780629)) (node (lf 16845856939) (lf 6862891440528599253016) (lf 16845856939) (lf 16845856939)) (node (lf 1892547) (lf 1135043453861691464) (lf 1892547) (lf 1892547)) (node (lf 1007735) (lf 6567779555349635563528) (lf 1007735) (lf 1007735)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 990882084149297164) (lf 4630814725)) (node (lf 12953329817) (lf 810743601377476654) (lf 8707809069770579001418) (lf 12953329817)) (node (lf 7181295691) (lf 8855247889082935050268) (lf 7181295691) (lf 7181295691)) (node (lf 16846250187) (lf 134153237331980) (lf 16846250187) (lf 16846250187))) (node (node (lf 13624369291) (lf 3375437) (lf 828755799856988180) (lf 13624369291)) (node (lf 2885984269) (lf 927847087293972544) (lf 2885984269) (lf 2885984269)) (node (lf 1728661) (lf 113254932742184) (lf 1728661) (lf 1728661)) (node (lf 7718199347) (lf 860285396771553322) (lf 7718199347) (lf 7718199347))) (node (node (lf 10182728842672787832836) (lf 3219847) (lf 8560172045895129923620) (lf 10182728842672787832836)) (node (lf 134702591025317) (lf 684626313029550096) (lf 134702591025317) (lf 134702591025317)) (node (lf 68725718605853) (lf 9150666023434607001652) (lf 68725718605853) (lf 68725718605853)) (node (lf 16712114361) (lf 1062960569982378058) (lf 16712114361) (lf 16712114361))) (node (node (lf 10537361547) (lf 878307490654584856) (lf 8707854088174666743850) (lf 10537361547)) (node (lf 105565599989916) (lf 1008889885857480728) (lf 105565599989916) (lf 105565599989916)) (node (lf 7315693605) (lf 74773166129160) (lf 7315693605) (lf 7315693605)) (node (lf 1958079) (lf 8707610875103090622472) (lf 1958079) (lf 1958079)))) (node (node (node (lf 9597689991) (lf 3440941) (lf 101167015542796) (lf 9597689991)) (node (lf 3557105701) (lf 1080959579020197934) (lf 3557105701) (lf 3557105701)) (node (lf 6241738765) (lf 1134992876326420508) (lf 6241738765) (lf 6241738765)) (node (lf 1135039063399416036) (lf 1004418175557320724) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 3154255887) (lf 3424599) (lf 8560172037099036901396) (lf 3154255887)) (node (lf 16040452263) (lf 113262784528456) (lf 16040452263) (lf 16040452263)) (node (lf 47834326425623) (lf 1117010363385823272) (lf 47834326425623) (lf 47834326425623)) (node (lf 66528306044981) (lf 1004411580500721714) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 10537312389) (lf 95668450910254) (lf 828755801064947750) (lf 10537312389)) (node (lf 135801968418983) (lf 1008885487810969616) (lf 135801968418983) (lf 135801968418983)) (node (lf 1826911) (lf 9298167921729048674362) (lf 1826911) (lf 1826911)) (node (lf 16980599019) (lf 1062977068226936936) (lf 16980599019) (lf 16980599019))) (node (node (lf 10478164982626875818004) (lf 783715955829489692) (lf 9003056040948131495986) (lf 10478164982626875818004)) (node (lf 175930450911294) (lf 9297969744653746339864) (lf 175930450911294) (lf 175930450911294)) (node (lf 7449944167) (lf 909832137216704520) (lf 7449944167) (lf 7449944167)) (node (lf 17249018097) (lf 909828288926007304) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 40134925950983) (lf 3359031) (lf 990899676335603724) (lf 40134925950983)) (node (lf 30239321546759) (lf 1008913530995081268) (lf 30239321546759) (lf 30239321546759)) (node (lf 13893198023) (lf 1135002771930857512) (lf 13893198023) (lf 13893198023)) (node (lf 16175194287) (lf 891817740586237988) (lf 16175194287) (lf 16175194287))) (node (node (lf 10035172900632860393480) (lf 3514795) (lf 7231871364596804927524) (lf 10035172900632860393480)) (node (lf 63225878470707) (lf 1080977173353726030) (lf 63225878470707) (lf 63225878470707)) (node (lf 16711868569) (lf 8265006131814288850990) (lf 16711868569) (lf 16711868569)) (node (lf 16980549813) (lf 891820484734795844) (lf 16980549813) (lf 16980549813))) (node (node (lf 12282159251) (lf 878300893047848976) (lf 8707755006783841157158) (lf 12282159251)) (node (lf 136901614280857) (lf 8043645186436697161744) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101304993) (lf 9298276011418640646208) (lf 15101304993) (lf 15101304993)) (node (lf 14020102025498824900700) (lf 990866690986311688) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 516119) (lf 1080953531236483100) (lf 990907379091210322) (lf 516119)) (node (lf 1613893) (lf 8855364980474223640600) (lf 1613893) (lf 1613893)) (node (lf 66528037642343) (lf 105014366601228) (lf 66528037642343) (lf 66528037642343)) (node (lf 3350935) (lf 9002902895471056437256) (lf 3350935) (lf 3350935)))))) (node (node (node (node (node (lf 548883) (lf 3326217) (lf 9002920909869565952008) (lf 548883)) (node (lf 1564833) (lf 95668450738216) (lf 1098999267706437724) (lf 1564833)) (node (lf 125357547602052) (lf 9150566928849641881624) (lf 125357547602052) (lf 125357547602052)) (node (lf 66527500738633) (lf 122606686879756) (lf 66527500738633) (lf 66527500738633))) (node (node (lf 40134925950981) (lf 3359035) (lf 990900775847247884) (lf 40134925950981)) (node (lf 127005875364007) (lf 107214598111286) (lf 127005875364007) (lf 127005875364007)) (node (lf 16040714383) (lf 927840484519739432) (lf 16040714383) (lf 16040714383)) (node (lf 16040714415) (lf 945860936114782244) (lf 16040714415) (lf 16040714415))) (node (node (lf 1224996691971768328) (lf 3309923) (lf 828755800930730020) (lf 1224996691971768328)) (node (lf 133602945179827) (lf 1008923975214694486) (lf 133602945179827) (lf 133602945179827)) (node (lf 136354475983000) (lf 9150666020136072118318) (lf 136354475983000) (lf 136354475983000)) (node (lf 8121147495) (lf 1004418178778546244) (lf 8121147495) (lf 8121147495))) (node (node (lf 13745439023113) (lf 864780748316999696) (lf 9002956955159259398182) (lf 13745439023113)) (node (lf 1116994424628740248) (lf 981863889644355600) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 942183) (lf 1135020364117164104) (lf 942183) (lf 942183)) (node (lf 141304224719085) (lf 6272559592575707807752) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 7158066364012550996100) (lf 3522841) (lf 990873288056143884) (lf 7158066364012550996100)) (node (lf 2214797329) (lf 117660831105064) (lf 8707908145663846449220) (lf 2214797329)) (node (lf 1035945575395639430) (lf 1080949679992406044) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1925227) (lf 115461539381260) (lf 1925227) (lf 1925227))) (node (node (lf 1138699) (lf 3293509) (lf 1099008059235991564) (lf 1138699)) (node (lf 7181033515) (lf 927843788759089210) (lf 7181033515) (lf 7181033515)) (node (lf 12470512453668972421186) (lf 1008908577555300392) (lf 12470512453668972421186) (lf 12470512453668972421186)) (node (lf 17248952557) (lf 105015709843494) (lf 17248952557) (lf 17248952557))) (node (node (lf 14161207443) (lf 3277173) (lf 882806693040783396) (lf 14161207443)) (node (lf 134702591025331) (lf 1135030262339436640) (lf 134702591025331) (lf 134702591025331)) (node (lf 9224371956933029675210) (lf 1135006070465953844) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 13872528070710259515496) (lf 990900776048754758) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 12416393353) (lf 1134996725959720976) (lf 1044936280029069354) (lf 12416393353)) (node (lf 9224227823600260169882) (lf 8264843990133075312664) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990851) (lf 9298167937122211463254) (lf 1990851) (lf 1990851)) (node (lf 2105591) (lf 8117306057544056471560) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221666949) (lf 3326245) (lf 101166210138124) (lf 13221666949)) (node (lf 8265006124671490523280) (lf 878304193596047406) (lf 9003074068540780544074) (lf 8265006124671490523280)) (node (lf 99740291233317385788735498) (lf 9150422815860589019164) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 8389501035) (lf 1004392886789505044) (lf 8389501035) (lf 8389501035))) (node (node (lf 1946263563) (lf 3408207) (lf 7305712375291212873748) (lf 1946263563)) (node (lf 164933992267812) (lf 981891934036115520) (lf 164933992267812) (lf 164933992267812)) (node (lf 1810629) (lf 136347495497768) (lf 1810629) (lf 1810629)) (node (lf 16577880243) (lf 891817740988891178) (lf 16577880243) (lf 16577880243))) (node (node (lf 86321931657363) (lf 3506557) (lf 9002902910864219226148) (lf 86321931657363)) (node (lf 1499191) (lf 6641530507245635469328) (lf 1499191) (lf 1499191)) (node (lf 15101305051) (lf 8043645207327418089526) (lf 15101305051) (lf 15101305051)) (node (lf 2056315) (lf 1004423677276291154) (lf 2056315) (lf 2056315))) (node (node (lf 12550627467) (lf 963877532842246168) (lf 1044936280565940274) (lf 12550627467)) (node (lf 138551351476380) (lf 7600842268271616311320) (lf 138551351476380) (lf 138551351476380)) (node (lf 16443580645) (lf 1004393985495842824) (lf 16443580645) (lf 16443580645)) (node (lf 8658067521) (lf 7453250292487068925960) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 13355835527) (lf 3408175) (lf 1098976173398310924) (lf 13355835527)) (node (lf 88255274414891845003001860) (lf 1135014320159031342) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 7315628045) (lf 9298167905236374257692) (lf 7315628045) (lf 7315628045)) (node (lf 138554573168868) (lf 860278799299035172) (lf 138554573168868) (lf 138554573168868))) (node (node (lf 9731956875) (lf 3391835) (lf 8560181044298291658772) (lf 9731956875)) (node (lf 16174669969) (lf 123158389325896) (lf 16174669969) (lf 16174669969)) (node (lf 14430134471) (lf 1135026961187029032) (lf 14430134471) (lf 14430134471)) (node (lf 139104933028083) (lf 1099000916571226162) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 1677910023) (lf 136352529055779) (lf 882806693175001126) (lf 1677910023)) (node (lf 9076653869361651925142) (lf 7084360451406527102992) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1843423) (lf 1008911876090298432) (lf 1843423) (lf 1843423)) (node (lf 16846250171) (lf 1099008059235991647) (lf 16846250171) (lf 16846250171))) (node (node (lf 14832345243) (lf 837759151358033948) (lf 1044942878038360132) (lf 14832345243)) (node (lf 1581217) (lf 8855274908481676066840) (lf 1581217) (lf 1581217)) (node (lf 6912794663) (lf 990896930509520904) (lf 6912794663) (lf 6912794663)) (node (lf 17248821441) (lf 7305793433487435923464) (lf 17248821441) (lf 17248821441))))) (node (node (node (node (lf 1204357) (lf 3457297) (lf 8560280116893024223240) (lf 1204357)) (node (lf 1564827) (lf 98960543219752) (lf 7453376426261984362564) (lf 1564827)) (node (lf 43435608825863) (lf 9150666008041444212760) (lf 43435608825863) (lf 43435608825863)) (node (lf 66527500509225) (lf 122607492284428) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 40134926082057) (lf 3522875) (lf 990902974870536204) (lf 40134926082057)) (node (lf 1035927981061849222) (lf 981884785264377910) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 16174932113) (lf 1080962874132037672) (lf 16174932113) (lf 16174932113)) (node (lf 13577380161132323242088) (lf 1004423674189283364) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1187977) (lf 3260777) (lf 7748398213060121411620) (lf 1187977)) (node (lf 8929061900174174208146) (lf 1135024766928781398) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 50033349713947) (lf 864790089333997620) (lf 50033349713947) (lf 50033349713947)) (node (lf 16712130803) (lf 1044942872669577284) (lf 16712130803) (lf 16712130803))) (node (node (lf 1261021641035644936) (lf 89619861930000) (lf 9003056034351061729318) (lf 1261021641035644936)) (node (lf 11585104751532957909034) (lf 1134986279256653840) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1892581) (lf 1080983764853276744) (lf 1892581) (lf 1892581)) (node (lf 16980549869) (lf 7305577260705321746440) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 2483101701) (lf 3473693) (lf 747687700647411724) (lf 2483101701)) (node (lf 6509830161) (lf 123151745310760) (lf 8560199086184591867974) (lf 6509830161)) (node (lf 57729259986953) (lf 8855220867485170778140) (lf 57729259986953) (lf 57729259986953)) (node (lf 7181262891) (lf 122610311200780) (lf 7181262891) (lf 7181262891))) (node (node (lf 5033287691) (lf 3260743) (lf 7305649324896429572116) (lf 5033287691)) (node (lf 102816082649227) (lf 1008913531397734458) (lf 102816082649227) (lf 102816082649227)) (node (lf 14698602707) (lf 927847081589604392) (lf 14698602707) (lf 14698602707)) (node (lf 2105585) (lf 1004413778718703654) (lf 2105585) (lf 2105585))) (node (node (lf 1220629) (lf 3408249) (lf 990893084097871908) (lf 1220629)) (node (lf 99517816152213) (lf 1135039058432458864) (lf 99517816152213) (lf 99517816152213)) (node (lf 9224371956382669815962) (lf 9150548929844295155764) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 1693423836756623464) (lf 1062972120894373958) (lf 1693423836756623464) (lf 1693423836756623464))) (node (node (lf 6107144219) (lf 107212584583192) (lf 8560172049193664806954) (lf 6107144219)) (node (lf 12550840477) (lf 783709901133512728) (lf 12550840477) (lf 12550840477)) (node (lf 1876069) (lf 9298239996915272777818) (lf 1876069) (lf 1876069)) (node (lf 2056439) (lf 6272640657369000624136) (lf 2056439) (lf 2056439)))) (node (node (node (lf 1006706695) (lf 3326247) (lf 882798990016725004) (lf 1006706695)) (node (lf 352291) (lf 107214061240366) (lf 9003056064037875679324) (lf 352291)) (node (lf 1053955576127045770) (lf 8855301932278463594524) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 8389533805) (lf 1004400583371014164) (lf 8389533805) (lf 8389533805))) (node (node (lf 1946296333) (lf 3539279) (lf 990893083024130068) (lf 1946296333)) (node (lf 61026049777679) (lf 1080969474624847936) (lf 61026049777679) (lf 61026049777679)) (node (lf 1613973) (lf 1008919572671741992) (lf 1613973) (lf 1613973)) (node (lf 9224480056519836713138) (lf 1044928579018416170) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10537312403) (lf 3408255) (lf 8117513238520078680100) (lf 10537312403)) (node (lf 101717107957927) (lf 9150287701274697891856) (lf 101717107957927) (lf 101717107957927)) (node (lf 14832853149) (lf 8855446061760190873654) (lf 14832853149) (lf 14832853149)) (node (lf 8389615675) (lf 1099000918718709842) (lf 8389615675) (lf 8389615675))) (node (node (lf 1286173) (lf 1080947480969109528) (lf 8117450195821876772914) (lf 1286173)) (node (lf 516143) (lf 9150368770466037219352) (lf 516143) (lf 516143)) (node (lf 15906676933) (lf 122607895642120) (lf 15906676933) (lf 15906676933)) (node (lf 8657969249) (lf 9002776794681489833992) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 7305658333200028598407) (lf 3522863) (lf 115461069619212) (lf 7305658333200028598407)) (node (lf 125355399856260) (lf 878307492533633076) (lf 125355399856260) (lf 125355399856260)) (node (lf 1495254456089526284) (lf 837765192095219752) (lf 1495254456089526284) (lf 1495254456089526284)) (node (lf 7449960527) (lf 860285396368900132) (lf 7449960527) (lf 7449960527))) (node (node (lf 11745222795) (lf 3539291) (lf 8707854076080038838292) (lf 11745222795)) (node (lf 16107552912) (lf 136352529055816) (lf 16107552912) (lf 16107552912)) (node (lf 135804116066455) (lf 1117024657037197352) (lf 135804116066455) (lf 135804116066455)) (node (lf 139104933028069) (lf 122608835559494) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 5838659603) (lf 734172510832263184) (lf 1098979475289178150) (lf 5838659603)) (node (lf 101717107974297) (lf 9150395787665754980368) (lf 101717107974297) (lf 101717107974297)) (node (lf 1843297) (lf 8265069192104676802624) (lf 1843297) (lf 1843297)) (node (lf 68727732084845) (lf 747672307484426248) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 990879889489084564) (lf 107212853280796) (lf 945864785747656774) (lf 990879889489084564)) (node (lf 581699) (lf 8265006119719660945432) (lf 581699) (lf 581699)) (node (lf 16040911047) (lf 1062924286098661384) (lf 16040911047) (lf 16040911047)) (node (lf 3195139) (lf 8707745983091911983112) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 1204359) (lf 3277077) (lf 9003056017858387312648) (lf 1204359)) (node (lf 1826967) (lf 102265520603176) (lf 8117477227315245695044) (lf 1826967)) (node (lf 47834057990151) (lf 819740897712603164) (lf 47834057990151) (lf 47834057990151)) (node (lf 136905372803303) (lf 107758515421196) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 79791760605869319544422404) (lf 3440961) (lf 990907372917112844) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 1080971125167358006) (lf 57727112241161) (lf 57727112241161)) (node (lf 16107815056) (lf 100060390408232) (lf 16107815056) (lf 16107815056)) (node (lf 1657395039200723048) (lf 1062939679261450276) (lf 1657395039200723048) (lf 1657395039200723048))) (node (node (lf 1812111379) (lf 3375473) (lf 828760198977306660) (lf 1812111379)) (node (lf 64324987412517) (lf 1080983770423492698) (lf 64324987412517) (lf 64324987412517)) (node (lf 121510733439179) (lf 8855301945472603127860) (lf 121510733439179) (lf 121510733439179)) (node (lf 16577880279) (lf 1062972120760156228) (lf 16577880279) (lf 16577880279))) (node (node (lf 10268893333) (lf 963877532305375248) (lf 7748434245155675324458) (lf 10268893333)) (node (lf 12550824091) (lf 9150593946049359642640) (lf 12550824091) (lf 12550824091)) (node (lf 1876131) (lf 1135030259721961544) (lf 1876131) (lf 1876131)) (node (lf 1056891) (lf 9002677715489687502856) (lf 1056891) (lf 1056891)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 882795691481792524) (lf 4630618117)) (node (lf 12953329821) (lf 136352529055784) (lf 8707908146763358076998) (lf 12953329821)) (node (lf 1477237857281671176) (lf 810733699665920028) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 15906726059) (lf 129755190755340) (lf 15906726059) (lf 15906726059))) (node (node (lf 11476787339) (lf 3490121) (lf 9002749779680795328532) (lf 11476787339)) (node (lf 1053937981793255562) (lf 1135014320964337722) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1810643) (lf 1080969471201902632) (lf 1810643) (lf 1810643)) (node (lf 7986896979) (lf 1062954526560845862) (lf 7986896979) (lf 7986896979))) (node (node (lf 29139004497941) (lf 3506553) (lf 7305793448880598712356) (lf 29139004497941)) (node (lf 12416622741) (lf 684626310882066448) (lf 12416622741) (lf 12416622741)) (node (lf 53332555816989) (lf 9150566944242804670516) (lf 53332555816989) (lf 53332555816989)) (node (lf 16712130745) (lf 990902975072010314) (lf 16712130745) (lf 16712130745))) (node (node (lf 6107389979) (lf 878301993096364056) (lf 8707773023381373927466) (lf 6107389979)) (node (lf 16980123829) (lf 927825091356852248) (lf 16980123829) (lf 16980123829)) (node (lf 7047258149) (lf 122606687084582) (lf 7047258149) (lf 7047258149)) (node (lf 2023647) (lf 7305658325498614562824) (lf 2023647) (lf 2023647)))) (node (node (node (lf 2617368583) (lf 3522857) (lf 1044928579017981964) (lf 2617368583)) (node (lf 1400995) (lf 981891932828155950) (lf 1400995) (lf 1400995)) (node (lf 7315480645) (lf 1008892084880998428) (lf 7315480645) (lf 7315480645)) (node (lf 1024109) (lf 1004411578487455764) (lf 1024109) (lf 1024109))) (node (node (lf 1171471) (lf 3293523) (lf 7453367392674450538516) (lf 1171471)) (node (lf 11745452175) (lf 1135014321366990912) (lf 11745452175) (lf 11745452175)) (node (lf 16443285653) (lf 981902372551442472) (lf 16443285653) (lf 16443285653)) (node (lf 68727329415221) (lf 1099000916034355242) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 10268876933) (lf 89619861889040) (lf 8707908128071660404772) (lf 10268876933)) (node (lf 135802102669479) (lf 927820693310341136) (lf 135802102669479) (lf 135802102669479)) (node (lf 139103322218653) (lf 1008908577555415098) (lf 139103322218653) (lf 139103322218653)) (node (lf 8255266875) (lf 1062972122370768988) (lf 8255266875) (lf 8255266875))) (node (node (lf 51129237020685) (lf 1135014318682636312) (lf 9002902918560800620594) (lf 51129237020685)) (node (lf 1564847) (lf 8264952076524132401176) (lf 1564847) (lf 1564847)) (node (lf 15369543845) (lf 891817738707189768) (lf 15369543845) (lf 15369543845)) (node (lf 17249050865) (lf 9002812823478508863496) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 40133315338247) (lf 3326259) (lf 134152767569932) (lf 40133315338247)) (node (lf 30239724216359) (lf 963877534721294388) (lf 30239724216359) (lf 30239724216359)) (node (lf 12322848423038629232654) (lf 1008901980485435432) (lf 12322848423038629232654) (lf 12322848423038629232654)) (node (lf 16175194347) (lf 882810541331480612) (lf 16175194347) (lf 16175194347))) (node (node (lf 13892968591) (lf 3440993) (lf 6272640672762163413028) (lf 13892968591)) (node (lf 1466419) (lf 1008919577168183374) (lf 1466419) (lf 1466419)) (node (lf 1761433) (lf 8264952088618760306734) (lf 1761433) (lf 1761433)) (node (lf 136905641205941) (lf 129757338861676) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 10268893319) (lf 783715955024183312) (lf 9002893904764476096550) (lf 10268893319)) (node (lf 136901614297241) (lf 7084387473004291375120) (lf 136901614297241) (lf 136901614297241)) (node (lf 12987084341976450695200) (lf 9298167925027583557696) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 14020102025499227619420) (lf 891787497707765768) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 221207) (lf 981891931620196380) (lf 945866984770912330) (lf 221207)) (node (lf 1630403) (lf 1080947480969412632) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 105013292728332) (lf 15503777959) (lf 15503777959)) (node (lf 3285391) (lf 8117459179931387346952) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335435) (lf 3408153) (lf 801722100888010764) (lf 1335435)) (node (lf 2214830105) (lf 13086818344) (lf 8117513256112264724548) (lf 2214830105)) (node (lf 98531217821735768159698950) (lf 927827290380107804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131957033582820) (lf 122608834625548) (lf 131957033582820) (lf 131957033582820))) (node (node (lf 79174032212100) (lf 3547567) (lf 1062970465587003404) (lf 79174032212100)) (node (lf 1333122667058069512) (lf 1135014320695902262) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 1728595) (lf 864793387331960872) (lf 1728595) (lf 1728595)) (node (lf 16175194345) (lf 1099000915631702052) (lf 16175194345) (lf 16175194345))) (node (node (lf 10134659219) (lf 3482023) (lf 8117369123332002562084) (lf 10134659219)) (node (lf 1387172460461588500) (lf 1080987066810892384) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 138003407855819) (lf 981883680853655604) (lf 138003407855819) (lf 138003407855819)) (node (lf 16577650871) (lf 909835989198389318) (lf 16577650871) (lf 16577650871))) (node (node (lf 10268876937) (lf 1008913528579162128) (lf 882806693443436586) (lf 10268876937)) (node (lf 16845856923) (lf 7084252369413516525592) (lf 16845856923) (lf 16845856923)) (node (lf 1892515) (lf 8265123242996786741326) (lf 1892515) (lf 1892515)) (node (lf 1007727) (lf 828752500516749320) (lf 1007727) (lf 1007727)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 1044925280483049484) (lf 10000343173)) (node (lf 15100813465) (lf 878300895061114926) (lf 8560280153176907939914) (lf 15100813465)) (node (lf 5302214667) (lf 9150395794262824747036) (lf 5302214667) (lf 5302214667)) (node (lf 16846250155) (lf 134148203995148) (lf 16846250155) (lf 16846250155))) (node (node (lf 13624500363) (lf 3391821) (lf 8707628896098669903892) (lf 13624500363)) (node (lf 7315218469) (lf 927848738507571264) (lf 7315218469) (lf 7315218469)) (node (lf 14832787653) (lf 117653516124200) (lf 14832787653) (lf 14832787653)) (node (lf 16577896691) (lf 1004400584847409194) (lf 16577896691) (lf 16577896691))) (node (node (lf 10182836931263069331474) (lf 3375485) (lf 8707745998485074772004) (lf 10182836931263069331474)) (node (lf 134702591025301) (lf 8264825971336519286800) (lf 134702591025301) (lf 134702591025301)) (node (lf 8389402717) (lf 9298239976024551850036) (lf 8389402717) (lf 8389402717)) (node (lf 17249018089) (lf 1062972121162809418) (lf 17249018089) (lf 17249018089))) (node (node (lf 12550643867) (lf 89620398800920) (lf 9003001993354556440618) (lf 12550643867)) (node (lf 138551351525556) (lf 1080947480969150488) (lf 138551351525556) (lf 138551351525556)) (node (lf 7852564549) (lf 122604673400840) (lf 7852564549) (lf 7852564549)) (node (lf 9445859000902036996286) (lf 9002758780282980319240) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 10134560903) (lf 3457325) (lf 882803388063301644) (lf 10134560903)) (node (lf 2751766533) (lf 1080971124630487086) (lf 2751766533) (lf 2751766533)) (node (lf 7315480589) (lf 8265105201110486532124) (lf 7315480589) (lf 7315480589)) (node (lf 1135039063399416036) (lf 1004423673115541524) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 5301739535) (lf 3473751) (lf 8707745989688981749780) (lf 5301739535)) (node (lf 131403384938639) (lf 117660831105096) (lf 131403384938639) (lf 131403384938639)) (node (lf 12618104422856248672326) (lf 1135024762163740712) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 13724936103172250681396) (lf 1004418177570586674) (lf 13724936103172250681396) (lf 13724936103172250681396))) (node (node (lf 12147990677) (lf 107214597963811) (lf 8560054953404329705510) (lf 12147990677)) (node (lf 135801968418967) (lf 1080943082922639376) (lf 135801968418967) (lf 135801968418967)) (node (lf 794719) (lf 9298239979323086733370) (lf 794719) (lf 794719)) (node (lf 16980599003) (lf 1062977062656868447) (lf 16980599003) (lf 16980599003))) (node (node (lf 10478164982626875817996) (lf 878297595318222876) (lf 9003074055346641010738) (lf 10478164982626875817996)) (node (lf 1441222253865320480) (lf 8264961083723387158552) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7986815079) (lf 909801897895477256) (lf 7986815079) (lf 7986815079)) (node (lf 17249018081) (lf 945857085945036808) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 22541129293829) (lf 3408183) (lf 1044942872669356044) (lf 22541129293829)) (node (lf 56628540153895) (lf 1080971125033140276) (lf 56628540153895) (lf 56628540153895)) (node (lf 16040714443) (lf 819754091852234792) (lf 16040714443) (lf 16040714443)) (node (lf 16040943823) (lf 1004411579561197604) (lf 16040943823) (lf 16040943823))) (node (node (lf 10035172900632860393480) (lf 3539297) (lf 7305658340891777351716) (lf 10035172900632860393480)) (node (lf 92487031301390908245950482) (lf 1117005970372755534) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 2040033) (lf 1008901980485648430) (lf 2040033) (lf 2040033)) (node (lf 16443547829) (lf 1004411581708681284) (lf 16443547829) (lf 16443547829))) (node (node (lf 12282159239) (lf 819744752043212816) (lf 8560199068592405823526) (lf 12282159239)) (node (lf 136902151184537) (lf 8265006115321614434320) (lf 136902151184537) (lf 136902151184537)) (node (lf 2105569) (lf 963883575726948424) (lf 2105569) (lf 2105569)) (node (lf 139105067245805) (lf 1044909887320064008) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 86441664369572614215221262) (lf 1080971123422527516) (lf 1044950574619754578) (lf 86441664369572614215221262)) (node (lf 6778593349) (lf 9150512885654113337368) (lf 6778593349) (lf 6778593349)) (node (lf 66527500755017) (lf 90166329114636) (lf 66527500755017) (lf 66527500755017)) (node (lf 3178761) (lf 7748542312855034740744) (lf 3178761) (lf 3178761)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3375377) (lf 8117513223126915891208) (lf 77978150488493595035746308)) (node (lf 1826977) (lf 107214061027368) (lf 1062977067757174888) (lf 1826977)) (node (lf 1630279) (lf 8855446045267516456984) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 105014769303564) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 22541666230281) (lf 3391803) (lf 1044943972181000204) (lf 22541666230281)) (node (lf 819750800901554310) (lf 927841589735833654) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 8781650092016033906830) (lf 963869282075574312) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 8855513644349823500462) (lf 1004418176631062564) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731956873) (lf 3342691) (lf 7231889378995314442276) (lf 9731956873)) (node (lf 6863008549520194945170) (lf 1008923977362178134) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1794139) (lf 837768491569725492) (lf 1794139) (lf 1794139)) (node (lf 8121147479) (lf 990899676537126980) (lf 8121147479) (lf 8121147479))) (node (node (lf 18143619751945) (lf 864770297789153296) (lf 8560280133385698639910) (lf 18143619751945)) (node (lf 1116998273120780440) (lf 1008885487811231760) (lf 1116998273120780440) (lf 1116998273120780440)) (node (lf 843843) (lf 1008923970718318664) (lf 843843) (lf 843843)) (node (lf 17249050869) (lf 6567707497755597504520) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 1089541) (lf 3244315) (lf 1044916484389896204) (lf 1089541)) (node (lf 4362346521) (lf 119857706909736) (lf 9003056050843736145988) (lf 4362346521)) (node (lf 8486466157489704943750) (lf 1116978477548240924) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7449976939) (lf 115455096930316) (lf 7449976939) (lf 7449976939))) (node (node (lf 2885787659) (lf 3342661) (lf 6272631656766815633428) (lf 2885787659)) (node (lf 3959775243) (lf 981886984287633466) (lf 3959775243) (lf 3959775243)) (node (lf 12470404365078690807826) (lf 1080966172666970152) (lf 12470404365078690807826) (lf 12470404365078690807826)) (node (lf 1974509) (lf 122607895887910) (lf 1974509) (lf 1974509))) (node (node (lf 12013756563) (lf 3309941) (lf 891813892295540772) (lf 12013756563)) (node (lf 12148170917) (lf 1135030264486920288) (lf 12148170917) (lf 12148170917)) (node (lf 8191345281055680184474) (lf 8265069185507607035956) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 13872528070710259515496) (lf 1004423676470984774) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6789122479188201341064) (lf 1135014318145765392) (lf 1062950678538584106) (lf 6789122479188201341064)) (node (lf 12953542837) (lf 8855139800492854706200) (lf 12953542837) (lf 12953542837)) (node (lf 1990819) (lf 9150666042126304673878) (lf 1990819) (lf 1990819)) (node (lf 2105583) (lf 8560027915313891016712) (lf 2105583) (lf 2105583)))) (node (node (node (lf 13221798021) (lf 3162407) (lf 1044926379994693644) (lf 13221798021)) (node (lf 1335331) (lf 864786796906020910) (lf 8707854110164899299410) (lf 1335331)) (node (lf 129207314800843) (lf 864776895194464284) (lf 129207314800843) (lf 129207314800843)) (node (lf 8389501035) (lf 1004393986301149204) (lf 8389501035) (lf 8389501035))) (node (node (lf 1946263563) (lf 3440975) (lf 8560090972305744085012) (lf 1946263563)) (node (lf 164933992267788) (lf 1008911880586788928) (lf 164933992267788) (lf 164933992267788)) (node (lf 2007261) (lf 138546787188776) (lf 2007261) (lf 2007261)) (node (lf 16846315731) (lf 1004411579963850794) (lf 16846315731) (lf 16846315731))) (node (node (lf 99516071190675) (lf 3539325) (lf 8117477209723059650596) (lf 99516071190675)) (node (lf 11437512784544503578662) (lf 7084252365015470014480) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 139103322218715) (lf 8265006136212335362102) (lf 139103322218715) (lf 139103322218715)) (node (lf 8389615731) (lf 1062964968028889170) (lf 8389615731) (lf 8389615731))) (node (node (lf 14698111115) (lf 981891931351760920) (lf 1062950679075455026) (lf 14698111115)) (node (lf 532543) (lf 7895990173451506008088) (lf 532543) (lf 532543)) (node (lf 15638241477) (lf 860280996443275272) (lf 15638241477) (lf 15638241477)) (node (lf 8658034801) (lf 8117333079141820743688) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 11208417415) (lf 3440943) (lf 107764488110092) (lf 11208417415)) (node (lf 125906229436549) (lf 819754099167117364) (lf 125906229436549) (lf 125906229436549)) (node (lf 1495254456089526340) (lf 9150666010240467468316) (lf 1495254456089526340) (lf 1495254456089526340)) (node (lf 1957999) (lf 1004393987374891044) (lf 1957999) (lf 1957999))) (node (node (lf 9731956871) (lf 3440987) (lf 9002902902068126203924) (lf 9731956871)) (node (lf 16174817425) (lf 131948912115747) (lf 16174817425) (lf 16174817425)) (node (lf 16577650887) (lf 1080987063388209192) (lf 16577650887) (lf 16577650887)) (node (lf 16712114419) (lf 107764958822468) (lf 16712114419) (lf 16712114419))) (node (node (lf 3691192343) (lf 138551552344099) (lf 891813892429758502) (lf 3691192343)) (node (lf 9076653869361651826838) (lf 810727102596153360) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827035) (lf 1080969471201968192) (lf 1827035) (lf 1827035)) (node (lf 16846119099) (lf 1099008066416705644) (lf 16846119099) (lf 16846119099))) (node (node (lf 10805813397) (lf 878304192388087836) (lf 1062957276547874884) (lf 10805813397)) (node (lf 2105537) (lf 9297996766251510611992) (lf 2105537) (lf 2105537)) (node (lf 16040927463) (lf 990866691188293640) (lf 16040927463) (lf 16040927463)) (node (lf 9482761497348356702400) (lf 7453367386077380771848) (lf 9482761497348356702400) (lf 9482761497348356702400))))) (node (node (node (node (lf 1335429) (lf 3490065) (lf 8707854069482969071624) (lf 1335429)) (node (lf 1826971) (lf 107214463729704) (lf 7748524331441874059332) (lf 1826971)) (node (lf 56630687899719) (lf 9298239960631389061144) (lf 56630687899719) (lf 56630687899719)) (node (lf 108807751488355205487820872) (lf 12819300364) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 79790579942186610048679940) (lf 3350935) (lf 1044946171204288524) (lf 79790579942186610048679940)) (node (lf 8486322024707295297670) (lf 981891933365026870) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 16175079569) (lf 1116991671687872552) (lf 16175079569) (lf 16175079569)) (node (lf 13577380161132323242088) (lf 1044940127917113380) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1319057) (lf 3309929) (lf 8117333094534983532580) (lf 1319057)) (node (lf 8929061901273685835922) (lf 1008926174237950042) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 104575551798932480008470554) (lf 7600923348458071916596) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 16712130791) (lf 1044957722250641476) (lf 16712130791) (lf 16712130791))) (node (node (lf 1261025489527685128) (lf 107212047974416) (lf 828760199379959850) (lf 1261025489527685128)) (node (lf 11585104751532957909018) (lf 8265105194513416765456) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1925349) (lf 1117012562409111624) (lf 1925349) (lf 1925349)) (node (lf 16980549853) (lf 8117233999950018412552) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630585349) (lf 3490077) (lf 765702099425329164) (lf 4630585349)) (node (lf 6510092321) (lf 123158389325864) (lf 8560280150977884684358) (lf 6510092321)) (node (lf 57729259970569) (lf 9297942725255005323292) (lf 57729259970569) (lf 57729259970569)) (node (lf 16040960235) (lf 127556167467020) (lf 16040960235) (lf 16040960235))) (node (node (lf 2885902347) (lf 3293511) (lf 8117306064141126238228) (lf 2885902347)) (node (lf 129205167055019) (lf 1080966176089964602) (lf 129205167055019) (lf 129205167055019)) (node (lf 16309248211) (lf 963875879145439272) (lf 16309248211) (lf 16309248211)) (node (lf 1990771) (lf 1004418176765280294) (lf 1990771) (lf 1990771))) (node (node (lf 15944596496403) (lf 3424633) (lf 1044936279626416164) (lf 15944596496403)) (node (lf 134702322573477) (lf 1135039060579942512) (lf 134702322573477) (lf 134702322573477)) (node (lf 1810525) (lf 9298122882434240004148) (lf 1810525) (lf 1810525)) (node (lf 1693423836756607080) (lf 1098987168514957382) (lf 1693423836756607080) (lf 1693423836756607080))) (node (node (lf 6107127827) (lf 783715955561054232) (lf 8707746001783609655338) (lf 6107127827)) (node (lf 16980074677) (lf 810731499300388888) (lf 16980074677) (lf 16980074677)) (node (lf 7315726437) (lf 9150666047623862812768) (lf 7315726437) (lf 7315726437)) (node (lf 2056431) (lf 6567788562548890320904) (lf 2056431) (lf 2056431)))) (node (node (node (lf 1543577607) (lf 3424553) (lf 891806189405683724) (lf 1543577607)) (node (lf 417827) (lf 963865988708352046) (lf 9003074078436385194076) (lf 417827)) (node (lf 1053962173196812426) (lf 9298023790048298139676) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 925805) (lf 122607895740436) (lf 925805) (lf 925805))) (node (node (lf 1946296333) (lf 3162451) (lf 1044936278552674324) (lf 1946296333)) (node (lf 11142328850567594852366) (lf 1080971125838446656) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 2007189) (lf 1080977167783411752) (lf 2007189) (lf 2007189)) (node (lf 2007157) (lf 1062972119015325738) (lf 2007157) (lf 2007157))) (node (node (lf 86321931657349) (lf 3441023) (lf 8560235096289913225252) (lf 86321931657349)) (node (lf 101717107957911) (lf 810727101253877776) (lf 101717107957911) (lf 101717107957911)) (node (lf 139103053766813) (lf 9150666024534118629430) (lf 139103053766813) (lf 139103053766813)) (node (lf 8255332443) (lf 1044956066809110620) (lf 8255332443) (lf 8255332443))) (node (node (lf 51129237069845) (lf 1080947480969371672) (lf 8560172053591711318066) (lf 51129237069845)) (node (lf 1581247) (lf 9297942723055982067736) (lf 1581247) (lf 1581247)) (node (lf 15906676901) (lf 882810539452432392) (lf 15906676901) (lf 15906676901)) (node (lf 8657969217) (lf 7231925392399170682888) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1122313) (lf 3162419) (lf 120958627840012) (lf 1122313)) (node (lf 1026919682161262724) (lf 107214463893556) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1495254456089477132) (lf 95662343831592) (lf 1495254456089477132) (lf 1495254456089477132)) (node (lf 7449960495) (lf 1004400584444756004) (lf 7449960495) (lf 7449960495))) (node (node (lf 13892706443) (lf 3318163) (lf 9003001981259928535060) (lf 13892706443)) (node (lf 131954281660560) (lf 138551552344136) (lf 131954281660560) (lf 131954281660560)) (node (lf 9076798001593970114710) (lf 1135039055815114792) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980582645) (lf 122609640865874) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838659591) (lf 878287698908119056) (lf 7305793449980110340134) (lf 5838659591)) (node (lf 136901614297269) (lf 9297969740255699828752) (lf 136901614297269) (lf 136901614297269)) (node (lf 1585337444088922204) (lf 8855419045659984740416) (lf 1585337444088922204) (lf 1585337444088922204)) (node (lf 70926889558125) (lf 765686706262343688) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 270363) (lf 927848736091652124) (lf 990900782021443654) (lf 270363)) (node (lf 614467) (lf 8855301930079440338968) (lf 614467) (lf 614467)) (node (lf 16040911015) (lf 1062972116733624328) (lf 16040911015) (lf 16040911015)) (node (lf 3219847) (lf 9002893888271801679880) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 1335431) (lf 3293461) (lf 9003074032256896827400) (lf 1335431)) (node (lf 1564815) (lf 105564055535656) (lf 8560199085085080240196) (lf 1564815)) (node (lf 98531217821735768226848834) (lf 837755296490520604) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 136905372803301) (lf 122608700391436) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 79791760605869320014209028) (lf 3473729) (lf 1044950569250865164) (lf 79791760605869320014209028)) (node (lf 57727112224777) (lf 1116992774085738550) (lf 57727112224777) (lf 57727112224777)) (node (lf 131956429406352) (lf 963870381587218472) (lf 131956429406352) (lf 131956429406352)) (node (lf 1657395039200706664) (lf 1062972118612672548) (lf 1657395039200706664) (lf 1657395039200706664))) (node (node (lf 3422724115) (lf 3408241) (lf 7231925407792333471780) (lf 3422724115)) (node (lf 64324987412501) (lf 1117012567442522202) (lf 64324987412501) (lf 64324987412501)) (node (lf 138003542139083) (lf 9150449850652492824628) (lf 138003542139083) (lf 138003542139083)) (node (lf 16577880247) (lf 1098986074036666436) (lf 16577880247) (lf 16577880247))) (node (node (lf 10268893321) (lf 981874338628845584) (lf 8117369126630537445418) (lf 10268893321)) (node (lf 16845856947) (lf 9298167898639304491024) (lf 16845856947) (lf 16845856947)) (node (lf 1925351) (lf 1117024657037197384) (lf 1925351) (lf 1925351)) (node (lf 1056887) (lf 6125057697579801018376) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 891802890870751244) (lf 2483200005)) (node (lf 15100813469) (lf 138549404860456) (lf 8117513259410799607882) (lf 15100813469)) (node (lf 1663051) (lf 7896017197248293535772) (lf 1663051) (lf 1663051)) (node (lf 16040943819) (lf 129749620613132) (lf 16040943819) (lf 16040943819))) (node (node (lf 13624270987) (lf 3162443) (lf 8117315071340380995604) (lf 13624270987)) (node (lf 1053944578863022218) (lf 105564055601216) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1728709) (lf 1116998268757737512) (lf 1728709) (lf 1728709)) (node (lf 8255332435) (lf 1062972118746890278) (lf 8255332435) (lf 8255332435))) (node (node (lf 29138736029701) (lf 3539321) (lf 7453367401470543560740) (lf 29138736029701)) (node (lf 16443187381) (lf 6641512492847125954576) (lf 16443187381) (lf 16443187381)) (node (lf 8389369947) (lf 8855446060660679245876) (lf 8389369947) (lf 8389369947)) (node (lf 17249018101) (lf 1004423676739420234) (lf 17249018101) (lf 17249018101))) (node (node (lf 85232590957988797898440714) (lf 878304192119652376) (lf 9002920928561263624234) (lf 85232590957988797898440714)) (node (lf 16980123805) (lf 963853888912687128) (lf 16980123805) (lf 16980123805)) (node (lf 7852630117) (lf 122608834625599) (lf 7852630117) (lf 7852630117)) (node (lf 2023615) (lf 8117315064743311228936) (lf 2023615) (lf 2023615)))) (node (node (node (lf 4764852231) (lf 3375405) (lf 1062942977795899404) (lf 4764852231)) (node (lf 1466531) (lf 1008901984982138926) (lf 1466531) (lf 1466531)) (node (lf 5033730061) (lf 1080949679992668188) (lf 5033730061) (lf 5033730061)) (node (lf 139104396091627) (lf 909808494965243924) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1140973579) (lf 3342675) (lf 7748515297854340235284) (lf 1140973579)) (node (lf 16040452267) (lf 113254932742179) (lf 16040452267) (lf 16040452267)) (node (lf 1098999269451923604) (lf 1008923970718318632) (lf 1098999269451923604) (lf 1098999269451923604)) (node (lf 68727597867109) (lf 882810542271004722) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 12147957909) (lf 107212584542232) (lf 9003056033251550101540) (lf 12147957909)) (node (lf 135802102669463) (lf 963849490866176016) (lf 135802102669463) (lf 135802102669463)) (node (lf 16980353181) (lf 1080966172667084858) (lf 16980353181) (lf 16980353181)) (node (lf 8255135803) (lf 1098999263142862940) (lf 8255135803) (lf 8255135803))) (node (node (lf 10477894764999764770828) (lf 89620666974236) (lf 8707773027779420438578) (lf 10477894764999764770828)) (node (lf 1581121) (lf 8855247886883911794712) (lf 1581121) (lf 1581121)) (node (lf 9003074085041038983332) (lf 891787499385962504) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 17249050849) (lf 882806691161735176) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541666164743) (lf 3391797) (lf 891820483057057804) (lf 22541666164743)) (node (lf 25841275035655) (lf 981891933230809140) (lf 25841275035655) (lf 25841275035655)) (node (lf 12322920488879339945998) (lf 1080959575597105192) (lf 12322920488879339945998) (lf 12322920488879339945998)) (node (lf 16175194343) (lf 882795693293994020) (lf 16175194343) (lf 16175194343))) (node (node (lf 7600842263877932630150) (lf 3473761) (lf 6567788577942053109796) (lf 7600842263877932630150)) (node (lf 32439284441139) (lf 1008919579315667022) (lf 32439284441139) (lf 32439284441139)) (node (lf 16711950551) (lf 9150395804158429397038) (lf 16711950551) (lf 16711950551)) (node (lf 16712114357) (lf 134155385372788) (lf 16712114357) (lf 16712114357))) (node (node (lf 12282175639) (lf 878297594512916496) (lf 8117459196424061763622) (lf 12282175639)) (node (lf 106115288703129) (lf 837748700360425488) (lf 106115288703129) (lf 106115288703129)) (node (lf 1585337444088922144) (lf 9150666030031676768320) (lf 1585337444088922144) (lf 1585337444088922144)) (node (lf 14020102025499227553884) (lf 909801896485683208) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 221199) (lf 1008895937198424092) (lf 990902981044699210) (lf 221199)) (node (lf 1663171) (lf 1116976278525247512) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 81370235961356) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3293443) (lf 8560181037701221892104) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597579) (lf 3424537) (lf 101165002031116) (lf 1597579)) (node (lf 2214830097) (lf 113260637044776) (lf 8560280149878373056580) (lf 2214830097)) (node (lf 1035945575865442498) (lf 963856087935942684) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 136355080093924) (lf 111063492804620) (lf 136355080093924) (lf 136355080093924))) (node (node (lf 83572078723204) (lf 3178821) (lf 1098999263142838284) (lf 83572078723204)) (node (lf 1400875) (lf 864793393975787578) (lf 1400875) (lf 1400875)) (node (lf 63228026216531) (lf 102259413696552) (lf 63228026216531) (lf 63228026216531)) (node (lf 1974511) (lf 860280998456541222) (lf 1974511) (lf 1974511))) (node (node (lf 10403094675) (lf 3506545) (lf 8560090981101837107236) (lf 10403094675)) (node (lf 12416622771) (lf 1080987068958376032) (lf 12416622771) (lf 12416622771)) (node (lf 120410684874907) (lf 1008905279020531764) (lf 120410684874907) (lf 120410684874907)) (node (lf 9150697582724241866934) (lf 1004413780866187334) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 12416393365) (lf 1080953530431176720) (lf 891813892698193962) (lf 12416393365)) (node (lf 102816351084699) (lf 702645109585575960) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990891) (lf 9150666037728258162766) (lf 1990891) (lf 1990891)) (node (lf 974959) (lf 7231862342004387381256) (lf 974959) (lf 974959)))) (node (node (node (lf 11074084997) (lf 3195173) (lf 1062939679260966924) (lf 11074084997)) (node (lf 12953329809) (lf 819750800632234030) (lf 8707854105766852788298) (lf 12953329809)) (node (lf 7181393995) (lf 837755297430192156) (lf 7181393995) (lf 7181393995)) (node (lf 15772246187) (lf 134155384815628) (lf 15772246187) (lf 15772246187))) (node (node (lf 909820593553129611) (lf 3457357) (lf 9002776801278559600660) (lf 909820593553129611)) (node (lf 7315218445) (lf 963875884313002048) (lf 7315218445) (lf 7315218445)) (node (lf 16443482323) (lf 119852807815208) (lf 16443482323) (lf 16443482323)) (node (lf 16846332147) (lf 882810541734133802) (lf 16846332147) (lf 16846332147))) (node (node (lf 10182836929063844724740) (lf 3391869) (lf 9002893903664964468772) (lf 10182836929063844724740)) (node (lf 12148056213) (lf 9150269686876188377104) (lf 12148056213) (lf 12148056213)) (node (lf 6510321693) (lf 9298276004821570879540) (lf 6510321693) (lf 6510321693)) (node (lf 17249018041) (lf 1098989367538212938) (lf 17249018041) (lf 17249018041))) (node (node (lf 14698127515) (lf 107212584845336) (lf 8707908131370195288106) (lf 14698127515)) (node (lf 1135012671697354908) (lf 1116976278524985368) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 7852564517) (lf 1004384089891045384) (lf 7852564517) (lf 7852564517)) (node (lf 8658067577) (lf 828755799051681800) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 11208302727) (lf 3506477) (lf 990889780730806284) (lf 11208302727)) (node (lf 6778331173) (lf 1116988376039227438) (lf 6778331173) (lf 6778331173)) (node (lf 7315628101) (lf 8265123215508996046876) (lf 7315628101) (lf 7315628101)) (node (lf 131957302051044) (lf 1062930883168428052) (lf 131957302051044) (lf 131957302051044))) (node (node (lf 5301723147) (lf 3490135) (lf 9002893894868871446548) (lf 5301723147)) (node (lf 8781505959233624260750) (lf 119859854393416) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 12617996332616565440534) (lf 1008926169741606952) (lf 12617996332616565440534) (lf 12617996332616565440534)) (node (lf 13724918087124272316468) (lf 1004423675128807474) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 6641530511650192507012) (lf 13086818339) (lf 8707628905994274553894) (lf 6641530511650192507012)) (node (lf 135801968320663) (lf 1116971880478474256) (lf 135801968320663) (lf 135801968320663)) (node (lf 778331) (lf 927847081589669952) (lf 778331) (lf 778331)) (node (lf 16980598971) (lf 1062977070374420584) (lf 16980598971) (lf 16980598971))) (node (node (lf 10478164980977407000588) (lf 878300893853155356) (lf 891820490707484740) (lf 10478164980977407000588)) (node (lf 1441222253865320480) (lf 9150404799263056248856) (lf 1441222253865320480) (lf 1441222253865320480)) (node (lf 7047274567) (lf 1004413776705437704) (lf 7047274567) (lf 7047274567)) (node (lf 17249018049) (lf 990893082218823688) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 40133315338245) (lf 3424567) (lf 1062957271447273484) (lf 40133315338245)) (node (lf 88859811084653856798556166) (lf 1135014320561684532) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893197967) (lf 837768490630152232) (lf 13893197967) (lf 13893197967)) (node (lf 16040943791) (lf 909832139095752740) (lf 16040943791) (lf 16040943791))) (node (node (lf 1224988445433233416) (lf 3162467) (lf 8117315080136474017828) (lf 1224988445433233416)) (node (lf 92487031319405306755432466) (lf 1135020366734786638) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1843353) (lf 1080959575597318190) (lf 1843353) (lf 1843353)) (node (lf 9298276040563618513076) (lf 909834883244310596) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14429905047) (lf 878301992559493136) (lf 8707773021182350671910) (lf 14429905047)) (node (lf 864792845495992472) (lf 9150449830861283524624) (lf 864792845495992472) (lf 864792845495992472)) (node (lf 1843361) (lf 1008919572671742024) (lf 1843361) (lf 1843361)) (node (lf 16980599029) (lf 1062924286097981448) (lf 16980599029) (lf 16980599029))) (node (node (lf 1319067) (lf 1116999920441557020) (lf 1062964973129269330) (lf 1319067)) (node (lf 4899512325) (lf 9298086838244058185752) (lf 4899512325) (lf 4899512325)) (node (lf 66527500754985) (lf 122606552645644) (lf 66527500754985) (lf 66527500754985)) (node (lf 3211529) (lf 8117477194329896861704) (lf 3211529) (lf 3211529)))))) (node (node (node (node (node (lf 1106053) (lf 3408145) (lf 8560235080896750436360) (lf 1106053)) (node (lf 1269911) (lf 98959536488483) (lf 1099005864776204392) (lf 1269911)) (node (lf 47834058006599) (lf 9150593950447406153752) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642281) (lf 93464864047116) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 40133852274697) (lf 3440955) (lf 1062958370958917644) (lf 40133852274697)) (node (lf 1035927981531652258) (lf 927848737836482614) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 16175079631) (lf 981883680853491752) (lf 16175079631) (lf 16175079631)) (node (lf 1974385) (lf 990896932388569124) (lf 1974385) (lf 1974385))) (node (node (lf 1187983) (lf 3178857) (lf 7305676355290286866468) (lf 1187983)) (node (lf 8929061901273753084066) (lf 1080981571400237142) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 51133398278219) (lf 8264979113515059462196) (lf 51133398278219) (lf 51133398278219)) (node (lf 8121147447) (lf 1004423676336767044) (lf 8121147447) (lf 8121147447))) (node (node (lf 10330320810210796666888) (lf 878307490117713936) (lf 8707854085975643488294) (lf 10330320810210796666888)) (node (lf 1116998273120764056) (lf 1080943082922901520) (lf 1116998273120764056) (lf 1116998273120764056)) (node (lf 843811) (lf 1080981565829988424) (lf 843811) (lf 843811)) (node (lf 17249050861) (lf 828743704423596040) (lf 17249050861) (lf 17249050861)))) (node (node (node (lf 872488965) (lf 3375389) (lf 1062930883167813644) (lf 872488965)) (node (lf 6509830169) (lf 119859854393384) (lf 9003074065242245660740) (lf 6509830169)) (node (lf 57729259987013) (lf 1134992876326158364) (lf 57729259987013) (lf 57729259987013)) (node (lf 7315742795) (lf 122609640030220) (lf 7315742795) (lf 7315742795))) (node (node (lf 5033271307) (lf 3162439) (lf 828752501322055700) (lf 5033271307)) (node (lf 7181131819) (lf 981891933633462330) (lf 7181131819) (lf 7181131819)) (node (lf 12470512451469747699730) (lf 1116994970222805032) (lf 12470512451469747699730) (lf 12470512451469747699730)) (node (lf 17248952553) (lf 1004410480183771174) (lf 17248952553) (lf 17248952553))) (node (node (lf 14161240211) (lf 3252619) (lf 909828290805055524) (lf 14161240211)) (node (lf 12148170901) (lf 1117024659922944112) (lf 12148170901) (lf 12148170901)) (node (lf 9224371956933029675162) (lf 9150512901047276126260) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 1693423836756623476) (lf 1062958376529264710) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 1269787) (lf 878287699444989976) (lf 1098979475557613610) (lf 1269787)) (node (lf 12953542813) (lf 9150287705672744402968) (lf 12953542813) (lf 12953542813)) (node (lf 1597603) (lf 9298167939321234718810) (lf 1597603) (lf 1597603)) (node (lf 2105567) (lf 8707601867903835865096) (lf 2105567) (lf 2105567)))) (node (node (node (lf 882795696851320965) (lf 3211559) (lf 1062940778772611084) (lf 882795696851320965)) (node (lf 303139) (lf 878307492130979886) (lf 9003002015344788996178) (lf 303139)) (node (lf 1053962173398212802) (lf 8043645193033766928412) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 893035) (lf 765693306889125908) (lf 893035) (lf 893035))) (node (node (lf 106507) (lf 3457359) (lf 8707664924895688933396) (lf 106507)) (node (lf 164933992218636) (lf 1008911876090257472) (lf 164933992218636) (lf 164933992218636)) (node (lf 1810581) (lf 963883575726948392) (lf 1810581) (lf 1810581)) (node (lf 16846315699) (lf 1004423674591936554) (lf 16846315699) (lf 16846315699))) (node (node (lf 10268876947) (lf 3359103) (lf 8560199067492894195748) (lf 10268876947)) (node (lf 11437512784544503578646) (lf 702640711539064848) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123709890977949) (lf 8855301946572114755638) (lf 123709890977949) (lf 123709890977949)) (node (lf 8389615723) (lf 1062972121699680338) (lf 8389615723) (lf 8389615723))) (node (node (lf 14698373275) (lf 1008895936929988632) (lf 7305793456577180106802) (lf 14698373275)) (node (lf 516155) (lf 8264925054926368129048) (lf 516155) (lf 516155)) (node (lf 15638241445) (lf 1004396184519131144) (lf 15638241445) (lf 15638241445)) (node (lf 8658034785) (lf 8560054936911655288840) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 13355901063) (lf 3457327) (lf 108863999754252) (lf 13355901063)) (node (lf 98967120789636) (lf 878301994975412276) (lf 98967120789636) (lf 98967120789636)) (node (lf 1495245658788495372) (lf 9298239962830412316700) (lf 1495245658788495372) (lf 1495245658788495372)) (node (lf 7584211023) (lf 860280998322323492) (lf 7584211023) (lf 7584211023))) (node (node (lf 11745239183) (lf 3473755) (lf 8560199058696801173524) (lf 11745239183)) (node (lf 12886327440) (lf 131948912115779) (lf 12886327440) (lf 12886327440)) (node (lf 14430036119) (lf 1117015860944044072) (lf 14430036119) (lf 14430036119)) (node (lf 136905641320629) (lf 107764488331332) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 5838675991) (lf 734170311808974864) (lf 1044936279760633894) (lf 5838675991)) (node (lf 9076653868811560468630) (lf 8264952072126085890064) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1827031) (lf 1116998268757803072) (lf 1827031) (lf 1827031)) (node (lf 9298289549712696230074) (lf 666607512983797768) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 14832378013) (lf 864780749122306076) (lf 1098986073566904388) (lf 14832378013)) (node (lf 1597507) (lf 864774696171208728) (lf 1597507) (lf 1597507)) (node (lf 15638257863) (lf 1004423672310235144) (lf 15638257863) (lf 15638257863)) (node (lf 3162371) (lf 8117450172732132589576) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1597573) (lf 3522833) (lf 9003001974662858768392) (lf 1597573)) (node (lf 1237135) (lf 100066497314856) (lf 8117459212916736180292) (lf 1237135)) (node (lf 47833655336967) (lf 783712100156768284) (lf 47833655336967) (lf 47833655336967)) (node (lf 108807456308923179341512744) (lf 14966784012) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 79791760533807327459983364) (lf 3375425) (lf 1062960569982205964) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1008906383028650038) (lf 22542605918217) (lf 22542605918217)) (node (lf 16107962574) (lf 1135006070465789992) (lf 16107962574) (lf 16107962574)) (node (lf 1657386792662171752) (lf 1044925280483532836) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 1204243) (lf 3211631) (lf 8560054952304818077732) (lf 1204243)) (node (lf 1482805) (lf 1008926176385433690) (lf 1482805) (lf 1482805)) (node (lf 104576584825608357357961242) (lf 7896071253637961613364) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 16712130775) (lf 1062957277017636932) (lf 16712130775) (lf 16712130775))) (node (node (lf 1261025489527668744) (lf 927831143100301328) (lf 7231925411090868355114) (lf 1261025489527668744)) (node (lf 11585104751532957843482) (lf 8265123208911926280208) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1990885) (lf 1080987063388209224) (lf 1990885) (lf 1990885)) (node (lf 16980484317) (lf 8559955857719852957704) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1409392645) (lf 3522845) (lf 801730896981164044) (lf 1409392645)) (node (lf 10805813401) (lf 131952334995496) (lf 8707854103567829532742) (lf 10805813401)) (node (lf 1477237857281687620) (lf 6862999529118679597084) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 16846266603) (lf 127550328922124) (lf 16846266603) (lf 16846266603))) (node (node (lf 5033385995) (lf 3342663) (lf 8560027921910960783380) (lf 5033385995)) (node (lf 837765199679471754) (lf 1116999922454822970) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 14698569875) (lf 981890277923356712) (lf 14698569875) (lf 14698569875)) (node (lf 7852679251) (lf 1004423674323501094) (lf 7852679251) (lf 7852679251))) (node (node (lf 29139004465171) (lf 3449251) (lf 1062950678135930916) (lf 29139004465171)) (node (lf 134702322573461) (lf 1135043458626453624) (lf 134702322573461) (lf 134702322573461)) (node (lf 6510321755) (lf 8265123228703135580212) (lf 6510321755) (lf 6510321755)) (node (lf 16712130805) (lf 1099000917913403462) (lf 16712130805) (lf 16712130805))) (node (node (lf 3959644171) (lf 878297595049787416) (lf 8560181056392919564330) (lf 3959644171)) (node (lf 16980074653) (lf 864774695634141208) (lf 16980074653) (lf 16980074653)) (node (lf 7852597349) (lf 9298240000213807661152) (lf 7852597349) (lf 7852597349)) (node (lf 2056383) (lf 828753600028393480) (lf 2056383) (lf 2056383)))) (node (node (node (lf 2617319431) (lf 3457321) (lf 909820588183601164) (lf 2617319431)) (node (lf 1351843) (lf 963877534318641198) (lf 1351843) (lf 1351843)) (node (lf 8634058124478159274122) (lf 927827290380369948) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 8389501029) (lf 882786897200971796) (lf 8389501029) (lf 8389501029))) (node (node (lf 139277) (lf 3195219) (lf 1062950677062189076) (lf 139277)) (node (lf 11142328850567594819598) (lf 1116998271643877440) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 16443482309) (lf 1117005965339246632) (lf 16443482309) (lf 16443482309)) (node (lf 68727597867123) (lf 1098983323848310826) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10537345173) (lf 3506559) (lf 8560280132286187012132) (lf 10537345173)) (node (lf 135802102669491) (lf 864770297587630096) (lf 135802102669491) (lf 135802102669491)) (node (lf 16980386013) (lf 864793387868880954) (lf 16980386013) (lf 16980386013)) (node (lf 8255332411) (lf 1044957723861254236) (lf 8255332411) (lf 8255332411))) (node (node (lf 18143888187405) (lf 1080971123154092056) (lf 9002893911361545863218) (lf 18143888187405)) (node (lf 1564859) (lf 7084360455804573614104) (lf 1564859) (lf 1564859)) (node (lf 16443547845) (lf 882780300131205128) (lf 16443547845) (lf 16443547845)) (node (lf 8657838145) (lf 8117369107938839773192) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 13745036271623) (lf 3277107) (lf 127555697704972) (lf 13745036271623)) (node (lf 1026919682161262724) (lf 927840490224205876) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1695823) (lf 927837185984806952) (lf 1695823) (lf 1695823)) (node (lf 7449731119) (lf 105015709827108) (lf 7449731119) (lf 7449731119))) (node (node (lf 11745222791) (lf 3375457) (lf 9003056024455457079316) (lf 11745222791)) (node (lf 131954281660560) (lf 963883583041880142) (lf 131954281660560) (lf 131954281660560)) (node (lf 1843415) (lf 1135043453861691432) (lf 1843415) (lf 1843415)) (node (lf 139104933028021) (lf 127556168122472) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 5838921751) (lf 89619861667856) (lf 8117450189224807006246) (lf 5838921751)) (node (lf 106115288719513) (lf 7084369458605781860368) (lf 106115288719513) (lf 106115288719513)) (node (lf 1585320401457348640) (lf 8855446067257749012544) (lf 1585320401457348640) (lf 1585320401457348640)) (node (lf 68727329366109) (lf 101164196659208) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 270359) (lf 963877533110681628) (lf 1044943977549987910) (lf 270359)) (node (lf 680003) (lf 927825091357114392) (lf 680003) (lf 680003)) (node (lf 16577781959) (lf 1098953083654496264) (lf 16577781959) (lf 16577781959)) (node (lf 3227907) (lf 7453376393276635529224) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 738671705165299724) (lf 1597575)) (node (lf 1826959) (lf 107215269134376) (lf 8707773037675025088580) (lf 1826959)) (node (lf 98531217785703672605851654) (lf 864776894657396764) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117024664621465828) (lf 108864469516300) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 684626317392527492) (lf 3506497) (lf 1062964968028782604) (lf 684626317392527492)) (node (lf 1333088032240467976) (lf 1116999922186387510) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 131956429406352) (lf 1008906378532012072) (lf 131956429406352) (lf 131956429406352)) (node (lf 16175194349) (lf 1098983323445657636) (lf 16175194349) (lf 16175194349))) (node (node (lf 5570207763) (lf 3441009) (lf 7305712384087305895972) (lf 5570207763)) (node (lf 64324987297813) (lf 1135026963804553306) (lf 64324987297813) (lf 64324987297813)) (node (lf 121510733373595) (lf 9298023803242437673012) (lf 121510733373595) (lf 121510733373595)) (node (lf 16577781975) (lf 1098986069003329604) (lf 16577781975) (lf 16577781975))) (node (node (lf 12416393367) (lf 981891930814890000) (lf 8707664936990316838954) (lf 12416393367)) (node (lf 12550758555) (lf 702645107438092312) (lf 12550758555) (lf 12550758555)) (node (lf 1990887) (lf 1135039055815114824) (lf 1990887) (lf 1990887)) (node (lf 1056879) (lf 6272631650169745866760) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 909817289648668684) (lf 4630683653)) (node (lf 10805780625) (lf 138551552344104) (lf 8560235117180634153034) (lf 10805780625)) (node (lf 6107553867) (lf 8264952078723155656732) (lf 6107553867) (lf 6107553867)) (node (lf 16040943787) (lf 129757338238988) (lf 16040943787) (lf 16040943787))) (node (node (lf 11476885643) (lf 3260747) (lf 6567806583544469602324) (lf 11476885643)) (node (lf 8633913991695749628042) (lf 107215269199936) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 2007251) (lf 1135012667535654952) (lf 2007251) (lf 2007251)) (node (lf 8255332403) (lf 1099000915765919782) (lf 8255332403) (lf 8255332403))) (node (node (lf 29139004465157) (lf 3187075) (lf 8117450188125295378468) (lf 29139004465157)) (node (lf 101716973625493) (lf 7084234350616960499728) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869853) (lf 9150593965840568942644) (lf 6241869853) (lf 6241869853)) (node (lf 16712114409) (lf 1044957722653294666) (lf 16712114409) (lf 16712114409))) (node (node (lf 10537361555) (lf 864780748853870616) (lf 9002956957358282653738) (lf 10537361555)) (node (lf 16980025501) (lf 981868287690604568) (lf 16980025501) (lf 16980025501)) (node (lf 7315693637) (lf 105012487356424) (lf 7315693637) (lf 7315693637)) (node (lf 1958111) (lf 8560036922513145774088) (lf 1958111) (lf 1958111)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 1098971775351734284) (lf 4765048839)) (node (lf 1351717) (lf 1008913530592428078) (lf 1351717) (lf 1351717)) (node (lf 7315628107) (lf 1116978477548503068) (lf 7315628107) (lf 7315628107)) (node (lf 139104396091621) (lf 1004413777510744084) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 1140973575) (lf 3359063) (lf 8117450179329202356244) (lf 1140973575)) (node (lf 11745419407) (lf 113254932742211) (lf 11745419407) (lf 11745419407)) (node (lf 1761367) (lf 1080981565829988392) (lf 1761367) (lf 1761367)) (node (lf 68727597867061) (lf 1004410480989077554) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 99516339626117) (lf 107212852977692) (lf 9003074047650059616292) (lf 99516339626117)) (node (lf 100617327796375) (lf 981863889644093456) (lf 100617327796375) (lf 100617327796375)) (node (lf 1135030266232520860) (lf 8855446063959214129210) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599027) (lf 1099000919389798492) (lf 16980599027) (lf 16980599027))) (node (node (lf 85837127537679366701088780) (lf 107212853018652) (lf 9003001997752602951730) (lf 85837127537679366701088780)) (node (lf 175926223028256) (lf 9150395792063801491480) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 1004411577682149384) (lf 1892455) (lf 1892455)) (node (lf 17249050817) (lf 891813890416492552) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 40133852209159) (lf 3424565) (lf 909834881834975244) (lf 40133852209159)) (node (lf 56628003282983) (lf 1008905283517022260) (lf 56628003282983) (lf 56628003282983)) (node (lf 12322920488879339913230) (lf 1116988373152940072) (lf 12322920488879339913230) (lf 12322920488879339913230)) (node (lf 16175194319) (lf 1004410480049553444) (lf 16175194319) (lf 16175194319))) (node (node (lf 1187857) (lf 3490145) (lf 828753601907441700) (lf 1187857)) (node (lf 32439284424723) (lf 1080977171206242382) (lf 32439284424723) (lf 32439284424723)) (node (lf 15101255833) (lf 8264979110216524578862) (lf 15101255833) (lf 15101255833)) (node (lf 16980549861) (lf 891820491177246788) (lf 16980549861) (lf 16980549861))) (node (node (lf 14429659287) (lf 810737552788455440) (lf 8560181054193896308774) (lf 14429659287)) (node (lf 136902151184565) (lf 864770298124697616) (lf 136902151184565) (lf 136902151184565)) (node (lf 1843421) (lf 9298239982621621616704) (lf 1843421) (lf 1843421)) (node (lf 14020088513050675347548) (lf 945830694041518088) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 188431) (lf 1008913529384468508) (lf 1062960575082758218) (lf 188431)) (node (lf 1728707) (lf 1134990677303164952) (lf 1728707) (lf 1728707)) (node (lf 1908841) (lf 122605478772748) (lf 1908841) (lf 1908841)) (node (lf 3326211) (lf 8707754990291166740488) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335443) (lf 3473689) (lf 882786895388639244) (lf 1335443)) (node (lf 4362346525) (lf 113262784528424) (lf 8707854102468317904964) (lf 4362346525)) (node (lf 963883583311200390) (lf 981870486713860124) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 136355549880550) (lf 111057050353676) (lf 136355549880550) (lf 136355549880550))) (node (node (lf 83572548509830) (lf 3195205) (lf 1062977062656868364) (lf 83572548509830)) (node (lf 3959808043) (lf 878307492936286266) (lf 3959808043) (lf 3959808043)) (node (lf 50033618214931) (lf 927843783054671912) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175177961) (lf 1004396186532397094) (lf 16175177961) (lf 16175177961))) (node (node (lf 12013707411) (lf 3539313) (lf 8707664933691781955620) (lf 12013707411)) (node (lf 101716973740197) (lf 1117015863829921888) (lf 101716973740197) (lf 101716973740197)) (node (lf 138003407855771) (lf 1080962874132201524) (lf 138003407855771) (lf 138003407855771)) (node (lf 2039929) (lf 945864779774967878) (lf 2039929) (lf 2039929))) (node (node (lf 10805780617) (lf 1080971122617221136) (lf 909828291207708714) (lf 10805780617)) (node (lf 138001260109979) (lf 7600761203478323494936) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925315) (lf 8265123247394833252438) (lf 1925315) (lf 1925315)) (node (lf 115457138689183988937637950) (lf 7305649318299359805448) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 13221568645) (lf 3260709) (lf 1098968476816801804) (lf 13221568645)) (node (lf 15100813457) (lf 878301994572759086) (lf 8707908148962381332554) (lf 15100813457)) (node (lf 6107521035) (lf 8264979100320919928860) (lf 6107521035) (lf 6107521035)) (node (lf 9224444023324234301610) (lf 860277698713649172) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957195) (lf 3490125) (lf 828760197903564820) (lf 1140957195)) (node (lf 7315169293) (lf 963877535526600768) (lf 7315169293) (lf 7315169293)) (node (lf 16443400389) (lf 123151745351720) (lf 16443400389) (lf 16443400389)) (node (lf 16443662515) (lf 882798991828877354) (lf 16443662515) (lf 16443662515))) (node (node (lf 10182836931262867980292) (lf 3416479) (lf 8560181053094384680996) (lf 10182836931262867980292)) (node (lf 16443154597) (lf 9297843639466133225488) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057693) (lf 7084387493895012302902) (lf 68725987057693) (lf 68725987057693)) (node (lf 16712016057) (lf 1099000918181838922) (lf 16712016057) (lf 16712016057))) (node (node (lf 12550627475) (lf 927848735823216664) (lf 9003074050948594499626) (lf 12550627475)) (node (lf 138551351525532) (lf 1134990677302902808) (lf 138551351525532) (lf 138551351525532)) (node (lf 6778560549) (lf 860277697908342792) (lf 6778560549) (lf 6778560549)) (node (lf 8658067569) (lf 7231889363602151653384) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13355786375) (lf 3522861) (lf 1044932977064558604) (lf 13355786375)) (node (lf 3557072901) (lf 1116999921649516590) (lf 3557072901) (lf 3557072901)) (node (lf 6241689613) (lf 9298140883638609985564) (lf 6241689613) (lf 6241689613)) (node (lf 138554573168874) (lf 1062972117538930708) (lf 138554573168874) (lf 138554573168874))) (node (node (lf 5301723143) (lf 3539287) (lf 7748524305053594992660) (lf 5301723143)) (node (lf 12953444497) (lf 123151745351715) (lf 12953444497) (lf 12953444497)) (node (lf 12618104422856248672278) (lf 1080983764853276712) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 13724936101522781798452) (lf 1062954527366152242) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1237015) (lf 113262784528419) (lf 7231925408891845099558) (lf 1237015)) (node (lf 7010591510958326464662) (lf 1134986279256391696) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778327) (lf 963875879145504832) (lf 778327) (lf 778327)) (node (lf 16846315739) (lf 1099005860212703327) (lf 16846315739) (lf 16846315739))) (node (node (lf 10478164982626875768844) (lf 819744752848519196) (lf 909834889216999492) (lf 10478164982626875768844)) (node (lf 1581241) (lf 7600896311467144855576) (lf 1581241) (lf 1581241)) (node (lf 7047274535) (lf 945860934235734024) (lf 7047274535) (lf 7047274535)) (node (lf 17248952545) (lf 1044936277747367944) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 22541666164741) (lf 3506487) (lf 1098986069003108364) (lf 22541666164741)) (node (lf 88859811120682653817520134) (lf 837769597188259894) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 16040714439) (lf 864790088797028392) (lf 16040714439) (lf 16040714439)) (node (lf 16040911055) (lf 909817291058266148) (lf 16040911055) (lf 16040911055))) (node (node (lf 1224996691971784716) (lf 3195235) (lf 8707610890496253411364) (lf 1224996691971784716)) (node (lf 92487031319406406267060242) (lf 1135020368882270286) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 2039961) (lf 1116988373153153070) (lf 2039961) (lf 2039961)) (node (lf 2023543) (lf 1004413780731969604) (lf 2023543) (lf 2023543))) (node (node (lf 7896026202252887867526) (lf 837759150552727568) (lf 9002920926362240368678) (lf 7896026202252887867526)) (node (lf 1116998273120780468) (lf 9298023783451228373008) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 843877) (lf 1080977167783411784) (lf 843877) (lf 843877)) (node (lf 16980599021) (lf 1098953083653816328) (lf 16980599021) (lf 16980599021))) (node (node (lf 1319063) (lf 1134996726765027356) (lf 1044956072177893468) (lf 1319063)) (node (lf 11953940559313576148996) (lf 8855401009271242670104) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 57731273269289) (lf 105014500835340) (lf 57731273269289) (lf 57731273269289)) (node (lf 3260681) (lf 8560199052099731406856) (lf 3260681) (lf 3260681)))))))
set_option maxRecDepth 524288 in
private def p34834 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x28612780a0a57b0fac95e440387e2100a968c56525a1499e2a69266a4ff010493f42dd87a60b72134c24f04d112162b48484855f094c15742b384a60aca158c2530561148e2b28522889f0fd4227444987ea1122223c3f5088d0d861e8836086cb0f441b2436787a20d9a1d1c3cf07450a2e128828a850f0944143428d84a20a3215ac25305690c1612a83048613095418444b187ee12c2142c2510509108e1f9842289db159c276435f87a20d7a1b1c3d106c50c3612a830c860f0954183430b84aa0c2a15bc253056d10961f9842488430fcc210441d87e6107220fc3f3083d112e1fa844a889b0fd4226452b8aca14aa293c5650a4d14962b285248a531594294525787ea495a077c3f301dd4cbe1b99356a62b094c98a45a78b4e4cba40ac24f10294b0e12a92c2a5470f44951528b84a24a2a9bec03b264e05729bdc11505f64bbc09f537983124dde479881d925e207292ec21d019649740fa81d4a6eb410c8b482bd22b14dce01b83fea6e304fc98283fea6df045c99b536d8b2e1bf2426c92f10994dae43f88dd91f2237243ec92f10f909b61428287000e162c13653698dba0ffc4518924a6cf045499b536585a602cc15953638d4e24929b0c5f10bd21d029afc6550cae16a29aec1c5251d0b6e3dd82db043103be03485f3084903ae07780eb00450ffe1f483fea6b7003c2c8826aa6b3166400b8288a6af0f44388817506c54d562ad87cf0ae14d4e2c5826aa6a306a40ec534f8b8218729a6c22111f60764417c89b105d4d2e11692cca69308dc0d245758ab615d29a3c6750ce616a29a2c3d102ea0d7a9a1c8f3125b24bc49653418bd2186299fc03b012d4cf616882b0a677114c2309090a607174c98153398f461eac3c8533787d200dc09e930507fd4cd651989d1010a2682999cbf5010a2e22998c7d3258e4c8c2d452cd8ab61f3c2b892cd07b94cbe2cc8017051507f60fe820703494cb6102821303494cae0078017012d4ca69919324a64f004c04b532580ba0a2a991c5f10bda1eea17dc24d05f54c8611781a4a58f1f4c963531f8b9a09aa98ec5dd00a21844049890d100323b4400531b8076066c04e531987e6179c210531784a217a414353158c7a02ec15a53138f7a1b5c3b953118b621842987c6810cfa16a2985cd391a664bdc69e508ba1164c2c83c845321354c2e845930b08a241f2986c42d0b620ffa985c4572117423c845845d20ed4c2622c8455243d228e47688a2902b174c022826c8d4f23b440a469b8d4e1a6c3dd53078b921e2c37e5305914a205e4468816a6070114135530188ba117c7be52ff8b2a165c3b352fd8b1a163c3b3525f8be6497a97dc5c10bd24b6a97cc7af0f5a1eac1418367041e0b7297bc7bf0e92192429a877525eb1a44979c93d127e2452978c6690c961a421edc7c307b515ce2ad87cb0ae54bbe4368810a5db4b6c3e887baa5d70fcc2b4856708494ba616e80b501e6112a436c93710d90cde1278337008209b2973d2e70b7a16e491352e7a27616d489e52e5825212c21a3c3c9068d4b8e3fe889ea49f0f1492752e1837a06e422452df911e21864a48860a5bb23c4414c93f10514b2e38392caa5b71d643ab85a885130944144525f84a2497a96cc1f501fd4b5e0d58510a5ab19a434952d38cd209cc16752d18ebe12b429352cf8b8218c432e52cd912e23de47c88f6a5970f241398669059e07dc1a452c98eaa06cc1c64763879e1d8c963c6730f754b162b283cf0eca1eea201c04308054b0e364812906114b0618a8115027d4afe2d98262a57b178c02b8418a577024441e87fd92721ff295cc89d07fd4ade3ae87baa56b1f4c3c852b38eb61e42958c8d712922062957c5910b1a1132956c6a525571e3c32f52a98ede1b7a953c68705d54a962c9858d05651fce3f989230dbd4a8e38d817d06c54a86085809aa53f1b1c3b2830aa53b045c09f529b844207ec2b88831129223ba94cc3ef0d5e045c2545297827e4a5641f88139222204a949c1670e0a06343959291904223e4499528f8eb6149a050c5c704d1027e0508007013d4a3630b873b8e621cec3dd411d87ea0472945c5e906a20194145411d8c7a02ec225411b823a046c10c4845a5162112940c5690d06121292dc255065e496a425c17506d606923fcc7f91095242642488ad91da22b2133d2811212099a45ac9371169099e127802d004e00a4012901f067a099a453c5d104dd1fa63f488a6a51724dc48348bd923622f2944c3df070d4a1e0bb821891a31fcc46852858bba105a484c0250ba609aa3f6c7ed12114a0e2e2927890df1fcc43748a98fda22a2940c02d0056009c0149271202d49fe127833704cd49f62e3826a908f24e4423527b8b8e174c2e69222a4f30fc420152778d52186a93ac24f04cd49ce3e2872684d7093c1355271899640ca937c937108909be127826ea4db040c405c8f50cc7246c405465f8cc6163432f526b82f605e4011526982e605c401152678eb606f4293526581b20402931c65324c3033c235525f80d20a2a49dc883129224ea1eec3c507b9497606580f8a4b7047c35f8308a4b349648f0845523e9496622c845f23bd495e0dc81bd0899495692a91f708c2477a92ac45b08aa4792929c06100ca0862928d25124a6009c0159016a4a749447c080311ecd4946014802f006a3da2927c22d07b5) (ReplayFast.packedGroup 6 0xe3a5ebc4f7191a2f5c9e78d149a4f08a4690c0db274204025ebcd33076a30ec1d48d0903520f1c27b8c8d091a121c5b58d211a4e034410e80890ac2036c08188050fee13f4277938d17ad34ce6998d3ca7f717a414453f98346027a9fbc2e509ed34ce27b8c8d091a121c5b58d211a4e022406d8d331a2a4fd63e193f384524f6a986c2c307b934ce64684f7091a2dac69084871a4e036c6998c3b01120e9c6848653019e03f44038857058a0a7c98653f182ce0632699c0890a82087406680fb100e20a445d81db034e06ac0d48d331a121d9493184350a8614a207cd39301f14fbe2e68268a7db06f429453eb8cce11d29f4c5f308454f8e0d5853927c31d2428853c79166250a9dbc221278d4e9e117814f03d54e960fa930b85720e3a69cc74b127e19a414f891310c2220c9d282cc8d2b071c3b2852889ef34e46468d210c124c2c34a8c3b076a34549eb864d1a6e1a3c48f889909ee4f7c1148b6a8d2b323469c8d210c121a5468a93e5112a2464326868e8d2b323469c8d210c121934068868f123a203434a8b6b043a4eda34ac3a91a12323469c864d1a421824347891510ae0b1414f93e28d1f1a543cb868ea617323469c8d210c1234f43df86490d2a247448a88f7117e24449858c3b274e34dc29d85710eea08b43a58d15074e34229d3cd21191a34e43048d3d0c921efc34a891d11ee22fc48a8911261630ec406891711624e9c3ba874b1a120e9c9f053a789fa2f5c04593a708662dac22f822302054c2e69c8d3d0c921efc2a087750e861e6c3a5930b1a12071c068846b086a14a42a18d3727cf08842b853e5843e4f7a9f1c2df19e94f8668a84f705e14f7e3e683dca7bb19a414f82cca7b70f7408082c3901a225a160c22d0f9e0f74448885705820b0c23192cca7b334549ebc22d27ab1f3c9e9c3dd112e4f4647b8574a79f12346908b6b01124f3611480cf02064e86331889507ad34ae1ee82c710b6225227bc7cd0912348469393a10cce247448f88c911320f740f8822508ee2f5c20384f71a554f2e3e783dca79300f413753c7a6ae4b740ed53c581b611d29e1c66302014f0648c8692a77f06a40ed53bd83b64eee96e8570a773199c2038476a76f022408153b588b6076a9d9c899123d4ec6068864d058d4ebe414881aa75b4e742ba53ab9042225a9d3c48d091234e469387bf0c12199c324868b09de245c69588b1274d4ea60ca8218a74f101c21853a583ea0e3a9a0d34101354e8e2a881eaa74312342448d391a4e18243338692a73f15c49cec8f712394e6e32982c6a733042c04f53978cde0b3a9cac1032727198c415539191a222829c7c7490a1d4e360b38d2aa717236426f53898ae24e1e3ba9385922223c29c1c3df07854e064518834a6ff02140658102a4db08ac067926d0ae14d0602c805b04314cf63fa883490bf217c4a2533181964ca696c81daa63b07ec481530d85c233d2984c0ff0d224bee407891ea5e3004404b52e98b764da296bc5c126814b1e3a4891aa583036c08052bf807a49d295cc7c10a7e15c2954c38f2537222c47d5285853a0e3a932c1290d920c2a4a8c2512661253e2dd92b885b70f4c16d494d8ab64a6a4a5c42b263925261289328928f0fd4974493f8f7e4bc249ec5b5255124e622d9308926f00b4986492f8eb24b1a493c2512679248e12892fa87b70f141ed491b8aba4b5a47cc3eb250923b612392be91d300dc96042cd87960b32221c3ed0885226e1149264882b0fac20a441987d610621a4c3c9069109fe124827e84fb092413e42cf87960b3a1a2c3c906890e2e1e3838a84c7091c13142ff849a0bfa17ec24d05f90f661e283d887af0f141eb44a787de129a20bc3eb082d106e1f5841a89470fbc25144a587de1292286c55d0a1914462ae851088eb158423a4831913620c244cc89b1131222e44d888a9103226c440486b913621aa42fc89b10bd214e44d88529047226c411480f9136203a0fdc8f903f520b647c882c917f23e445f48c991f22322459c8f911d1203647c880c911b23e4459482191f22082002c88d0009210e4468842900722344014873911a21ca3fac8ed0fe9234e47688d29233246c48c48c79236231a433c91b10cd216e48d885a909f246c4274877925e21da46cc92f11b122c649788b0922324fc49e48e3927e238a45dc93f1175221649f888490eb24fc43a4857927e215a47fc94911fd1fde4a487f691c3252447048d79292235a460c9491181220e4a4888290f3252443c490f9222248a0dac927036919c649c8670907324dc41c47e7926e1f9a466c93711991e7e4a8879e920b252c3cf4903929e1e7a480c94d0f3d23fe4a3879e8ce3243c33845899202162247ec8ff0b1120e647e8588906f24142c44835920616220fdc83703f520ce41a81fa906320e40fd4825906607ea3fbc83103f506d641281b4800b1fdc00247f58fea00123f8c7f100091fbe3f780048fd71fac00247e78fce00121c6c3c707190e3e1e3838e8a1f157428744db8abe136a26fc55f09bd13762af84dc89c3157c27044738ac211ca238c56108e111de2b0847689530fbc25445718ab615c22b6c55b0ad915be2ad856ea6cb094c9b2535d8aca4d729aac22d26a94a3e2b2928ea64b09449925357845615ca927c7cf249d4b861fa92e0a5cb1b24972529f84aa4a7a964c3c72591)) (q (ReplayFast.packedGroup 6 0x3b0ea9183d107a6175c2ee828d00ba374a74bc7af079e1ee41e883d31d2e165431f828d00220aba74bc3cf07a60aec1588e83a9e6371273cc4bd29e636fa25ec24d2a460f3c1e883d31d060a5414282871ce639e474b8e91009200442ca85d707d210b415b8e670c52114c73e844b08de23e445484bd11f93a0ea9195351d063bdc743ce791e4e3a1c2298f1a9d0f548ca9b82bb1d853a0e9848e731d22114c73e85dd07d60934a9b8e670c5254ec41a84bd8d723a0c22e84bd1d0d54ee016842b11460ffa984d3091e1e0afc708553980561774215805107a60f34452889f10060bbe3f6809105de183a984c02b0bba10ac02883eb126e2274452889f0fd2200c3f688f90126024430786110446036c06787c50c9a199c9845537879e0f4c31e80bb056d54d678a8f6108c238e2a93cdff2a4e0f4c1e8858b050d54ce3148838aa63001c93c552f8b2a112a9e8d3d110fd549e6ff952724f154b646888aaa88316cca2088ecaa57158407081faaa5322a43f5552787a20f4c0038284aa4b1fd4420552387a20f4c2f98069051954761e883d3262d3ace2ca801105193a8e23c811c882b177420a4e9d80be108a731c841107e1a9c487951c9bff3a8c7318eb31d3a0ae46ff55218b9e546aa8ec13f0dbe1da4a8e551f82160262759cea31cc65454759551d83960f3c1e683be82530f3c1e881290d920c32a8dc03f24f153de35082e89d4753dc751551985620abca8bc58d001209aaa7bc33129ed54561e783d32861544e35f8306a6d74daca6655118e3e0e02a87c42b0bba014420c550d806a4a5609e929504c5542e21385dd2621542601c94c2aa0f1ae408c84a6aa0b098c36e9503921e20fa759ceb3057e37faa80c307060a163c005826ea9eb53d41bf5283807e4a0aa7fc6b10db953f608582e685df03dc34382eea9f74dac27054f7a9ee0f441e68ea329f313fc1be54f787a20f341bf8ea2a9eb1ea41e887b5079a1d040ce837c914f00f445354f387a20f4c02e8284a9e319a43485447878e1d2c47f42c384520b0a363c6c7288d53be3a58774a9db15dc24854eb819a08740ed54e98dd21bdc98754e78e0a1c8aa24c0e1289153964688588a9c707d408054798a621d2495cc7c1044251e495c54e181b6236c46b88c711de11dc3cb94cea9bf089ca6ec189103a23cc2ba54db838e1d94293547b8f8251eaa6cc0e301ca008aa6bc1a929ab1d2c1c654d38e320d9aa68c22b28bd533e1158574a99b1c240b78348a9970a7ca1a54c98a7e076aa63c1670e0a137aa62c843106d530e2df83fea9831cac3ce868aa97f199c34854bd844206ac29993bca97705943838348a97319343298daea96f181467254b58c0a33baa59c64b0ef152c60be84eca95f1d249c454ad844e0632a55c7050e4d52a60b294a0a94f422c49c921308c248f2091c1270246086262fc53b0a7a14bc62f54a58c9a3032a51c53b0a7a2ea2a50c7c72837089ca0d549f86ea0692a4ec22507b5526e1e781bb04315266043945896d70a7c5b554438656510a9e5c22d053e1d540d993cb071e525e4428890a5bf18cc1594621a5be0b3230fc61f0b161882994c21d101a20b49945495901603faa49c423090952460a3815300455156a2a80fea91f08aca09d41302014e569ca81d4a91b013c13f548b810e0632a44c63b0569521e099821b03b1521611092b8a9071d243ba529f86164a7c3648526a903231c47a547f836e052c0f5547d823e0c12a3dc57128f34e143b95477896213529c4c7c1271151d61fb83f50a4951ce9d781d4a8435084462482f905e076a5ebc1a90e962f5c0ed5471a70a15c2a37c81d11260f72a36c5ef084551ae2e88268a54b49d41348009254951a6405943aa8cf238c478546587ba518e0ed9461905a225aa2fc0db01fd505ea0b83fe82c7058c0b082fb10de1fc2a2ec691123a23dc2b6545b836e06e4011545982ca063297dc60901121a3c97d8102a8af08641ab82dca8ab198c419545391c6230aa28c7c32851513e27e809ea89b230423a544b886e51263378474a88f1b0c3dd54458cde0b32a21c04104dd510630887ed107950fe92b8484a87b22c4218543b81b203faa1cc7b105b950de3e08570a86b06a4a19c74b071d50c631982b0a50f159c943542f8f8650b61ee87752857244444854298452033c1615427829a050c0115425853e0e3aa11c90128432364270541f810e0402a0ed3ad0d21506e2ba9377031934263e68d08a833098ca0bc8431149505604381032827202c2ba541190c22012a07c20f034950363aa84370a21502e1ee9409a7560632a03d26b06c94f660708476a59b087c29f92cca76f1d9429553578442032c9ab93b711ea07d433180fe9a7b101c69bc70902de138268ac17506c50b0e1ee82c301fd34269f28cf5a7661a4261dc6490f7e15040d58749086e1dd49e3851097af1dd4417c82f12892dae0d98755071d13de69e8bd71a6e13dc1da93d889ef34f45eb8d3709ee30ec110853d259a34541d482e505c234245b58cf501a206a4a02c0d92807076ca00d39301fd4cc637487909a7b2f5c69b8d3d266234549ffc22d0a764b329fec17506c94fde02e8288a6632f5c69b8d3d27ee2dac115933118760e9c68493cf8e964e363e0853b0ca64e22998cbd71a6e34ce11587c10a7e15c447888f51052198c9984c8d83da) (q (ReplayFast.packedGroup 6 0x3e0c7c08dc11b7e045c49e830f1f323e6c2618fa303a63f14182830b1f0a3e84225844d0a0a12a446a88170272060423c847b1c121b1c39e857b0a053f167d1849b29b6113422c8fa0927b011401f80431f02009449e86a7253a074caa1493d808a00fc7e28fa70d5e249449e95429f8b011401f80431f02045c3578401004a00247c28fa1089a141425488d5102e4a740e98fa30a9219827c2c045007e552a7c1c2b91f8a00947c18fcb1f0a3f0c200803f00123f3caa095489f8b00947c18fcb0b7a3e1418b8fc30d5e100401f8009057e0ae47e28fcf857e0c5c2de86af03a653dc09f86610d4e1da449286de9f8b3f3caa482b507120bf443689210dbe1da43308fc49f9f130c7e74f859f86100401f8043057e54d47c84f839f8600fc02180090232045c7c282b92a823e0a7e1c03f008a010c7e18f81057e3e4415c86331f053f0e801803f008a553c15f80251f9600fc00482b91f8653dc7e2c4c320193f0e801803f0c663f0c22c92ad1f89554e352865eaaa30b44144554f9f42552e22c9542aa8f22141c65003a00600fc318863d2a8d55262618fc4aa8f0afc7e4c2b91f91400e022803f0c7a18c4801554389863e8a7cccf9906260c547c04f999f0a0c5c7cc5003aa863e9a7e5c03f008a3ea47e582bf20293f2e01f9547200601147d480090c6211342829549119a505c7e55549801200fc0228fa900863e4c08b80252a962044aa4813eaa8f00fc22c9546aa9b1ad435c838caa970c447e5cfcb1fa555260e995478986403a7e5c2bf057240547e586332a8155164668810aa870af47cb48d391a621c2a96d52d094555061c882b4aa7f1d6c291553d8c661982a9dc3ad056954e6319865caa6f0b4496f55358d4a1972a80c631089553de18b86af022e074c94e8811119a12a42828507057240047e494b18c7a1132a46c577091d3b7e0d08197043138e62ee842b00a2105a719c34b051538362ef948c908f177421586108fd7211c3f54e098e3652c26fcc58d0b1611e42108df38022112a13dc03100563dc2094ce0d1bf238440948e091be609eca808e3884f709ec71982bb08a63b7a13dc6b10622045417783d3079a09ec14894f71c59549e7b08726aa4723fca8ec9290e55540619a83cf07a20f341dd86ed06fd53d62de86b104c60bec436883a9cc70a9c152827884f700d42de8e6304c509e6124827904f64cf2a32c21f28c951f63c59308a82f046435c84a8a6a754ac48153098b9218c43304f61913224d278ac2fd10e620da767c22507b939e63e48727126a388e44c83dc9c3b1f241ee4053849202a402980048ff3141c25442b78ff22292094c129056e37e270bc47929d938163f388109b6f1a8432e42b7879e0f44192950082530bcc09485bf0b7a39e41948f14825304a47168e0d079e0f441e983cd05d21a8471982bb1c0a0c741578019060904a61e783d1025251f41908e0c825337cc708803907d20bbc2ef829102520adc476883b1082228c767893707fe109c46682ef0492388c6db8e17022e1abc02f8839094e12a426b843d083e11e470e4ecf80720bbc14888ed1082228c35383e902520f3c1e88e231c72045c35f8937027a0c346db81810016004ca8f42b782520f3c1e883d3079a0c3c18b8305060e00642ce86bf056e3b3c15d83bb1ec21e3c26a4f5990fa2022793c3d3079a0bb275ece1105723af278dcf1b005a009c7084f1b9b9a00cc6db4edf9c0a54dc70e4dff8bba183a177cdff2a3a0bba76ac7370c2d3ae697183fe9d2f00b41ff92e301210bbe6ff8e9705dd3ace44e83fe91571fcc4554e9787a20f4c142800707a20f4c9a982869d2316543304e87800e09aa741c3cf07a20f4c73ec2b11d660aba735c80109790bbea9382ef1cd616cc2d88e729cd73c242df8e8c85df549c6ff82ef07a60f3446dc6a505d1231e46388da9ccf1a1c32e4e3f884e0ffa6f4c58b0b2a19726f1c1672956377e94881889ba71ea43da8dc58dea1d02456c115027920d601c8dc504c512f6028809285df12f4177830f1d061b341e883cd106a39ac18a8e6f29ea38fa41ac30f1d060f441e983131d2d0bbea9183d3079a20d477b8f091ce61774a798dcd00a210ac14a802b04c6210441e880105dd20d625e95231d723a1c6f488351d2222b46ef4dc5907a1fb4a8548ad8072109c14a953907fd20d66f484270bba1ac412683e9079e0f441e98dc529e636fc0288285050e00442ca82b71cce18a422988351cfa22b46f1844a9b8b1ac41e783d107a63b7c14a8285050e53cc6e980110b2a18a415b8dc48c87190c41c4eb99daa3ae2761c0391d853b561e783d107a63b541424edf8072109c761d41704c512f61e783d107a612f475c8ec31dab004c1868597050d3b0e1e883d305093ae61e883d31cd63a5e76f82851d2e16541e783d300220adc15d8eb89d2f0f441e982869d070f3c1e883d3060e0c142cb8013051939e61e783d11e2a544c76a44bd897a37a67468f59057e38b26f1c46f082d37662bb8498897b12f473c8dd929e637326eccdd91bbf53cc6f44dd99d2e3764a9b8ddf0c523a0a6efce971bb2374c35c8dde9bb353cc6ec4ddf87a20f4c142828729e600442ca8ddf089a144c22e8de29ba73a5c1f48ec3049a23f4454952307a20f4c142828729e6012400885951ba63764225842708de23e274bc4351d2d) (ReplayFast.packedGroup 6 0x56d444e8117119a129c25485070a125634ab7804d030a060c27088df1062012c3f380a91d99013604a85df0bba12dcada84c51eba160cadb84cd2b1e045c2ff9587085a00b42bf83ff113a23342548509094e229440188170e7236cc2ed85630ab204e4299804d0bfa301a04ac5df0bba12dcada84c51eba160cadb84cd2b1e045c2ff9587085a00b42bf83ff113a23342548509094e229440188170e7236cc2ed85630ab2060409c81cb009a17f4ac4404d812a024c10e804d009655ec27045ff8bba177cad585f7120217742ef85ff099256022ffc323062e21fcaca43238bba177c2eb85f72b6e0c8cac395ad1d521c846e185ff1203132ca214721834600fcac145ff8bba177c2ff95810646561c6d985db0bb215fc2c1855900522404aca83451076210441f88cd0d4e243c39084b52b691c8608b84a7027a12a436e86df02ce1c843a49422920356dc191958710ff0cc440a45ff86461324ac34345852a098a191d419006e17742ef95b71b66176c2bf85830b0a161c2eb85670ab215a41a295810e7217fc1ff889d114a233440b890101de4bac7e280491b8621fc7509563064656d408b84a9094e4cdc09f87e70356059c27081852b660374abd4901a83200dc2bf95b70bba177c1a295810e7217fc1ff889d10da176c2c185d71d5224049928dc310fe3b6435f83230612004c145487f806e0ffc44e88cd10da045499b82fb03060d2443f84b711ba56d427084a692030d0c1a58ed9022a0bea2ffc5dd0bbe56dc216957d1b850d16a0c80370bba177cadb85d70ace15a42ff9595068a10b420e8dc31d52068c01e9582868b506401b85ff2b2a17742ef95b70bb617642bf85830bae159c2b493690e4217f41a2841d1d510d1601b83ff1142243c36f93691b66159c2ac856901de36d4480887d2a0a3b641a2831f069631eaa82c03707fe2274436811505f652ec99b4db58aca1d241988c869b67159c2b48db501de36ca2ffc57f0b0617faa0cc5dd0bbe15fc2c185f72b46510caca84cd007256042ffc5ff26d20ffc2fe94188bff15fc2c185fb0bfe5412a81d50304c556ee02e8e32ab733b640778ea0ab6f177c2ee95aaab6b159c2b48ead01de3c82ad9c5630ad2349426285331eb956c60e99002ab5f134c80155ad8ace15a420e4dc38ace15a46eb80ef1b8556ae2b385691dd603bc75250038ace15a480147fba4de1feaad4c391056156562b385692b29569e35282ea915f200c45755a586960c1aa99c24b0b5a54caad1d5992885567ea378188a887134c6fb4e57866249d2724c1190d723c52269ce571f9e510c72b956f1c920af4269544389a6510c72b556183d2155aa21c4cb2ade0af42308ec09d9b3b140778e9e9d670af476044d391d6397c75985b10b5e134c7894eb391d6395c72f959f1d2a12e47a3956f1d9a5584ad185650ad2111c311858d2b4a3c4c0198eb307de092c41c86b928863b82ad2c33d1029134e2698f64ab47159c2b485df0bba566aab0d5611e56109c2658f12ab430d2c142559f9cae567cab782bf05723b32acfcfcf1cad3c36786889eaad7072cab5559d8bbe013c149827cab373cac0778eb4ab33010419e92749cb71e3c2ab4e579cb6131c72b55978c660ad2acac5df0bba564673280ef1cf5395e72d95911cad564e1ef82f0ab23130c22a8e50aafb158c2b381a30a05396eabe8e5aab1f159c2b485df0bba39140778e52ab13315c2998d90aafb132cabe845f2b1156362b385690bbe177475580ef1e39104e24f84130fcd562e2d8842d052a1842ac4c4591dfd561e2b385690bbe1774ac2cea701de3beaac1c05d013956062b385691d6e03bc797557f823e0c2aabecf350996555622a8f06aa7b010493a53279bce3f147924f5d8ace15a42ef85dd1d5e03bc7924f4f8f1654f272dce5708b2396a79bc507282d3c363f6860c865f1afc08f832f061538c60059326882f015c2f184169b3f1abc9b1929c91d723ac78695551e6e115471848eb9c62367c79b845911d5367e7e78f5d08c623ae2618f4e91cb23443f8488ba6861caa02ac0550fcd1ade35888170b760fa418a88e9022a1b7c36e821b03561adc17e82fb0a72143c0b288e511d621f444588312976014ca1a4d9b8ac6159c2ac85650ad2367c6cd816f298e559cabdc8d9104955e60b382270f824de42b855778e3e140aabac58d056955ce02f92eaaae3013c3f34fc58ace15a47e247f38fe62282748c58b1d2155be2b28569017618f4227556d8d7e0c2aab5c7690aad55a63cb8570aacf037406f87e6aacb0f7c1c883baaac7159c2b294f6aac3159c2b28569083a107c2ca8011089d557e1ef955d87220ee29b1d3630dbd51160709444aab7158c2b48490aab30f7c19883c2aaaf4c1409c462181c219bc31055559f9e38c42308f5ca7834f041ee554fa73a1a4a9e0d3c1112950aea158772aa97107c20e9549800e162c93c554386960df2aa0c5670aca043c08b81151c4e382c36484b0a9ef0fdc972542d8b9a4fa61988268a5df00f498f52b7862e098a801ce1b01de380a7e7c5650ad23f2e31884469f8b017c20f4fc38e0a059c3e483dd1126207446c892d031a3e86270842b0e553e163e1874928591ade35b874b05f93e0e03493e89b7f1f4c95b493d822a1ac418a813d25de0bf2012c03f008a010c012800b0012126c7e586af1f86)))) (q (q (ReplayFast.packedGroup 6 0x563e215842d242156362a78790892f13ec24b5587824612c2445c88b0ae95616383872aab07045c3f35581a68615d2abdc7072aef1a2cab9c72b2acb24b448b555f91ea554648c868aa26b554489a845b206555462308453206d3816702813ea44f489c92184552145550e016842d0ff7013cace87fb012154ae3298ceca9f7059ca0d54f580be1082a79c6b1022a0bf2a64c115120152ce00882b2929f0fa44a74e4987de3922a0ac22328294dfe10e937ea95f14c4a5748358b6220d2a4fc7bf2965526611094c8a903088ca4c4949a9e625224a3c3d3128d3b360928ecc938708844e14e658a6639921a2c5b3068915fe2e4857e8ff316c43fc4dbf879e36faa25c3cb2a55508e11c949ea8330384a25540d83665032969c3cb25a538361498e0c84f700e413d53c9843e0f6a49bc3e9126d4dae01e927ca4cf04acad14eb18aca499a0e6c1cd1d614c6e02f931aa6d317a4aa852e58a964b92992c707068d4c1e2b8948108ed4b962559297837a149a94ac08b295947662cc85910c2d474e033841ea1df081c0ff81eaa1cb17ac21050c580c60862861c23101ca0862801c5df04f93d767ae8313062243927aed0c3062e474a78ecf1d23b20c5c8624f1d86260c448774eef885a10a48bb4ed985de0a447774ecd841a082c75ac6c706153ab62b480e904313aae1128188938714cc2b849c19382270c2d44b31843e08a41128b309d5319ec2d44ea58c961efc3484ea18172145c2264e9f8f4a1eb43c84e658356370a701c22103b1370e11081da9b6b1f1ca554db39132493a6cdc3eb0fd220e421c8e3894433cfcab78ed292031ac417d48a7862e0c5473647f9884e4dca36ec1170ff11ade46684a68bff00d494b8262867f174419f82688bfb1724319857e8b4f174419c82688a131724983878b0b3a196a26ec7c7297909b619a9288839b17dc0e684d31c05073604a84dd1d4e109c2fb81cd0b620ffc450890f114a205c1368ead0a123abc2628eb70b4e3ad42fe83171cca50b475245fd8d5e158c2b2929d2ad61b7a2d3c26d1d5a025426e8ea7084e17dc0e685b107fe22742848eaf098a3adc35785a708a63aaa2d3c09507d60134ab78fcf1d3e54cc75a450989ba3a9c2288eab2ade3f3c74f8eb5057a380a26ec4c31c063abc2b18569091e1a942318eb484db02542fb84b51d4e16c40e68427096a3a9c2b3856507ee4b94750826d0ac612dc75b83150d624cdc9b481812aed09b62b38565022e045475694f71d41074637a8d1c839b00dc01c95a31cc904e61a5810f87be0dfa04ac0950b5e56042d884c90b4d025626e85db012a21fcad54095812a56d425b80952b6a15a42b3826d01de169c1f485851b8624dc450890f114a227421685f709ba176cad18029039a12cc75740958b4e16146e185f709ba176cad1810f0a12025409c81d12b0104e626284dd0bb6169c1f485851b8624dc2b4856704da03bc45288170bee568c01485631d5e17fc09c85d78302140a284c4dd0bb6142419684dd28d6176a284c49b0bee13742ed95a30256560426a84dd0bb616146e195ab063e09b41f985090ad2159c07785a707d224dc44e804d285a175ca9985fd1d3e1554ab245fd8ad2159c13680ef0b4e0fa42c28dc3126e227402695332abe3a7a136c5a707d216146e189371142243c452889d085a17dc26e85db2b46043c014824f009a3aa436e9581039a3c9425995b50d5e074404a85fd266e0c3cad5834b285a09b42eb953305a23b122fecea909ba176c0c095ab063e1b222acc3df06f907461f48937113a2334436842d062a4cdc0c185fc839b560440b886d0b4e0fa4087812b1b66159c2ac85650a5a13541fb849b25ca142404a824d062a23a49b493370dbe0bec0e681d10d6e14fc6cd46dd9d52169c1f485851b8624dc4528817113a17dc26e85db2b4600a402685d1096e56d426285ff1e4a04e4ad5833904de002436e818107060d2c04a46dd919a15942b4824d0d723cdc41c8f1d0c46113a09cc10f2b6204e2364c3df2a8517fe39c95aa8bb7159c2b495908baf159c2b4959a89bb17dc26e95ae8b4f159c2b4958489bb043c2c28dc300560a542d985670ad2175c131883b108220fc43688cd0d4e228c4879295027e176cad5818301de169c04a85fd2b6a17fc26e94f5096e56022ffc567144224dc25a8efa89bb4dac26e45fd8d720bec25394cd0e1253ea2d3c5690ace03bc2c28dc32ac60d2cada85a707de24dc77d84c92b02142436f84a90a72130c792410f822e045408795b50d9202522edcea907e616146e18295005616cc131883f121e158c2b392952b560604281871f0e72560428486dc8baf0c3c18b83112b0256ac04a86bf0e720f7c98385871d6a0afc801458786960dfa2c2c10b2ab5160e19f88a6821f159c2b2810f022e12c4ada457f8f16196a284c5670aca1abc35895b525ca0252191c03d04d501362fb85d70bbe17740268dc32ae656bc2ef85dd009a370c191830f0bae3aa42bf95952792229c2c79581062a56ac28480948aff0c4404a95bb2b551426754834b0612004c719404d8bba177c2fb95af0bba177c02695812b6e0c8c18785d7062e0c54aca80950a12001c93a4509a5d638cc75440958ace15a4adc404d8bba177c2ff9587085a00b46d985db0afe160c2c285870ace15642b484cd2b1e131425b83ff1eba) (ReplayFast.packedGroup 6 0x5ace02b827ea523059c94894aaaa8f04ac0c4487baa8e21eab58c64929dd24ee49d94349ae71f246b956af844a086c5a256ad845a15d2b55c7c70e0a222ab54c5450f215a9e3838fec8837015c20d53078f824c1ab52c22b2b9d56b63e495acad47087c7f653318f5a1e9499856a1835258a26b9c7bd1ae55a7e228969d88be4232a38c53f28e15a6e902906f08c2478ab4cc45521b55a5e8ab9679a1620c5488f4f1dacf23c72b4ac6bf06115a4e3e387c91add431e18990c69fdb1f247f640e581ca01aab48c22d0442089c5cd568f8bd61072b43c58b2d0d5a3691f845124455a2e5f5821b189144fe0b3913ead131f243e68d94ad0f1634342566b8dee3a7aa30c21f2cd651840ea56858c0a402cb41d22d08524872b02c705080e581427046378c6e0acab40c0b7043159fe00482b2acfb094c12a8ac12b762a72b3dc53d269559e63668728927724eca775677802210829ddc53f27765262b3ac637056159ce46e8896a7a3016c0bf47fb844e58e4479892d0f8e05949e887fb295159762a5965cace315240e455c7844e1f1cae38893249d571e0b287072b8d59be29684d4a6ef4ddc2b7566d802a1082b35c21f07b9579e09995e69f43059c38282250f920f6ca05889311b224b47d055e784360f744498897103a20b4af3495183b2075422c94488f731ee43d687b70f624d1c4a8825304aa5992b2fc36306c205ec144441188224cf2af2c7c1026614fcb2f4825abca2092b32d66506cd59a6a4e86d72a4d4c4e3de9312accf04ac0eb55518f8a1b5c32495510e494c4e11093129c9309347245665840e0e8ab31c49b298d1fbe37c87eeacc3094412a8360acbf086c2b888f311e2207441495e7abce0622989c53f0dae4c4c2b8452b834e14aa754c62d0cb919fe33f8ea8ac7f088cb1f565d895a4a5ab2dc1c7077d05be0b7959a8e5b1cb4b0c513f844a44faa8ec6052b0944fe099959e8ff71fecac24795a27e10a489c472d8e0a235ca8e47298e5a1e5439456598e0a1caa915cfef245610b490556538f82594ab2bc1bd03d5594636b87c72ca159561108b44aca714ec2b656518ada4c4e47988f1125a244439387992625593e110964eac5358a42b754bd81a252f2b27c56f11e203444148e64ac9b5034a299418a52b059494a5637844e0594b1b542181c205bca10564b82ce502ab24c74b071551c6a3894eeac8f24b4488962683bb03440ee56278dae589aa10c4070e125082a41d4830a0559167779170ac8712d427656418c1610caa41c4ab1c114fb648894828a9b15349f6563f810e4ac2b1ec57721354ebe9d781869bbf377c39355e38266578ab1dc80d111158e63e38574ac6f4de42b7563586024a8ab19c17d06cd58c6259852aac5f3c747ae842b1f254b7696e9614ac5b05bc26f53858dae4e123fdc7fb29b94d369a68570ac570dc43a05623844e088c5ac50ab8f8e33aa78ecf1d2156588c8aa5629a5ba370a7d4c0512a1e22be45780909f273e4c7d456278ee21e64393557b8c0a55eab12c1330311588e18a8317223958861d483b306155086a108476ac3f08c475652b182ce5864958818cac3b04ac26a55778f8a55dab0dc165283558660b39612ac2f0594992561584424efaa39c13328e5584e20396118e0a1382b07c9111255583611393d0ac171f2c2ba56098f9615b2855cf1d215d3d767ae90aaa8e7086ca398188ac031814b0056078a8a14a2b02c1f708ed4f469e894baa26710b4215913283bb04cc0ee5603823605fab00c7cb2abe15d2affc7cf28354a46948818ca4ab4954838906508a641a2afed0111ffe116c7bd441b8bc6106aafdc18d25221c9aafcc17d06c957de40e9480abeb427c83e8427210d57ce84f8f7d0856421aaf8c7c72be148ce8089223085248caaf8c22b0aea57be40580faabdb21e41a455eba47e427c22a9222abd315dc8458939247e485422e923aab970494ae548e391c62242ae1c73f2b8520be0d5882f29053f4e39f861e9f3304cc0c34f9384ae3e647c983111fa5077e1c8834083bb07740f681de831f12aca6d418b831e07bc0c555e783e60762a4fc31320c14e1629f9485270a527aaf2c87d2649578e29f948525ba077aaf0c503096613b2aefc065051557768918f9b085a44b2aedd2051fc210b48f255d997fe101c5fc540b844a502a8a1c315214942ae8a190ab062a445aaebc03f0131575689d903d08aa4522ae9cbb102663062ae8c331257d573e3e3888aab77071c1d1558d80d20a22809c3350e720e1a7fcc0652b7521162ef959d108a183a7d4cf991f513fb61ee8f610e551fbe3d687a52b1906d636b94aa815f3fe480984271fd901be36b87bd01b615841118727126624a441088c903f6511c47f8189031a11d408980af0e9204cc09a806f036a1fbaae6c06709ce108aae5c39306155726113870702ca1f1c2ba88f32b8f207443e892d2b8d1fee01487faab8f4c940c483150e4d56f630287072b7957163de86d70e4d4c7638381652639570e39c85d4ab831f1cadfc2270ae9449689191251f3543d618a90f4ab7b089c44555bb86a20a2aadcc87d29994bc600492f0a87b50f446255b780a23a5a892c429224956d625a8e08aaf71f14abd55b380523e72ad8c397056956be11293d4ab5b08b444555ab8e12566e20384e0ab2b047c184559182360572aa8d5511261)) (q (ReplayFast.packedGroup 6 0x49e2bbbc33101411af62f4828a8d771af435d87ba82af052c0ac80ea829305240ab80eaa72f03849cb57758c0a5b4c3ce872aaee71c3438585a8aee30f740fb8893103a522abb7c3790c3d5db61b993fca7b708a404293daac23059cb0853ada75a4b52a45c22329154eae9d593deaed71f2ca6757698fa21e42bb3c7c5299e23cc47a892d12321c8ca13c79d0d25450e80b8315205d44068a19100858f096416353638b7623a435893628bdf1074b47814d8bde1eea0a1c14d02860f4c07582190372509abb2c60519155d8e12882dcaec34c5416e5439a8720d9abafc063083d5d7611483dcae9b1814334974d29cd5b4e3e296d299eb19bca248cf5059d5d6e5258aa11a722bb2baac6670f8a18143498917123a2364baa5759ac1e1dc2babc17503495d564649604aea7181439557519ec20f62b36c59b2cd94c369868102ae9f199c0a0574daaca1a4aba5c05f01355d2610e80cb105d50ae3e1942b29395d1e31c8446ae8b18bc32d57438dda1d029e9c7c90c2b08b49e946138c2a184c96d574182ea0e1aa86d445289233d646488688c43188492741418f9a33d41ec413b8b7e045ca8640018282000409d573f886e199c3df86490a6a1d24345891d116623242888ed583ea11d22f2c5e51da95cf63e587c11aed5c66304868e8d2f1a5cb8c570b8b7e5c2a973c64125cd35ce3e38d72ad5f088cb5756938f8a5a4ab03c75b2c0d4f6633793d8868b00ac1a2565d8ebe59722a6c75b0a9957e638d95f8ab1b17ccac64d9b8bba366a209c3eb08253c561268f14a8af0f4ca2b416382ca058ab9dd06f20ce109c83257398d0619dc17450e588fe4392b9bc2bf22055cd63e38570ae67163c75451058bca171430d504ba0960afc15e9104a097412c15d9032ae630a644268892adcb454cb72909eae5f1f3c65a572d831a5ca69d583d6ae0f0174b8347ef82161fbab93c0b90a3a07223f7c69d0fdd3eae7d596e6ae0b3e5cb65545d8f8a378a8c2c6072aed43f63e5945c9f473e8c87e8295051e46122f6c5ed050d4e7e3e5939f0d21557e3e5955f0ae13eae88182bd20611fbe1d98fab0fde5c127cbcf6d2dc63e5c8ad570f99524d2c65f52bb8b6610ac02892baade75bccb7bcf6f057a3ef2b79d6f3057a456414991a2ade7410c149906eadd744bc7f0828f22d15b9e897907105724692b71c2bf2dc53e5e15e97149edb3e5c7b656e3851e5b9a7cbc2bd057e3e5ab65d6cb2312454c1479010ad975b2c7d382911f715b2e14a970e9f8717ac23f86849f575bdc7d596cb07665bac3208665076e5c9c2448ea92e321734b8096f30cca3f0cb719729043e32d4648957b19655ca66098c252af6308ab71c6650f6257e49fe96e3172e089460b4fc38cca3f0cb948ceb1966308c64c80d12d4e5cae7b7842d20c95ca67da8cb52af632427dacfb507ad3f0e33287b12bf24ff4b718b97182e30947e18c1cae4f0eccb825725845a088460b5705ae0a123ab43d6871d515c8e045818cae430884b8fc227172d5c767b890f99ee6109c7bd4fab87660edc3c796eb2dee190407b8ea90b960ba434182d5091e13f4332830f066216ac87c971f09f60cc43d896f12d1e3eac045971d0c161824605571dae365914147971d21f95c7e27d86650f625bc4b718b97182e309460e9713844a3f0ab71d6e319d632cc5dd8cd7043e3f0ab71cd09175e32d46558cad2d8f18143e2872ca1f35bcc87c8faa9f6b4eccb634fab9f463eacb714fa39f6a3e8c148900aadc73e7422f8f68a1f35b8c87c971b2e265c7622f9138a1f30a4c14a902b08be43e2b71d0fd2dc60a548c2571ba0760a3c822516b851e45aab8cc5cb1d515c5e02b933c9f573dac15c8faa9ed73dac1488f7aae2b40ec149902aa1fb453c14990fcae27456c12e96e3052a0ae482257118b764552b87d0ff0526454ab80d70d1f365c047ef570dae1a43dc149912cae1b0a541479166ae1716dc2d89152ae1316cc2dc85bf24455c1e2f68288ae0b1a0c17457038bda0b64144570185223ebab7fc02d25d1550e1499542adfb45a415d9158adc70a3cb714fab9f8e0a447d556f98d5e1b7ab79d6f32df15bee29e9629844258a2b7ccca91982342460c56f78bca5bd62e0861aade7193466056f1870a0c74b1956efa25a459c1478fdeaddb32a49eb8cbeadd70b64b74c3b305d1456e8ad8293052a43ca8add10f051e456a7b6cf6d05763da2b73c2bb20815b9615c91bc9f933df47e48fa6adc7013c95dc02b2576098ab70c051009e45e2b6fc03725d15b760129008adb700d47c456d98b72098a973c5b725cd5b5e7de82bb1f355b0e8cd82bb22455a2eb61968aad430884b505643ac86140ab48d205057e44b2a0ec7cb28395a2eb48968aad731f24b5c83dca83b1934a0e56d5853e5112b69c6050d255b46116822517e158260d585331c050206040818ca73b58249ce868ead9f10a484256cd8f965072b65c7a50f625b263778740ad8f1f3434856c58e0a136ab61d691044a087c5d14ba7844a087c5d3529ba90a4a6ca1a55818f8e56046da4483890603d2b60c207041e02f493456bf8c6a11ec22356bda64a07cc1c656bb8a921e4290bc1bd274d422e11596ba9273422ca53893908c6117c90b53c78f8650349e394eead77033429e93bcad733d8439456b79ec25712037c70502ce01bab5ad2651c11) (q (ReplayFast.packedGroup 6 0x538654f8749276e2b0a69ec40729c234f2bd6c3f307ea03cc24257ab92f2021450657a987e60fd433b8484a94f0fc41fa94a6af4f06f4a3a57a5a43a3f9c907c42b241d5e8ea68941128894a060799280ae8755b49328125251d5c0e1b8871107a20d8c1b0821302f65c0c3dd54ab8e220d849b0965e83b306a411087c7138623cc47788f1125a220c41492c903b20c54a55539f8c924e7aaeac22f293544d689a95d4ae2f1e643ba5657845e595ab85c00b0012078c0e45709844e08b45f6550188f25402b1cd2cd183150f6a1e93d8ac670dbc9a2488b8e0e222a9dec1a90a7a03449de55df993a5af4662559d844214cc9a654ad8a5e321a89dc53f04424e22860c7d12e853b9628d84d49d874304772462d8c5a18bc3dd475182ca52b2375d7092e1644ec2d691388dc71b8c37585a88e9b1c3c38d83828a1b03a4071844a85fb1ac417e4411a076074c85740df8b7e3b0a06ec4370356246c068850d0f361d343a8846703ae11ac24f847508e216dc01b80dd01be1042a96c64d0a7a4e7a9d6c6090f964eb29d4c22b2c71473638281670cce036c23a88c709bd47260ba95dea38f1c6cb194ee59dca44f28c7c2392ead3d5e9048f5720e5128602883ef0fd21f9c250950ea2bf54b4a8743378b8e0cda7e6c47923a52426230971708b6472423191cb239a463c8af97a312963b5c31e811d1d463a84237847d238e5e6c16489091f9a042c9d4809e921338e4484959ca753067c9d4518f88b61184b8b91c92f4a0af4bcd918eaf4b5c5c23082d12f470af48c757a18c721454226579d88f217cabcdc0bb0c7a0aca8e6c4612e2e473435484612e2e47347e991c0af2302d423e8448aedb1aa430f57639bf211e493c952f800e0024a9784208c8716d435786432df15d4e3548498ae2f130c9818463057e446ab88c0c10fcd39ae7358840ae0f1fa471c56b58e225db2986c22901964c32b40c7052ea520be29c882eac075ad495155ed8a764e22aaac6c7061951960689464aa6f0b5c144410387260c3207ec0fd03e2040aa13c7c5112622544968919284e1caa418c3c902ca20c2a37c7c3035614e4a3254678a5e10dc28843038e2a0d941b38303070d14462b894670a214e6e42b8862a64f0a4c39553098f7e5ac293ec0d127353cd615782b100323cd2825c287050a1654a594f57857a469a7a9c2af01665a027a7c3692bf13d0e3e5954f2ed53cd62ca859d0616597a792c18b1e370894a3742fb94da13dc538961914e5046608c82fa9e1f1ec4b8383649e1318c42264f07ac06086277bc5a10b261982772c2572182473c18890dc9dbb16c4b884db18c9a194c6d84ec78b36164c30c4ebd8b3e164432c46178b2a163430b4e7384a65d8a708d04b235a44ec15c907c9b9b15dc49c47eb8fd609f24a5ce11129639cc15f8ebd2a2a3c3a4a5cee506620f441e6837d06fe060438f82ef07a60f3417382e9014209a495f92751e12162c2d58dcd1e36001c24582931296108477b4eaf8d520ba2745c22504522cea6f3c17507a21eec6f393fc9c5705d41e8871b2bf21eec6f3c36706d60e7c76649278cde5082445c7c70c1609ccac2888b125207bcaf64721808249f2052c24b014a1f9a02bc0571e6a55bc7638e2b1f9e0af47a9405780ae1c84783487182aa140a3fac2492e2d015e02b93031d15134e2b385692f21015e2698f0700ae3cd4390c4551c55015e02b956f1d8e0aecbce93091ea5134e02b85cf1c560afc15c8f531e9e3b1a02bc0571d8e0ae471540579eae55bc79a84d31c560afc0538f532aaa18cc18b80351e8655bc79a83ed2f3616f412382130ace1ecc2b480571076098c9938eaf01de249c16895371e4a0e4476e801110e20a143fa836300a21c846f3532785220a3c47592831bcd015eab78f3507da21b43f38edd124e3abc02b804f264d3b761c4839105fa3b72269c4d311d65e842e086331b6d540e2de95032df15e867a982bf1c55134e2fb84d31c555e7e2e086a10cb55e7615d878b1ea53d0e08b81151e855e6e35886af1e873b74ab18f42ac8f1f0c1ed88932c8e2242bccc6af09515e5e1708492af2b2eec611813319155af617a87070e965af449495c4ad7b21e444196bca57314fc95c46e58de21b942d457938a82194c5eb53bd84424ef2bc8c5e708395e260e29788928b25143b8578f98a62fc40998d1caf1b172432c578b8ebe16a42228528928b388c4a24f619ec21c92bc4c1c100455e1e10784eca76f071c9db475f8ebe1d842d44cf58b7633d2315c2d12b19110e34c87ba816315842ae80b10c56110a4a7c4150fd2253abbec31706894e4616482ea99eb0ffc9c884a28d73551494e44a38d5e15742af84a2882b15842af8414894b15742af811709490bee35c82fa904b038467a41118226044408a8824abaf00f402e809aa9630f4438887baa4a7088c0429292a35702eca5845f380d217ca8d4c70f0e8144ce929828ca1835df418b8313218141e626581ea9f7f46a48d5842b1f7d417684c90830856109c7bc95d720f13e9681c831320b91e567d291330f295e160d1819d2c5d5e0e5a6808717595e065e8808516c917ce2f984209f4b3e947ce84271f3d5dfe0458089166952261cc9488aefb42a418a9114aef71b1c18350db983202145ce46c5a1d6436c22890e88d831b1436087ba8bff0c5c2ff57798b96) (ReplayFast.packedGroup 6 0x89c4f281a7040e08243d587430f5a0f1c24284ed13da27bc0b3870526a6276c407952707b54d4e3379352a5735f3c45c83f507ee4ae43a1874b0e92148c1d28aa6af9f08b49aa88fb11320f6abe6c6cd098a14ec3e0856d0f8223c447d891111325f3411383db2f955f36bd389c50e921dcabe5c3b111715f265808e0915194ae695c947b044e269abe3c2e513355f161f983f52f87123c24c97c181d21212bdec3c50796203c52b57b5880e4f62bc3c6670cd25dae57a97ad14ad5cfe2a889ecad6715444fe56b18aa227aab26c48b019a266aaf7c52d26954b1e21b92c6aabf44c48d382b920e5553e1b783d5101e4d649a254e18e921f0c3b954d78f1e5e7aa4bd49729ad5006171809aa5ef08343dd52f58d4a0bc2930c71106c102ae00b800f25410156055805495a72c9429a8b0e959b08acaf7856e9593288c2038a1e957714b429d852f165e498458a4ab78f965dac333954e953f178cb594a479536382458549e9946e281449f8a30930f28dc50693131465239e1e483cb147d22e64738ad3156e203c5238987157622e45648a9f13d20884299856f11de2304a0c498791722b2454f89e90442261c4078a4709162b34561c66928392a7e45c8ac9130e239c569880f148e0fd42a68ac3153e2aec2458acd0cd214bc32690fc953f239c56992f5075e2a7a97ac80f148e0fd44738ad30a9a2b0c45c8ac91d4b14bcb264ab79586230e2a4926091732adc4738ad3211e2b0c4c3880f148e0fcc1fa848d09122b3455d866901c210dca0c88c3118222ec48992f513d214dc75288b90c821e4c232868b084e153c91452f591ce2b4c2c8859f0aa61974bde51b3af0e12124c3c80f05da239c569880f148e261c06c97b50a5a46cc564822b0ade23d4331855513d2033407f51b3af6a239c2a78ad2a2fb08ac07f48e78ca6239a235d419086e230c45d846a91cf45f44739653159145f64738ac90a761f048be9386937319a487e48e7937227a42a889b913d21da44738ebd2f79239e4738487157545f61fa83f70e9653824dcc769137230ee3528ebc937326e48be91b31876122c56651b3959208843e08541101e291c1fa83f7157615c447788f1118220a4488941928922b0c9db8a9f277e116ca77517d93722b2411087c10a82072c3b483f107ea0fdc4c389390ae2155c47893b7105229ac54f4c3b93722b2411087c10a82072c3b4880f148e0fc41f983f507ee19a432485732abe23c44888ab729de2a7c9db8557142f48bc213921e93730fc41fa8dcc901f5eb440789b9142e0b7c55d89e915a645f456686670f7e30ec54f85410c924bd49844c3b942e203c4dc82df15a645f456683f707ea4edc56189e92f5a30ec55d517d85c6203a733c8bd2802280250bc80f05be203c50b82e31599285e50b85910b3e399a50bcea5142d423e2a292609d4b153cbde4a17af5a203c171848e9373203c171880f05be285c5698acd2f5a2aec2c8859f0cb608c41fa83f726b63a949db81bb15865cfc325859907ea10dc79d82d113725b9a752cad3159a1efc3338a9f1d4a4bdc48a8ac312225e9c29696b0942f203c16f83f50a9a2b0cbd68abb05c62b3450b935b2f8245f4168864d086e45248d982b9211d5f062c8859f0cb945f61fa854d1586042c326843722fa45241479000ae7f4d6c56685910b3e2b4c32d864b02165cfc56197bf8a965e9ab9fca17159a5b2c2fb973eaf7b0fc41fa8938af770d4c145532f8b4600841da89a713c25884997571b85c21252550c3f507ee2a849db8adcae2b5c5414a971aa7274e4c73257b987e60fdc0b281672f6f2a447048b04892f5eb424b57b3a6b60fc41f98a3114f654ec574571dae3a2c843e58b28ae3b1f143e38b1caad34d6c1f883f309ee28cc575953b84b21e524dcc3d305ae3fe410c480f9372203aa00d4011649514e4f08e0913dd50062998b18a4a71f1430392529f4b3e9484e526187ea0fdca9f49b9af5a5e5a45ec8bd0a7214fc58748bd93ee14c44f948b9a7d6514c48d480faf5a2aec40788b9159222f454f857707ee0fd49db8ac3086e261c0678abf156d22f645c8ac9130e5eb455d880f117a2adc4dc89e92f5e2b0c21b80cf157f0fc41f983f51272420483b869f084e42324dccab7130e005c1f8800f07e60fd406689390d3e13f44dc8099010e5c72473c3f307ea5ebc5618ab7086e14d4914840709de2afa45ec8b91592261c2a78ad3117a08742a889e8917b14b4bd68abb01b622f44f480cd280229aa45ec52d2f5a2aecbd78ac3086e503447388bd24c529ae06693be917322e456197b714d61f042a48ad294d7261cbd68abb2f6e14b41158a6b2f6615c2535c0cf130d22e6bdb852d130e08acbd68abb01b610dc535864124c222e445e88c111ea55a423a4a6baf5a2aec21b8987003a167c1f883f5142e4d6c0679135211e096415d865314d6413ca9d8ad2af6f203cbdac3f107ea1a9449c57b391ea198ca6857b182b61352bd7c5472f4d203e50b97ad1576261cbd8880f2f5e2b3456987bf07e20fd475e86491fd64004a5f8455123a203407e57afaf5e261a407d7ad07ea0fdc4078ac30eb6148c2a28494901f261c40797af81122ada407cacd2f5a2aec06d97af159210dc9f588cb101e040411184fd1371401e2839006af63005c007809aaf5f08ac080866311ea5daabd6c6832f59))))) (q (q (q (ReplayFast.packedGroup 6 0x18142bb89fb07e20fd475e86492d1a49222fcd1d90b3e0f9c1f883f307ea0fdcbd7815b0aa21354bc6866d0d662bac4ae8adb15ba14d432486c5249248bc90f9245247a17e430087f9093a10f49c046b38c920fc43599223243e181429a8b148d670fcc35983f50a6a114458a8605247d1ace9248427245d19b6bd783f107e62ba458985350ca6285c9244643900a03ea295c3f307ee3fcc2838ff0881f168c2c8859f07e216641f983f713822c244c98b071602021c30290072d0910361f883f307ea48aa19cc3f307ea121c19c848d12da26344c897af0aa213bc4cb840d13250ce624385a30b22167c2cc83f307ea0ce44d389bd137e13bcbd7855113822714206c407086e14d4914433981ee121c00b83e707e2003c1f983f507ee026427783392e7e27b4577895f15b25ebc0ad808715e214d47fe90051fe63e347f3843f087a127c24e840d081e00dc1fd933c86730c3c1f883f507ee14ac4f596b12f5e056c56e84d5086e14d49098ffd010a47d406f8339228914ae1f883f307ea021c29584072c7e3f8c7f796b308a23fca295c4ef07ea27bcbd78551160210dc29a8ffc88e706b400b83f1001e0fcc1fa83f713a62cbc50097af02b6154458c84d50d9a13bc5768b0b08e62cb4243848d15fe269404c8407010e10dc7f744738e0a1f143028723126624c446e89192c322bfcbd692d514c506b603b81ad02262c92205c0db01b25daa204c017001e02720d6c07702262c843de89c90436072c08983f707ea15040d68557276e2aac0689792835b16442cf8661294d044e2c8859f07e20fd43308dcc80ef0fc41fa83f70ad622f49a980770396044c20593b70aae135409581ad0811102e9a98077117a14fc3e082210ae223c44148473025606b49a8840b154d11ce0e5856b07e20fdc232c4d50aae102e11087c107ea0fdc9c680d10e8614ac9dd44098a7e1f04110857111e620741f983f7031255e40b297c883630fcc1fb8a871c122bba0d6c53f0f8208842b888f110525822089d35300ee22f44e8853f0f8208842b888f11052072c2b583f107ea0fdc089896914d603344da93b7138a155c0d5966709a9044e1108113137e5eb424589af137a273c33486492c01044e29f87c1044215c44788911105223bc47088c107ea0fdc96389c5276e26d49df94ef2612116c4e7944905c626ba03bd3530f8222f41f883f700ee269c0ad84d50a5a152c4e28749022626fc21b856d11de2304470941927c226bc0fa93eb139e06b41718968835b1f042b688f11176498a089d7ad135e0f2c4e8856b0ab60fcc1fa83f70a0638242b689b311de23d4383866311fe199424280d301d225a41158081819e03fa03bd3530f8222f42ad83f107e60fd41fb822700ee27f40ad84d50a5a152c2b88b1511e623bc3a4881d10fa23042328b091c122a5c575808115f6044cbd48485165219949cf411387e60fdc7048a9702ca0f24069811281034a540b28963044e0f9ca339419086e07d40d681b108e611d4204840b0f3a0d2404087ea88cb15ac13ec4d70a05044e3fb81b307562aba03bc077103a23ccae04077a6a622f41f983f700ee3824a3a4077844e1f042ad83e707e20fcc1fb811309aa14b42b888f311de24b403b88e10ea206344f0895b02be07cc0fc816702c2152c5448a8d09da1d249f0938f0dfe23fc21e827d0e4e1cac2ec84a70daa5392089c12b02b606240b289e080ef089c3e0855b061e0f9c1f883f710fa01dc13e811302ca1c1cb0b958529760624393824d022a16bc14985df009e04ac014929d09aa2044296926f10da20e42b8900305fa23bc336944682271f0403b827d11b2089c18783e707e20fdc4f0895b02b61354296854b0ae22a3447888bb0226045c014813f1022204c35388cd1142249425396111b6a59642ee87f90daa190c6cd846484fb1acc36787268227089c3e0857111de23841f983f507ee0624abc815f03e62a249f084ed086e2a0c3d88a87010e1214074897c80ef21f4113830f07e20fcc1fb8077031205944f0815b21aa437c2148a8280ef089c3e0855b07ce0fc41fb812b00521354296857111de23ec13e8113027e2044436895726f206cc0d882fd12b61f9c03b8a8285fb1c1cb0b82fd0e4d255e1f383f507ee4edc2a589e512ae27840d79571297509f6470852d00520fd41fb938f26f24edc2a589e525722784a23872b2c2e20c4a5d82cb0bb20454025829304fa04fc3538848a6f30fc41f983f7151a561456e842b085a48329a9c30f07e20fcc1fb89d3165e089c3e38a4726f214b42b888f3103a21f4496945328ea382454d8aed2c2e1d44ac2952726a606249b1842b2419549e52387c7044e1d44ac29353031200a42d78d9ea8a70fd41fb9453035606a458c93b71565514e4e98227165e1f1c9bc852d0ae223cc496887d103a0c3c1f883f307ee514c096947509ae382454d8aed2c2e1d44ac2860326a61ac4215842d0dbe483435b8920a8eb15ac2815453844e1f1c296934ca6f3274c5238b2f044e22f41f883f709aa04ac9bc95c0948f0fcc1fb816702ca291a45ec8bd165e274c366945312664d4aa29c8f72b814d4e3e383f307ee1c9c6da8707148d22f6be684c5117928fe1f983f7147e382452752b987e60fdc382870728a522f636692b90f8215ac2ad83f307ea0fdc29f88bd134e27f49db94750a46) (ReplayFast.packedGroup 6 0x4d44fb425f8e0a059c187800f004205740d683f107ee062440c881b1042235c41488751266531cb08850709aa1b346f187290f8a15c418d801707e2003c130825904be0c642c4842b084e547c7c4458987e20fd46ff8907121a23344518f3707fe434a2b8c5dd0b22003c187826f07e2435c85684270b6200e41ff889f0fda096430745078a5a153c0ee89f6835b0fc41fb87c7044e377c0c486cd103a1354479852d2e6905be2c8800f061e09bc26b81330a0604d62c8859f07e20fd409a848d0cba373209ac9eb07aa203c00e859f0566005c2c8800f12da0264b1f808713da3db47e484870cb901de03b816f14fa2cbc0d689d3148e168c2c886fd07e20fdc09a88b90f9216241128a0107ba567c44b812b11ee1354296855126aa2c9224fd0a5216e0c4c85e427587ea0fdc13a849f0ae2141c2324571a36e0c4c8c9449fa36a0c4c8c84465a32a0c4c8dd427587ea0fdc8859109098e09d209ac3df026909d6283910c826b00742cf83d5101e0acc0b78a630b22003c03b826f14fa2cbc0d689d312ca168c37e83e707e60fd41fb9359146e09648989127220644a487b86d90da20a7c15182a104ea09dc1398ab3106e2a6c9db8e0916322c2c283849f225600142638135214d06b603b816f165e168c2c886fd09e62c2c38283f107ee13f45928aed0f8e11942b8872b140206b449944658c1628da17fca830c0a2a4a0d6c8f7029e59bc2b6416f80ee05bc0d688b905fe13dc4d8822507b6225c47b846514f213bc5368fa114e511969aa8531259a29d4bdf89dc85ff01dc0b781ad11721f0c2c8800f04de168c37e82ff13a252744498897103a23dc2c489fd08ca5efc5908b150a624d522c4c02107e2003c1fb81cb2bce0574b37446587e20fdcb5984d509de04ac58481671d550bfe3e182ff077a5d44ae243bd8b4616442cf859907e60fdc3828707138238244d942ff8dae1f0c1f383f107ee527411296691126223cb2387990e021c0c383881d10ee220c32292e7285614b426a812b1d560c6c18c81f302c2091c15d8589071e21bc17f41ad87be164403b800f003a167c1ea880f056609bc0d6865b0ca65b9a0d6c01d0b3e0f5440782b302de1644007807704de168c37e82e518764cac0d696e7077a4cd47b643bdaabe5b9c36b97ab1ed906b64e889b10dae557a0b7c0ab0c3a05bc45c880f00ee168c2c886fd09fa003c13785f907be119426383bd0b22003c13783f507ee4d64ab493fd2e021eac5068a2d0a461b5c0d643bd802e16641469701077918760b788b900ee168c2c886fd001e09bc0a785f901560f7c232c8b9101e168c01080170b320fcc8c7828d06125c0423245f98b22166430e4465941a58bc50d43bd93ae261c51641ad944e51e44eb416f87aa01dc27e83f507ee05bc9db97bf077905be2d1859100ee1bf41f883f702de14b4733814f09a905be9a58b2114f22c3c30086d729c2583cae2407780ee13f40b78aed02de2cbc03b81ad0b22166430e84648ae30884b554465946e182c2798b0b0e0a1f1c2fc872b117236cc49a416f835a01dc27981550f82119411797bf0ae2288c5198a270e0a1d24298866d1436288c382822f0d6605bc477856c82df286c51187050ab6005c00788c111ae05bc508817506d61b1450f8ac92c0a4f643338a05280228c2362d7ad09163c3cbe2416f91ae0fcc1fa83c902dd1ace2ad83f307ea212c508856d079223cc47788d902df23fc0b786652f82287a336ca1b0f82156c00b800f07e60fd404d89711096533c50888ef11f60f2469e88ff1132287c332975d090a22e410794228ae35efc2b88b150a620ec49a588b88ae301dc2c885990ae2182c30e81cb09e605540c0830f0bf222e4336836b045a56b4b558707151119b611683f723f6433408b80012b5a5aac40887010d6d17e600b83f1001e0fcc1ba91e323de10a49508fde8ae315c411697ca8ae35efc3e08add0a6215c436288f088cb06b403b846513d6275c4fe92b909e627bc3e085910b32182c30e866d2ae617e2336c60b045a5aaa2fcc9d7002e003c40788b913b64d641ba92d513f60b9404d935b2e0111961f8807702aa0fdc27981ad08ca14fc3e082210ae223cc49683f507ee1b34262947b0e861d2c3a4852315422c0458a8a270c16539a0d6c1ad00ee13cc5828b2502aa2b8c59085910b3228b430e85f9163a5e1c30586010c9255da2fccae3145a182c4fb83f30bf219b44cd80891fea101c57a964d1ef519b611b848b10962bd4548892705c6295a2fccae3145a182c00b800f07e6068c04d848b15ea101c8f7433985ca22e20d6cb2100ee05541f883f72f7e06b426a86cd15c60ce4239c60b14590ce659287bd0c021c8c4958911164a2c3c3a48ad30ee506b659297bf161e18043de852d035a17e458e41adaf9614b4bdf8b0f164a1acc329848b15ea4f1c1d58aaa80ef01dc0d6833913ee11ccbdf8b0e88e706b403b833913ee2c9459087bd139214142398b1d15a619b4be586d587ba2244362c65327d91ace4cd840b28a22c92336c22504465f1c45c44738d0e11ca300c3f307ee1c1438397b68bf31d242ae86492f0e5ef447f8903122617e457a97ad29e2295a2fcc8c9116610dc76a93e088e701dc19c8b1d16422b8cbc38b2507e60fdc324957b0a0638245484339835a11cc19c91d909de17e44fe89eb13f6)) (q (ReplayFast.packedGroup 6 0x2484466950682235704479892d10fa23ec11387d307e60fdc70487c70ab61da420481652c1a5724a6f8249009e00a424896172b0a0fcc1fb8e090ace0f9cbd697a90cee0a3447380d3042a1eec37f88310e4e044435885af0dbe248443687e7035e0bf2204ca83010e25f218cc07701ba05bc09a83f307ee062470481b305fe1f1ca54831912fa1244bd480d3291d0c6646194a9151a570447788c109160c621deca8d06332a1ca0c8a3f2b5e203a17fc077118603740b7813507e60fdc0c48e0903660bfc4b483bd137a26ac30596a485ff03dc24582ff03b2182c4d542ff8f8e27144d9852f0ada23cc496958483b326f4ae088ef118223cc49687c7137a2a0c56c81650e0e5834ac294a929be4c9c01487fb1f524f620d9c1b3101e0764175428d87e60fd41fb87ab0f5a46ca0d9c1b3031205bc09a83f307ee38243e383f12d5a23cc496828d0d9a135409582ff1366273ca8e89bc85ff08b41f983f71c121f1ca6e815f02ca13b417f86ff2b590a3639387290e0e0bfa0ecc16f026a1f1c0ec86151171076600780172a3e47641f983f7031238240b781350b320b7c9ad828d03b209861ef970083b31f1c50889ab143656f451841b3a3b20fcc1fb81891c1205bc09a87c700ee005c2cc852d291a15b424c97c52f5a23d433287ef051a2464204935b2f660e0cb699701143506b62d887f90bba4e020c4c50302df037403b88c30b46005c2c8859f07e2166400783f509fa153c2778b0115b627040b7848d090e264c04c8aef010e10dc7fe8fe508be2afa0b7c59f0b32037403b84fd0b22168c2a784ef13822b6c4618b01160e4764302816f002e0fc400783f501321224577843724765a7490a416f80ee13f42a784ef15b647644618b0107e20fd40b7848915de10dc2068fff085248520b7c3f51326103c0438ffe826b037403b83f307ee18045828e0909e62a444e481d902de5c7458e9787035a27dc09a882112661cac3038a2c826b13cc4e4821b07e60fdc7048a9102ca01dc1f88189025604cc53c86f90fde135409a948c835b2a444618b0f0aba5ef430081ad14f20ebc555875505ea1e7c440961682df05bc112833882df122c57a816511862c3c2ae97bd04c20b8c52b80e10fee06ac0d9816f13ed098644782e51c3a22e20ecc4f313920fcc1fb8e09152205944618b0f1336088c0ec881929022b8a0ecc99b08161574bde87f70a0e06cc0b7c3af1555037603b80dd04c205bc27e899b11862c3c0ec852d0aaa27dca7680d103560874bd6940514ad076603b80dd09fa05bc5718261002e16441f8800f07e60c6453c826f0bf2026ca9d8a2c82df1f1c0b794cf11f6226447a866300ee230c26e8473076a076226ec22b019650ec26e924f101d1376a5e8a5288e71f1c0b794cf11ea198c11593d7019e203ca1d89da83b3493c45c416f8f8e098403b88c3132e05bc2aa94bd12d905be13080771186265c06e831912f205bc4b6853303b24d2c4c083a9117105be03b93d702dd0c661f883f70df2055426a427588561382130c0dd09fa0984571826101ba13f418c82750e0a27dc23996a284eb0c6413080dd00ee230c2d180210b2200742cf800f101e22e41d985f909fa09bc15983a914f227dc5878a5706162aac0d58755053e0e3c443892d09ba1334263827489bb11cc78e431984c2037403b83190d9a13f4571816f0e0a1f243938933126a24c446e88991232137458e97872da513763e4848b15ea584c0f783dc84c34f5c130431987e20fdc0a782fb8aaa1352130c0771186203c45c83a9076a0bec3e387050abe09844f989e513b606cc3aa829f071e221448286650cde04d44f642618f8e4ef413041d98a660762130d4bd154d05be1da88b8826b0fcc1fa97c081bb01dc46183f307ea04d4130816f136227144d383191182238433689c90a66088430e88f1105222ec26e87ef01ba5f044df40dd92aa0f9c06e44dd934e25a406588c3138a13744d3466d82de04d44d88261134e0c6446b88c100ee230c4e2801707e216641f983f50a9e26f429b866d12d203346e6934f20b919b64de848d0912273c4df86672c090c6603b88c3138a06ac37c83f107ee23bc413861d1392153c26a812b0a6e19b410f83188cdb03440eb461d8f8e270a283c9f72f7a266c0d5840b0fed05be0b78507103a224c18c85898f923b3a2b8c82929d5141e03b816f0df2059c26b83f107ee0c64755812b09aa153c281431980ee0ecc45c42fb878e0f2c521427d8b5e22ac47c416f826a0984007802102ba277413e807707e20fd41fb908f0a9e29d426a86cd14da05bc4bc848d14f6476424486050a6e29c421b923a82df58fc53897ad090e28ec0b78a7a84c304d403b81ad1362059c03b81ad0aaa135c1308a7914da0beca458979091a122453d96c714e10bee5368819103e208446b891912660bec2438a7b0f8a5dd2130c16707e20fdc3e382272b025374366961c835b15541f883f70df25ec209ac1350359097e3348667135e5eb44df41ad87e20fd449c85910b3e54d209ac13500ee15542a78549134e27244e287c7297904d60b3870500ee04d445c87c9227e08943e483f107ee0f74acf8893112e04ac49688f70e4e1b3426a852d0aaa153c9aa89f6826b01dc1da813482df1f14ba6413582ce0c3c382807700421644007815d04de05bc0d6825f0436) (q (ReplayFast.packedGroup 6 0x203c45c8a4b06ee09cc184826f14da3eec7ca83131f590f9e07b80770a0e103219cc00f002e03dc04d80af00ea02ac2cc828b00ee0fcc19c873f07ea0f9c7fa8fb305224d6c7cf43f580ee1cfc1f88fe91f620a449ad8f9c87cf01d40578017015616641458077084e3edc13983e720221a9424b8a5a87cf0fd42298ffe867301d4007801701ee026c2cc859107e20fcc7ea8fd7084e49dc7ef40af80ea005c055800f1462284405789710136286c03b83391356180451693d711720dec3a3433982ca522c111881f0cc6040496080d32f52287a057c2e3140a123450d80af1356059451695ff067102be2458a1f0cde01dc27c9421144501d603b84ff00da02ac1f883f307ea02bc03a861d07ce10648ee91e90d8a1a7c3a24419802e166414582e308321d44245870088330fc41f991650852458a1f3c0170b320a2c171801d0b3e286c5418a4b04e64d6c159970121ee1a84b7e4075815e005c0558599051601dc1f987390e7e142c5748a1b137a2a0c171807f00ea292c13983e722ee0a549ad90fa87cf2ba41718a4b09162b640558a8304e625741f883e7087245c42d78418887302ac541827300ee1c7c2d1802107ea0fdc2dd8419230245ec357843725d22a8418782f50612458220cc27300ee1c7c2ee860d120e4e5c3f488652b7210621f3c0770e3e0f9c1f883f507ee45fc8c1918b22e610e421d85dd0b62183448384a11071142e03b873f002e02ac2cc828b07e20fcc285848b05c61b643a88a1f1422281449384f114451d4604589af04e626ca380c07709e22b2236cd6451dde10ac8b6450b939e022c51840af8e0226ac3b989bc815701dc055836d06e222e42fc83f307ee382439c873f0db208940578b0714622ba40b3808b2e5902be45c800f002e027403b80af141a29cc5368167011657fc27d8a78815f1644007826f117202bc24582e30ea2142c045848d27ae28b2285c01d0b3e0acc9ac822507ea0fdc50d8adb14962b648ad816704b20a7c1eb8aa1112e223ca258861272e0a4c8a6850b228d1d46112875115b6059cb96475187e20fcc3ca848d27ae096451640af917208942c8800f04de0fc41f9875111262074380818d0316059c56d8795062e02ba380c701131a021450d4751917208941eb47018116021c4b846d9815601dc00785f9002e027439f859106da09bc1f883f3135626f4a9d89b0815717e4055861d9462273c00b859107e2166400783f315d2027430d808b0da23f52055c0ab0bf2187403b86d908164d64bd6932b07e60fdc70487010ea21d1c0458773811225a23a3c3f107e63f543a38fd68ea326f456d81670ea11b6699583f307ee38242d185910b3e16640af820f2f521c043a889c112d226fc4de80890db11d461128751011602144c6475187e20fcc7ea8fd7031a207c331874715b24b044c64747884e1aa47ef4701a6560fcc4d5897114362b24380474588a647c230ec0770e221f641f983f71c1217e430e800f002e02749ad83f3091601dc00e859f07e21cdc17182b326b25c0450d8ac90f2a467415c90668e0713ec4cd4701810e3f5a36cc4071fad1b467eb84271fbd1b161f98113885210b48f740ab80ee22e43ee880f0bf21c441f983f71c12168c010859907ea02ac9ac965f26b6588436282e50d521d04b8083291356288c51b830b141a157c9db83a7144e044c4eb46c5a6b64d642c885991462186cb8046b3adae3f82336c7d90c3b1aa43a0461589f62722300c50100ed17e627f80768a0f263411487cf0aea141c47a8ad90cc65eb444d8a4a8a571f44b64450781b6504a26ec4fb00ed11ce7b68fc8881f10b48d7440d89f62b8a205c71106c9044e10d81ab0a72521c413882911e250dc20581132f71102e03b84fb0a0d10261d482ec877b1d1c3a288fc8633137c0f9938e85ff496483642fda43a41ec22c9214851b06ac29b946483b3489c99d921908b641fa0d9ca3b14ce09cc50641b181b650a20c4c22527bd04d611593a9019e51a2088c6670cd206c4bd68a3e81bb52542b740999fce3fcc213900a80ef01dc46180dd162a157409a89d1031226841118099101e22e452f83cb01b2044459084ef15d62c240438167020220143fb81ab076a27f2088c0dd0312268404c880f14be036409a89d115762bac04380cf1599026606e813513a206244d0822301322becbd68a5f27ae2c842438b2915d64f7c0438897101a226a04cc0dd022203740c489a1026a274403b88c3162a005c00783f307ea153c2778b0915d6026404384070a563fba0c4c0dd03662c840c48a5f101e1f3cb5688fb113204d44e8822707b906ce06e807711862c541f883f307ea153c24484ef15d62bec5848437080e482c914845f2101062606e813513a2089c0c493d51171062606e8aeb01ba04d44e8822705ca2ca49d68a3282df04ccb04413581ba01dc4618b1509fa2c8409a880f1172297c1da83a913fa2abc11081ab0a661d5414f92a90add04d606e84fd02234f5c59040dd81ba05bc09a811100ee4f4c2d1802111720eccaa783a90615037606e816f026a04442798adb15121c1c511860b1116293cad6880e822305bc09a80dd00ee230c3b483f307ee062470481b305fe570447788c10632044407b848b03b20ef4ae088f3125a21f43e383f107e60fdc38395c92b0a585c3938603085610b435886df241a) (ReplayFast.packedGroup 6 0x384489a95f508a60aec827437b86f6123452a437b803e291400d85a1269614f429d852f13b22984528848b089615321bbc5930b4254d20aec133010a062a00fca0306f626b400f8a3d02ca0ddc27c8a4104a205741ef85f914720ecc1d88a6113b2141c37a85a322d604ac300850a8a0f0ddc12786f522610576283801f147a057419a857e8a0f007c51e837b09f2290451c83830bf105761bd89ad07660ec4530850713b1007e1ef837b135a095412891c7149a059c27c8a41003e093c129800d24c20d8437f861514c20ed41d989d902ba28e40d48133214e51cc15c90b88c2b0dec4d68a5d02ce0ddc27c8a410e961ef430a8a590d360ddc4a0892d0e461814524461586f626b41bb82e512e6280c11180852bf50dee12a825106f658cc51e437b86ee13e4520865906f6185451c83b3076229844ec874b03521acc4b9867d105a250c34d8a590c3a280a359c61514720ecc530865906f6093c2c985a104a60b9452c865b0c965b9a34dc7bf0c961dc233ec0cb2932140452a46158cb20dec27c8615148119661ef8a030aff29741bb824f0b42094c30e8a591d8e181c89691a3240e15fc15d92048c3b13e4520895904aa093c128825305ca25cc2fc8a390762276406590432092416481882a7054a0be417b825d04b609e22fcc2f50bf116461118085030d0dde1ef859114720ddc53086d714ba13e4520825504a2498451e861585ea280c2fcc255049e0964889437786ee0ed44ec459186ee0ec44ec437786ee29842c883b31471167e40d881f1052198c92e45918b2226b40e5801f001a0c3c099815d07be095412790bf0626429a2c8c37714c213e45208255049e09441d98a3907be4d1451e82f5222609645014377839613e4520801f002a00342c8859f135a086c2fc812b02ba0ddc3009351105a250c9848a5905ca280c4b98097019602147b746018a7e13ec52a45f98d9a13e452083df0b470954127825124c20d0451e8a3905ea04cc85f459f8b221da4366837b09f2072c1e0859984aa093c0aa83408b231b3412a824f14ba1b5c51c8507135a05541ba83408a0f1504501821b14ba1ef427c8a4104aa093c12885910a0e28f48e38369149a0d040b395468a0f13e45208a5d0f7a086c2c8850728b116463a581a91032206c4418829122250d40ed82bd0ee9142e10d93af26a1141e127859304a2166c042897307be5c34172861889f30ea4530824f04a63bdc32983df2dcd06ce0e381b289db19f416e44dd8f924fca250c2352745125e3bc87930eed11de00786130d3510e620388c111ae11dc3ce959a88331f1cac2440d85a20ba21fbc72f0e6a1eea1fac037022e555c1ff43f3807e026a1f8c5e30fe90f9e110821f043a2dea19cc5490a5106ce12a82530eca0e8a088c0f301d20b9a04ec17d0e36578203bc2e50709008659883d6803b1f349e040178b821962007c00f03660074088807727ae22e400b8377141a022c5364017803a06cc11380212c1623d448c93d7101e4d6445c800f0b221664343861b26b60444b868a0d076627a2007c01d03024d6c08880210d0e01dc38f80170b220fc42cc800f07e60ce4407935907ce186c04e8fd51fae3e6cb8088351fbd0f9e19c88b9003a06cc01087cb022201dc1bb83712c36299a19cd3d703650ace11293ab1d5506ce03b840d003a06040078017013a16442cc80210d0e186c9ad811100ee0fc41f9879509ba28b453c9787011618247ef8f7b06ee0afc0a088b8803b01dc00e85f90c29007608880210d0e01dc2c885990672186c9eb880f11724d641bd96b5003a28340d98a6d0c12459a00ec0210d0e01dc175837b003a167c15985910b32186c9ad83f107660e9432d975b0216384436286b286734d6c08880210d0e01dc00b85910b32003c4d589b10c3602749eb89bd101e22e4304935906ee5bba137c5bb07fd097e08582f0822317e401084dd022227243e5825f0442269c137856d0a5a5e9c29789c484df137408889c904be08840f893d7117201dc010880f135e26ac47788f510c22464969893f265e274a12fc111004213744e4825f2839044626e80210672203c13782270f960f9c0b28167022250721f3d41b044e0f9c525808b14090f9e561802084df13742c8800f061e09bc0108687002e0fc42cc83f315c60274516861b2a750ce601093d7044a5e1c057c64d1f6902ae21591dc80eb109c8334021867200840578075015601dc1f383f527ae1c0a1fac48b05c612341fa93d715210fd61fb827307e90fde9eb8a5687eb4f5c52b807707e60fdc57a939710ca207443e94cd160a13e438784ed1392057c112818c87cf22e41f382e513190f9e45c880f002e1664145807707e2003c1f982e512fa026c4ba874704e61cfc7d98fb7084e3ec219cc021015e005c0558599051601dc2c8899f0c360ce41f388b906f64d6c085970087cf01dc28093d716390ce65748021133e02ac549807500ee005c007809d139e18740b28339117257fc1128b1d031a13d42448819160e2be446b95aa867316442cc861b00ee0ddcbd9402181ee01d400b80ab001e026c0108a8315261d1c19c83e707be22e21f3c0f707aa0b9a19cd7ad101e349c5434021801e005c07b809b015e01d4055859905160ce40108faf04e6292c1f3880e8043003c00b80f70136166414580770b4600842c8873907ce)))) (q (q (ReplayFast.packedGroup 6 0x1f0c36a498b835608842884987822e12a24c0c0f9142908361068e2a92fb0884a96497b8e9214c447f88ef286d1e963d887a50e81190e06d8167010e10e4321414d8bd60532371d6b707b5003e00786e28dcb003c3724979801e5e2a3afc00f0ebd25d6007978882af003c0ab4973801e516a309c00f0c2525b600797728293003c0a44143801e050a4b4c00f280d259600796c08cff003c33f4963801e53a24afc00f29b12576007949092b7003c9874959801e4d7a4aac00f268d248e00789229283003c9764903801e4b6a473c00f24d5236e00792688047003c01145a9801e16a2283d143207d0b0612a824f04a20c5c87a40f9803e0b2448183df05d2141c07c82c1049e094412988db11ce09cc4aa825104a623f44ac48e786d60de400f88e7152a2a043e483d9111e2184a22848b1509240e4b6850691cf007c14f8a7f12d20eac0d983a513be2a2c4a08a808a0f03e4160801f0592094c17383a507be0ec436c850704e625ec53f89df053e032c824450781f2007c16482e707620f7c1d2824f04a2094c481895d11ce43cc815829f0a0d240e127825104a62554128825312b623f615d82bf208103e6160801f0592095412888db12064d144b982e701f2005400689630136257a07cc01f14ca096407c8a7f053e259207cc01f12f603640d983a707522a2c4ef8a9911fa087406581ab0a7201b407c94ea92e7240c4b6c8db021623f24aad02b12da43fa481c3df003e0b2417486a912a9236e00f82c912060f7c46d4903803e0b2448195a692c7007c139896292af13cc38e49038216093c2c985a104a236dcb8042c18b2616844818db712e6042c4ab82c111f925ce4ab82c11206007c1648015001a025c17586a111fb257c47e4971a05625b615e90f292af240c00f82c912ae3aba4b4ca7f075a2a624b3c1150d623c524b2c24f04a6440a4abc3df12ae240c4ae88fc92c7093c12890f692af240c4ae801f05920054006895705ce025c1ef895f849e094412996eb0576257c14796fc92bf094c7de4957920625744ab810b0c39257600f82c90b421a84b74979e92b7093c12996e692b3094412987b892af0944129828f2dc61ee68ae82b9208d0b0600f82c907be0b9c00f82c907be1ee416082e88f73003c00f82c907be0ba42d282550b2609442ac838707720f0c38887b906ce084c6df49039206255600f82c907be0ba4127825104a625547cb86a52d95255600f82c907be53f24a0c21f0a7251bc15e8f8492570894b96490384a20054127800d2a3e5c0247ec24f04a63eaa473c25104a6235c15c91590522468a46bd043052241ba461c20b25ed20661108818917b1f74b8148b98f8a5a02459c227275917963ad96ba8b87170c2f248ab8f9244fa081c1250205222e2df8edc91030dbc8c74875845a3a2a437c7cf2e7903ae00782c9003e03aa41ac3c92639207e3de9626903708849a648198f8251c2407c52f2c9d058e12681628ff71f0cb3447f78436578a3bcc42b1f511dde14a92ba8ee71f24ac242c18582093c12882531dee1aa408597048583007c160829f0ee612341d783b5153a4f5c5544773876a1cba160c3b5003e0b2417383b5075e123424583b70ee61ddc00f824f04a2094c12c90f304e60b023bbc01f15522b14579944510c62184442888f07b20f5c3c98c8c8583122c1da8255002a093c128859b04a60b045408ab9238e109455e9107080e2ad23b9c01f14ee29a43108a6e8ea34e4400f47478ea214fc3a3475193e214c44fa47478a722c323a2c89707ad1cd6a9283448e5f007c16482e68e4706f42a593a68e030954128837124c11b6612a82512c651b1614f8a128a0f278c065897e89f31f042ba44959dee18721bdc98b010a26ea0a0c01f05924a9a00fc4f90a0e0504562801f05c20dec16f849482831b1427c850704a2007c0a082e314521aa400a824f04a6003404d8f968d8b13e42838251003e05041718a290d521a9400a824f001a026cb65414189f2007c1bd850715e62c6c33381410a0e13e43268b1a8a0f4f5c36c801f0d8a0b7c08582e31596164c2d0865d0c9a141a36cc01f0d8a039c739866505be0b8c5178a15045a02ba362c6d912de08ac36293d514291b6600f837b04aa094436286d927ae260c55c89b7045602149608809103a06340b281671502471c55e46d98d8a1b642fb86a927ae007c1bd898315722adc56546d98e021b1412a824f04a21b64b80837927ae29a44c1819d0e723e4c0448ab48e0726a49a28a0e8e031b1400f837b27ae260c55c8acf275223d433180cf29a11a4e30386928db30054006809a84c3093c12882608d8b007c1bd84f92e351ace06d93f28d37056c0f5467da2d24814148912e8cb3414c15d903a8c3b093c12984728c33022404589668c2b132c1a0401d8c0e007227cc01f06f613e4300c5a10036112c2c9800d24f21a946e645f9ae2a3dac7b445a3841e0b722bfc4fb029e0e1a27cc4f906f6124a285c0db28a113e62d0837b0036112c17184f88a0f093c2c982510b365b2cb75873f0c3113e62d085930cba0034283437b81e61a0c739401f803e0dec17684f914aa16842c9865d00360034244844b0a0f49e46e644f9803e4f5c522437b803e29141bd8973045213e49ea8a5489f31a941bd8973019e093c2c9801b0b42094c00686a9090e292493c966d0896) (ReplayFast.packedGroup 6 0x39843fc889d114a200c44f87ed0ea237c4213804d09a24c4438f957c8ea3028c21389771cc200d43628117048e0fbc028829501221f9c077c0bf1c79028e268830f0ace15a4051899901de134c7e281cd11d6265402685db131e24dc2168093113a227c0c0926f0fda3834ac583df068654422edc5a10986015a051c9770d8a0fbc2d080571d361d1c73d85db1c86134c7e2811711d6370430e8293012a00a4051889d126e0aa62618e76814709243f380a3009a092493788390fce400c3a882a905923a5496f8e68933325dc72983171e5d26564bb8df1062e36f24c7c9771e320c5c72840938056530c971802b009e0a3c049498383021c7c1c144d192ee3bd42688e71062e174e4bf8e4c89a3260c18785d309a209a473844d189a225dc77a85650b42015c2b183172ac23932268c4d11dd2168402b878f1de6118470744d192ee3bd418784d1062e205473844d18b42015c2688e4c8ba716344c785cd0ba615942b4844724a9263e4bb8ef50b42015c73883171c9a07a44c784d10ba9169e4cc83150b4e25dc77a45a7933204ac17985a100ae26544cc85a7062a0bcc1878815285a3c6471e84610da5266617985a100ae25fc7268991132b13143274991aeee510a4c7c5a100ae158c2b28e5a931737c478c84291e5d260e18780a09303001c144497f8b42131c02b49778b42131402b496f862a4d9a4b5c96b006e00b46de496b9ca200a46e84961876a0bc24aec5e90c350cde19b926692a710ac2138dd0914f56246c647f583461e4a362c5650ace193ca7b86c51cb11e4e2b185670e7e140a3a3c6af0d621d1c74247518c4e18a4740956f1cd11d1eab18e6c8e5f0c549b147098c0a18246124703a9f20dfa380c58f09611bf6319979e8de7393439f94428dcf004404d46d989fe187a369cee1062a3d92362cf4b062e3a12327c64f1cc2390c1898e4a8c9f229c77183111d3519162ce858f0cb917862588f028b4316842b18569091d025602780510129168635285690aca168422385e08c8733a436b8ce68b431a942d0461d8b5e16cc74d46199e06558c76b460199f614ec68045a18b4217862f08e3708b23cea2f0c46308ae38822d0c58d0aca15a422485a10b4b002493c45a18b423c4c2318e148b43117422f8e368b270d941b3836b061515c61118642892b145477244439db239ba204c7092c590dee3518442867359e418b90c685eb409c18b903c8367428c15c91be812f1bcc37385a880df03b4078895c802b03e400a401b8ca608acaf64015802a003419c801b012e01bc24a401b8036282400f82c905ea006c5048339146a25bc00f8253019606cc1d2837514260a7c82443398036282400f82c907660b9a17ac9d507620b9a0d9c1cb0ed228541df946f03662892127d74106cd01be037861906f501be4b78a19010e26a200dc24f01f2006c00f872f07be0e9c362806e849f03e400d801f05920954127896f13aa0b9c06582c187be09168189073062641620a0c317217d04de15e9156825f03e412a82510e0501be12a824f04a646348818313234d006e3a8830f0e5e03e400d896f002a0034352809b1432187404384ff1351006e07c801f12de036400d85a50b261bf41d483b5142627540d48487043a032ca01853d0811006e0a0801f025e0364122806f00360b0417a813713ce1f3ca1441378456007c09b80cb2876198c47a8895290a493c5688a9d0eba59f217acaf315522b140d9899116190b06097824500de006c00f82c1155227d406581b307520874a1d8b0d1646201c0d587470ae10b06037812f048a08ac16089e303660ea44f889ff0ca652ba160c22b003e04dc065943b100a201c33188c1105223d4a4282c115462ac45529449086a14f43ad8dc3034e0ce2160c1b307522c5a09bc22b003e032c9c9943a825f0914037801b003e0f2c4b5898f12a626644bf82210ac2038433781b3132a06ac29982f507520e944d18977290a1f04a578749260e51e4477898b2b3a193c32288ff0da60b042208137025e17843fa42f5a696260a122c24500de006c00f896b131e266411081a9053e5114434886311ee2214a1287930ae90916037801b003e091457989f5053e08740659445282250ea122c24501f22872122c245003d01be00d801f0b420e9c1da806f13462ac457e8b23048b0a7c06797a280df16841d883a70036007c1e58255048a0944300898115e625845548a770cde0a7ca228863110a592417a8a8f238e1b643808b03138e01bc58f4981874e260407c8a12930308ac9e74601803e263c4cc897f0f821d2c14f944510d2218c47b8885284a07b42ba45a18036007c2d0860127ae2c8c57983af15520a7ca869445086a218c2a6888516d62c32300c01f15722b441d78a9d053e5434a22843510c615344428b6b1581168620493ff1301102607c8a288037006c3008409165626744fc89ab155a033410e85a1003d26ae10e801f03662c440d5853901965012204c601133a006c4fc821d15ee007c16480cb287620144309445053e102455645a1a87658eca65401b8036168422589ab076a3bdc6e68593001a49e24d5c01f0592180417649a780ce43124d2c5392e9126863e593e6933f0334994499b8a7615ca4cbc0cb0585264e4b981ea9323036c11480cf285210dc07f8797289a2012057c667015d263607880228dab)) (q (ReplayFast.packedGroup 6 0x1842362c0b701dd1b06388962a8d77087c7cc464f8c9a194c6cb462d8896112431c85268c4f03bc4b986108c3b17044919744809b01344d3414d809a05321bdc04d06f511de026847687ef01341fb4619809a5dea308c04d2b2117be026862c8bc30134aea45db809a3c1a2ebc04d0e75174e0268ede8b4f01347a945a1809a55522c9c04d1bcd16160268eb4828701340a14569809a1b022b3c04d0d75159602685ee8ac7013489944d3809a4d02268c04d2961110602690c2882f01346df4413809a1b1a16dc04d2935048e026812285530134a2b428f809a0b6a10cc04d125d08160269322839b01344a4413f809a250209ec04d0ec504ee026928c8237013408d4139809a1eea077c04d0431037e02686c12b0d030e65c8c6d197e32747528cbc812b01344d3842081271aa4bb7404d8b0a013202bc5970b1e186a026c1390b42015c02682a9027201346e081cd0126025438f873f0e7223ac74d842d0e8e5bfa04ac139009a37046fe809511d6134c73d842912fe390c04985a100ae158c2b384c509663a6c74285bb0bae4dba04ac97f1c860fe4013813e809b07340498441012a01342b2897f0276104c026897f07d200ac12380930b42015c269820500a212cca6180df113a229415f828f102e04f407784d11e8e030cac1413d9c8a105c72f413b87d200ac12380930b42015c2b18567085a10a428188eb096606042698f211ca6045c09d813d00f2204c06387f08acb02542208565085a10a447584d31c3515960e68441012a25fc6fb9541009a16fc04985630ace175c99b404d8056024c38f873f11d6013414a842d2881025604a85db12fe394204ac4410056091c04985a100ae15942b485931f96176c70a8eff07da029c2598f03022e169c47580950e69169e2d080570f1e0ae437e8ec08b27168402b84c31c2a0afc78944d181264a747a344418b42015c22084c31ba111066dd845508c237747e78dec866f10b419b413f8126168402b85630aca39dc2d884c5096624dc74d8e85114a22843a38117102e243c36f956b027d105e2f4934e81df170439f80ee842700aca2042058b42015c15c82bf1d8a3cac31994d6839b081410985d3025606946e585a100ae13140e6441391d60cde14a80de852316ec4b741cd9dea024c2d080570f4e158c2b387b30966131c2818eed1c9a130c38f87410d5e3ba426996df08523baa09cc97702721e9c3d982910e8207342b185670a050a462d080570ad21aa4a464217864a02820e6c1390b42015c263932c82730cdca16813912ee0cc440a896b1e265ddc47585ad0272568c2b385650ad20cc440a8e151e324fa472b858b0b1a163c00380090016113c77f80a70c4e17842b48567084a3bec1f781170d5e0fc4753828905a23aca09cd77711d616c4ad180930b42015c26284b3039a36ecaa08e3d1c4e10b499b8181066204e20e6d777285a23ac14888a5102e085c21a956f2eee23aca1683e90b42015c26284b30522227420980951142243c45288170b62568c01b81cd0126045c09f80a50396288419896f907be1da41e14413809a37c46f08ded1b8e1abca994291926e0a4210bd7772b4623aca1681cd042e0a462308dec842f0cc449b8037022e0fa404a889d014a024c09e8181027e072c2d08057098a04e479f8ed3014e0f7c3f3955d049a3b8a09cc42d01261abc09c96de839b0cc42d0805709661314bbb88eb2b46024c7a58de1126e2274937886d07be4fa472b87030b16001c1a18e0d299207347198eda82731c7c94440ef8d42185c32e40a39a1e101c686409381260c3c9f784d101264fa405184d10126162c97580071cad028e26880932ba2024c209858b0272134419b899112ee169c72b8007014638cc14486d31c160b4415e8eba8147024c2e388eb09a2163c2b285671cae002c25880ef0ad21634004844f066e25ac0e6824905220a4c0518953085a3bea051c0930b8e073426883371322045c2b485650b1a395c004844f0b5625dc051821685230a442688093066e26444bb8df11bae37b46e88ddd0d5e189c0d642178126134472b800b07be171c475804d0b1e16ac18787b7042e084c3d986110c1e1c7c343838706fe0ba42c9836707220b72051c907121a1fa446688a307fe3bec78c8eff257a028cbcc40ef81de3c82209c4d127d2024a148c3e907d63bea09cc4d110fe024a077c5a701de10ac18784d101260cdc4c880290bee159c2b288150c321fe444e88a5113e49bc40187ed027207349f48e570b16163c003800b1c6612c476d413985262a7c25e950b0686260a077c5670aca3724a7b8de081471fa412484170882104a049c5a100ae131c4bb84d10b42015c05180931c8603bc38f873f11d61874154804d0b42015c2b487f9084e227c3f6860d0d0e5232077c97701263a6c05184d10b42015c2b185670a06130c0c081a312d639dc6e085bb00a210a41ff88a51006023c07b955a8127028c4bb864f09a20c3c077831728861bcc3fa85db132a263c21487930302024c09c8e4481df168402b84c312ee398401a86c5022e091c051840507de193c268898f0b7e0a4439f87f5132a262c02883ff113a1f9c36480ef1d2d1b264bb84d1061e0a3c09c8eb6852325dc4c78e610146193c268830f11d61fe444e88a510061d446f881a313320a4436481cc933325dc4c788eb0146) (q (ReplayFast.packedGroup 6 0x140c0be871b2bf204e42f9809d1c1212acba396431271012632880488ffb58bc27b8c7f27a63222328c65107a228841cb8a228de70f440be871b01de0e8409c465187a20ac42d3863b12b101261e8804902a205d41cb85a6811b31fc64495af175901261e880490a0605f437992a280930f442d3817d0a05010e08686ab05ca1aa4083810b05c6123424580f7008618541c2837f0092098cb82808c84c70a1caa48284811b055492884732dda05540c084f3011a552c3d9408d861e10ac02896e5011a19443ff87fd063a204c41e8263215e22b488e404986fe384402483cf14725c141438a1b0736081251cc3ab0cb22952024ce1108e600b4375838503020dfc51c97050be60a1437d8049011f3ae40474a399c220ccc51c81290cb2117cb874a398ba6196452a81bd0185196651c8f6d08c210b432c4a399f9210b4b724615adce185415e97368c2b40c415d904880870434355869d05ca1aa4083810b05c61234245811d00860dfc221861514b629142d283cf14720dfc26584c3121a27840688c25172e305c6108c112b8e304a021c10d0d561a7417286a9020e042c171848d0916010a52acca9197e59ec60c4615823a4952221d7010886185473e83a11435010e04a8043070a295452d8a4514720f3c2d2c2b1055e16342d24a39944228e409c4a458b1616545224a399472296252dc59d0b1e291252ac385066a0ccc51086fb14aa296c7418a5d929604a423096ca94b7296c2ca8a4b0ba5296e510813914b20e5c2e94a598562169c2ce8a5782ee1c7252aca55195232fcaf787908c2b5c042218614812b288452783cf029a293c1cb80948df71e544cc82bf13dd185610282868087047492a86150012010c157839109920d0230ad2790b1a1becad4861494ab32a466293ff197d294e0be871b06020d9a528c2810045293e15882af0b2a59da526c77f0c5e1982387c70f02fd206e0d4881a949702dcad84a499682021c60c4a4796ba021c66149e993d22e12156c2ad0722273c1b349e589e61c742b3c56713c92916b3f92788407080c10881a494670f0c51983be948702dc15a45c18b821972520cca30e9633a251fc7c50e5528f67ae8ec31f2656dc7ae8ec308523e4a51dcd63188a203e4078d6094730e5c943871c945f1eac5174a37a3ca3f8421491f0936326c42d347138fa61c4c09c4a35925e4bc2519c31d074528c62a58802944318ec5104a2f8c7e273a516c0ef144f048440b4a258eca56ea4ddc0111375288e077895986aa04e2389c14d08461c4c4ac4a2187320ac20d0c1a1033a07aa50fcd691a161b5c6b346c18fba1b0250ec04d0845286e39d8284942f08c40f54a158f021d6c509d747127118b631689388f131e043c441cd8fa628443bf81cc942319e4164801f07a619543e986570efe283e4e78138941b1eac1ca8362940b0efc3f783b8940744c48898315214d28066608cc51986320460c9385197d27be4f790f9085a5b3a4ffc04d083d0e0e198838293fb155c25993b693f732a46629639197d27e60f1893893ef1934a9549c3a25e270c86749f58e220db429549f38fa213424c1d27504d2001c4c149f1840a0a2a4f7d07520f610ac7b849ed86a604e24f4c9e916c927ae3de89a493d32d1c5c593131711279e6b1808717d527962b484d4801f003c3d249e38b2a26fa4f0d07120d2115c83647898f1204e24efc0d12d412776b4c90e893b7407c8138453204115e60f385790485276632994a493af089c9c649d3829a10824e8c9d121b23e3c21490e293a3274421684271f1527467c4842b21a1273e38c87150b51236e164801f07a60aac1cb88db01dd27264ba8528938f167418649c58c7204e24e1c3112389270604b8340937f167438e49bd9f0658ba4ddc01902fd176e07785db02fe048c26a49b789d2140a4dac397077126ce1cb80b72b2d26c61cb80ee935f13a40bf49ad8efe1e1c09c43818ba60e044d5c7330e7a04e24d4c4e5027104c6100820f026206924d3cf6f20ca10a4833475180ce1d424d1d5f90a05267623c92e0933348ccac78feb084e3fda207cfbf1332103c7e04999884e10a47e3499592da1d024c8c0d1019e2d1a0ccc193033203ba4c7d72b20dd262e38887409307162c14545f18be25eea4bfc5570ebe58c24bbc28b12e6239c077496f89e23e0a4b5c7ab0f421d022ffc1170bfd254e1179286929b172ca8d49498b9619724a0c4e7083d24be0ca819f01dd243611888eb837607aa474c7d1114b240c3c848a38ebe148a35bc6b7102121ce2de8035256d0bd617a90a2902f104c184480387761a6c1df444f8a42113a3d9c7b31006421c15c91b090070aec15f904c889f18e4227451f8a3e230a3fac3a105691fc63ad81c88f77041407747b7873603ba3d9d03522820af488347a7a21a40e415e91508f27070c0df80228ec7342c68d8cf11a0a4f2c68e475189d651b2287c0b90899058e100940e82a30f440ba80ee828b08c416d4131828a0544075412d846e039c07740538eaa0884b9a88ef11c2246c1f681ab0a1e23c4414888311e621f41e387c71cca380c1c7838d2a9a521c0538131025a058ca83894d11aa014c43994bb02311d1e07582dc8e7f0b44bcd473b80ca018407747358b5e38fa37ec02f03a64a72379c39d01dd1b4e2dd93728d930c54a6446c791d24c14137403b8076) (ReplayFast.packedGroup 6 0x3112533c59500220a224b4d66112d1299622991f494c704940774a619faa11847f04a5f88b647d252ec21f2d4e3fb43828c9494b7325c6748c8919ce5af46514a598a0e118c22d9144928b1f0c4a247258f7a1b5c3924a558dee25523ddc53b0f75293e5278f7508a63df2527c46108aa4002522d6310aad1eee3e093872ca5014e2998052821304243dd4a3b844a591a456c287115a0a1251cc341075a0c32224c0b9089128b639d8288828b0f0c0a283ba94271d6c09c49f98e2237124ebc7c907b11b9633a86e493470544ae593449303140c38d964285cb25cc17247a5a0e6118c90140978ce619d404b87a4928359ac4a0496d84e20a1c102c2ef0409250699889549097474c42548d78aaa07aa438c14d1439212eac694d308391ff62ca84228ad34b844fc420d827215a424a820c8f73458c1498fd48d43081c05e88e68caf14bc29e8c1e891b14ec24646558cae195435186a112da26543bd837a8a33146426a47678a2a1d9a3c9cc191762331464095e5197d1d8e7ee91ff052a44aa38bc1651255174666e8537184112362a08c2080871a94021448b806e405a221c7170be90fc646b90308747466c83282b922450e861e780ee873b1bb4bb442a5854a4cf2196c7b921fd0c061df83c306020e8a195c2bb057e414a04ec09d0a050b963c983be85c709a493a858b1301083631c8766825318ec1584103a176465c8d68291237d028e8f29065057a466a047c3eb07e101267b78f9b057e3f82021c08f05c61aa402180490e221f64246848b0216041c172869d021a13440519303025209a493a858b0b1a174400380090e82108422583730ca224e42968743142a040c5f38d6313ae35a2081d3d702065b44a178d9282530db44b5832d0251028e3ec84d1014608341e896ed2e0a185439c834b06a203bc1cd83b903c206f40f1876304b21e9c28384632d2d028e3ec84d1041a1c4419e84cb06560ee41dd80a30f023b340f5432b882e0e6c1e184c303d5028e264871107720eec3c090ef06ce09c42f984f1014508361b686f512d504a61b686f52955023e02480430fb20b8c34e8a2109a101261728049011e09a493a848b0012163422593030e064952024c08f06620122081d34b0ca6364a024c08f00861f6424582e5021a012437a930324aa08342f2820d064a1ff451292e1077d023e047810305ca1c0c30a4103811e010c3ec848d09160a7408586a905c60b9434e810d0252040c2218a2106fa06744d583cf1d06169452e4129811e042c354810d0d3a0b9408382e300861f64245884b079e04a41be85d3074226aa094c84b073a110c19586fb099613248d4962f02510e761e7839d1459212e52785a50df504a66428c7b18d2249c641408f80861f64246848b011e04a4171810b0d520b9434e84732dda5c14143828504c6165400882710e1a112c1778139226a0a54b728653142a284a310d03b057a443a094c08f00861f64246848b053a0474171810b0d520b9434e810d0206110c3998a2102720f3c74185a52d9644d419982bf0251040e6548cbf1972188463640c3855e26ec2d3408f80861f64246848b011e0b8c08581070d520b9434e810d08e60cf413184cb0dea5c1408180c308561ecc278954a81875b940618e2d1d1a0ae476440c386f226ac26186530cb20edc3ad80c32e8e034484687ff88ae4262081c3410e8225ac8d487b50e16159408187b301de10ac09096e50b420eb4329865999d24f5c65b433d8cb23842047c0430fb2122c171810b0d521a74086808e8657293c1e7831f074215941fb89ab23510c7e026894101dd02564b591a90ac9023e51080950df6169426586f5079e0e444d5834080ef002c0bf4043891a122c171810b020e1aa4172869d0d560434021930300ee023c1349275254a162c2c6858f000e002421082890896194418f8151127214b40d395cb03c60ee45128a3b27ae364462987c928c90c7e1c389a2811f0f44981810d02160c7c42585030e3604e404785f30ffd023e38d817d011d0c7e93f832b254621c2047c365063e471a03bc0430d560b94245808f00ee0cf4198837e946337e4a97826a9427364c9eb8d68915b162c743433da6060cf413492750b1a00242259254867b4c0c086810b067a07f492a820d0ffb0cfc19285e5144a28c41df465193de103c15e899880ef023c02193030d560b94246848b00ee4954328826924ea1634004844a8ca34c0c92a820d0ca20c945124651a60649541068503067a4c0c19f85e5092a4b941df420d888e545c22440c3972e305cad78c20811f010c171848b254a0cc4024c11d26064952021c10d0d561a74172810702161234245804307a219445098151009217cc10688ad0b25012608580f70916123417181070d520b9434e86ab021a010c0248651142605440ce925106d605d40c084f3011e132426180c30bc20e6c3c8938281870dac1e88ecd01865c1413883530272028c1dc92e12cae1d8c12c85070f4e1164231914881471eccb1783bb0eb6028c9eb8cf31a5e349421b882481871ff41dc96570185023e23987b300a21bac70886fb011d284e1e883870a0605f438d81391472284cb214a398a061c6c1c387ff142717ccb7847ff813a38242558a128ca319440a89757099605543ff81c3038e11244acc4c7127122b63d585648fff053c1dc465187a2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a1c1ff92551f9a02ac4c88b22932b0ba40cc479385ce1a7416e4445888a273a36fc6530dbd1b9611d97568da334dc65646c581661b12098c13105b919d608f85848ce7108c50e8011039119564cc89ef08c61184bd24579879e536c2234557883a107c2ca8df282270afc3ca400f8d4a003a055c0ab02261b42007c00f0aee16c21ffd70115e6155a09ec6f92569025e4cc840f05761e52007c0970d521e4c3ec8043002a003c930840b0e2205e43a0956d027a0e5437284d0801f1a9400780970d521e4c3ec804324aa16c41ff833f04d20ba493a91a90b1a001c004800b1d42112c0bf847d01dd0ffe1f18578801f1a94354879307fe1f640078043002a0ba432a85d5132a495431e86148cab1df41fb43ff8d525c041ff82e124aa5e6c30a449185d21952007c043002a19cc33a800e812f1aa43c987d913f21aa43c98dd3012d09f6357827c8187331465f87bb1939025e35287930d52030c62c8043002a025c3ec82e7191a12442f28aef23564952646c0c30d521ee41ffcc8d0cb1030e35283e3074a1e4c17086a900861f643438c932352030c30a95990922028c3dc92552d3611e432883fe9927010c00a8097067e0fdc5108614991b5bb432995da98b31bd43c94c3b810e2eba609c4f10ace51da5b5c47912712b2e5a793d716b102ae8f180ab1fa91e4e3528acb0d522dac3c98acb0d52263c02192550b622cac2a591aa8f272b2c354879316d7263c0518b6b057a48142168fe096d7468c2168fbc95971aa45658af98f725bb2565c6a900860b843c985571826033c5a8479395e61a9435497010d3a1e4c16482e115f25bb44c782bf2bb91e4e30a850305d20b9c58283e316d626dc27280b30b4e2b2c1d483a70f26263c51b82bf2249304e5d88cbf16a2330c636962328d24ea25b5c2e107c62c144db89b08d43083c3504b2f8402055c0f54b2d816a03ba2d8c5b1165a117c2309200965b41c422e906c9657033c0688b4927ae2d12594c48d21352b6e3298f7c94cb1d741dc4557ade62b6a0e2ca650aae27f40e282ae94cb27f40948a448c1f2ca4307845d14c92ca68f2920108a247da3ddc6530e961eea592d6c323c92c8eb4d83ff20c92c868f18fd5052a448a58ec6e90dee16a256dcfe122d20a4c902460fa3c2115c8ef45b1a3ca4784231906487ff16c456d83ff113e1fb430785df163a410a58fd1c122460c4c8f34ae380262b8a58ec46122d12c6e244848705e12c665a880cb18312c5e3298bbe962b54641d292a495e70b8457992a4962733043258cc4962308145164b0fad2241ba57cd07123ca48148b48af91fc12c363a884849617010c2484b099f4a44ac232c2b908c92c1e14082e6960b0f9451081389607179c50e44038b96100a580cf6f20de0a548184a618d064a0407997608f735a6c56787b914c2118457fc29322d12bf6319894895f703440678b4095f3033caa14af78d9a5d9a57ac68315dd2b2e1708aca95e70b841d2951895e3145497f4aef81e60b72533c2d105ce0e941588a67055d2bb62e6953895d70b448254ae98272053438e4ae38022072439d4add939e0d822dbd36905a252ca09bd03f026e44422d8c5b10b6e481256dc02d006e3e1a56ccbf30c0e2fd2569d0cd23c6481c14891c2927b479c864893d23812b4686790b9057a4072567d06f1ede0a4c8214acd82420c32370c2f10dc20b9a565c3a5055d2b263c5865e8dc3041c16e46db8dc2160436d4ac58c961efc4d24ac1875231f231bc2d50c6d2afe3298d3a85d30f341744abd8c961a3a55dc6692d992ae67ee876f1fc12ade9eb8c7e956b04841854a8f8a7643f2174c3d305cf0ba4173449f893e2a3c188831723312ace6b386071ac92ac6a5b8ce6954b2a942114aaf9ad2358c2988d60955b428ca4f903c95570e641dd42e980860ba2554c34d072603ba553c2ab11cd2a9697f814c9547034416241e783ce078c0774a2f8f6228ba549c58b26d9298e01b93708243048453147838f06197a313c25106a2189a3dacc932bbe330a3d4c7b50f521d024eec1bd13b92a3e880911085ff496417f8a9308a241a253cca79151d27762a58a1693b74334896831123851dee4ed89dd08b61184869465b8b9217bc3bd865a888f18d42234aa198fe2a769eb8c88953734749eb8d0a87435a5435f8125824a04841d08306953313dc54c8c810c0e347a54cc60b2ec92a5e31a844c94271f443a049c58fae284a31ac6351389062e099818a8c7318d431c89aa903f24b4488881e952b27cc1be4a93a4b241922fac0390be92a4629e8c5894f3182c53c8d74951f29e46594a8d8f3650ba545c7d113292a2654285c0941f0f445074a878e324fda542c5950b1a186a245c033091517d60188035203d04fe3f785f5027d2a0e6308609184128ce3d687ef14652a062bb809c94ff4f5c60b4a7d8e1231943058c2294f7308c6768ce51032329253cc6090c0a32d23c1c5c90f0617bc32e4a77a5fe081253ac7c92c9529ce3f789ac94e31f0c3594a6f8b623c341ff4a2783364df2109c29504251b5629a86d48aff056c2bf405587d601520a1c22f028508461088a268e6b00dc39a46c7806e1b1a096c3d30259081613882048fd709243f5484585262112180d65b060129b640688508dcf002437348d38352521a08cd41711a60462535cd730f8235e2534cbe70266) (ReplayFast.packedGroup 6 0x2de05b814f13ba130c27984fd09fe06841ef82092606010c2478197046e197448689bd137e292c3fe858d2a6126fe6e4832a921b010c0d08209091e19741ef8dc903724c0c0cb8237121a001c3fe89bf2dd91ff610582091362292c8d587fd250124361ef93030086123c48692790b1a0ad4b768043137f26fc57a82e685eb0ae415d82f49aeb10740724c63803e0b2417349bf881a26fc19593d714f12ac62d691530b6a45522d6c5b30b5e16b48ab49cfa486452418991d4816f067405b4761939e4262291d4db262a0ad43b0852293af31542a08d9688cb3e9423287a6816f0f7c05b49bd95624f5c55940b7937a02dc38183d1032e08dc08380ef008613fc0d184fd09e6123c32e88150c3e12d426183b929b60e5c6ba93d7188e2acc63189cfa29e0afc9244817adda205c4dfcce7196233944eb8605284d26f60218fd3020e02dc0d1819709fe13f427984c9137919762e5865d1d5237a4bbc8631000e524a4dec815046e0ba4077810f06de2a84b7682e707720e4c1cb89bd2871205eb9293d7195a32d453c96aa816f065c27f84fd09e602dc08380432ede0dac1ba823705d203bc20c82e705d24c0c2479739139e2bd44df83bf1bba172c40b4ddd9aea4f5c1958ab394f22aca6bac32b156329746ee8d7494bb182c3038d8e937f02e418e83ad073628941f08205027226fc2264419adda106452e96932e5d02de1ba84b5098602dc07382e6816f065c11b825305d203bc1cb8a4b016e4c542ca858d11460724005927888335bb452e972527ae29e420c8cb494bb339c6108cb119ca181452e4621a7ae2ac2195d6e5065618826f1c64f0c1636c26f0c65315450cae19596e492fb19a44be4ddf825a0b9a6eec6091b21375e10f80ae992b05441bf4c478ad614f462344198aea5aac4798c95125a10624f1c1b924ae278c54b4dd399ca19246744dd18576415a298cb7916f614c45bf4517824e072428b84d48b47165414194d3056a168a6e5cfa30bf2118cb654dbf9fd63f9422d8f70902f37a43228ea90e3a26b21e7c3cf102d34be35881ac8b5317bc2d44c63a1323de414a903898bf1a94ac94b3196622e6a62ecdbf1a212e562468dcb184d2e466978c5f18c614d462e4b8f97222e3c29a8b949b9714f46744b918a7614bc5c84c47989214bc6234d2f8a7a34ba6e4c6a91fa527161e689c4889f02e42274b278a5a24e24f2c01500862c9a4bdc7a313c925de12889768f5315744bd40958f520252518c479146128563bf8a14855b094c1564967862a259a0d6c3eb035918de31b81389b8f05640a580229b8b18cc9b244eb89d603ba6e1c0cf16852cb62878b2d1e112c8659087629aeb36b49eb8d749b835c1c44e4dbf84562d8a590cb2108be2c026dec22b2ca936ee09083049a5f150469740bd837202f26dbc0090899017602e83f2847708ec09045eda4be4a042f64db3ab9607aa445c57b0fc916f62de888b227a16bc89c4da7869e0e5409c43cf879e0c124ffcead13fd0f861f087e49b372b8c1444d79988a14dc6b04d3d89de51da697c5371b4d125624a92fe81eb018c07a4d278f364e22692c2210ae9344e3e286908e4f1f1c3934cf385020dfa51fc02d006e3e024c6c49502710ade15b8e0c90971b2c6898bd52e2634a2365c6050d1e559451f439f87a21074425856523a6107c2cb8063073d0d361a6834f073e230c07745edab1a0a142f6806109091a16342813881db03b44c645a1824216822e8c6570ba10c8625c83210d95093e127837e99e319a43338c6e8d0b08143424c93998232a4ba78cb8873f03bc1cf8ab491cf239c1b34189a84e06222dec88b0b7a16cc9124a7794ee0a22646c4f5083d3166b399610964752d46764a1d943a4f7a57cc6070d1d2bbe90e909908aa48ea159cc97177233946588165056514960de852492eb1d6c947935d0a4625d4104950100d5049e093972688db22ec2364a93819a03f250ed3b30d1d143e318850e824b049418449f986d64e624e7caf524be4a022d4c14d0b51263e0a79320927b1154230923e82870a040ba814326411fc614382050eba09c41778287050a286c102801100261fc246bd3011fd6118c7b847f5816e1fd23dcc00b003255d413543ff8ca63312007c3ff09fe003a1ffc7b9001e053c1ff87b9001e08bc0fe88d687ff003c3dc814f001e0ffc3dc8203045e07f40b1928726421aa40558fcd143a3a44307800f0f724c840b8822f07fe080c0fe8163250e1aa40558a1d0b2e5d5c4e7830915263a44aed81730302152c4fc898f077611841c48fd5004e24f24fcc7e1074e2a924e7c00f07fe1ee4101822f03fa058c94386a90156287474893211f9a183c00787b907fe08bc3549321040607f40b19287015605cc2a583ab0d562a921ffc7b9001e053c1ff800f0f7208bc0fe81ea87ff1a941ff86a90aee2be21ffc7b907620b8435483ff13f11ee63dc86a9008602ac35285b11c2e49523dcc7b9139e2bba579cc17019a2d3a577c6a50b6215dcb7647b98d521a943dc49cf939e1aa417083b307fe1a942d889f98aee010c4fc43ffae024fbc1ff49cf8d4a273a4fdd08d08a641ea4fccb51197e330c09a8c6c939f273c1738aef0b6219e4354800f0aee131c0b1925505ba27e44fd4aef8d521ee24fccea30155273e2d884c70d52003c11c83cd02c607f494381a50086)) (q (ReplayFast.packedGroup 6 0x13bcaa545ab816e010c6858bd11a3e34642d0c225015d158e05b804313b1148683a920b08b64842286d5f308b2452224bcab506cd0246b708090888b1e1c32f44238c6a143220cc445145d0fd667982e6860b348c3248d1e833326f40cc96ec85fb0d7c5438d1485df010c51986e084c305342114251aeae07f450d4237949e36fa108cd8d0c0e362a0d0caef2d3e0bf20cec485028f02e40a388c2825b1cf43998485135602e4096419994f226f4310419794fa306462b860718a9064e60c8cb91982375c6544171892e217c162406984a201a40114163a01a454491787772491055613882ef2eae07f42b141478a421132097c7870efe26b416c8684825b148454b40e598a64f5c62240e385b227b205bc10b008613fc30f84ff09fa0394071814f13ba08dc27981cb016e0604021812d034a058c101817321de155426284b3291a4aac09783ab064a0ec4397888b2e722a9424291ab0ca104be134858b0b56108c055864f23ca433c1fa91fc825b039419880e501c6053c4ee84f3016e49d4a358269000e0024005858b0b1a163c21184b109aa11341ef804305ce4a04a4640e581ca010c36c40e581c6053c097888102ea0f4405b804709e60b9c16480e7025a007c2f081b912e60a040728411133a565c0f38938825f13fc27e80e3029e277411b84f3016e010c07b812f034a080c0b8817321de14b42aa84c50b7a051c1d382df07620f945528305050a5c0452d8a3d19162a640a9c64d2739051e071814f046e04bc0d284fd0086123c87784c50aaa080c0b184ff0fca051c1d583412e7216820a3c0e3029e08dc09781a509fa010c24790ef098a155427f84f3016e1f940b181a5008e060417397390776084446d872f0822103a097c197016e038c0a78047046e041c0a38011025d051e1ef82e905ce03bc164801f12e504be1ef84fd0086123c0718197020e178427f80b7029e011c4ee84f30e06010c17482e72e7211040a385ed025e278a0a3c01300861d1c07282b50b3a18ec574812f876e222a081c36f268a4ff436189a281c7042c27e812f033a02dc11b804309e613fc08180e32692080cbab81710cbe37a4322848f25561e2c3c3877f0e3a135409c84b108f614a2071c04309fe187c279812f016e08dc0aa8153028e54f40c9865b025a0f340cc89ff01c6257c96f8261081e2862081c12f016e08dc17481030326131c25c81991d5a038c3164103846e067402184ff0c3e02dc0c093492eae05cc20c82df050a19ec1d983a503420cfc1928b1524aa28c43f98acf0ca203443278c29187a0a7c08147f38c3e1944339467b833a08dcbab841907ca010c24782e909fe13cc05b81a128d649d413480090b16163c38e867b08f6263454b467b833a02dc92a41a1833a08dcbab934902e6106416f8285008613fc30f84f3016e5c040d08fcd2f36103c33941a1833a4d2420c82df008613fc30f80b7008e123c0b182e9025e1fcc24287ad0cf6068426289388343011c0d0896505620ea452289388fe71d44ae6847f0b362c144b24419816e067427984ff046e5d5c021861f083226f4b4d47958b1609a2397c61f2dda26f4569465b8326377a0dfc4731c2210a43d9412f89fa042c0ce81fd02aa54f40ce81fd098e13fc27981530972051c1058209040e02dc11b8043025e0b7cbb689b1037e197c6f483770752196c2078b210ce731b460c8cc112fa32fa32dc20b040e3e0c4ba8672837f123c2378b6b038504be27f80430c3e06740fe84c709fe13cc0a981550412081c05b8181025e010c5908418825f0d0c09781bf05cd103e3ca840f057227ba0cec10b03390b9617289fb0b3324f422d92148387384419584730f66370449b419d833a070a208cf8305ba2bd4b4741df8b761fca0e1c1df0662070a186c30d20f6427c22e9098861b0c34911845f24910c36231846124390b9693d893d213d077e1ef81c324ea001c27982690b16108c004858d032e13f402183b9137e039c09681c70ffa123a0e1c3df18c6070c1ba80432ede0dac0cb84ff09fa13cc05b82e7025a123cb9c82e900860cd418e81df0c8a37a432f871d14e5077e20c89bd05d237745758a4b072e5b2c2fc85950b3a0efc38e87690f123e8c15f913922aa42bc88e84110e5d01ae03582e483870f7c0cb80b7008e1c0c17380e7025a06fe1dc8397037e070c1c98a51287104c63d587a10cb5030e14094d31ae902de11b80b70186042c0a78131098643ba061c10b0185068612a859901f22864b178a088263132c0d240c38996010c05b84f302c613f4247865d269205cc0b884b509fe130c11b975703fa080c98184c90c3e04c416f83e504c65c040d083b306820e944e3830d0b4216749688fc317221d8423987b30856030a0d0d3030086187c16f82632e02077c1e094db172206845008817138e58bc4014817865611cc21587b283430f9416f80430c3e4c0c3a890e5160a0f3c0d0880395321d820efc3e50c3e3a7c99c928f079e2c140d08a99065506862e88464826312d427f84fd09e6130cbab81fd04064c0c1739739102e28e440181df29b606840984a3982e24c0c51c83ad251e165c33981a1250246ac57a48178c3e4c0c1e1928f102e0684b8049c78722271cad44db7a3fe3f7421591ec937f0f7c173490d85d203ba3fec44d2e7212120d0d1c90bda162c2ca8db724f1) (q (ReplayFast.packedGroup 6 0x24b40c081cb0002045c40888cd09521bb475884f7190e28646da84a6943312742798c848953072c0c080011022045c05b8b4d140208ac64784a90d6a51ea254c8cd09521d24a3d4a158936137c26d81f702d605b421497112be1280629d8c8f076a2ada271c04309c51c3e3d887ab0f46001c005870e937726ec36249fb811608943e686092e620f72235c53708d51d1e00c800905561d1a4e7d303001d1a863508a2f06c9211e0148317052a540a25ec8471bfe38e4a8791cd097924264849121139e27ec8ed49cf9402418c8e786a5139d2806484912120c60ae415f919923b627fe3528afc93f70afc83149ed8e22284a4ecc03d254124264ec890923b5276683186a52606473c4e7c45f2556475a4e3c8ad001d24264849062937b02e451a46bd8e761af24d4c00f0931268eafc958d2c0526369cc800e92fb326c9eb8ca28bb721d41ee457f875a0e1a09dc4fb0275154e2de85f3001d04ee09d85ee88cb13f49cc413b8276154c2bf84650afa121c0f584c90bb5230e00a800b0026264a09dc8c30276154c3ea87910eae1d6c1db857f260649d40058d3c91871194243813b0aa60f4c99c821912fa0edc02197970c2a13f41c345ab88224a022a6c4e510e11196232848912c111961da82e70a9a124c2de85530276263474f83b70faa0ebc2bf857d03d63b3410487910eb225f44618815076a0b7408586d908ca205c2d546d98b8a2572232c465093e1b6417a8a58931b13242a6497d8afe15f42a982ac92eb2f2c5e28bc92eaa2f0a461c44f03d5188627d861e8bb704ec2b4454d827615fc2be85530ad207aa156ca4b03d504ee2a9857f02761a943c585db0a9a19142be947f1a7904ee4af86a5092615f42a99079129a1f5434b877f11861bfc2e5820b1bd204ec27d84ef076e0ebc76689b3041216f440a878b076a176c320857f0bde0b741568621161258bc64982591602259622c912692bf122424385db0afe1f542a983b50efe1ebc10589b305da1a0e9408af50d0626a47c147af8afa07aa2edc57f0afa154c318925703d515fe0ad85530afe133425c8eb1075e1f542ed87910f5e4ce498a84cb09fa13ecba38a9708de121c244847925e2187ca9e81c28bb715fc2a984cd09723ac41d7931503c20ed426584fd09de15f47e596bf2f22121c2448f271e12004431885db135a2cb41ae894705d915fe4af83b50afd257e265855305fd236e4b58790889311240f548c7841e2c32445c21d01964e5242fc3a50391212615c91a290170344624434d816e0df2092c34d0249200e01b85bb1b3d1fce01e974a892f0b6c24b47e58d3e1702387c4d10e1d123e585848e8f6f23d40fb93c28ec3059ca4546d1844a1c1473c4685918e5ed233dc1672e45196e11180870f925dc49f9443981b64b0421c88048c6f18dc3e590aa8c6f33943e28ce68beb0f3427282608be3522431b45ef876a0b9a2bdd019204e0aec80b448b8bea122a2b2d4972791143637c85e489c7033c5a644b1901603f21a7c139069e1862221cb890196315a212c577161652321f0c31529e50e6e1688a67254905fe273817e86ab068c9cc43038d3e2a2204dc00b0026026a177c4e308850ab64a497790bde001c2f841d7a00a00947bc41b7843a03340eb41638da23242061c6530d09024615680b707620e1408380910186079c0be885e81870ab41db83b10122041c4df8331016e0e1418e895f142e06f40dc90ef00861f9405b838528720d4c54b876100860662048c2ad020e26fc1d88331016e0e1418e84890aa20d0c1db83b1061e02dc02180f721de285c0db81bd25c215a43b082ef14ce292c8e3830329a616340618425096249e41aa89f70122058a1aacde32d950246928804301ee27dc32d867b1c1a2124937880110760244476850c85df03dc3b08043287211cc2f988170f66193c3bb914922a2116481e42ad86620c7415683b305de02dc1c288db0086103440142ef816e0ab41d98385075a1fbc198839b063a0c3c02184890faa041c2bd8a67262a471c17785f92d960afc89a42ef83261bec50a8564855b0cc41cd85d5016e010c1aa83e107be26fc083810d070a0efc1648047003e1edc1778aa705590bbe4df83df063a0bba3dbc3510f6e038a1cdc31d016e0e6c1d983850fe6222c4afca6711b7471c42f488b8fe60e6c1d983311007010c0cc832a8fe7041c05b839b07660e141d687ef063a0cc418784890af6299c98a91c70a9e010c2de8761032e03442fc8043032e03440c98a7910061934af947618fe61d822bdc7d5137e02dc1c2804301ee0b741a980e30be61e243ad832b08e6205c3d98193032e1ddc10885370f4d0e6e05b804307be26fc083810d070a0efc1aa83e107360b541cb839914450e6e02183e107be0efc086848f15ea0d44071839b1d590d561ef83bf016e0e140868107137e222c16a8397073203bc1aa857b0271222e05b83df070a041c4df831d11160bbe17782072871222e1ef83bf016e0e140868107137e0d441a982d901de0e6c2bd88c290bf02dc281484b846e0a5489a4803816e010c5dd8ceb0ffb5c4c66b47f38fe61164231923e8fe7423422b909e8e5f3de484c842b21051b665568459139d0716bcd81c482ff019c0bf46858c9a35da33dd6dd1ef9196e7dc918921fe1ddc8bc4621816e010c27b884b0b5517861138ac28b7b) (ReplayFast.packedGroup 6 0xa622f1c7c50d2516e625f84630b325d8c261922c897f12fc981903a897f12fc2659024897f1664bb1908507d616e412b85990c82191c19593152f360e241c882d120be411418885e312ce392485084bf212916662cc845308b61bcc83d4715865255b2379c4c30b32116c3ff4599a11a118c91d86410986166236fc69d0931189e1db88148b570c5c2da86af2532233449086de84070824101442381e616aa10ac2150845040e11c8102847f1f5411f406180c254da2e0c7b1118d122e1fc848a812b010c04a422d845a15acb4580b71b7915ce27f897a86770f44313432186760c8223ac3cd16090f4e110853d01a24b742b9423f8eb65aa20dbc0db035610dc0db88271182238423a879b123506863db94a08287348c5b28c3313d6346a092c7b5190104263e287bf1b3103be10d821d043e2cda04ac0ef1026025416f80b702120e1c1c282d105aa0f4c281817d14a6050a077c813012a02dc16f8109070a4e6431985c11bd22bf438a865f05aa039c1e980ef047e1f54244811d032615dc0d0817d0de604920d0c41d0341042640981090912047431985c11bd22bf404a871505be03bc438841d10bd21c62778109812a204c16880b70a0657e4084485f821615dc0c981a193de068406881968213204c16f80950c8a18cc2e08de915fa1c5432f82d507a6292c4d6871d09d2139408480ab2dd9025642f865f0fa21c5440982df07a603bc2fe863315fa17048d4896b012a18cc244810b021a5bb452588710155025608587d1012a02ac0c9485f8cbe204c16a83d30efe26aa38ac65f10260b4416a83d30bfa042c38a877f10bd1c5640988a12b2e002498f810b05a21c5430f97008e2b204c16f88a1016e0f4c16a82d1262a565c00480190022197c2fe8253070a0e1c3bf878f06660c744d689c9238e1c5457e9476914317f440983d305aa0b4432f810b0eba217c16f80b70afe204c2fe83d305aa0b4432f810b0eba217c30f8aed2e01217e31982530bae26acb8085cd151521262eb92d69027204c32f483f98d230445d68c8b191219a410d96cc902750c41d482e681df197c07783af286103be40980e7016e197ca8a813b046218cc3bf8a4b01de05f428182d513e5204e32f80e7016e5454118863314960ebc0779597137613a416a89ac9023212489648038762217a3fcc6f50d811aee11297290d751ea611789928f271e4c3e387c91ac51e4e6c887cf1acd1d265b280cb186512a69818340893b27e41a04467893a43742548466884b11e421246bd8b8e257235ac47929e9180e32f84930932257c4c844a9a052127486e84a92556117c8764511a5a225e2275c0f70931127628890b3093a43c42e5902909520ae42754511893a43c4022931e89d754e485e44a989524374352846788ce43c2254c6a50951136627e848e895343c424ed02908c6130c876446788c240a221fc0512a52543a21ec43d0a8214ec629443d9522364a208c6ed182510262a1850287fb082410081ea87333e0c57a975f08210d2e3f082e114ed0c663c982f084ff0db41b88c7f04fe04ec54e427f89f60db4647837118fe322429d934b191109462a0909a841714bc29a8ce8800300046404203840e082c4d841f989d604e20b6c0b7070d050e02186e1021a049631986c5056903ee2098124818318c44a4407d864a4afa036c7111e6a0e641c888bc80ab0ecc5604001800213f4644400180fa323c2aa8055039606040368001102620fc5008143102a12d4264914b10e6491a03ec055016e2d341158a010ade23bc47088f311b2053c27f84f709e632143828319190e152cb2b405580aa13fc27b4055940201b40608117039606040008811119a015450c84a680ab02dc5a68a0100da03045058a0700fa0152060c49b039606040008811119a02dc5a6822b190e4a644c38eb10d6a51ec647407d82da07cc0fb87c7022e072c0c080010d4e2494408822b0ade23d433188ef11c223cc496807d07fa1f9c060843f01f64f84216880329cd01f626c87050f8e15bc479892d116210bc30181f92df236d202ac7050f8e01b408b81cb0302000440988a1102202dc5a6822b140215bc47a866311e222ec479892d11b2281c2708203019e49b423380ff00fa0152101c7f90e5507e62b788f311b223bc4708319093a1d2445881f303f2136428887a9085e10f42ec88388287072c0c0806d0002204405b8b4d09fa32241158a010ade23cc46c814f0406050c25b84a92435050e4a584f3190a13fc27b81cb03020004409883f102221b4937814f045e02dc50484d52442126c43984092d8a44dc63d8a9f0d9245bc8e5834b2bae050c128420389e6321427f84f70e0a02dc5a6822b0ade23cc49688d91416281c1fe8203142a1352101cc850d9a36d2036c14f016e2d3427e84ff09e6322427b8c850f8e4ea438288f311b224b413f806d03461cac2fb89d1080a34dc63d836f154101b613f80b7169a13f464484ff09ee4ea447988d909e6321438287c71402080c036926c8407053c117898f2eae080c0fe815f09c210144e8861f0d7a003a13fc0b7169a13f464484ff09ee4ea4479892d11b21f1c50084f3190a053c40a84c3215a432c38281a30e563e342fd842b068a01cc69b90e110763e0c937827f216912a60a78a010952131426490d689531b3424d80b7169a08ac500856f11e6)))) (q (q (ReplayFast.packedGroup 6 0x34409d8c64800b0b7c085976d0076015400b80b7008601b45dd89cd13962fe430584ef2bb22ffc9ec8705118a232ca1e88b111b224b4435808300f210bcb0984db272e51141fd816b04ee0a8c15080050e521abc41b41058086197c2b1909e80db0b7c085976d0076015400b804300da333408284ef19ad054e2a0963c820b1a14b0c40ab8cbe27dc84f406d8216182c02bc08b0f69015605b804318ea33f45e48d030c16022c7bd87b701a2197c09d8c2a8077123c00bc0170912042c16f823d016e010c1e683df007617bc1d983a90ce601549f78de92dea1e2cb808d9b2b1a0a1c4f6948280ab0f3411e82df07ca122400b803b07520b941d983df0c2a4c0c19f927504d249542f28009255d00ee16f80b70086193c01d8bf117822fcc5fb8669151d00ee01d8d971b1e14ec3dd96531aaa23c41d383a5105231540ee8d1e807700ec67d8d93127e34e448e8d53105a0e9c1d2843d18a6077468e403b844e2b0cb6686011a4e340200bc489020e042c16f823d016e010c1e680ab002e00ec02a806d02a61f5c0e283df07660ea41728057020a11cc0458ba513be2f8a082c3b302160f7c3eb930301420cfc93a81050ca225ac00385f480af5db42818615067e1794981805724ea19443c0970b08fe07e20e2c3b502a7054c349803a82a702ac00b803b00aa054c03680b7008630343dd83a717c5054e036848902160b7c05b804302a630345d28563290a1eec06888f117c60e9442b82c717a9054e04582270ade23c4414815301a20774b0a8f7d0ca634ec1d28d5a82a7319c3dd8653188240341d281c513fa11cc261847901421942036c60902a5015601d801705be02dc021853b0a7a015403694a318ce22cc616406d8a5a02ac08582df047a0f343eb83a905ca0f7c1d9861500af4c0c0508b6b0ca1015601d80170156042c16f83a7076a14bc29d804300aa193402b856280ab14bc29d80b70086015460680579b56022c4ee84cb11ad01563e59719123a244c47b88612c1656fc0f88be527ba2f3201dc01705be02dc021803b00ae015429d83b518f233b42f08bbe80af00ec02183b513ed015601d83a7002e0b7c02a8c6b0f760ed463c4055802e26e401d83a7002e02ac16f823d00860f34652829f0f7633b43eb82e50aaa46e201dc0170156042c16f80b7008600ec02a97211586308c5dd80d10a7a15bc478882903ba585464583a51949015605b80431756303c63a822701a214f4326856f1efa427c478842d08d900ee00b80ab09120b7c02185f70c3e015c01d8c0f18ea14f40a9403b8e6e0f7c3ee85f7020e0b7c11e80b700860f3401d838900aa0ecc55a94ab00da308c5dd9795193214f4b1b406d95860f4cb8f4055816e010c4fb805514f500ee2fb82df016e010c39b8731007627dc02a8c23177629ec67680d1074a1fdc41f4055a73a2b0c11394a280770f7c083823d00860f341d983a900aa041460a8ab5194a03443268aac802f02ac2448043002e3394326803b05b601b461080d11b9241c2036c2df18e6010c67283a7194634e42f78ce880770b7c244801700863394639803b074e328c69c83b519d100ee2e083cd016e08f416f8107091202ac00b804319ca01b43268c7302162a0c0688f7d20aa10b414f907d00764c0c26584c9207a0bd41d2883e8b830f3405b823d05be041c24480ab002e010c672806d0fba1934bcd82e5074e2a0c06883a919d227f459442e5af36169c09496750b8204e216dc0430912005c672864d01560b7c84f80d118420b6cbcd893d24460e9c2d242db8912005c055804319ca193484f80d118420b7c63991bd053e0e9c651406d98e619a4326976d19ce1814abd909f192e0344281817d18420b6c0368ca2802f02ac244810705be08f405b8043079a1a4c6028bc70c121934b8c8917122621f443080172eda301c84f92cb01a2140c5ed8ba302fa0b6c5f0806d8b4e0a7c8de4017816e12240218693180a193430482df178e02ac085801717a609640369153260609a44cc847905c901b605b84890d260b7c5e380170086301432680ab02161fe46e496eb2b1a4c5c36c806d037d005e05b8043180a0ecc1d88c09074a34e400b47f9816e12240218693180a1934b8c891510ae095c05083b127622e8a349c0ab07be042c16f86928f6f4044afe8f7b2f360af47e347b587be3f7a205c6090c9a4042055c0430cbe0ddc3228de92dea02543208489020e042c16f823d016e0f341ef878b0f1e17bc1d483b3156a4fbc2059701107e2c242e886f3015611e417f46f38b96030425a88a28817042c1ef87d705be08f405b83cd2b1a28b4143840f040e102c4c0469381163f840248b1501165bda346c4fb091d102e45e877d29550416050833f142500ee05b8be1187e1bcc205830f02660ee41e6823d05be328c12c803b020a54f43468f9a820b429c9f7951915a100ee05b8105257e00ec853468d8116354a205cd070816354c00bc0431aae0ecc6ac87bf0c961bcc16f8cf70cd2328c3ee80b717c2022c304868d122e21343498d410ff2042c542801705621cdca55832508e5102e37980b717c2010c6ab8d511aa61ed4651808b13f624ac138815f08151bce1ef8d510de6341c1b68d530f6b02dc5f08d4102ca328c045892a8de7328c1ef80b717c230fc10d80431aae35449ef889110ae09649d8469384e6) (ReplayFast.packedGroup 6 0xba457445b585d22ad22d3c2e9160516161748ae28ae70ba454b412185d204820f3c2e903cd159e174863882630ba4098413f85d204fa2b1c2e90c69111e17484468aaf0ba43c1452f85d226b226dc2e913610c7e174831e841b0ba410644d385d21e22260c2e90acd127e174857288ef0ba4497438185d20e02236c2e90e2511ae17489d288870ba44f8444185d226aa21fc2e912a510ee174873a886f0ba44bb40df85d2037a026c2e900990536174814c86f70ba41bd442f85d211da1fbc2e907ed104e174861888170ba430843fb85d2174a1e8c2e90b4d0f36174858487970ba4269439f85d23ab21c4c2e9250d0ce6174844085eb0ba4209412385d2048a10cc2e90431046e174811a82730ba409c42e589aa4fbc134823f0e010b6e195801715310b3e6408c1919862d446608cbb1762574c10e945c8597032c62a42c78446507a162c22528b10a8e5598a7919510a8617485d6852711e42ab4055807e0152143c2e9016e067c26942778b8a09be2f3861a84070ba41688a2105ce0f8c1f2820316210936173800505d508f63058fec8477032c6114057832e032c58c805708850846174823b1c6107ee78d8eaa81df03bcb578b3083f31a946ec41f1841206f406f41df864e572a0eec3ef022e38120e2c043016e2eea0c2c42d038903e675181d880970fa43588029022a093436382910da65b7c0558185113a1ef4436804b0d920f840d480f8815316d4358802901561b4cb6f876d0ed62274054889e8123010c30f8090838b00dc05541878a2646aa0b2c0b701220f341e8838481531b1c148821b10da0f840d486c90d620454126803707d205941c786291072012c07c85d91069012e02580a90fcd059638383c902ca0454126803707d2221c444888510fa24b40fd89052a0a5614ab385d90d121894165867082d706a4a778bd71276250c052804b03f5058643683e082132c8c66241058d624dea07cc831126a5612070c21f1c3902ae0ef826e8107436c5a340798b9a01b6318953480af181c5c3405580be4a8201dd67508e9005e24f82f5026e141c15e8338800b001400b868c800b005c08582df016e010cbb6803b000a0154041806d00f2015c326868f123a244c46488610156022c5fd80e128325ed408492d31806300432f968717ba1c6c4e240ab80863dec20580d1012a197c7e3813b053e0ea4621405780da001400b976d0076015404180790cd2178c4898861122e042c02b891512222474464892d0f8a02dc021864d0156197c082840b01f204245fe8d39074e2f7a084c91310c22474464944927b2511421a8405053a57a4981881681f303445cf8ba928924e5c22c9717264d02ae002864d02165db402a808300da005c01d80790cd2178c02b891310c2247446480f905be08f405b8043079a04ec05580d1213e37a4277854f083a27bc98186f30bf20ea46cd40ab82762e7ca249419288a10d45d0829f0a8a1a545cc407982160b7c05b804300ae13bc4ba406d85be005c0028cf10106015401d806d2da6247448988c910c202ac0848079183604ec1d38cd11a72327a03cd449288a506421a829f02c2305403c8ca082c30e9c0b58c1e82130b7c08440ab80aa001416f80170076020c03680ab021331bcbaa84ef18e102ae02a800505be005c678803b010601b4b69891d1192042cbb680430c9a034484f80ab012a0ddc829829f02120ea464f41099bd25d549ec9419080a27bc26184ef0de6334a036c2df199e31dc326868f00da2472041c055000a00ec08581072eda005c16f823d00860f3430486050c9a333c63b80830e1203442358ce102120a7c65381c707520c7c32f95f2821351149cd82c4810704ec1d38cef1a72329a036c8c92f6a13bc66c4055800a00ec00b82df0086042403680830c9a0344333816118da330c2358d1300aa247448988c910c25124a228435053e32740b5c5430d29058600b800500da020c021810905be02dc3038ad919fe086c0b084f704b204cc9d8885910ba215440e882d119221844a8939703e60a4c0c3416180860014326810901a205841d9865e82c30f7c838406d82125db40364109800a00ec02181090276315c0cb8c190c9a1f1457c8917125a59642778c5082135db4021865f0c9e04240cb807e8213001408480430076193c32f976d002e0b7c11e807f0106199c348891d1192058467f860718d90586a0c944900aa10d42a381bd20f224e2041cd810c0e32e202ac2111979001601d976d0086001402a806d18aa04ec32f864f00ff0f7c902406d81a20f7c837405585be042cbb6803b00aa010c00b80051afe038433785611b2a02dc5f98ae719822b941e5806d00fe0a5414982cf104a2194434886310ce10d421d843711b2232442b8d8b27b201e462a821b24fa365c2a296072a7e069c24d8833298e058421f4079847a010c09d8547037a149432f8dcd098207aa036c06d18aa04ec32f864f07be3f82036c0d107be3dba002c2df02165db401d8055002e02dc02180051b3a302c67589e5011601b403c819701a2020c3208de90cbe11ac277854f1b52107437989ee8107010c6ce8f7d1b6213bc2a78da51ef2101c46b85bd1ee501e601d84ef000a010c085803b027636c432f80b7181633ac04580171b3a0b7cbb680550fc608f46d28927080e35347fb83b1073d01b63db8f7b0cbe)) (q (ReplayFast.packedGroup 6 0x1a82169c179065255741dc86f70f16132408886bf0652572c3c2877d04aa13f424786df09320a3c50785e30c7e0d6423e87008223132435f83290612006496195cb0f1a1e2c12181110c59090e08681070241044612a86bf0dee19fc14783292a260ea492d84c92b961e343c2877d02f204441d083810afa090c24f8477040a26a2144c205051105e61db83af0f0a1df41da8179069e0bc435f825514a90abe16982ae82f30ebc19786bf076e1e34185800b002609543d4830702f20ed437b82ed06b20bc471884678992003a176c6bf04aa0a3c1b2895505d9114e23f841c818f1b8406382e688a30b2400f895a88530b54b3a404b86fa0a0c370402f805e012a20dc02f2a4502a601780a882d700bc0b54415805e5152201c02f0f3d0e0e01788fe851f1e143be813880b7016c99f425f851e174a0e9c43b0515031e071838481631cdcbb6402f818e074c063802f0b921e2c33086310161048e35581388163048c05884550805074e09180b108c2097a091c02f0992031c78280b1005e048c78885c908b201b477e4123818e3c1423180b08173151c0de87ae816302c470980c71c52117471a80b91c3e51f401740c7898a00ba05cc02f0172131471440b98162114470940b1899200be01780c7016212d471240b1805e048c6fa80b9016238d42ae81d30b5637ea0e9d303018d048e26580c7818e00bc709802f016238d422e8e28818f00bc70984c71bea00bc0588e35006e02e42298e1f0aba109470c84b31c4a4a6467a88cf0b5610a44548dfb1b72031c08595d71c0100be01784610245061e08595d68247048c017930308c6130c15f8e888247074c0178efd030e46ac091418783a63bf420d802f030e123c23c84631e0a10542a484631e0a157c2ad854b0706368c62d8649019a36840218b8c8707382427884f307063b9a20dc02f08c615dc7824187805e061c2318f04830f074c77e802f030e048a20ac02f057e39d20e9c45b005d031e2b0855f083500be05880c71e22132c72e84c3005e3d440e980b10996397405c9303096a3a4c7a283170d72128a0fcc1812731031e05880c71e52115479c842504bd031e05880c71eb607e42148deb0216117c7a885772ea507e605880330172115467a8f391e8a07e412fc45f1ea107e62ae855b03f1031e01980c7017107e62bb85131b11048e15e8ebe8163097c0fc81231c2602c472784c708b23c120fcc12308aa048c0588df508a2131c71441238246387c12f8efd0162395422f84c71e6502c612f8123017202c40fc8efd255a100e22f8f3283f302e4091825f0162115422c92ad1e0902c67098e1f080622dc22880b11c52381c04a81f88807157446892991c4a11442598e2884bf097c201869726061054747869f0fca185c31782a0882b0ae418189ff1d95100e1818e2e84bf100c981825f1c8237d435282b915fa391a12fc0b902465de40068009000e4c0c2e5951b0d2e130c12f8467082a39fc22c8e8888cf376c22c8de4882b1574bbe883b119a4a6420a84b51e6110562ae883b119a4a6422c84b51e81097e2b08e1f1bf636e4bbe883b0fd222d471c80b11c32381c3199539056a19843ae846c824718c43f2806d0b961a940918e2f1e16117c9558f4c824702e403685cd0b9637e4352855f082a384c73a8ef904be048c6e7425f80620a54215877901ee180a091c0b900da17346fc85cb082a1a949558f051c2639d477c825f1e02197c2af810b0c3612642498f090afa04ec23d847d0a3a12e42978123121a11dc72784ef27a20c5c0e9835b093a30d212fc6a50aba157c357915f1b9e3b9c1ef825e882b119c2458e19082a37ea245c033018e3c7c67a842d1baa117c08581f91e45119e25984b90916031c70c845f1e45105601c80c7884e253a05cce3b01723a6420a8f3d0e2601e47b140b9848e119c78b80c70171119e15c8ed10e263d8c04a845f03f23d5205cc4151e7a02e46f780270e263d8c201976308ce3cb41f580510ed6129408b88e4882b115478b93031d321c4c7b185cb0d4a54e415c8ed081731c4c7b180b91e7a253478b84551c7502e620a87131ec6540423c80b501721a1424744158e263d8c20a92ef1d3110563898f63082a3d7c085869f0e75105679687131ec6253478b8427082a1fa444e95088edb017c4ec47139c761c4c74c846126063c5a3b5c4b51e9109de35482768e774e64bb685010931186e05a861a8e270afc71d42b187224d1201dc2b100760f442ca859d02ea295a384c64d157d05560aa800e8e0311dc007404d809a107a364c087044623cc47a881d0cc606340fb82c6847b08a411e46c58cce3422349d53d27de433a348ce3900a222ba344c391069d1a162be831e85db0b6417643118af60af415f90a48283280c0a08467062224220a0c31302811a0e53287908ceb06a41c64673aabe0c5c85c82b9203919c61a2802b1cd50ba630c948883e30ba40f8466985d22122048c2e9012118e61748acc8c6b0ba4b0f441185d21042312c2e91375186e17489bc8c330ba4362454d85d2153224bc2e9092d184617486828be30ba42f8434f85d20d3a130c2e904c103ee17480fa8c030ba4554412d85d204b2097c2e9025d038e17480e28beb0ba46dd45e385d2369a2d4c2e90b51178617489e28bb30ba433a45d785d2304a2e9c2e9162117061748aa48b7b) (q (ReplayFast.packedGroup 6 0x34bc27140618c2a05ac30a80a3006600bc21690710da6227493780a900c24162054c315015100be1fc80332092185483787210d524dac2e380a1067e085c13784e31ede0c3c7ab9059134e00ba019c6150066028e19f8f56806700cc2e180a280671854019832508c21a4c230861500660c9405083f902c2576c9028fe10da6227493780618c2a0c9413492750b16163c00595cb06120d0c706937505c601841ac82d9055201541f1810d0d560bc2019c46107f2058430a91c500661c8435485c704de187c2718a370e3e12ca019cef11fc20fe430a92052bb600cc0b5d59915a100ce358803307d20c5422f8115030a1b4c36384b3052222740e787bd030621b40b583e082c318549b5876d00fa4c0cacc80a309c611848d291c523e2092c35892050e6a06b444e82a702c1170e98186148b570b841d389a28b534d0c393457b8c0a02922b0c6490f7e1b5c2bd95510d161e642b0457b8dae1e743cd97590e49158697987708a372cfc0458b8a8a0b179cae642b7856e24da253c0190e8e0c2a222c22d07ce3122202c65f0e22155c4f643958d4a0302032c6a9072a187403293fb05b219a21cad28b00ca1af49b4861486f707840f2890c806f00e451f4035806e00d4ad943118fa21792166c3110af642c415c90ba84ef5db435485c512ba09dc93c8009220a2a1412682a1059a0d3e22697a10a36148c4a34345aefe5e0a166c4fb2f850a1e27b813317e909267b48f771efe09547b3420ba0da41ac83982552061029e105834f19c502962cc924880ab04e41ca83cc809f0d44370400d898600c42e59279000e0034526804f0d461112027c26109ca0dec32285a8806312d42028031009e425cbb184592471013e01884b5080a4c0c26484cb04ee01547c185ab2d964944166828721623e9c8ab90ff0d5e092402780a5022e0fbc05388e50db90a1e2659303080a132401880550b5612d413b8f832d960b34928856104ee132c202930309920a1a02ac277099600c425a84052606132402a8345094e427c7be82950599129e2649303080a00c4265827709ae01541a29251094e0a1ebb18459247e490c14a8286894f3e4480a8317022e1abc35b86fc868b40f422c80a5aec64522018c4b5080a4c0c264909b22a2493492286af099609dc8759249062e045c01884d7094e23544218345201a0d549004031822e0fbc98191510062091c7c185ab230e3e8c806804f10e620ec46680a50fce4a648dc80a70a0a46ac91e440580aa10122dcc0bb0a4646aa202c4c3096a10142dc845708c65d8c84445b9a126116cbb19234880b132498182770996170c20285b908ae118c2e685cf0b925d8c81b45c98b9209522e7d76321211736bb190208b9317e414a85f308f23dd22e1c4c92606101413b85b90996130c2e1845b057e5d8c8a245c39ef2408c84e90390ca6211a2d5d51b0b163a722bcd02504aa42822b0d0091f22405412a900c8abf0c9caca455d952a0e1a1e4c3b305cd0f1e1e483c5078e34fa2adc5850515151e1048b2e8a532efc3248bba8a2b23f419643f18a2a0fc4981903087e3130c25a84e304ae1454085805d25060fc4836906b04aa54842744515896a042c02e9283129a138c981951b0b9e13a428a912f08c6130c8954515929a4c0c15f91fd0cfa130c28a451da25e449c22d90308a2b480412a912e89d313a4981913089d341cc12b955f057e102c90444e389d2138c26190c889c7138c86784e92556138c35290ce89d3407427490c908be432a274d3030a2a433c85384e92039145685382bf20390a263c3877f08860a241ac82d90a5d144e38f8a6e89d30ae420590b889c7118480e402d806600b401c8f6889671ac418a96de896304e428a92fc894b06f448641f183c607c2251c7d10f22236c00a861305e112760038011160e25a2245c2e12f3510e60b38223010e10e2241c21b2c4909d630982a0831b09d40c6447f8c9650ba23dc7c91e4911b66088b4d1916323c5628c8688171a9404a92f50c662524955840b0cbd10561e381a90829102e3198a4b1b8a0f8c48683e50bfa025417582d5076a0ea41d9877f0a5e565c98a852909d2002406f84d5132a102a1c7c8ef11ea220c33194e3071d10a621480052e7110a6346976c874319346454381845239e21b7c0f3137d0d6e25893a8869f14ec66e41f183e21352197c74112d61c444b643298d3a04e2183c1390ebe15ca176cd730e550b4e01596da84ab00d412a42cda07a409c851925104aa425a143d14921d2095643988410d4e20ec46683172a064a6429c929c824310a41e68019055e0482121ca6105d505e60028b4d09fa2eb4111824319160b842718c6901b205e4641866f2876201443082cd053e0e9c63e417982f2090e09d8c8f0d0e1924121868f09f62a62121c91d101a00145a684fd175a033c07e8087190105e62438c8a822305e408886bf0652572c3c687850f16090c08681072ada2434300835b096e0a3c0be80b70086170c12a90c10a0509562448579099224e20bcc17904aa0a1c264811105a60a3c1ac898d05e10b4e34e82f082f30a1c0bc825506520ee439c857e84ab0f7c35f962100260064005878d06520ea4ba1811104aa0f8c0909791055e0b4c1ac82d709060a3a169c78b05d90a1e08886bf0652572c16983a92c4208e41b7832f00160a1cbab42ed8dee) (ReplayFast.packedGroup 6 0x13f41b580391a8a32c43058d51011e0bdc18e8092811f13f401c837506d635146588ac71aa202dc5bd82ed03da02cc153860b04b60974383837509fa09cc3118279035e023a139ca4307f507b627e803906ea0dac6a28cb104e633e4153860b1aa202dc5bd822f0d5a0be40f686390127024c0d18fd083db03cc0f642ed89fa00e41ba836b1a8a32c41398cf904e202dc5bd82a70c16096c12e8d5115ea0bb40f6c1ed1ad5096e064825b01fa29b414d425d8c16097414d8851109e223449896410b761ca20f6c0db05f21d3c0f683c7020207bc43d9324878f2014441838c83db07cc0f693251eb24b02176c4fd00720dd4138836b1a8a32c41398cf915ea35ac15387070c162b1c6a883c705da06bc13c87530cd60edc6b9841a85db13f41ba803919620dac6a28d51016e0a9c305870716f6023e04780bf876e0bb2047c933126a24b4446880d10a610c407e829b017e023c3a9847080730a9c1b58375016e1f1c22b8b4f16e62dbc4c2860b0e0e5614ae78933125224d40f781ed111a21e44418853264a0d24b20816905360be42df80391cc602dc1db943316fd115e067835a854f0de41ba84fd016e006c2598b7d0112115c1538b7c88af13f46b880b716fa198c47a94cf076e115a259c01b096602249eb8b9289674f5c9e68b92893f225c40682a688e32024443930b01f905a617b816926490aee06981f5250a0b720b5c7a702d60aec15f905088af1f3c535445386660cd426a44078f56101a0a3c563028d04be2cd812e86231bb418842af8bd6114a059c0b3055d0b4e01c82d283af1ec424f403f807e075a0cec209033904b6104812c882306f42f041b78a6e06da203c7a30a990ffe3e888da85fb05d417e43f78d02168a1f4c3e927310f3e1e7835900a90fa635283e189fa02dc24c43a3816e0e1219bc3df0c290c361ef906c82ab20543ca823905c2566495f8154861703446e142b9819e03445a542b7a13e12fc1864251966603345cb415395f613f40a9801b16662efc5cb821d0f7a2c5c4178bb70a860cdc12841538302027c0a982b905c2121c19b830b07fe0e8c354857709de3de415b876f1efe26fc264855313dd0e8e1ff80870ca62d7a19bc1530d4a0ae2185c4870302027c7be8a490aee13bc84d8541056e331215cc09f0cbe27dc13d8f7c82a71a1c30f865f13ee427c0848153032d0ade5af8cd10872336a00dc2b9177a0c2c30f8ceb066e30940688cc30036339c15b9399000a2d7452382a91ef50c2e15c8337184a010c5ae821d01a2006c67382b705c231dca1d8805118221845de809f148e1a942438f7d199e194ca0c94492daa0c2c67743379986006c67384fd177a0cdc675804316ba13bc2438cd90872333a19bc01b19ce13f415b9399066e00145ae43378036339c09d86870cbe187c677865309fa2ef466182a9010e404215cc01b09fa339a15bc2b9056d0c565468fb4857332d415c8ceb0036339c09d8c2527ca225c40684fd177a330c18a8b5d148e2a4a18accb5057233ac00d8ce7027630949f28897119220b427e8ba7091213bc6678cd90cce4ee420386c503ea11c422b93b4856f330c65a82b919d61f3400d8ce719de13f45de822507ba225448c86491f6a1a3c33382b7199e12245ae42b98036339c15c8c25027633bc27e8bbd196a010c5ae8229019e0f6c44b880d148e03f215cc2b919690c2e6708435194e151434a42b980860ae46778b5d0196006c673854f09fa2ef404f8a47261a03f47bc8797100a1a9424388c11efa333c22b93c48573010c5ae822907b6225c06ec0cb0a824ca200dc01b184a14f406e8ceb0036309415c935716b90ae606e8ceb0036309415c88fb13410ae644c93e5000a32d206ec04316ba006c612853d0196088406e801b184a07d4b14401b803632d415c93ff19dd006e1d383b5194e33bc3a587c10ca614eca77894311ee006c5ae80b7177a089c27c430985aa0ad43ac813885730ed49eb8cb4856f0aa4302863719ce0a44067941485530a440438605054e202440e84ef0ec23362153c0cf01f90a465dd8bbd0c0a2ec213dcbbb16b6021c660426f868a5e046404217844214fc325939f0f3644ea039c07301ae4fca108c095005d073e3b284d0835b55fc6d94191840618520c2c48f020e13c432e41838aee19520b5d09b057246e20b0c7db131504be2c5859505062b72016c7ab141a0d8c19385d8804f00b413d8f9d004e40ca02dc19100b5030634183c280eb3f7422f8f6e80671a64322402f80ea00bc3528061006604bc060816112ca44aa0b0c033005e1a9406080610572468422c919e825f01d40308033074604bc15c845f234104be03a83a30066018422f912a81570fdc2844075805e4c0c030803300f24962030d2ad005d00ce01786a5255600bc019906500c21a9417f806d259e18c403c858b0b1e197c83790310ed201d40978673066e3dbc0858493093211f4108962105e101d6818803920e6091482c83370d623dbc05586b500e904be08f855f064e077cb10834306160ebc0979043056e3dbc0858a26825f1a941ac82f106ae04bc086839e81471f4420840618d4a2b22019c6a50cbe1e3c3c59303206209dc4a68b0120da41cc26584b509c60954835402f806600bc2e19064805f00cc83890490c52092c30a802f00c23dbc2c1876d00fa56647ab906720b2))))) (q (q (q (ReplayFast.packedGroup 6 0xe9c0f581ad2b32042626682c0815f04240578ce9016e2efc113804319da19644fb8abb05be31e2057c109014e00cc296853b008632fc05b8bb919ca374c0de81530036001465882251f6a0f6c057879d11262254665881d11b2246431a868f02be13c40c68cd482a7010c65f8ce50f7e02dc5dc8dd3037a08c438f860502a600140c94153837a006c2c4889311222364488825b29b629043b886430d363222084c005016e010c27d801b02a633b45df8cb7021206220a9c03309f6006c2968005016e010c0e5853502a60a4415184ef0b12224c40e88d9125a069c5898cbb198228ec0b3870514ea531c9398eab00524a74aa29298834f162444988d90c0a335c53a842b2c21054e27d801b000a02dc021815319be2edc0c48cae82a713ec00d8005016e010c27781bd0326054c5da852917621c1436581c482a71ef42c481531126225466b892d12321924a604193808608c4659869b0036158463f41538e0a08947f6403380662e540a98043016e00140c9854118462e5c60b8c1909f629f40c4801a832700cc5ca8153000a02dc0218c27177e32dc10d81ed09f6006c38281091fd9054e0198b95034e064c27d8152834f00cc5ca854116be07b406684fb00362d7c0a98cb70f920b0c06b84fd177d035e10e88ab01ad064e60b84fd172e13ec0f7801b2e26306209ac8b919d9035e06b80db0b121c1453a8893112e0e047f6808711b205a413e9610806700cc0f88135032614b42e881a705e22d6435287d319621d6c514831112824ad400d81390d9a1bfc1c040338a5a04d40f881930ba200cc0d38b59019a0ecc64481c127de12dc1d49265058107063eb84b70bc900ce0d38b59019a0ecc644935d2a7e148c019946b28fa0cda019c75b0a4e0704a6d83b30fae17949f782c12c4200cc76641a7816e2ee413983b31912034409981a7095a12bc0ea86ed06224fbcb1082c083ab2ee42558cd502ce006c12d88df1046120a0d3c04319ca193406880b71772086c3ad94db0a4e328c0d381d51056216c551829f05be31ca139c0b71772086c0218ce519624f94068864d015e224c44b88911996236443e882d117e215c551829d04e6069c0e381d5194604ac099829f191231cc37c87ef15ea09c414d801b04b654fc26a843507f211a214dc75b0fa213c42688cd5299a325a139c04319ca4f9444988d9016e2ee4947849b095633540b384df0f3a342212dc49b0956531c66a41938a5a096c08580050912010c0f88537032613bc27d801b0c3e034414c864d0c0a09cc3478de9123e10741bb889913de4f943798cae8533010c0e287fd196509ce30282b684bb0ccc048425b83e214dc12d825d04e60f7c29686a5047e09e626485b084e7097424984fd09de0ecc27d809f0c3e0bac1ef827915f609ca13cc1f10a5a14dc12d825d076613f427d861f013e13bc11f86cd099212dc19f82cf067a16e45934273875203cc120878b27de191432e840b0b6a0e6420782451901097629681f10a6e0bc412e8b4f19522bcc27e84ef175e32b42b884871955097627e825d166613f427d801b0f92121c5d9826781b6265a12ec25b09de13ec00d825d16aa5c4c5a8425d819a13bc10f875b0ed213ec00d87c90cb632ec38288ab190204f432080e10da24c346958267112e540c0b4425b96ae03345ab8cbd09fa2edc043809f04b6121c66f84fb0552187c7bd425b96ae32f427e8bb7199215c42778cd2847b0cd411f41f1826a308427e8b97047a006c60c81f1008613bc6118197091230743e2872d183507c660c84fd172e2d0452484ef183a088c00d81f12562308c2438c1a847b04d427d8c2083e31f143438223010e29f494941358a5a14f432b875b026a2e5c11e822704b6308cb0588f3125a0e7400d81f10d9a49cc3ce941c84b70e7400d89d5256a2504366828f0dfe16a4ae0423d8d4a2e5c1138c23047a582c47d8899000a4f7c60b423d8ad6126209ac53d016e2d0411584ff026a190412d8c232c1623d448c823c84b71a9409ac53d016e2d0427f801b04b64f5c60b82e1026a303a12dc53d183214f4611852d0cae02dc5a084ff00361d6c53e8af703e108f660c8a7d0d1e308a0f8c7910fae29fa0f7c4ef183907b62778cda835f4f2447193e2808b08bc0a7855503d606e4104947f075e0edc05b801506fe17bc1788a110fa6250495a93390612164c1e692f9050210dc00b804509e607c20b4c8dd101a137c0fb81ef01fd058e2a09463279103262fb802f01923f841cd8afe81931854101867c817f1e949044093812649c42834093862e0c4c80d84cb20b5023e2ee85df22e900e61d5836b09fa02dc15380390f92023c1ec8893125a4f5c5ac8b710c161dca047c039054e0dac1ba807384523874449892d10fa23649eb87c909fa01cc04787070ee608f42fd897d145605a4049842b1a6e13cc66a40938e0e08a470e8897101a224c43e84dd113603f40fb80d501921fac1a4408f845238744478883112e2034449884d27ae350464b860b011208f426e829b01fa1e649d24039854e0dac1ba80b70072023c648808916dd023e05b84fd029e023c5a78b7b0c161f1cac2893311ee15b429683b72cae14c2047c70709fa022465887c7299e5a94479842b11b213cc0b14039854e0dac1ba84fd007232c46a2860b0e0e023c14c884f126202fa047c2a706ea) (ReplayFast.packedGroup 6 0x197c24784fb0afd0626021865f000a5ce409d848e830b102c017400390da240435880031071028e4b080178dda005435486a50aaa4ad41ff83b70fa20ebc34e85ef0146005c0a785d90ab2061497c9315099624e20c2c6ed11d2132c2ea401781461a943768555030a1aa495a83ff27f20ed43ab8759076e04ec6d982ad09fe005a051c6a50dda155435492b507fe1d6c34e95990145061637686a90d4a155495a83ff27f20ed43ab875b076e4ce43e883af0d3a04ec0ff8201045e07942ac817b06ce080c00b80a3a606395c00580a2802f005c54d834508e505ee1e695a50032522418c415385ae05440e94135841250fa091c4990dbe048a084c1350212126209ac001021213f409a827b02a504d62a8813482a713f4084809f02a504d609a8c2282a7054c1ef8fdc82a704241784135839604245ad823b09f6006c09a8ced0f7a197c4fb8001134a426c2a18cde826b04245ad823b09fa153c9cc827b00023de2084c109000a32ca084c3d5026a13ec0844135a7ae3392084c01b198213bc14c40bf844a316470e40af810a0574099859e814f18ec3fa4093826e0afc6e8408d842209e499c4073897e427a022c53529c100ce27e803305c209040118325074a0ecc1d89303067e010c3f1809f001e22b402294ab2546102435285b0806700cc02ec043289d00ce01983a705c21a9402e85a50c29017635280478322003a019c5770d4a1aa4021804715f600cc186404783225c02022c5850695008e40a92bf05c6003a00ec607003a0f743ce8f60800300cc03983b50a5a00cc03980a705ce000411880e7075e0edc0228023008e17d402e808d01260504122845f09962c7a049c81527de16c2046c2c9003e258c147405d808e0b9c0738231016e01740088019037226bc486405d8f621eac3d180470086029c02e84430dc202548d587910992183a02ec3b7000e49d43d583af05ce039c11880470bea029c02e86ed073a05041228f090996496202ec3b7000e49d41d782e701ce08c42fa80b7008604ec30f8199136e276c0f08338808f02dc09d80470e221c6c281404785ce08c4164801f014e127402380091326132c025c2110b61011e118947f076e0ebc6e38a1721de138c1b283630e2a572c144859d0b1e02fc2268269062e1472011c3b7075e08c405b852d0ab2011ca3f8022808f0edc05b83870ab21c4417380e70462010c164801f027614b4004801113260cec02380950a5e5afc05e40478dda14b474f82dd23565f0c0188b26804702dc1c386ed0fa21c449cc82e701ce08c402182c9003e04ec2968573061201746e38023008e3a7c593804b08022292023c04327de0614023405d85ce05ec14086e1092e5ccc74f4045806601cc09d94ad19110006019852d00e60b9c164801f0002151c17886790fa604ec1d783b7008a0174049808d0826499417a85b50bb213540ff800d1301024e3c58278811b0edc97a813b0b62189c04684cb028101763768491094501160198073076e0ebc296800105ce0bc433c87d30592007c053813b273215742ac83870f561d643be877f085e09fc278848f2dda2b2c067805d0012006493a83cd008a2ab4265845d012641fa02ec44d0612108a022d0ef076e0ebc1e680a306ce189c01882d1102d00060198073076e00cc117814f00e60bc43e982e70a5a029c27980012356112457a93a724ae143c3ac839d0822038c14081fd07e616c2000c03300e614b417382f1029e4e9c02e84ff03fa0dfc0008a11164e1324022405d8a5a0b9c164801f0a8e0bc4057805d063102be29693a7149626cc2c6951b164d01760e6805d164d029e75880a71d6212e44ee40a78eb60bc43e984b725ea1e42039c0af006614b409a853500e6029c1d8810909fa13bc27d801b01721ef45ab8bb7190e32f40a98cd28213132c084415384461b5c043929082130f7caa985b0814f00cc03981350a7602bc29680a7037a08cc0f581bd02b2052c1d88c8916b20e9c94f9275019e0422039c1350a7602bc0198153014e2d6403987231772063465887c3031106360b384f119a906266588cbf1772021ca054073826a14ec0a98cbf003600cc0c480a7037a32c40578b59031a034c0c9822f02a20eac0394193997e006c658865b17710636658945116b106262968033015e04d429d8153014e32c43e18b59045232240c487990e864a5c972849b031a1b8c00d418d99aa32c45ac84ff2eba2ee44498167271506260a981350a7614b401980af014e0bc465887c3078a2d640de8189031a5d7444b888f101a0e0c37f819318e6226c9d38bb9010e32fa0c9c7d90cf24b141dd418d826a054c057853b191232c45ac8229031906260a981350a76322405780a705e232c45ac82290312063632186531289062629d8c8916b2194c3ec86650f3a32c43e182292eba2514449888f10fa220c0678d2b28520c4c0fa81f7068e0e3464b81cf1945054e05782f1026a02bc243815316a232a40afc50b1971054e24384ef09f6006c3de84fd02a62ccc5a78b5316aa0894b0c8e2311bd054e24384fd02a62ebc2858bb282a7121c27784fb0036021c0a98cab14ea331a0a9c4ef09f6006cb1f865b195904d6057815309f6006c27e8bbf16be13bc6628cdb0ec258fc4108cd11266121c09a4153815e2d7c2968033014e196406783b1191e08cc0de83b12cba)) (q (ReplayFast.packedGroup 6 0xeac19a816507620edc083890d0096123c021824d262a5ce457a8ff90b2a165c3b3844080cb031c03b8569133a5ce40964013821a039c4fa806507661f443f786ef00ee02dc02180130f5625ac3ae80c70662570c370824d04a60c2409f861909ce1892009c3b30fde01940738107021a0edc4fa80130fa21bbc22081390e160eb431c80f706821f448d4810d020e02dc02186e1012a18943dc83ff056a1634135870f2ce2243207bc3ad13ea0ecc3f786ef009602dc021812b02121b8415980950f964f5c1ff8c17193614b440d40e78fa20ecc3f782a10eba1cc4032810d0fde012c02186e1049a4c5418486190a0a5f0a032c0650fde004c1d9804b2dda0a843ac80430b6e248c35e8077021625bc0df406580ca029e063821080cb043400983b300ee012c08589f524be1f44286806506621becb76406593ea1f443779361076e0eb42ad4013802613c41d987d100ee043403289f50a561c341db83ad014e156c2a4802a814f04343f7804b021602dc02197010dc24c543dc80950c4a5f0c28681c9080d01963f782a10eba043427883b30096010c03286e1262a029c2d397c280cb04343f781070fa213c4150875b01be1d7439886ef00ee17a41db87810ab61354193806480271fbc220873309e21d6c1b683b30fa21fbc377807700860ccc26984530bae006400994890dc20a14073810d01bd03d631285f0818302dc02197091aee52bc6b640bb87520eb42ae407781ea001402580b700ee06241d1407781ea1cf426484cb001a0014063804b091e01dc2619739025a285c060407781ea0db407a800d000a012c24780b7008604341739739250204b42208567073e01dc37080bb069d01de21d81d30b1649e4278807681eb012c01282772606042c2659251091e11bc07a9701000a0b9c168861481eb130c00680f7000247fc8f68db70d223f7205ec6050c12006a05ad3032e010096264802480db212c034c5992bd5012e00282e7009613ec026c005016e404c026806c809715dc05a8069096a012a05ac577017a010c32f808d811a14ba034c57709f603d405a930300d2135205ac04302160014017840d091204742bb84fb2eda02dc58797010546042405a82910b4232e207ac4c9009502f608582c9008603dc3d8842905b20b5405e855709920cfc19584731c22550c075c32d0a2a25c205ec4fb017a132c16a80ea817b0b5405e84fb01d700bc036c005021602dc063806c817b13ec05b8005085202f416a802e817b1eb43d880c724fe0e1c2ea832108a102d608480010af6006a036c091070d01a6002804d0996019e26385b080c700bc1cb9314809b0ccc0b6401f800a042c021804b018e49fc7e9834d06a219546e596ec80230134247806300d25ce417382c901ce11e4008801f00cd00460368063046201a417380e702360b2400f8043029e002400881b9017a03ac203840d02fe57341b0859702b6129a036c06905ce0b2400f806301ce08c4026814f018e05640ad84cb098e1c0c0b681910e7a13c41578f83073203ec47380bb127101a60028063809a126434e801500d211e40318157016a03d2031c14f00c6056c026819109321aac09c806908f2113c18f81ff06f501a603180c709962562031c04d0932132c0a58159002a4c6c007862b2b1a01a40ab979d0179013602680630fc60e9c03695cd06f501b62bb813b029a12e497f8525037a11e43424063809a1f8c98d80630902439498c85f3191a108420f846b05de16549b2858b099615dc10787e32b3204ec1d392ff07be00b41d885252e020494036833c809b08d40dd8149163601320a4c1bb05ce0b2400f82352636053c27a84e7121a05241c381f0837706e40dd84ef05ce0e6415a8595163610720f8c2e701ce03cc2a982f081d703ac4b9890c82f70bd418e839102f61a220f7c225062907b65a78c3b195101960328360818b4474213911680f345148a8845b207100ae2d882ff0c621f94025802b0d4a01e432f8b2125ea00041da8afb20d900ae1f485b0804b130c015894d0996031c13b93032ef212d401f80c5160200947ed40c5aef2172c036824908b200947fd402ba60600ac06384c303da44aa015c277018e03140158257129a5c0458082031021031625a802b09960314181839503dd0316261802b018e09dc8ff402b8056132c00680c7052a16cc0fe84b50986480c8fc81f104ae138c10580c50bfd07f6265800d018e12d4274852d0b660a54015825709c621cc18b825503fa20ec420883d23d610d43f488010fda10ac25e8776840f10ac33841fd89c6082c12a845923e507c68fc84e3048e21cc41d83ef022e1f9c02891ec83df07bc22c8579212907be92090e704aa48da0f6d03108c611648978395224d079631e84ec80d7081c104806a80cf0dec0338dc683c3267c3a241d586620e1a01ac0352151073e09984e2839b133c7ea41c5804a12ec7ed406580ca0d8a0e0c21d07ae225c4068a92834f207446c892d017e4fc402881a6835b14ec93641a78f860f14b2c96110da21c142d78dff0bba1b3c48387ed0fd220e41de88f90cd6100a05cc0b91a79064e925900f085648c20afcca916a2057c66240c7818e317a0c8c7330e9a140a0c6c05f04c10626281800d2b69031e00281890086025405b865f0f0e1dfc2978733018d062600297390312281400280b70086) (q (ReplayFast.packedGroup 6 0x121c08387c901ae027c37f83430d4a15dc07681cb0216262459c8b81044a1fec0b386d1017e38745b281fb15720144449888f075600a446c888316ea0414a63874b29aa0e2c05681dc82171f24008809f07aa08a473c8ab9021602140af410b83622fba083c01100362e246cc933314e23602076c5030aee121c00880ed00362e2462b9333038103b61ea801101de027c35287c91c3a035c4498897103a1aa40768b51168e16c42a093030ec503b640683d5002203bc076810727e21acc5f741078022037404140ff87aa1c4438d85030f561bfc352813b01de15dc99c813d0d9a133473c84e3050e315a07bc04f131d035e06b8b8a81db35ec04a8c5081d3315c04a8d8081cf0f74071c1f72811035e06b93d71b25035e66284fd090e2fdc9ed80db1b05034611582231ac613f45f340c59ad2359c0218b771ac608acac08d5f2ca214b40c78aae8187194c5c540b3890e026e2778d7a812300441784005800a01de0088498800b13ec0028d652d1201dc6c58091051a3152048c09109f636540028d6509fa2fcc09d8d9715ca2b9c04684ef1b0d023611280c31c39001603b8d8b011a15440028b870276365c32f864f0a6a033c84d408d80ee362c62a808d1b2e153c29b80d1061901f610f946f035e116c7c24077816613ec03b8d65012202cc03e8d970276315406680e317e613bc6c38d952d12035c1614077812202cc03e8d970276315406684ef1b0e038c5f9816704460ecc03b8d1f03ea51ca03ec0e3016613bc6c380910ed201f427d8d950f7a026c6b283a70762355468f864f0e961b5cbac81b481370f54062407d81c62fcc04d807d1ac9038e27e80b28137026c05940c59b2a1ef45f9822315ca2b9c6b2975d018729d44498899010a069a059c4eb0121026e62a8769011a362c2a18005170e0b2c32f864f13ae426a03bc0ff1012236403b84151aa901f662a82250f860f7444b801101ba2e1a037cbaf27ae2ee202cc167125500f6061819b033e061c01e8043018a160c19192bf26061b9c04d92a10796162c2c6858f00b201bc03e934480df010c525831910061f8434e89570272147c28c40638722048202fc2b50631016e2798f82809f030c0cf805b00be01742478677009e030c02180150d4a026c0ca80630412016407980ed07e600f430a936501660b9cbcd84750b2a16341d4839112fe0bf40eb405b80be017424786770186010c00a805b00de018a02fc05d091e013c06186a501c6002401e86150902522402f81770712136c525839709ca0b8410c83be80bf017c355826081c7010cba5404f81c61a94073861500ba123c0748009291219dc355804e81d3038c02f805d091e030c021801512e6120423b40e781c6010c3f940e3818608bc0a7805d091e06541f886770d4a018c23e925480c724340318484818b13fc061c043013d03065a7934b16b102de0f383be814f0ccc944409985a239f204ac0cd28bd0236046809180222e1a046c53903961da4165865f0c9e58f203bc4ef0a8613f46c384fb29b62fccb318d9480cf2e2c5ba8565168d018604c9683085a483a027c13909ca0632026c11526f61604531404b80960c0c88e404ba05e012c00886a50c05012e817804b004a4452025c45f223617dc062842522321154817401f93ee0ecc1d0401394d2342a008c061098e0014026801300ee029c027806100ce0d340b687110fa2012c49c8683042a0dec008801e80c3013c0538077011a49542d8854923560182046c0a7009e0134002801302da0c443e88077009613c424780e9011a3a7c34184d50462037a046c04b091e013c2aa80e9000a004c1a6816d0e22013c3e88043021a09341dc878100ca18040719664809b013c376804d098a0252027c04f000a029c009807724aa0f0c2d8802f03d227748d54065855617c2027c04d000a004c025834d091e5ce42208107000a004c02181451556013a009c0650df2019400980650fde023404884d301290236046810b04b9025603b802a8123012c05b85030086187c0468065076601dc38d83850121023603287ef018e1e3c046409183325a6a032c043018202540258daf00ca318405b8c05043600146b787c307ba224c40e81091b1e022c33d8da101220b146a5836d2c6a0efa048c04b016e010c60281091b1e022c0328c610436042c6d6861f14ba5ae423d8fdf0d9a04ac0638090818302540328005009602dcb45810b0086197ca5c80c119622fac4058d6301163df2060c7cd07ba3ed444a879b123203dcb8c8ce9091a0c5204ac00501ce019408d948511e6207410b853f2696010c04a81091aca4a546a3948511e2215c29f934b042e02dc025968b0086030c6f0938d01820a743a18300823702dc025968b00864ffc60b8c4b0c96266c47a89192e323112073c065000a039c08d93d71899039e02180e71aed046e0328005023602dc025968b008621bc2ba88f511f6246444c93e51ad2030cb8c411b984e59ec65b40fb9032521447888290a7e585415e929a81ef364c21e847e81cf4ffc021967b18cd025602580b700862e9460292cd17d901960218065000a02541db89f6812b0edc1d58065009602dc02181090cb225f400087bb196207bc5dc406580ca0844032802f0756019403b931524a901960ad8dc90662031c03b810b00da0ec419a816500ca08c40f580c70216) (ReplayFast.packedGroup 6 0xf7c1d9815504720b8435283a900760cda021c137012606ca014c3b305c200a44df80330086140c3e9832f1319010e17089bf076a0f8c01483a90fa6010c4d187f1013e003a014c6a505c226fc26192b5144200ba00bc6a50ca1004e00b801307be00ca009c0110052005c27e809f090e35746548b7717ce021406d80d10202201402988e10d3a017409d8c45008a004c2ae81b70eb63582029c01100522ddc00b84871aba036c0688ca909fa2f9c04281011012213404f80531a161aa4033827104b20a5a033c0b5001d014e008802916ee005c2438d5d01b6034465484fd17ce0214080880511c2027c029813b00bb35a432980cf0d4a3df2029cca916ee02143528c45019a011456d8d68808b1f7c352850d075a35846bc940d1a9d005e02280290022014c6548b771ac6034402e8be7010a019c6b380171ad21f040d6405d8052014c0088b7701a2358c02286a5002a05d405f814f045e13fc1b587931ace01746a784f31abe15d4ac088ef0d9a287c44187d30aaa179434e82e7256a4ce46b082e925920bcc12792f907ea0b5c481815312e6037c20082fa80bb342c1d78a1f0189014e022805307be02fa029c05d008a0f7c1d885ab0a050116029804500bb0dc4017871105c21a7423a405380a60044022805d17e232fc5c2808518a60354404881d013e032c03883691edd01c60088b8517e20214629978f0b2207cc4454053808a014c62b805d00222d1c1158083173a019e0d095c080a7004403380450fc21a940388b5116722e24ae088f311e221dc414805313d22d9412c813302de0c6c5c186cd0bc9014e008809f16722e243e395c111e62074426807b16a20e942818b7509ae03ec28d80530a1a2e0a03dc01116a2062ca7d8b6517020da47a78fe104e2299cb6b8257052d01c603380cb044201143f086a500e201ec5fa93a911ea198ca1d82e1178101ee042801b2b8223d4331943b05c231b2038cd33019608841ad80fd1b32006c5fa8663015e23d427b856f0a1a229a033c04500bb0f7c11c82e100b60f7c017405b82ea080c15883d0808b00a46b18c45008a016c33188f509fe1e4c692405b8052311400880451ac62ddc066917d03ea13fc3c9908a808b00440148c4516ee32a45f38085152600a45f38c451ac600445bb8ca91012198c40e88f5290a57046b48d670d5227d40ae8d0a805300441ea93d7008a016c0778029197e2e145f8808527420352014c029090e0f54008804500b603bc02e83d7112e203404a8a9280bb0f5400880ef01063484627402987aa0044022805b01de00a43528b4700ba019c1c38b890f9208f41468b8280cf2ce41ea871106da2d941eb8897105a1a742ae84170eb62dd45c1853711a5017659c8b470fbe0d0c5c593c90a82225c03e882d17060174388836d16ca234c5ba869d258901765c18b4717164f2444988d916720f541c38b89061e13bc2a18b81298e126c08c94db00cd016e27e802906e601149eb8011170a314c6c880e1112e016c06e8d9280b74f5c0228c53002200a41b98d9101c2225c00a805b1b1200445c28537133d016e3e9836b07aa1a942f285490dee250426c828f0e3210644da8510808b017427e93d700520dcc6c88011170a08a470e8897101a020402e84fd27ae00a403880451b260ebc6a987d30cee0dcc6c88011170a08a470e888f110608bc06980d902a233ec0de8d890eaa0aec1a9821900b60672022c4fd06e636440088b8504523874448891106d6347436b80450e463622038c4d900bb4f5c02e8cbf00222e145f8808510ea00a41ea8071070e005c6c9849f07b501c69eb805d197e00445c28bf1010a21d4014836d1b22127c70e405d8022121c09d805d09f6041c3e480d728a20174243813b09f6041c00887c901ae1a1c06d8bef15aa2b5c046809a80bb04ec24380710e3e00a41ea81d5002204ec59c8225046a027c35482e717162d4435280c30daa5b2c5c1835105ae1292014d3d70d4a004402e87c90052013c05f807b027602b45a886a9018602ce0649204815b02b43e49428815b08a470e8893103a121c06d8bef197202149f880b280f7004465f8b8510ea2fc42ed808501c64f6a014c05d0f9200a49eb8011015a345403d82f304523874447888301ce314c07482671af903a61148677019a0b0c0fa81631b261f4c20b81391aa61d0c33a40e7890e136206aca9318a502b61ea805d27ae00440778e1d112e20340568cbf170a2fc49bf8c52815b01741ea801101de387424386a90aee004404f86a5015a3f847ee84631edd02b644b880d0022027c041809516a2264401593031601025604a8bef010a32e202ed3d7002201745c484fb170901769eb80110452017405f80ad197e36445f88017010a364c9fa87c301cd02b602e80bf090e04ec038c4fb020d017611493d700ba01c46c88487274203a2038c02927ae1f6403886a90e8213ec0e8407189f632fc5f88c5309e2021435d81671b09017627f86a500b900a69eb86a500221c44014807b00e2017602e8d9080f71a945c2805d80ba1b942bb84cb0b6101c63e48029017e1c6c37f93d7045202b470e846f090e224c44b8cbf15be2b846c28c5311b224b440680cd15260b0c03d807103ea07dc06a80ed09c61cac0b484e1022e54a447c40ed8256518205fc17501ed02b626c8029802203fc388871b0a06)))) (q (q (ReplayFast.packedGroup 6 0xd5c9cc805900ba03dc0c1861f150a1af4086405d806613ec029d3992aa6187c0c1864f20e1007e06f82d707620eccaa983a5061e13bc7c18203006609040168343121a014c1ac87110052108c093805900ba007c07d907080bb00cc30f955300ba019c002864f212e427c83081970c0e04646cc8ac50105019e23289ee80bb00cc30f80f708ca060a02dc03b0305016626484a880a7037c16b8241121a0b642778f8300661f8c0a39281005100b6029871b02fa4a8cafc811f00b21f8c120802d064e097c087839313450166029817d0e3600b4091405380b21a94019848f05c211bc02e85030472014c02d95990996066c35481c280bb016438884cd0cd9016603b959909f601dc27e84c7005211bc30f84cb273201641d983a52aa624e414993150385016603b84c709720164101802e80b31f8c1208029049a2bd42dc8063250204bcae6835e80a73e0c11c93fd268a101c36181de802f13c40c49399074a3d3c170958d0252005a023c59900e6029422c923e808b19541498938806f024401b8047008a342a023c0d1006e2f3c68584871a1a10e42778d0e806f13f468580d1006e022463f40379a2200dc08080d10aea23d433180fd019e0342022cd11006e03445e794cf11ea198c163803701a22f3ca6788f3103a07dca45403781a21f1c3e084f71a2e00dc27d8020806f13ec03b80370e66031c0238053008a134c33b848e80a71bb43e88487047e111c6e64047898601160518037018e1bb43e88682806f13fc05180ef008a13ec01b8047015e1bb403b86a907fe14b40f04045812201143e886a50dda028c18786830302131c1dc875d0d3a15dc05d81cf006d011627d8044808f011c27f8bea808f00dc05784ff062203745f44037814600dc6298c4909fe01745d1808700b213c462d40378146039c05180370fa202bc3768045061e1a0c296934b188a019c2b788f50cc603f40448c16808b028c0108045008e30c49eb8c36808f1f4405786ed01461a0c2968037008e03240f08d10808f15bc9a588f501a2198c06592d92c51011601080450752028c6828133186634740d496fa808b008401183a9014602bc0228c370192341c6448d35043a032c0d480890c124bec07e8809100e22c4414843308ba076a022c0a3008a024c04083d301a90116051822b008a30bc6088c390112582c30488f51e86198c48c879b01fa5c6415e838e808b08ac06e80cb008a23d433180fd09fe04da022c6ed0fa2582c2b78d310a5a4aca010c3c909fe04ac33c811b13ea0ecc05180af0ed213c41888045008e03fc0108893112e207440680532dda03945f8937f0135014e01b80530112021c037405381d2025433d807c808f4f5c09f8047011602240564047901e0392022c04501ca011c9eb880e808f2fc46b187171a91011601b8045008e014c4048663103a22541eb8beb29023512029c0e701f9011e023808d0e2e01f2022d3d7026202d40338053008a01c42999377252904c69eb81310196037407e8d4317d257dc404413197361b24623856e81bb032c06e412b8766024207fc9e7008d02ae07f80aa805b1e84016404b8096447a07fc6a50261038e30f82da805b1eb401640df8066093206bc295040d02661ba8091006313f411783df0062078c247867701320dac1db83ab05ce03cc0f3843f02e61aac06b848514c2074c578844281af152c2e0409989fa123c1b784ff0062078c1ef822f192900e635583288063053c11784fd007204ac0f581b907be13fc04c87d3091e19dc1bf8ecd0bde0fdc90b83fd015e13cc06f80d7099200c495a87590269035e1bf85ef07fa02bc26a828f01c60d4c0f28938807313f41db803881330ebc1d5812a80731aa409583df00720eac1bc879306d60cc41aa921701ae02bc0b580991f465c3a06bcaaf01ae03fc9eb82290daa3622095c14f045e0f7c47583ba81571a9405540dd835614ccb14403781ba08b401b812a821f0f94087410b821613da087c2d9079d02be3528076815b014c01180ae810b331404280ac806f08a402e4035806e0b4c01a405f8026043a008c01100bd035e00880d681830044060413f802207b2035c01102f5005600a806a827b00441284137802209ba091c0110245028e00880a2826700443a4412d80220ae2095c01108890496008830a82430044121411b802a09d208bc01108d9044600a8306821b00544e040578022015a077c01101dd042e0088142820f004418c41058022230a080c01118b903fe0088b8e81f7004457d40f780222642076c01115e503a60088aca81cf004459540e3802a2c72070c0151325037600883e68043004401040db802a19fa06cc0112b2503560088b6081a700445b640d180222d8a064c01116cd03160088b34818700445aa40bf80222d3205ac011169d02be0088b3e815b00445c5409f80222d4204dc011170902560088b8c812700445b4408d80222dc2041c011171102060088b4280fb004459d407b80222cf2038c01116dd019e0088b4480bb00445a4405380222cda023c01116f501160088b78802b004400a403d93c2118c52f403ba732068c01e83e080530044249402380520f7c170803b0df2008a01dc2e100520f7c088803b008a0bf49cc404580520f7c35284c9008d00ee1f182e107be0ed401487d30fe2119c1ef804e80531aa401484ff0052) (q (ReplayFast.packedGroup 6 0x13dc01280bf0c0e004c00780d30f7e192c55e891512221dd43cc879b230900e627e8012802b089400a401d806e0094009800f01a61efc00e80be805f0f540084015845213f406240058c160012007c4fd005e13bc37486f7002a036c3ea801107520044376877d051e09b400785bd0e3a081401c402f89fa153c3ea8043267215f4277801107be003c07a802e8087031c0c2403f807e364c02184fd17ed010e00883df010a07e400b403f8ad6004a002c0bd007d000e0018004807f000c084403d80060c1201cc003024100d600181168067000c38440318006015a016c003153100a6001864e804f000c06c40258006024a011c00317a900860018d288033000c69d4015800600a2009c00300ed00460018090801b0934001c0430d4a000c0128355046e24e42bb869d0d561aa40348b270032123c006806d226a009c375801b048e00f4b7682e7018200d421680230bf603cc06784c500d603e483e905b20ee0084b6c86470d620fb4a62400d804a0f7c3528043000624e42bb848f004a0d5411b86a900d20064198805f085610b401684810d56075401883fb2ab226d417387810c21000e00184fd0006009401883df06aa21fc354848f001a130c028400d801a010c264802507be0064008837f0026000c43f86a90d4a161cbc284f71542130c305804680230094001836b002213f4012835510fe1aa402982630986012a008c02507be000c1aa8099001a1aa400084fd009e0124b764003804a4e6443f8019014e49441ef838506860e1c18e830f04da1aa402186a5001a004c0c48a81008e16b427784b50066012c000804d00f2023c0c9813b09420eac1fe81b9048e23b400880151076188c01f800308564742019c02500320f7c1c286a50d52004c9cc887f0406008a00cc4ff09f600f401287330072123c02186a500320cc443f893905ce1e0455584f10845006602c84fb007a1aa43ec869d091e00cc01287330e72010c00c837d026e004c01084cb00a60034242962f040203c402a402180861a9449c913503b2131c18b877a803313ec01e80250e661f6401c848f00861a941b680210bda26fc94080f315ea014ca448065127200640bf80b680b313ec01e803300861a9411b805305cd0156ad080550016130c07080518096014201ec3df004b010c352925509861a94012803d2401014e021800d2502123a028c4872dda000400680330e5e013e076800101824f5c0668c20809b000400d872f027a03b432d97130185012e3528dca8087010c026802e80870d54352804d00a61aa4011832b009e004c02c97630f66177402894f90e3e1a94011847306561a1c1878335063a084c55880430c1a242c48794ff0db6194c02540518d4a0cac2ee847300a20fac011838506fe0604018830f06660cd418e80d701ee49441668ab1008640b481e902f049618a408a86b1054a259a02cc6a5009a014c3548023002611cc02782e705920cac3438e110dd62114075925f0f6601641c2837f030200c41878333066a0c7406b80f7059a010c81e80a9205d016602680530d4a1aa419580230026013c17382c90d0e11cc375884501d6497c3d985dd1c22009c2894053809e013435293032ba20cc4bbb826924ea1634004844b08f211f432880131306041a027c2e1137e0134352861505c24c0c019800f138d0136bcd82e1023a4c548d58765038e11f42438ea30d521cfc01c804d07f61ccca418384809b00cc4e797012dda1aa400080330d4a008c08e8ea3090e122c01a80c1019e0126261872e806b1a9437d403386aa013a016c6a50a4100ae045808900f50096296803d13c211648fb4023867a003440b401f8cfa006a00bc0171faa008c7f097791ede0e547ec8459003e3f72011c0171faa008c9818f9a8047190412b8048803f07140e68017802e3f849568074802f11847b7400f803e01dc016800f047205d402781a4801f007c3f0802500260b840579399001e563401580170e221d049cc89ef13321bd437882690225005e00f80250fc200ac1709399001e5634009848f0cee008c2819483013a1c6c03081391722005c2d5402b89921b040c4400fabf2003c28184c9131500963548077003f00941d2801f006600ac09080288057009406f83a50766007cafc8399262a554c2bb800d1271009600f80330056083c1af82410fc6093403180248057007c0819399048200cc3f1824d09f6187c012806306c20d7c3a8857700524a0409085b9074e0ea425a9553030603dc029402595ea00a200fc0330fc6007c012802b07263b3416c824c80570904019802506ae243416b824c804b007c1018033005a00d4015930309921b64012804c806b00cc00f8203005a0ed4aa98059006a4c0c264804d82c2038a01ac02d09de007c019824d00b20ed427e81cb05b23e0c10182410fc60d0c2a884c1020a00d4a3580b8806b554c9cc8035012e193c2718b25138601348e2405980661882015c0330c420164019824d05b2007c2778f83005a016c015846513de2c04640405b806613bc7c1801f005a4afca3588810aee058493a800b28d60b94029402b9f065cec0a080ab1386193c3c6802a80b3007c2778f83006600b409280fb01ee016402e812d0c16276c9f7805a80bb14049cc84050305016605880a10281007e2778f83006600b41d983b101be554c141801f02ea) (ReplayFast.packedGroup 4 0x3c0148043000e00ecbb6801e8013010c05940078026003caa982030032004c007955300264c0c6e680070e7e0cfc01040078046003416b82d900224c0c012800724ea09ac2c5858d07c656641f283b3074a002426a8ea1121a074c1ae84b08013049c106890d06ba074a003c025004600441f283df07c6002c004800d05ae0b6498180430e7e001c134810f0b1a113451285e50781001e020800b0012001c1d983a5064a0994016812f02220d7428b890c805b0a2c24a8442804b008c00882332b320ec413492750b1a002492b844d0a9607aa011c73f0043010c00cc3370021005600984fd0032008c00a80190026088c001808709de008406780fd101220749f840198026003caa9801909f613dc01284fd0a86192401686072eda4e6409b9010805b004c27d800f2aa60064324802d2eda000492440258066004c017803702f20092019c013001e554c00c84fb09ee181cbb68033007a346c29a92490aa2042a019c015002613ecbb684f70c0e003caa9808900724e6401990108033004c007801909f613dc00a84fd09de2f646969253191d0096009800f0069005600a801d89f6004a00ac4f70026003c0698025017e181c00a976d0c960f7caa99204802b004c01b8015017e00dc27b80250c0e011c009800f01a600743b78a1c808f))) (q (ReplayFast.packedGroup 2 0x2c00780150012000c3e2803f0dae000465c94bf122e207c48a4001813e001c57a829d019e00040b8400f8022002438f976d00860f7c1d89205006241c2005c00f0025001638f80048013007400883df0026006c00484fd00564e6400b40098016004c27d8027001e00a4bb680090035002e009802709f6) (q (ReplayFast.packedGroup 1 0x1438f976d00862c3a001c01326060024000871f2eda15dc01d804309de0112000c001001600a2000c0090e3e0044bb6800300860004303807e8003) (ReplayFast.packedGroup 0 0xd00220f7c00180090002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34834 : (runProg 6 (evenMask 217) (s34834,get4 s34834 0) p34834).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1_H4_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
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
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.pinC 14 0 (by decide))
  have Z725 := (m.pinC 14 1 (by decide))
  have Z726 := (m.upC 14 0 [15, 12] (by decide))
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z736 := (m.upC 14 0 [10, 30] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z876 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z925 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1261 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1318 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2174 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2516 := (m.upC 48 0 [50, 32] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2763 := (m.upC 53 0 [52, 37, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2940 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2943 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2952 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2953 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3002 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3005 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z3006 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3008 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3011 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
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
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3216 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3902 := (m.poolC true [13] [16, 32] 0 1 (by decide))
  have Z3915 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3922 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3970 := (m.poolC true [61] [16, 32] 0 1 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 55] [16] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4197 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4198 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4200 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4231 := (m.poolC true [19, 42] [32] 0 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4316 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4372 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4380 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4390 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4406 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4408 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [35, 38] [16] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 47] [16] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 47] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 59] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [19, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [18] [30, 46] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [30, 46] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 40] [30] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 18] [30] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6111 := (m.poolC false [9, 20] [46] 0 0 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6227 := (m.poolC false [17, 53] [46] 0 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6236 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [18, 53] [30] 1 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6344 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [20, 57] [30] 1 0 (by decide))
  have Z6347 := (m.poolC false [20, 57] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6485 := (m.poolC false [27, 53] [30] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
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
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6579 := (m.poolC false [34, 40] [46] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6599 := (m.poolC false [34, 57] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6623 := (m.poolC false [36, 53] [46] 0 0 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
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
  have Z6710 := (m.poolC false [53, 57] [30] 1 0 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 27, 40] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 45] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 18, 45] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 36, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [17, 18, 45] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [17, 36, 45] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [18, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [18, 34, 45] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [18, 45, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [18, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [24, 33, 45] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [24, 34, 45] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [27, 34, 40] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [27, 36, 40] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [27, 40, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [27, 40, 53] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [40, 45, 53] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  intro h22 h28 h38 h70 h84 h86 h88 h94 h100 h102 h104 h106 h108
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u24 := (R u88 Z1182 88)
  have u30 := (R u94 Z1500 94)
  have u40 := (R u104 Z2030 104)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s34834 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3357,Z6861,(R u1 Z5 1)⟩,⟨(R u79 Z744 79),Z4188,(R Z7683 u28 28),(R u79 Z744 79)⟩,⟨(R u106 Z1758 106),Z5045,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2658,(R Z6039 u70 70),Z2658,Z2658⟩⟩,⟨⟨Z156,Z3579,(R Z7001 u70 70),Z156⟩,⟨Z960,Z4426,Z960,Z960⟩,⟨(R u104 Z2010 104),(R (R Z5225 u84 84) u100 100),(R u104 Z2010 104),(R u104 Z2010 104)⟩,⟨(R u127 Z2850 127),Z6204,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z378 u24 24) u40 40),Z3771,Z7189,(R (R Z378 u24 24) u40 40)⟩,⟨Z1262,Z4676,Z1262,Z1262⟩,⟨(R u108 Z2287 108),(R Z5472 u100 100),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨(R u63 Z3019 63),Z6547,(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨Z565,Z4004,Z7385,Z565⟩,⟨Z1443,(R Z4862 u100 100),Z1443,Z1443⟩,⟨(R u49 Z2511 49),(R Z5766 u100 100),(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u94 Z3213 94),Z6731,(R u94 Z3213 94),(R u94 Z3213 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3437,(R Z6893 u70 70),(R u65 Z32 65)⟩,⟨(R u15 Z762 15),(R Z4231 u84 84),Z7765,(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),(R Z5069 u84 84),(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R (R Z2699 u84 84) u100 100),(R Z6072 u70 70),(R (R Z2699 u84 84) u100 100),(R (R Z2699 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z193 u84 84) u100 100),Z3637,(R Z7035 u70 70),(R (R Z193 u84 84) u100 100)⟩,⟨(R u22 Z1026 22),(R Z4476 u100 100),(R u22 Z1026 22),(R u22 Z1026 22)⟩,⟨Z2099,(R Z5253 u84 84),Z2099,Z2099⟩,⟨(R u88 Z2898 88),Z6244,(R u88 Z2898 88),(R u88 Z2898 88)⟩⟩,⟨⟨(R u65 Z446 65),Z3842,Z7226,(R u65 Z446 65)⟩,⟨Z1317,Z4716,Z1317,Z1317⟩,⟨Z2341,(R Z5549 u100 100),Z2341,Z2341⟩,⟨Z3082,Z6580,Z3082,Z3082⟩⟩,⟨⟨(R u108 Z610 108),Z4044,(R Z7430 u28 28),(R u108 Z610 108)⟩,⟨Z1493,Z4916,Z1493,Z1493⟩,⟨(R u113 Z2536 113),Z5857,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3248 127),Z6756,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3495,(R Z6917 u70 70),(R u65 Z69 65)⟩,⟨(R u79 Z794 79),Z4322,Z7816,(R u79 Z794 79)⟩,⟨Z1886,Z5135,Z1886,Z1886⟩,⟨Z2753,Z6103,Z2753,Z2753⟩⟩,⟨⟨(R u38 Z251 38),Z3680,Z7097,(R u38 Z251 38)⟩,⟨(R (R (R u22 Z1097 22) u24 24) u30 30),Z4534,(R (R (R u22 Z1097 22) u24 24) u30 30),(R (R (R u22 Z1097 22) u24 24) u30 30)⟩,⟨(R u106 Z2171 106),(R (R Z5274 u84 84) u100 100),(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨(R u113 Z2952 113),Z6312,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R Z485 u42 42),Z3876,Z7263,(R Z485 u42 42)⟩,⟨Z1338,(R Z4751 u84 84),Z1338,Z1338⟩,⟨(R u38 Z2368 38),Z5594,(R u38 Z2368 38),(R u38 Z2368 38)⟩,⟨Z3119,Z6659,Z3119,Z3119⟩⟩,⟨⟨(R u79 Z657 79),Z4098,(R Z7568 u28 28),(R u79 Z657 79)⟩,⟨(R u94 (R Z1551 u86 86) 94),(R Z4956 u100 100),(R u94 (R Z1551 u86 86) 94),(R u94 (R Z1551 u86 86) 94)⟩,⟨(R u113 Z2568 113),Z5964,(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨(R u63 Z3267 63),Z6784,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3536,(R Z6969 u70 70),(R u65 Z126 65)⟩,⟨(R u22 Z882 22),Z4366,(R u22 Z882 22),(R u22 Z882 22)⟩,⟨(R u38 Z1943 38),Z5187,(R u38 Z1943 38),(R u38 Z1943 38)⟩,⟨(R (R Z2804 u86 86) u102 102),Z6168,(R (R Z2804 u86 86) u102 102),(R (R Z2804 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z320 15),Z3733,Z7141,(R u15 Z320 15)⟩,⟨(R u88 Z1217 88),(R Z4575 u100 100),(R u88 Z1217 88),(R u88 Z1217 88)⟩,⟨(R Z2214 u44 44),(R Z5305 u84 84),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R Z2991 u42 42),Z6444,(R Z2991 u42 42),(R Z2991 u42 42)⟩⟩,⟨⟨(R u15 Z513 15),Z3959,Z7329,(R u15 Z513 15)⟩,⟨Z1389,Z4814,Z1389,Z1389⟩,⟨(R u63 (R u15 Z2421 15) 63),(R Z5712 u100 100),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3164 127),Z6710,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u94 Z703 94),Z4140,(R Z7648 u28 28),(R u94 Z703 94)⟩,⟨(R u94 Z1645 94),Z4998,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R u49 Z2608 49),Z6008,(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨(R u127 Z3299 127),(R Z6827 u28 28),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3394,Z6872,(R u65 Z20 65)⟩,⟨(R u79 Z748 79),(R Z4198 u84 84),(R Z7687 u28 28),(R u79 Z748 79)⟩,⟨Z1771,Z5053,Z1771,Z1771⟩,⟨Z2666,(R Z6050 u70 70),Z2666,Z2666⟩⟩,⟨⟨Z160,Z3595,(R Z7010 u70 70),Z160⟩,⟨(R Z966 u84 84),Z4448,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u104 Z2065 104),(R Z5231 u84 84),(R u104 Z2065 104),(R u104 Z2065 104)⟩,⟨Z2860,Z6219,Z2860,Z2860⟩⟩,⟨⟨(R u104 Z397 104),Z3794,Z7194,(R u104 Z397 104)⟩,⟨Z1285,Z4688,Z1285,Z1285⟩,⟨Z2302,Z5530,Z2302,Z2302⟩,⟨(R u63 Z3037 63),Z6558,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R (R Z588 u28 28) u44 44),(R Z4009 u100 100),Z7395,(R (R Z588 u28 28) u44 44)⟩,⟨Z1447,(R Z4866 u100 100),Z1447,Z1447⟩,⟨(R u49 Z2524 49),(R Z5779 u100 100),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u94 Z3219 94),Z6738,(R u94 Z3219 94),(R u94 Z3219 94)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,(R Z6900 u70 70),(R u1 Z37 1)⟩,⟨(R u15 Z766 15),(R Z4238 u84 84),Z7772,(R u15 Z766 15)⟩,⟨Z1822,(R Z5092 u100 100),Z1822,Z1822⟩,⟨(R u49 Z2707 49),(R Z6087 u70 70),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3644,Z7043,(R u1 Z206 1)⟩,⟨Z1039,Z4498,Z1039,Z1039⟩,⟨(R Z2108 u42 42),(R (R Z5258 u84 84) u100 100),(R Z2108 u42 42),(R Z2108 u42 42)⟩,⟨(R u104 (R u88 Z2904 88) 104),Z6260,(R u104 (R u88 Z2904 88) 104),(R u104 (R u88 Z2904 88) 104)⟩⟩,⟨⟨(R u65 Z452 65),Z3858,(R Z7232 u28 28),(R u65 Z452 65)⟩,⟨(R u94 Z1321 94),Z4724,(R u94 Z1321 94),(R u94 Z1321 94)⟩,⟨Z2345,Z5574,Z2345,Z2345⟩,⟨(R (R Z3095 u28 28) u44 44),Z6595,(R (R Z3095 u28 28) u44 44),(R (R Z3095 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z621 15),(R Z4054 u84 84),Z7444,(R u15 Z621 15)⟩,⟨(R u94 Z1530 94),Z4920,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u113 Z2540 113),Z5866,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u127 Z3252 127),Z6763,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨Z88,Z3505,(R (R Z6934 u28 28) u70 70),Z88⟩,⟨(R u49 (R u1 Z827 1) 49),(R Z4330 u100 100),Z7849,(R u49 (R u1 Z827 1) 49)⟩,⟨(R Z1919 u102 102),Z5144,(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u38 Z2767 38),Z6112,(R u38 Z2767 38),(R u38 Z2767 38)⟩⟩,⟨⟨(R u22 Z259 22),Z3686,(R Z7108 u28 28),(R u22 Z259 22)⟩,⟨Z1129,Z4540,Z1129,Z1129⟩,⟨(R u108 (R u106 Z2176 106) 108),(R Z5287 u84 84),(R u108 (R u106 Z2176 106) 108),(R u108 (R u106 Z2176 106) 108)⟩,⟨(R u113 Z2958 113),Z6338,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z491,Z3881,Z7270,Z491⟩,⟨(R Z1366 u28 28),Z4764,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u106 Z2380 106),(R Z5613 u100 100),(R u106 Z2380 106),(R u106 Z2380 106)⟩,⟨(R u63 Z3127 63),Z6671,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨Z669,Z4108,Z7589,Z669⟩,⟨(R u63 (R u15 Z1572 15) 63),Z4963,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2572 113),Z5980,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨(R u63 Z3271 63),Z6791,(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3542,(R (R Z6974 u28 28) u70 70),(R u65 Z130 65)⟩,⟨(R (R Z912 u84 84) u86 86),Z4378,(R (R Z912 u84 84) u86 86),(R (R Z912 u84 84) u86 86)⟩,⟨(R (R u38 Z1947 38) u40 40),(R Z5208 u84 84),(R (R u38 Z1947 38) u40 40),(R (R u38 Z1947 38) u40 40)⟩,⟨(R u63 Z2815 63),Z6176,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u79 Z335 79),Z3739,Z7150,(R u79 Z335 79)⟩,⟨(R u88 (R (R Z1230 u84 84) u86 86) 88),(R Z4580 u100 100),(R u88 (R (R Z1230 u84 84) u86 86) 88),(R u88 (R (R Z1230 u84 84) u86 86) 88)⟩,⟨(R u108 Z2225 108),(R Z5309 u84 84),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨(R u106 Z2997 106),(R Z6456 u28 28),(R u106 Z2997 106),(R u106 Z2997 106)⟩⟩,⟨⟨(R u15 Z524 15),Z3976,(R Z7341 u28 28),(R u15 Z524 15)⟩,⟨Z1421,Z4823,Z1421,Z1421⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5716 u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨Z3177,(R Z6714 u70 70),Z3177,Z3177⟩⟩,⟨⟨(R u94 Z716 94),Z4148,(R Z7652 u28 28),(R u94 Z716 94)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5007,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2624 113),Z6022,(R u113 Z2624 113),(R u113 Z2624 113)⟩,⟨Z3318,Z6845,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3412,Z6881,(R u65 Z24 65)⟩,⟨(R u79 Z752 79),(R Z4204 u84 84),Z7739,(R u79 Z752 79)⟩,⟨Z1782,(R Z5059 u84 84),Z1782,Z1782⟩,⟨Z2671,(R Z6062 u70 70),Z2671,Z2671⟩⟩,⟨⟨Z164,Z3615,(R Z7015 u70 70),Z164⟩,⟨Z974,Z4456,Z974,Z974⟩,⟨(R u104 (R (R Z2078 u100 100) u102 102) 104),(R Z5236 u84 84),(R u104 (R (R Z2078 u100 100) u102 102) 104),(R u104 (R (R Z2078 u100 100) u102 102) 104)⟩,⟨(R (R Z2883 u24 24) u40 40),Z6226,(R (R Z2883 u24 24) u40 40),(R (R Z2883 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z408 1),Z3823,Z7201,(R u1 Z408 1)⟩,⟨Z1296,Z4698,Z1296,Z1296⟩,⟨Z2319,Z5538,Z2319,Z2319⟩,⟨(R u127 Z3051 127),Z6563,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z593,Z4020,Z7415,Z593⟩,⟨(R u94 Z1478 94),Z4897,(R u94 Z1478 94),(R u94 Z1478 94)⟩,⟨(R u113 Z2528 113),(R Z5784 u100 100),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨Z3224,Z6746,Z3224,Z3224⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3460,(R (R Z6905 u28 28) u70 70),(R u1 Z41 1)⟩,⟨(R u79 Z786 79),(R Z4244 u84 84),Z7793,(R u79 Z786 79)⟩,⟨(R (R Z1843 u40 40) u44 44),Z5104,(R (R Z1843 u40 40) u44 44),(R (R Z1843 u40 40) u44 44)⟩,⟨(R u113 Z2732 113),(R Z6092 u70 70),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3654,Z7051,(R u1 Z213 1)⟩,⟨(R Z1071 u86 86),Z4510,(R Z1071 u86 86),(R Z1071 u86 86)⟩,⟨Z2135,(R Z5264 u84 84),Z2135,Z2135⟩,⟨(R u49 Z2921 49),Z6284,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨Z470,Z3862,(R Z7237 u28 28),Z470⟩,⟨(R u94 Z1325 94),Z4733,(R u94 Z1325 94),(R u94 Z1325 94)⟩,⟨Z2351,Z5578,Z2351,Z2351⟩,⟨(R u108 Z3105 108),Z6607,(R u108 Z3105 108),(R u108 Z3105 108)⟩⟩,⟨⟨(R u15 Z633 15),Z4068,Z7459,(R u15 Z633 15)⟩,⟨(R u94 Z1538 94),(R (R Z4927 u84 84) u100 100),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u49 Z2544 49),Z5872,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u127 Z3257 127),Z6769,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3514,(R Z6942 u70 70),(R u1 Z92 1)⟩,⟨(R u113 (R u65 Z853 65) 113),Z4350,(R u113 (R u65 Z853 65) 113),(R u113 (R u65 Z853 65) 113)⟩,⟨(R u38 Z1929 38),(R Z5151 u100 100),(R u38 Z1929 38),(R u38 Z1929 38)⟩,⟨(R u38 (R u22 Z2772 22) 38),Z6132,(R u38 (R u22 Z2772 22) 38),(R u38 (R u22 Z2772 22) 38)⟩⟩,⟨⟨(R u38 (R u22 Z267 22) 38),Z3703,Z7128,(R u38 (R u22 Z267 22) 38)⟩,⟨(R u88 Z1156 88),Z4550,(R u88 Z1156 88),(R u88 Z1156 88)⟩,⟨(R u106 Z2180 106),(R Z5291 u84 84),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z2969,Z6347,Z2969,Z2969⟩⟩,⟨⟨Z499,Z3886,Z7288,Z499⟩,⟨Z1375,(R (R Z4774 u84 84) u100 100),Z1375,Z1375⟩,⟨(R u106 Z2387 106),Z5659,(R u106 Z2387 106),(R u106 Z2387 106)⟩,⟨(R u63 Z3138 63),Z6695,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨Z684,Z4116,Z7601,Z684⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z4969 u100 100),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2576 113),Z5992,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨(R u127 Z3291 127),Z6815,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩,⟨⟨⟨Z147,Z3560,(R (R Z6980 u28 28) u70 70),Z147⟩,⟨Z917,Z4392,Z917,Z917⟩,⟨(R Z1998 u40 40),(R Z5216 u84 84),(R Z1998 u40 40),(R Z1998 u40 40)⟩,⟨Z2829,(R Z6188 u28 28),Z2829,Z2829⟩⟩,⟨⟨(R u79 Z344 79),Z3759,Z7172,(R u79 Z344 79)⟩,⟨(R u88 (R (R Z1234 u84 84) u86 86) 88),Z4632,(R u88 (R (R Z1234 u84 84) u86 86) 88),(R u88 (R (R Z1234 u84 84) u86 86) 88)⟩,⟨(R u108 (R u106 Z2271 106) 108),(R Z5421 u100 100),(R u108 (R u106 Z2271 106) 108),(R u108 (R u106 Z2271 106) 108)⟩,⟨(R u106 Z3005 106),(R Z6485 u28 28),(R u106 Z3005 106),(R u106 Z3005 106)⟩⟩,⟨⟨(R u79 Z539 79),(R Z3984 u84 84),Z7359,(R u79 Z539 79)⟩,⟨Z1427,Z4834,Z1427,Z1427⟩,⟨(R Z2477 u44 44),Z5748,(R Z2477 u44 44),(R Z2477 u44 44)⟩,⟨(R Z3199 u30 30),(R Z6721 u70 70),(R Z3199 u30 30),(R Z3199 u30 30)⟩⟩,⟨⟨(R u15 Z728 15),Z4170,(R Z7658 u28 28),(R u15 Z728 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5017 u100 100),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2635 113),Z6028,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3323,Z6850,Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3432,(R Z6886 u70 70),(R u65 Z28 65)⟩,⟨(R u79 Z757 79),(R (R Z4214 u84 84) u100 100),Z7747,(R u79 Z757 79)⟩,⟨Z1789,(R (R Z5063 u84 84) u100 100),Z1789,Z1789⟩,⟨(R Z2695 u84 84),(R Z6067 u70 70),(R Z2695 u84 84),(R Z2695 u84 84)⟩⟩,⟨⟨(R Z189 u100 100),Z3619,(R Z7031 u70 70),(R Z189 u100 100)⟩,⟨(R (R Z995 u24 24) u28 28),Z4466,(R (R Z995 u24 24) u28 28),(R (R Z995 u24 24) u28 28)⟩,⟨(R u104 (R (R Z2082 u100 100) u102 102) 104),(R Z5244 u84 84),(R u104 (R (R Z2082 u100 100) u102 102) 104),(R u104 (R (R Z2082 u100 100) u102 102) 104)⟩,⟨(R u88 Z2889 88),Z6231,(R u88 Z2889 88),(R u88 Z2889 88)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,Z7219,(R u1 Z426 1)⟩,⟨(R (R Z1311 u28 28) u30 30),Z4708,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2331,(R Z5543 u100 100),Z2331,Z2331⟩,⟨(R u127 Z3062 127),Z6568,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u108 Z604 108),Z4034,Z7422,(R u108 Z604 108)⟩,⟨(R u94 Z1482 94),Z4909,(R u94 Z1482 94),(R u94 Z1482 94)⟩,⟨(R u113 Z2532 113),(R Z5788 u100 100),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 Z3237 63),Z6751,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,(R Z6913 u70 70),(R u1 Z45 1)⟩,⟨(R u79 Z790 79),Z4314,Z7806,(R u79 Z790 79)⟩,⟨(R u38 Z1874 38),Z5112,(R u38 Z1874 38),(R u38 Z1874 38)⟩,⟨(R u113 Z2743 113),(R Z6098 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u65 Z238 65),Z3671,(R Z7070 u28 28),(R u65 Z238 65)⟩,⟨(R u22 Z1082 22),Z4522,(R u22 Z1082 22),(R u22 Z1082 22)⟩,⟨(R u108 (R u106 Z2166 106) 108),(R (R Z5269 u84 84) u100 100),(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨(R u49 Z2932 49),Z6298,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R Z481 u42 42),Z3868,Z7254,(R Z481 u42 42)⟩,⟨Z1329,(R Z4741 u100 100),Z1329,Z1329⟩,⟨Z2358,Z5584,Z2358,Z2358⟩,⟨(R u108 Z3113 108),Z6623,(R u108 Z3113 108),(R u108 Z3113 108)⟩⟩,⟨⟨(R u79 Z646 79),Z4080,Z7484,(R u79 Z646 79)⟩,⟨(R u94 (R Z1547 u86 86) 94),(R Z4933 u84 84),(R u94 (R Z1547 u86 86) 94),(R u94 (R Z1547 u86 86) 94)⟩,⟨(R u49 Z2548 49),(R Z5955 u70 70),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R u127 Z3261 127),Z6777,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3530,(R (R Z6959 u28 28) u70 70),(R u65 Z115 65)⟩,⟨(R u22 Z875 22),Z4358,(R u22 Z875 22),(R u22 Z875 22)⟩,⟨(R u38 Z1933 38),(R Z5156 u100 100),(R u38 Z1933 38),(R u38 Z1933 38)⟩,⟨(R Z2800 u102 102),Z6148,(R Z2800 u102 102),(R Z2800 u102 102)⟩⟩,⟨⟨(R u15 Z308 15),Z3719,Z7134,(R u15 Z308 15)⟩,⟨(R u88 Z1162 88),(R Z4560 u100 100),(R u88 Z1162 88),(R u88 Z1162 88)⟩,⟨Z2204,(R Z5301 u84 84),Z2204,Z2204⟩,⟨Z2980,Z6416,Z2980,Z2980⟩⟩,⟨⟨(R u106 Z503 106),Z3915,(R Z7295 u28 28),(R u106 Z503 106)⟩,⟨Z1382,(R Z4780 u84 84),Z1382,Z1382⟩,⟨Z2401,Z5704,Z2401,Z2401⟩,⟨(R u127 Z3152 127),Z6702,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R Z694 u30 30),Z4130,Z7631,(R Z694 u30 30)⟩,⟨(R (R (R Z1628 u24 24) u28 28) u30 30),Z4978,(R (R (R Z1628 u24 24) u28 28) u30 30),(R (R (R Z1628 u24 24) u28 28) u30 30)⟩,⟨(R u49 Z2595 49),Z5998,(R u49 Z2595 49),(R u49 Z2595 49)⟩,⟨(R u127 Z3295 127),(R Z6821 u28 28),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨Z151,Z3572,(R Z6997 u70 70),Z151⟩,⟨Z925,Z4408,Z925,Z925⟩,⟨(R u104 Z2004 104),(R Z5221 u84 84),(R u104 Z2004 104),(R u104 Z2004 104)⟩,⟨(R u127 Z2841 127),Z6198,(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨(R Z374 u24 24),Z3763,Z7178,(R Z374 u24 24)⟩,⟨Z1248,Z4640,Z1248,Z1248⟩,⟨(R u108 Z2278 108),Z5460,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨(R u106 Z3010 106),Z6535,(R u106 Z3010 106),(R u106 Z3010 106)⟩⟩,⟨⟨(R u79 Z550 79),Z3996,Z7368,(R u79 Z550 79)⟩,⟨Z1436,Z4854,Z1436,Z1436⟩,⟨(R u108 Z2493 108),Z5752,(R u108 Z2493 108),(R u108 Z2493 108)⟩,⟨(R Z3203 u30 30),(R Z6727 u70 70),(R Z3203 u30 30),(R Z3203 u30 30)⟩⟩,⟨⟨(R u15 Z736 15),Z4178,(R Z7674 u28 28),(R u15 Z736 15)⟩,⟨Z1712,Z5033,Z1712,Z1712⟩,⟨Z2652,(R Z6034 u70 70),Z2652,Z2652⟩,⟨Z3328,Z6855,Z3328,Z3328⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3359,Z6862,(R u1 Z16 1)⟩,⟨(R u79 Z745 79),(R Z4194 u84 84),(R Z7684 u28 28),(R u79 Z745 79)⟩,⟨(R (R Z1761 u100 100) u102 102),Z5049,(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2661,(R Z6040 u70 70),Z2661,Z2661⟩⟩,⟨⟨Z157,Z3589,(R Z7005 u70 70),Z157⟩,⟨Z961,(R Z4432 u100 100),Z961,Z961⟩,⟨(R u104 Z2013 104),(R Z5227 u84 84),(R u104 Z2013 104),(R u104 Z2013 104)⟩,⟨(R u127 Z2852 127),Z6210,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z379 u24 24) u40 40),Z3773,(R Z7190 u28 28),(R (R Z379 u24 24) u40 40)⟩,⟨Z1265,Z4678,Z1265,Z1265⟩,⟨(R u108 (R Z2293 u100 100) 108),Z5506,(R u108 (R Z2293 u100 100) 108),(R u108 (R Z2293 u100 100) 108)⟩,⟨(R u63 Z3023 63),Z6548,(R u63 Z3023 63),(R u63 Z3023 63)⟩⟩,⟨⟨Z567,Z4006,Z7387,Z567⟩,⟨(R Z1444 u84 84),(R Z4863 u100 100),(R Z1444 u84 84),(R Z1444 u84 84)⟩,⟨(R u49 Z2515 49),(R Z5767 u100 100),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨Z3214,Z6733,Z3214,Z3214⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3439,(R Z6897 u70 70),(R u65 Z34 65)⟩,⟨(R u15 Z763 15),(R Z4232 u84 84),Z7766,(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),(R Z5070 u84 84),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨Z2700,(R Z6078 u70 70),Z2700,Z2700⟩⟩,⟨⟨Z194,Z3639,(R Z7036 u70 70),Z194⟩,⟨(R u22 Z1027 22),Z4482,(R u22 Z1027 22),(R u22 Z1027 22)⟩,⟨(R Z2104 u42 42),(R Z5254 u84 84),(R Z2104 u42 42),(R Z2104 u42 42)⟩,⟨(R u88 Z2900 88),(R Z6246 u28 28),(R u88 Z2900 88),(R u88 Z2900 88)⟩⟩,⟨⟨(R u65 Z447 65),Z3847,(R Z7228 u28 28),(R u65 Z447 65)⟩,⟨Z1318,Z4718,Z1318,Z1318⟩,⟨Z2342,(R Z5550 u100 100),Z2342,Z2342⟩,⟨(R Z3092 u44 44),Z6587,(R Z3092 u44 44),(R Z3092 u44 44)⟩⟩,⟨⟨(R u108 Z611 108),Z4046,(R Z7431 u28 28),(R u108 Z611 108)⟩,⟨Z1499,Z4917,Z1499,Z1499⟩,⟨(R u113 Z2537 113),Z5859,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3249 127),Z6760,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3496,(R (R Z6920 u28 28) u70 70),(R u65 Z70 65)⟩,⟨Z810,Z4324,Z7817,Z810⟩,⟨Z1897,Z5136,Z1897,Z1897⟩,⟨(R u38 Z2761 38),Z6104,(R u38 Z2761 38),(R u38 Z2761 38)⟩⟩,⟨⟨(R u22 Z255 22),Z3682,Z7098,(R u22 Z255 22)⟩,⟨(R (R (R u22 Z1098 22) u24 24) u30 30),Z4536,(R (R (R u22 Z1098 22) u24 24) u30 30),(R (R (R u22 Z1098 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2173 106) 108),(R (R Z5275 u84 84) u100 100),(R u108 (R u106 Z2173 106) 108),(R u108 (R u106 Z2173 106) 108)⟩,⟨(R u113 Z2953 113),Z6314,(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z486,Z3878,Z7264,Z486⟩,⟨Z1341,Z4754,Z1341,Z1341⟩,⟨(R u106 Z2375 106),Z5603,(R u106 Z2375 106),(R u106 Z2375 106)⟩,⟨Z3124,Z6660,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z658 79),Z4100,(R Z7575 u28 28),(R u79 Z658 79)⟩,⟨(R u94 (R Z1552 u86 86) 94),Z4958,(R u94 (R Z1552 u86 86) 94),(R u94 (R Z1552 u86 86) 94)⟩,⟨(R u113 Z2569 113),Z5968,(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨(R u63 Z3268 63),Z6785,(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3538,(R Z6970 u70 70),(R u65 Z127 65)⟩,⟨Z888,Z4368,Z888,Z888⟩,⟨(R u38 Z1944 38),Z5189,(R u38 Z1944 38),(R u38 Z1944 38)⟩,⟨(R (R Z2805 u86 86) u102 102),Z6170,(R (R Z2805 u86 86) u102 102),(R (R Z2805 u86 86) u102 102)⟩⟩,⟨⟨(R u79 Z328 79),Z3735,Z7142,(R u79 Z328 79)⟩,⟨(R u88 Z1218 88),(R Z4576 u100 100),(R u88 Z1218 88),(R u88 Z1218 88)⟩,⟨(R u108 Z2217 108),(R Z5306 u84 84),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z2992,Z6448,Z2992,Z2992⟩⟩,⟨⟨(R u15 Z517 15),Z3966,(R Z7333 u28 28),(R u15 Z517 15)⟩,⟨Z1390,Z4815,Z1390,Z1390⟩,⟨(R u127 (R u79 Z2437 79) 127),(R Z5713 u100 100),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u127 Z3165 127),Z6711,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u94 Z707 94),Z4142,(R Z7649 u28 28),(R u94 Z707 94)⟩,⟨(R u94 (R u88 Z1646 88) 94),Z4999,(R u94 (R u88 Z1646 88) 94),(R u94 (R u88 Z1646 88) 94)⟩,⟨(R u49 Z2610 49),Z6014,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨(R u127 Z3300 127),Z6839,(R u127 Z3300 127),(R u127 Z3300 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3395,Z6878,(R u65 Z21 65)⟩,⟨(R u79 Z749 79),(R Z4199 u84 84),Z7733,(R u79 Z749 79)⟩,⟨Z1772,Z5054,Z1772,Z1772⟩,⟨Z2667,(R Z6052 u70 70),Z2667,Z2667⟩⟩,⟨⟨Z161,Z3596,(R Z7012 u70 70),Z161⟩,⟨(R Z967 u84 84),Z4450,(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u104 Z2066 104),(R Z5232 u84 84),(R u104 Z2066 104),(R u104 Z2066 104)⟩,⟨(R Z2880 u40 40),Z6220,(R Z2880 u40 40),(R Z2880 u40 40)⟩⟩,⟨⟨(R u104 (R u88 Z398 88) 104),Z3797,Z7196,(R u104 (R u88 Z398 88) 104)⟩,⟨Z1286,Z4692,Z1286,Z1286⟩,⟨Z2313,(R Z5532 u100 100),Z2313,Z2313⟩,⟨(R u127 Z3045 127),Z6559,(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R (R Z589 u28 28) u44 44),(R Z4010 u100 100),Z7396,(R (R Z589 u28 28) u44 44)⟩,⟨(R Z1469 u30 30),(R Z4867 u100 100),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R u113 Z2525 113),(R Z5780 u100 100),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u94 Z3221 94),Z6739,(R u94 Z3221 94),(R u94 Z3221 94)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3455,(R Z6901 u70 70),(R u1 Z38 1)⟩,⟨(R u15 Z767 15),(R Z4239 u84 84),Z7773,(R u15 Z767 15)⟩,⟨Z1828,Z5099,Z1828,Z1828⟩,⟨(R u49 Z2719 49),(R Z6088 u70 70),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3647,Z7044,(R u1 Z207 1)⟩,⟨Z1063,Z4500,Z1063,Z1063⟩,⟨(R u106 Z2110 106),(R Z5260 u84 84),(R u106 Z2110 106),(R u106 Z2110 106)⟩,⟨(R u104 (R u88 Z2905 88) 104),Z6264,(R u104 (R u88 Z2905 88) 104),(R u104 (R u88 Z2905 88) 104)⟩⟩,⟨⟨Z459,Z3859,(R Z7234 u28 28),Z459⟩,⟨Z1322,Z4726,Z1322,Z1322⟩,⟨Z2347,Z5575,Z2347,Z2347⟩,⟨(R (R Z3096 u28 28) u44 44),Z6596,(R (R Z3096 u28 28) u44 44),(R (R Z3096 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z622 15),(R Z4056 u84 84),Z7450,(R u15 Z622 15)⟩,⟨(R u94 Z1532 94),(R Z4922 u84 84),(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨Z2541,Z5867,Z2541,Z2541⟩,⟨(R u127 Z3253 127),Z6764,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3506,(R Z6936 u70 70),(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4332 u100 100),Z7850,(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1920 u102 102),Z5145,(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u22 Z2768 22),Z6120,(R u22 Z2768 22),(R u22 Z2768 22)⟩⟩,⟨⟨(R u22 Z261 22),Z3688,(R Z7114 u28 28),(R u22 Z261 22)⟩,⟨Z1148,Z4542,Z1148,Z1148⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5288 u84 84),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z2961,Z6339,Z2961,Z2961⟩⟩,⟨⟨(R u106 Z492 106),Z3882,Z7279,(R u106 Z492 106)⟩,⟨Z1369,Z4766,Z1369,Z1369⟩,⟨(R u106 Z2381 106),Z5647,(R u106 Z2381 106),(R u106 Z2381 106)⟩,⟨(R u63 Z3128 63),Z6672,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨Z671,Z4109,Z7593,Z671⟩,⟨(R u63 (R u15 Z1573 15) 63),Z4964,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2573 113),(R Z5984 u28 28),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨(R u63 Z3272 63),Z6792,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨Z139,Z3543,(R (R Z6976 u28 28) u70 70),Z139⟩,⟨(R (R Z913 u84 84) u86 86),Z4380,(R (R Z913 u84 84) u86 86),(R (R Z913 u84 84) u86 86)⟩,⟨(R (R u38 Z1948 38) u40 40),(R Z5210 u84 84),(R (R u38 Z1948 38) u40 40),(R (R u38 Z1948 38) u40 40)⟩,⟨(R u63 Z2820 63),Z6182,(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3741,Z7168,(R u79 Z340 79)⟩,⟨(R u88 (R (R Z1231 u84 84) u86 86) 88),(R Z4584 u100 100),(R u88 (R (R Z1231 u84 84) u86 86) 88),(R u88 (R (R Z1231 u84 84) u86 86) 88)⟩,⟨Z2235,(R Z5310 u84 84),Z2235,Z2235⟩,⟨Z3002,(R Z6460 u28 28),Z3002,Z3002⟩⟩,⟨⟨(R u15 Z525 15),Z3978,(R Z7342 u28 28),(R u15 Z525 15)⟩,⟨Z1423,Z4824,Z1423,Z1423⟩,⟨Z2454,Z5728,Z2454,Z2454⟩,⟨Z3182,(R Z6715 u70 70),Z3182,Z3182⟩⟩,⟨⟨(R Z719 u70 70),(R Z4152 u100 100),(R Z7654 u28 28),(R Z719 u70 70)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5008,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2632 113),Z6023,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3319,Z6846,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3417,Z6882,(R u65 Z25 65)⟩,⟨(R u79 Z753 79),(R Z4206 u84 84),Z7744,(R u79 Z753 79)⟩,⟨Z1783,(R Z5060 u84 84),Z1783,Z1783⟩,⟨Z2678,(R Z6063 u70 70),Z2678,Z2678⟩⟩,⟨⟨Z165,Z3616,(R Z7023 u70 70),Z165⟩,⟨Z980,Z4460,Z980,Z980⟩,⟨(R u104 (R (R Z2079 u100 100) u102 102) 104),(R (R Z5237 u84 84) u100 100),(R u104 (R (R Z2079 u100 100) u102 102) 104),(R u104 (R (R Z2079 u100 100) u102 102) 104)⟩,⟨(R (R Z2884 u24 24) u40 40),Z6227,(R (R Z2884 u24 24) u40 40),(R (R Z2884 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z411 1),Z3826,(R Z7215 u28 28),(R u1 Z411 1)⟩,⟨Z1297,Z4700,Z1297,Z1297⟩,⟨Z2326,Z5539,Z2326,Z2326⟩,⟨(R u127 Z3056 127),Z6564,(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u108 Z595 108),Z4028,Z7417,(R u108 Z595 108)⟩,⟨(R u94 Z1479 94),Z4899,(R u94 Z1479 94),(R u94 Z1479 94)⟩,⟨(R u113 Z2529 113),(R Z5785 u100 100),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3232 63),Z6747,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,(R Z6907 u70 70),(R u1 Z42 1)⟩,⟨(R u79 Z787 79),(R Z4248 u84 84),Z7794,(R u79 Z787 79)⟩,⟨(R (R Z1844 u40 40) u44 44),(R Z5105 u100 100),(R (R Z1844 u40 40) u44 44),(R (R Z1844 u40 40) u44 44)⟩,⟨(R u113 Z2733 113),(R Z6094 u70 70),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3658,Z7052,(R u65 Z232 65)⟩,⟨(R Z1072 u86 86),Z4512,(R Z1072 u86 86),(R Z1072 u86 86)⟩,⟨(R u108 (R u106 Z2163 106) 108),(R Z5265 u84 84),(R u108 (R u106 Z2163 106) 108),(R u108 (R u106 Z2163 106) 108)⟩,⟨(R u49 Z2926 49),Z6286,(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨Z471,Z3863,Z7248,Z471⟩,⟨(R u94 Z1326 94),(R Z4734 u84 84),(R u94 Z1326 94),(R u94 Z1326 94)⟩,⟨Z2352,Z5579,Z2352,Z2352⟩,⟨(R u108 Z3107 108),Z6615,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u15 Z634 15),Z4072,Z7466,(R u15 Z634 15)⟩,⟨(R u94 Z1539 94),(R Z4929 u84 84),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u49 Z2545 49),Z5890,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3258 127),Z6770,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3515,(R Z6943 u70 70),(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z856 65) 113),Z4352,(R u113 (R u65 Z856 65) 113),(R u113 (R u65 Z856 65) 113)⟩,⟨(R u38 Z1930 38),(R Z5153 u100 100),(R u38 Z1930 38),(R u38 Z1930 38)⟩,⟨(R u38 (R u22 Z2773 22) 38),Z6136,(R u38 (R u22 Z2773 22) 38),(R u38 (R u22 Z2773 22) 38)⟩⟩,⟨⟨Z300,Z3704,Z7129,Z300⟩,⟨(R u88 Z1158 88),Z4552,(R u88 Z1158 88),(R u88 Z1158 88)⟩,⟨(R u106 Z2182 106),(R Z5298 u84 84),(R u106 Z2182 106),(R u106 Z2182 106)⟩,⟨Z2972,Z6348,Z2972,Z2972⟩⟩,⟨⟨(R u106 Z500 106),Z3895,Z7290,(R u106 Z500 106)⟩,⟨Z1376,(R Z4776 u84 84),Z1376,Z1376⟩,⟨Z2390,(R Z5668 u100 100),Z2390,Z2390⟩,⟨(R u63 Z3139 63),Z6696,(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨Z689,Z4120,Z7604,Z689⟩,⟨(R u127 (R u79 Z1599 79) 127),Z4975,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2577 113),Z5994,(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨(R u127 Z3292 127),Z6817,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩,⟨⟨⟨Z148,Z3561,(R (R Z6981 u28 28) u70 70),Z148⟩,⟨Z922,Z4400,Z922,Z922⟩,⟨(R Z1999 u40 40),(R Z5218 u84 84),(R Z1999 u40 40),(R Z1999 u40 40)⟩,⟨(R u127 Z2834 127),Z6194,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3760,Z7173,(R u79 Z346 79)⟩,⟨Z1235,Z4634,Z1235,Z1235⟩,⟨(R u108 (R u106 Z2272 106) 108),Z5427,(R u108 (R u106 Z2272 106) 108),(R u108 (R u106 Z2272 106) 108)⟩,⟨Z3006,(R Z6488 u28 28),Z3006,Z3006⟩⟩,⟨⟨(R u79 Z543 79),Z3990,Z7361,(R u79 Z543 79)⟩,⟨Z1430,Z4838,Z1430,Z1430⟩,⟨(R Z2478 u40 40),Z5749,(R Z2478 u40 40),(R Z2478 u40 40)⟩,⟨(R Z3200 u30 30),(R Z6722 u70 70),(R Z3200 u30 30),(R Z3200 u30 30)⟩⟩,⟨⟨(R u15 Z731 15),Z4172,(R Z7661 u28 28),(R u15 Z731 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5018 u100 100),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2636 113),(R Z6030 u70 70),(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3324,Z6852,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3433,(R Z6888 u70 70),(R u65 Z29 65)⟩,⟨(R u15 Z759 15),(R (R Z4216 u84 84) u100 100),Z7755,(R u15 Z759 15)⟩,⟨Z1791,(R Z5065 u84 84),Z1791,Z1791⟩,⟨(R (R Z2696 u84 84) u100 100),(R Z6068 u70 70),(R (R Z2696 u84 84) u100 100),(R (R Z2696 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z190 u84 84) u100 100),Z3620,(R Z7032 u70 70),(R (R Z190 u84 84) u100 100)⟩,⟨(R (R Z996 u24 24) u28 28),Z4468,(R (R Z996 u24 24) u28 28),(R (R Z996 u24 24) u28 28)⟩,⟨Z2083,(R Z5247 u84 84),Z2083,Z2083⟩,⟨(R u88 Z2892 88),Z6232,(R u88 Z2892 88),(R u88 Z2892 88)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,Z7223,(R u65 Z434 65)⟩,⟨(R (R Z1314 u28 28) u30 30),Z4710,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2338,(R Z5546 u100 100),Z2338,Z2338⟩,⟨(R u127 Z3063 127),Z6570,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u108 Z606 108),Z4036,(R Z7424 u28 28),(R u108 Z606 108)⟩,⟨(R u94 Z1483 94),Z4910,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨(R u113 Z2533 113),Z5828,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u63 Z3238 63),(R Z6752 u28 28),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,(R Z6914 u70 70),(R u65 Z63 65)⟩,⟨(R u79 Z791 79),Z4316,Z7812,(R u79 Z791 79)⟩,⟨(R u38 Z1875 38),Z5113,(R u38 Z1875 38),(R u38 Z1875 38)⟩,⟨(R u113 Z2744 113),(R Z6099 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3672,Z7080,(R u65 Z239 65)⟩,⟨(R u22 Z1083 22),Z4524,(R u22 Z1083 22),(R u22 Z1083 22)⟩,⟨(R u106 Z2167 106),(R (R Z5271 u84 84) u100 100),(R u106 Z2167 106),(R u106 Z2167 106)⟩,⟨(R u113 Z2940 113),Z6300,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R Z482 u42 42),Z3873,Z7255,(R Z482 u42 42)⟩,⟨Z1330,Z4747,Z1330,Z1330⟩,⟨(R u38 Z2362 38),Z5585,(R u38 Z2362 38),(R u38 Z2362 38)⟩,⟨(R u108 Z3114 108),Z6624,(R u108 Z3114 108),(R u108 Z3114 108)⟩⟩,⟨⟨(R u79 Z647 79),(R Z4082 u100 100),Z7485,(R u79 Z647 79)⟩,⟨(R u94 (R Z1548 u86 86) 94),(R Z4934 u84 84),(R u94 (R Z1548 u86 86) 94),(R u94 (R Z1548 u86 86) 94)⟩,⟨(R u49 Z2549 49),(R Z5956 u70 70),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨(R u127 Z3263 127),Z6778,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3531,(R Z6961 u70 70),(R u65 Z116 65)⟩,⟨(R u22 Z876 22),Z4360,(R u22 Z876 22),(R u22 Z876 22)⟩,⟨(R u38 Z1934 38),Z5179,(R u38 Z1934 38),(R u38 Z1934 38)⟩,⟨(R Z2801 u86 86),Z6156,(R Z2801 u86 86),(R Z2801 u86 86)⟩⟩,⟨⟨(R u15 Z309 15),Z3721,Z7135,(R u15 Z309 15)⟩,⟨Z1174,(R Z4568 u100 100),Z1174,Z1174⟩,⟨(R Z2210 u44 44),(R Z5302 u84 84),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z2988 u42 42),Z6428,(R Z2988 u42 42),(R Z2988 u42 42)⟩⟩,⟨⟨(R u106 Z504 106),Z3922,Z7304,(R u106 Z504 106)⟩,⟨Z1383,(R Z4781 u84 84),Z1383,Z1383⟩,⟨(R u63 (R u15 Z2411 15) 63),Z5706,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3153 127),Z6703,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R Z695 u30 30),Z4132,Z7632,(R Z695 u30 30)⟩,⟨(R (R Z1629 u28 28) u30 30),Z4987,(R (R Z1629 u28 28) u30 30),(R (R Z1629 u28 28) u30 30)⟩,⟨(R u49 Z2596 49),Z5999,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨(R u127 Z3296 127),(R Z6823 u28 28),(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩,⟨⟨⟨Z153,Z3574,(R Z6998 u70 70),Z153⟩,⟨Z926,Z4412,Z926,Z926⟩,⟨(R u104 Z2006 104),(R Z5222 u84 84),(R u104 Z2006 104),(R u104 Z2006 104)⟩,⟨(R u127 Z2846 127),Z6200,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨(R Z375 u40 40),Z3764,Z7179,(R Z375 u40 40)⟩,⟨Z1259,Z4644,Z1259,Z1259⟩,⟨(R u108 (R u106 Z2280 106) 108),(R Z5469 u100 100),(R u108 (R u106 Z2280 106) 108),(R u108 (R u106 Z2280 106) 108)⟩,⟨(R u106 Z3011 106),Z6536,(R u106 Z3011 106),(R u106 Z3011 106)⟩⟩,⟨⟨(R u79 Z555 79),Z3998,Z7374,(R u79 Z555 79)⟩,⟨Z1439,Z4855,Z1439,Z1439⟩,⟨(R u108 (R u104 Z2497 104) 108),(R Z5762 u100 100),(R u108 (R u104 Z2497 104) 108),(R u108 (R u104 Z2497 104) 108)⟩,⟨Z3208,(R Z6728 u70 70),Z3208,Z3208⟩⟩,⟨⟨(R u15 Z741 15),Z4180,(R Z7675 u28 28),(R u15 Z741 15)⟩,⟨(R u38 Z1724 38),Z5034,(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2655,(R Z6035 u70 70),Z2655,Z2655⟩,⟨Z3351,Z6857,Z3351,Z3351⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3392,Z6870,(R u1 Z18 1)⟩,⟨(R u79 Z746 79),(R Z4196 u84 84),(R Z7685 u28 28),(R u79 Z746 79)⟩,⟨Z1765,Z5051,Z1765,Z1765⟩,⟨Z2664,(R Z6042 u70 70),Z2664,Z2664⟩⟩,⟨⟨Z158,Z3591,(R Z7006 u70 70),Z158⟩,⟨(R Z964 u84 84),Z4438,(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z2029,(R Z5229 u84 84),Z2029,Z2029⟩,⟨Z2855,Z6212,Z2855,Z2855⟩⟩,⟨⟨(R u88 Z385 88),Z3774,Z7192,(R u88 Z385 88)⟩,⟨Z1282,Z4680,Z1282,Z1282⟩,⟨Z2295,(R Z5522 u100 100),Z2295,Z2295⟩,⟨(R u63 Z3024 63),Z6555,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨Z576,Z4007,Z7392,Z576⟩,⟨(R Z1445 u84 84),(R Z4864 u100 100),(R Z1445 u84 84),(R Z1445 u84 84)⟩,⟨(R u49 Z2516 49),(R Z5775 u100 100),(R u49 Z2516 49),(R u49 Z2516 49)⟩,⟨(R u94 Z3216 94),Z6735,(R u94 Z3216 94),(R u94 Z3216 94)⟩⟩⟩,⟨⟨⟨Z35,Z3445,(R Z6898 u70 70),Z35⟩,⟨(R u15 Z764 15),(R Z4234 u84 84),Z7767,(R u15 Z764 15)⟩,⟨Z1817,(R Z5071 u84 84),Z1817,Z1817⟩,⟨(R u49 Z2701 49),(R Z6079 u70 70),(R u49 Z2701 49),(R u49 Z2701 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3641,Z7038,(R u1 Z200 1)⟩,⟨(R u22 Z1031 22),Z4494,(R u22 Z1031 22),(R u22 Z1031 22)⟩,⟨(R Z2105 u42 42),(R Z5255 u84 84),(R Z2105 u42 42),(R Z2105 u42 42)⟩,⟨(R u104 (R u88 Z2901 88) 104),(R Z6248 u28 28),(R u104 (R u88 Z2901 88) 104),(R u104 (R u88 Z2901 88) 104)⟩⟩,⟨⟨(R u65 Z449 65),Z3848,(R Z7229 u28 28),(R u65 Z449 65)⟩,⟨(R u94 Z1319 94),Z4720,(R u94 Z1319 94),(R u94 Z1319 94)⟩,⟨Z2343,Z5562,Z2343,Z2343⟩,⟨(R Z3093 u28 28),Z6588,(R Z3093 u28 28),(R Z3093 u28 28)⟩⟩,⟨⟨Z612,Z4048,(R Z7432 u28 28),Z612⟩,⟨(R u94 Z1527 94),Z4918,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u113 Z2538 113),Z5860,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3250 127),Z6761,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3498,(R Z6929 u70 70),(R u65 Z71 65)⟩,⟨Z811,Z4326,Z7838,Z811⟩,⟨Z1911,(R Z5138 u100 100),Z1911,Z1911⟩,⟨(R u22 Z2762 22),Z6108,(R u22 Z2762 22),(R u22 Z2762 22)⟩⟩,⟨⟨(R u38 Z256 38),Z3683,Z7104,(R u38 Z256 38)⟩,⟨(R (R (R u22 Z1100 22) u24 24) u30 30),Z4538,(R (R (R u22 Z1100 22) u24 24) u30 30),(R (R (R u22 Z1100 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2174 106) 108),(R (R Z5276 u84 84) u100 100),(R u108 (R u106 Z2174 106) 108),(R u108 (R u106 Z2174 106) 108)⟩,⟨(R u113 Z2955 113),Z6316,(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z488,Z3879,Z7268,Z488⟩,⟨(R Z1363 u28 28),Z4757,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2377,Z5604,Z2377,Z2377⟩,⟨(R u63 Z3125 63),Z6667,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4104,(R Z7576 u28 28),(R u79 Z659 79)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z4960,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2570 113),Z5970,(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨(R u63 Z3269 63),Z6789,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3539,(R (R Z6972 u28 28) u70 70),(R u65 Z128 65)⟩,⟨Z910,Z4370,Z910,Z910⟩,⟨(R (R u38 Z1945 38) u40 40),Z5190,(R (R u38 Z1945 38) u40 40),(R (R u38 Z1945 38) u40 40)⟩,⟨Z2806,Z6172,Z2806,Z2806⟩⟩,⟨⟨(R u79 Z331 79),Z3737,Z7144,(R u79 Z331 79)⟩,⟨(R u88 Z1228 88),(R Z4577 u100 100),(R u88 Z1228 88),(R u88 Z1228 88)⟩,⟨(R u108 Z2223 108),(R Z5307 u84 84),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨(R u106 Z2994 106),(R Z6454 u28 28),(R u106 Z2994 106),(R u106 Z2994 106)⟩⟩,⟨⟨(R u15 Z518 15),Z3970,(R Z7334 u28 28),(R u15 Z518 15)⟩,⟨Z1392,(R Z4816 u100 100),Z1392,Z1392⟩,⟨(R u127 (R u79 Z2443 79) 127),(R Z5714 u100 100),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3166 127),Z6712,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u94 Z709 94),Z4144,(R Z7650 u28 28),(R u94 Z709 94)⟩,⟨(R u94 (R u88 Z1647 88) 94),Z5001,(R u94 (R u88 Z1647 88) 94),(R u94 (R u88 Z1647 88) 94)⟩,⟨(R u113 Z2621 113),Z6015,(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3316,Z6840,Z3316,Z3316⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3397,Z6879,(R u65 Z22 65)⟩,⟨(R u79 Z750 79),(R Z4200 u84 84),Z7735,(R u79 Z750 79)⟩,⟨Z1773,Z5055,Z1773,Z1773⟩,⟨Z2668,(R (R Z6054 u28 28) u70 70),Z2668,Z2668⟩⟩,⟨⟨Z162,Z3613,(R Z7013 u70 70),Z162⟩,⟨Z969,Z4452,Z969,Z969⟩,⟨(R u104 Z2076 104),(R Z5233 u84 84),(R u104 Z2076 104),(R u104 Z2076 104)⟩,⟨(R Z2881 u24 24),Z6222,(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u104 (R u88 Z399 88) 104),Z3799,Z7198,(R u104 (R u88 Z399 88) 104)⟩,⟨Z1287,Z4694,Z1287,Z1287⟩,⟨Z2317,Z5534,Z2317,Z2317⟩,⟨(R u127 Z3049 127),Z6560,(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R (R Z590 u28 28) u44 44),(R Z4012 u100 100),(R Z7411 u28 28),(R (R Z590 u28 28) u44 44)⟩,⟨(R Z1470 u30 30),Z4890,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u113 Z2526 113),(R Z5781 u100 100),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u94 Z3222 94),Z6744,(R u94 Z3222 94),(R u94 Z3222 94)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3456,(R Z6902 u70 70),(R u1 Z39 1)⟩,⟨(R u15 Z768 15),(R Z4240 u84 84),Z7791,(R u15 Z768 15)⟩,⟨Z1834,Z5101,Z1834,Z1834⟩,⟨(R u113 Z2727 113),(R Z6090 u70 70),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨(R u1 Z211 1),Z3649,Z7049,(R u1 Z211 1)⟩,⟨Z1064,Z4502,Z1064,Z1064⟩,⟨(R u106 Z2115 106),(R Z5262 u84 84),(R u106 Z2115 106),(R u106 Z2115 106)⟩,⟨Z2912,Z6272,Z2912,Z2912⟩⟩,⟨⟨Z460,Z3860,(R Z7235 u28 28),Z460⟩,⟨Z1323,Z4728,Z1323,Z1323⟩,⟨Z2348,Z5576,Z2348,Z2348⟩,⟨(R (R Z3097 u28 28) u44 44),Z6599,(R (R Z3097 u28 28) u44 44),(R (R Z3097 u28 28) u44 44)⟩⟩,⟨⟨(R u15 Z631 15),Z4062,Z7451,(R u15 Z631 15)⟩,⟨(R u94 Z1533 94),(R Z4923 u84 84),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u49 Z2542 49),Z5869,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u127 Z3254 127),Z6766,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3510,(R Z6937 u70 70),(R u1 Z90 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4346,Z7851,(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1922 u102 102),Z5147,(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u38 (R u22 Z2769 22) 38),(R Z6124 u28 28),(R u38 (R u22 Z2769 22) 38),(R u38 (R u22 Z2769 22) 38)⟩⟩,⟨⟨(R u38 Z262 38),Z3697,(R Z7115 u28 28),(R u38 Z262 38)⟩,⟨(R Z1153 u24 24),Z4544,(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨(R u108 (R u106 Z2178 106) 108),(R Z5289 u84 84),(R u108 (R u106 Z2178 106) 108),(R u108 (R u106 Z2178 106) 108)⟩,⟨Z2965,Z6344,Z2965,Z2965⟩⟩,⟨⟨Z496,Z3883,Z7280,Z496⟩,⟨Z1370,(R Z4770 u84 84),Z1370,Z1370⟩,⟨Z2384,Z5650,Z2384,Z2384⟩,⟨(R u63 Z3136 63),Z6691,(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨Z678,Z4111,Z7594,Z678⟩,⟨(R u127 (R u79 Z1589 79) 127),Z4965,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2574 113),Z5990,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨(R u63 Z3273 63),Z6808,(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨Z141,Z3553,(R (R Z6978 u28 28) u70 70),Z141⟩,⟨(R Z914 u84 84),(R Z4384 u100 100),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R u38 Z1950 38) u40 40),(R (R Z5212 u84 84) u100 100),(R (R u38 Z1950 38) u40 40),(R (R u38 Z1950 38) u40 40)⟩,⟨(R u63 Z2821 63),Z6184,(R u63 Z2821 63),(R u63 Z2821 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3756,Z7169,(R u79 Z341 79)⟩,⟨(R u88 (R Z1232 u86 86) 88),(R Z4588 u100 100),(R u88 (R Z1232 u86 86) 88),(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2241,(R Z5311 u84 84),Z2241,Z2241⟩,⟨(R u106 Z3003 106),(R Z6472 u28 28),(R u106 Z3003 106),(R u106 Z3003 106)⟩⟩,⟨⟨(R u15 Z530 15),Z3980,Z7353,(R u15 Z530 15)⟩,⟨Z1424,Z4825,Z1424,Z1424⟩,⟨(R (R Z2475 u40 40) u44 44),Z5744,(R (R Z2475 u40 40) u44 44),(R (R Z2475 u40 40) u44 44)⟩,⟨Z3188,(R Z6716 u70 70),Z3188,Z3188⟩⟩,⟨⟨(R u15 Z726 15),Z4160,(R Z7656 u28 28),(R u15 Z726 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5009,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2633 113),Z6024,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3320,Z6847,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3418,Z6883,(R u65 Z26 65)⟩,⟨(R u79 Z754 79),(R Z4210 u84 84),Z7745,(R u79 Z754 79)⟩,⟨Z1786,(R Z5061 u84 84),Z1786,Z1786⟩,⟨Z2684,(R Z6064 u70 70),Z2684,Z2684⟩⟩,⟨⟨Z167,Z3617,(R Z7024 u70 70),Z167⟩,⟨Z986,Z4462,Z986,Z986⟩,⟨(R u104 (R Z2080 u102 102) 104),(R Z5241 u84 84),(R u104 (R Z2080 u102 102) 104),(R u104 (R Z2080 u102 102) 104)⟩,⟨(R (R Z2885 u24 24) u40 40),Z6228,(R (R Z2885 u24 24) u40 40),(R (R Z2885 u24 24) u40 40)⟩⟩,⟨⟨(R u1 Z414 1),Z3827,Z7217,(R u1 Z414 1)⟩,⟨Z1298,Z4704,Z1298,Z1298⟩,⟨Z2329,Z5540,Z2329,Z2329⟩,⟨(R u127 Z3057 127),Z6566,(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u108 Z600 108),Z4030,Z7419,(R u108 Z600 108)⟩,⟨(R u94 Z1480 94),Z4900,(R u94 Z1480 94),(R u94 Z1480 94)⟩,⟨(R u113 Z2530 113),(R Z5786 u100 100),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3233 63),Z6748,(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,(R Z6908 u70 70),(R u1 Z43 1)⟩,⟨(R u79 Z788 79),(R Z4250 u84 84),Z7804,(R u79 Z788 79)⟩,⟨Z1871,Z5109,Z1871,Z1871⟩,⟨(R u113 Z2738 113),(R Z6095 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,Z7064,(R u65 Z233 65)⟩,⟨(R Z1074 u86 86),(R Z4514 u100 100),(R Z1074 u86 86),(R Z1074 u86 86)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5266 u84 84),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨(R u49 Z2929 49),Z6288,(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨Z473,Z3864,Z7249,Z473⟩,⟨(R u94 Z1327 94),Z4737,(R u94 Z1327 94),(R u94 Z1327 94)⟩,⟨(R u38 Z2356 38),Z5581,(R u38 Z2356 38),(R u38 Z2356 38)⟩,⟨(R u108 Z3109 108),Z6616,(R u108 Z3109 108),(R u108 Z3109 108)⟩⟩,⟨⟨Z643,Z4076,Z7467,Z643⟩,⟨(R u94 Z1542 94),(R Z4931 u84 84),(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u49 Z2546 49),Z5918,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3259 127),Z6775,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3527,(R Z6944 u70 70),(R u1 Z101 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4354,(R u113 (R u65 Z857 65) 113),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u38 Z1931 38),(R Z5154 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2781,Z6139,Z2781,Z2781⟩⟩,⟨⟨(R u15 Z302 15),Z3706,Z7131,(R u15 Z302 15)⟩,⟨(R u88 Z1159 88),(R Z4557 u100 100),(R u88 Z1159 88),(R u88 Z1159 88)⟩,⟨(R u106 Z2187 106),(R Z5299 u84 84),(R u106 Z2187 106),(R u106 Z2187 106)⟩,⟨Z2976,Z6410,Z2976,Z2976⟩⟩,⟨⟨(R u106 Z501 106),Z3898,Z7291,(R u106 Z501 106)⟩,⟨Z1377,(R Z4778 u84 84),Z1377,Z1377⟩,⟨(R u106 Z2393 106),(R Z5669 u100 100),(R u106 Z2393 106),(R u106 Z2393 106)⟩,⟨(R u63 Z3140 63),Z6699,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R Z692 u30 30),(R Z4122 u84 84),Z7610,(R Z692 u30 30)⟩,⟨Z1606,Z4976,Z1606,Z1606⟩,⟨Z2593,Z5995,Z2593,Z2593⟩,⟨(R u127 Z3293 127),(R Z6819 u28 28),(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩,⟨⟨⟨Z149,Z3564,(R Z6992 u70 70),Z149⟩,⟨Z923,Z4404,Z923,Z923⟩,⟨(R Z2001 u40 40),(R Z5219 u84 84),(R Z2001 u40 40),(R Z2001 u40 40)⟩,⟨(R u127 Z2837 127),Z6195,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z349,Z3761,Z7175,Z349⟩,⟨Z1236,Z4636,Z1236,Z1236⟩,⟨(R u108 Z2274 108),Z5429,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u106 Z3007 106),(R Z6492 u28 28),(R u106 Z3007 106),(R u106 Z3007 106)⟩⟩,⟨⟨(R u79 Z544 79),Z3992,Z7366,(R u79 Z544 79)⟩,⟨Z1432,(R Z4839 u100 100),Z1432,Z1432⟩,⟨(R (R Z2479 u40 40) u44 44),Z5750,(R (R Z2479 u40 40) u44 44),(R (R Z2479 u40 40) u44 44)⟩,⟨(R Z3201 u30 30),(R Z6723 u70 70),(R Z3201 u30 30),(R Z3201 u30 30)⟩⟩,⟨⟨(R u15 Z732 15),Z4174,(R Z7663 u28 28),(R u15 Z732 15)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5019 u100 100),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨Z2645,(R Z6031 u70 70),Z2645,Z2645⟩,⟨Z3325,Z6853,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3434,(R (R Z6889 u28 28) u70 70),(R u65 Z30 65)⟩,⟨(R u15 Z760 15),(R Z4222 u84 84),Z7763,(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),(R Z5067 u84 84),(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2697 u84 84) u100 100),(R Z6070 u70 70),(R (R Z2697 u84 84) u100 100),(R (R Z2697 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z191 u84 84) u100 100),Z3632,(R Z7033 u70 70),(R (R Z191 u84 84) u100 100)⟩,⟨Z1023,Z4470,Z1023,Z1023⟩,⟨Z2095,(R (R Z5248 u84 84) u100 100),Z2095,Z2095⟩,⟨(R u104 (R u88 Z2895 88) 104),Z6234,(R u104 (R u88 Z2895 88) 104),(R u104 (R u88 Z2895 88) 104)⟩⟩,⟨⟨(R u65 Z437 65),Z3831,Z7224,(R u65 Z437 65)⟩,⟨(R u94 Z1315 94),Z4712,(R u94 Z1315 94),(R u94 Z1315 94)⟩,⟨Z2339,(R Z5547 u100 100),Z2339,Z2339⟩,⟨Z3068,Z6572,Z3068,Z3068⟩⟩,⟨⟨(R u108 Z607 108),Z4038,(R Z7425 u28 28),(R u108 Z607 108)⟩,⟨Z1490,(R Z4911 u100 100),Z1490,Z1490⟩,⟨(R u113 Z2534 113),Z5835,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3241 63),Z6754,(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3489,(R Z6915 u70 70),(R u65 Z64 65)⟩,⟨(R u79 Z792 79),Z4318,Z7813,(R u79 Z792 79)⟩,⟨(R u38 Z1879 38),(R Z5128 u100 100),(R u38 Z1879 38),(R u38 Z1879 38)⟩,⟨(R u113 Z2745 113),(R Z6100 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3675,Z7081,(R Z244 u70 70)⟩,⟨(R u22 Z1086 22),Z4530,(R u22 Z1086 22),(R u22 Z1086 22)⟩,⟨(R u106 Z2168 106),(R (R Z5272 u84 84) u100 100),(R u106 Z2168 106),(R u106 Z2168 106)⟩,⟨(R u113 Z2943 113),Z6310,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R Z483 u42 42),Z3874,Z7256,(R Z483 u42 42)⟩,⟨(R u94 Z1331 94),Z4749,(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨(R u38 Z2363 38),Z5586,(R u38 Z2363 38),(R u38 Z2363 38)⟩,⟨(R u108 Z3116 108),Z6627,(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u79 Z648 79),(R Z4084 u100 100),Z7486,(R u79 Z648 79)⟩,⟨(R u94 Z1549 94),(R Z4935 u84 84),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u49 Z2550 49),Z5960,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨(R u63 Z3265 63),(R Z6781 u28 28),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3533,(R Z6967 u70 70),(R u65 Z117 65)⟩,⟨(R u22 Z877 22),Z4362,(R u22 Z877 22),(R u22 Z877 22)⟩,⟨(R u38 Z1941 38),Z5183,(R u38 Z1941 38),(R u38 Z1941 38)⟩,⟨(R (R Z2802 u86 86) u102 102),Z6163,(R (R Z2802 u86 86) u102 102),(R (R Z2802 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z315 15),Z3722,Z7136,(R u15 Z315 15)⟩,⟨Z1181,(R Z4572 u100 100),Z1181,Z1181⟩,⟨(R Z2211 u44 44),(R Z5303 u84 84),(R Z2211 u44 44),(R Z2211 u44 44)⟩,⟨(R Z2989 u42 42),Z6436,(R Z2989 u42 42),(R Z2989 u42 42)⟩⟩,⟨⟨Z506,(R Z3934 u100 100),Z7305,Z506⟩,⟨Z1387,(R Z4782 u84 84),Z1387,Z1387⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5709 u100 100),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3154 127),Z6704,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R Z696 u30 30),Z4136,(R Z7643 u28 28),(R Z696 u30 30)⟩,⟨(R (R Z1630 u24 24) u30 30),Z4989,(R (R Z1630 u24 24) u30 30),(R (R Z1630 u24 24) u30 30)⟩,⟨(R u49 Z2597 49),Z6000,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨(R u127 Z3297 127),(R Z6825 u28 28),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨Z154,Z3575,(R Z6999 u70 70),Z154⟩,⟨Z940,Z4420,Z940,Z940⟩,⟨(R u104 Z2007 104),(R Z5223 u84 84),(R u104 Z2007 104),(R u104 Z2007 104)⟩,⟨(R u127 Z2847 127),Z6202,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R (R Z376 u24 24) u40 40),Z3765,Z7184,(R (R Z376 u24 24) u40 40)⟩,⟨Z1260,Z4646,Z1260,Z1260⟩,⟨(R u108 (R u106 Z2281 106) 108),(R Z5470 u100 100),(R u108 (R u106 Z2281 106) 108),(R u108 (R u106 Z2281 106) 108)⟩,⟨Z3013,Z6539,Z3013,Z3013⟩⟩,⟨⟨(R u79 Z557 79),Z4000,Z7375,(R u79 Z557 79)⟩,⟨(R Z1441 u84 84),Z4857,(R Z1441 u84 84),(R Z1441 u84 84)⟩,⟨(R u108 (R u104 Z2498 104) 108),(R Z5764 u100 100),(R u108 (R u104 Z2498 104) 108),(R u108 (R u104 Z2498 104) 108)⟩,⟨(R u94 Z3210 94),(R Z6729 u70 70),(R u94 Z3210 94),(R u94 Z3210 94)⟩⟩,⟨⟨(R u79 Z742 79),Z4184,(R Z7676 u28 28),(R u79 Z742 79)⟩,⟨(R u38 Z1725 38),Z5035,(R u38 Z1725 38),(R u38 Z1725 38)⟩,⟨Z2656,(R Z6036 u70 70),Z2656,Z2656⟩,⟨Z3352,Z6859,Z3352,Z3352⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3393,Z6871,(R u65 Z19 65)⟩,⟨(R u79 Z747 79),(R Z4197 u84 84),(R Z7686 u28 28),(R u79 Z747 79)⟩,⟨Z1770,Z5052,Z1770,Z1770⟩,⟨Z2665,(R Z6043 u70 70),Z2665,Z2665⟩⟩,⟨⟨Z159,Z3593,(R Z7007 u70 70),Z159⟩,⟨(R Z965 u84 84),Z4440,(R Z965 u84 84),(R Z965 u84 84)⟩,⟨(R u104 Z2064 104),(R Z5230 u84 84),(R u104 Z2064 104),(R u104 Z2064 104)⟩,⟨Z2859,Z6218,Z2859,Z2859⟩⟩,⟨⟨(R u104 (R u88 Z389 88) 104),Z3793,Z7193,(R u104 (R u88 Z389 88) 104)⟩,⟨Z1283,Z4684,Z1283,Z1283⟩,⟨Z2300,Z5528,Z2300,Z2300⟩,⟨(R u63 Z3025 63),Z6556,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R Z586 u28 28),Z4008,Z7393,(R Z586 u28 28)⟩,⟨(R Z1446 u84 84),(R Z4865 u100 100),(R Z1446 u84 84),(R Z1446 u84 84)⟩,⟨(R u49 Z2517 49),(R Z5776 u100 100),(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u94 Z3218 94),(R Z6736 u28 28),(R u94 Z3218 94),(R u94 Z3218 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,(R Z6899 u70 70),(R u1 Z36 1)⟩,⟨(R u15 Z765 15),(R Z4236 u84 84),Z7768,(R u15 Z765 15)⟩,⟨Z1821,(R Z5072 u84 84),Z1821,Z1821⟩,⟨(R u49 Z2706 49),(R Z6080 u70 70),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u1 Z201 1),Z3642,(R Z7041 u28 28),(R u1 Z201 1)⟩,⟨(R u22 Z1032 22),Z4496,(R u22 Z1032 22),(R u22 Z1032 22)⟩,⟨(R Z2107 u42 42),(R Z5256 u84 84),(R Z2107 u42 42),(R Z2107 u42 42)⟩,⟨(R u88 Z2903 88),Z6256,(R u88 Z2903 88),(R u88 Z2903 88)⟩⟩,⟨⟨(R u65 Z450 65),Z3854,(R Z7230 u28 28),(R u65 Z450 65)⟩,⟨(R u94 Z1320 94),Z4722,(R u94 Z1320 94),(R u94 Z1320 94)⟩,⟨Z2344,Z5564,Z2344,Z2344⟩,⟨(R (R Z3094 u28 28) u44 44),Z6594,(R (R Z3094 u28 28) u44 44),(R (R Z3094 u28 28) u44 44)⟩⟩,⟨⟨Z618,Z4052,(R Z7433 u28 28),Z618⟩,⟨(R u94 Z1529 94),Z4919,(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u113 Z2539 113),Z5865,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u127 Z3251 127),Z6762,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3500,(R Z6930 u70 70),(R Z87 u70 70)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4328,Z7839,(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1918 u102 102),Z5143,(R Z1918 u102 102),(R Z1918 u102 102)⟩,⟨(R u38 (R u22 Z2763 22) 38),Z6111,(R u38 (R u22 Z2763 22) 38),(R u38 (R u22 Z2763 22) 38)⟩⟩,⟨⟨(R u38 (R u22 Z257 22) 38),Z3684,Z7105,(R u38 (R u22 Z257 22) 38)⟩,⟨(R (R (R u22 Z1102 22) u24 24) u30 30),Z4539,(R (R (R u22 Z1102 22) u24 24) u30 30),(R (R (R u22 Z1102 22) u24 24) u30 30)⟩,⟨(R u108 (R u106 Z2175 106) 108),(R Z5286 u84 84),(R u108 (R u106 Z2175 106) 108),(R u108 (R u106 Z2175 106) 108)⟩,⟨(R u113 Z2956 113),Z6336,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u106 Z489 106),Z3880,Z7269,(R u106 Z489 106)⟩,⟨(R Z1364 u28 28),(R Z4758 u100 100),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2378,Z5605,Z2378,Z2378⟩,⟨(R u63 Z3126 63),Z6668,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4106,Z7588,(R u79 Z660 79)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z4962,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2571 113),Z5972,(R u113 Z2571 113),(R u113 Z2571 113)⟩,⟨(R u63 Z3270 63),Z6790,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3540,(R (R Z6973 u28 28) u70 70),(R u65 Z129 65)⟩,⟨(R (R Z911 u84 84) u86 86),Z4372,(R (R Z911 u84 84) u86 86),(R (R Z911 u84 84) u86 86)⟩,⟨(R (R u38 Z1946 38) u40 40),Z5191,(R (R u38 Z1946 38) u40 40),(R (R u38 Z1946 38) u40 40)⟩,⟨(R u63 Z2814 63),Z6174,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u79 Z334 79),Z3738,Z7149,(R u79 Z334 79)⟩,⟨(R u88 (R (R Z1229 u84 84) u86 86) 88),(R Z4579 u100 100),(R u88 (R (R Z1229 u84 84) u86 86) 88),(R u88 (R (R Z1229 u84 84) u86 86) 88)⟩,⟨(R u108 Z2224 108),(R Z5308 u84 84),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z2995,(R Z6455 u28 28),Z2995,Z2995⟩⟩,⟨⟨(R u15 Z519 15),Z3974,(R Z7340 u28 28),(R u15 Z519 15)⟩,⟨Z1393,Z4822,Z1393,Z1393⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5715 u100 100),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3175,(R Z6713 u70 70),Z3175,Z3175⟩⟩,⟨⟨(R u94 Z713 94),Z4146,(R Z7651 u28 28),(R u94 Z713 94)⟩,⟨Z1659,(R Z5002 u100 100),Z1659,Z1659⟩,⟨(R u113 Z2623 113),Z6016,(R u113 Z2623 113),(R u113 Z2623 113)⟩,⟨Z3317,Z6844,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3399,Z6880,(R u65 Z23 65)⟩,⟨(R u79 Z751 79),(R Z4202 u84 84),Z7737,(R u79 Z751 79)⟩,⟨Z1774,(R Z5058 u84 84),Z1774,Z1774⟩,⟨Z2670,(R (R Z6056 u28 28) u70 70),Z2670,Z2670⟩⟩,⟨⟨Z163,Z3614,(R Z7014 u70 70),Z163⟩,⟨Z973,Z4454,Z973,Z973⟩,⟨(R u104 (R (R Z2077 u100 100) u102 102) 104),(R Z5234 u84 84),(R u104 (R (R Z2077 u100 100) u102 102) 104),(R u104 (R (R Z2077 u100 100) u102 102) 104)⟩,⟨(R (R Z2882 u24 24) u40 40),Z6223,(R (R Z2882 u24 24) u40 40),(R (R Z2882 u24 24) u40 40)⟩⟩,⟨⟨Z406,Z3820,Z7199,Z406⟩,⟨Z1288,Z4696,Z1288,Z1288⟩,⟨Z2318,Z5536,Z2318,Z2318⟩,⟨(R u127 Z3050 127),Z6562,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R (R Z591 u28 28) u44 44),Z4018,Z7413,(R (R Z591 u28 28) u44 44)⟩,⟨(R Z1471 u30 30),Z4894,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u113 Z2527 113),(R Z5783 u100 100),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u94 Z3223 94),Z6745,(R u94 Z3223 94),(R u94 Z3223 94)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3458,(R Z6904 u70 70),(R u1 Z40 1)⟩,⟨(R u79 Z785 79),(R Z4242 u84 84),Z7792,(R u79 Z785 79)⟩,⟨(R (R Z1839 u40 40) u44 44),Z5103,(R (R Z1839 u40 40) u44 44),(R (R Z1839 u40 40) u44 44)⟩,⟨(R u113 Z2731 113),(R Z6091 u70 70),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u1 Z212 1),Z3651,Z7050,(R u1 Z212 1)⟩,⟨(R Z1070 u86 86),Z4508,(R Z1070 u86 86),(R Z1070 u86 86)⟩,⟨(R u106 Z2116 106),(R Z5263 u84 84),(R u106 Z2116 106),(R u106 Z2116 106)⟩,⟨(R u49 Z2920 49),Z6280,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨Z465,Z3861,(R Z7236 u28 28),Z465⟩,⟨Z1324,Z4732,Z1324,Z1324⟩,⟨(R u38 Z2350 38),Z5577,(R u38 Z2350 38),(R u38 Z2350 38)⟩,⟨(R u108 Z3100 108),Z6600,(R u108 Z3100 108),(R u108 Z3100 108)⟩⟩,⟨⟨(R u15 Z632 15),Z4064,Z7458,(R u15 Z632 15)⟩,⟨(R u94 Z1536 94),(R Z4926 u84 84),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨(R u49 Z2543 49),Z5870,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u127 Z3256 127),(R Z6767 u28 28),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3512,(R Z6938 u70 70),(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z847 65) 113),Z4348,(R u113 (R u65 Z847 65) 113),(R u113 (R u65 Z847 65) 113)⟩,⟨Z1923,(R Z5149 u100 100),Z1923,Z1923⟩,⟨(R u22 Z2771 22),Z6131,(R u22 Z2771 22),(R u22 Z2771 22)⟩⟩,⟨⟨(R u38 (R u22 Z263 22) 38),Z3699,(R Z7116 u28 28),(R u38 (R u22 Z263 22) 38)⟩,⟨(R Z1154 u24 24),Z4546,(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨(R u106 Z2179 106),(R Z5290 u84 84),(R u106 Z2179 106),(R u106 Z2179 106)⟩,⟨Z2966,Z6346,Z2966,Z2966⟩⟩,⟨⟨(R u106 Z498 106),Z3885,Z7287,(R u106 Z498 106)⟩,⟨Z1371,(R Z4773 u84 84),Z1371,Z1371⟩,⟨(R u106 Z2386 106),(R Z5653 u100 100),(R u106 Z2386 106),(R u106 Z2386 106)⟩,⟨(R u63 Z3137 63),Z6692,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨Z682,Z4112,Z7596,Z682⟩,⟨(R u127 (R u79 Z1595 79) 127),Z4968,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2575 113),Z5991,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨(R u63 Z3274 63),Z6814,(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨Z146,Z3559,(R (R Z6979 u28 28) u70 70),Z146⟩,⟨(R Z915 u86 86),Z4390,(R Z915 u86 86),(R Z915 u86 86)⟩,⟨Z1977,(R Z5214 u84 84),Z1977,Z1977⟩,⟨(R u63 Z2826 63),(R Z6186 u28 28),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3758,Z7171,(R u79 Z343 79)⟩,⟨(R u88 (R Z1233 u84 84) 88),Z4628,(R u88 (R Z1233 u84 84) 88),(R u88 (R Z1233 u84 84) 88)⟩,⟨(R u108 (R u106 Z2269 106) 108),(R Z5312 u84 84),(R u108 (R u106 Z2269 106) 108),(R u108 (R u106 Z2269 106) 108)⟩,⟨Z3004,(R Z6482 u28 28),Z3004,Z3004⟩⟩,⟨⟨(R u15 Z531 15),(R Z3982 u84 84),Z7358,(R u15 Z531 15)⟩,⟨Z1426,Z4827,Z1426,Z1426⟩,⟨(R (R Z2476 u40 40) u44 44),Z5747,(R (R Z2476 u40 40) u44 44),(R (R Z2476 u40 40) u44 44)⟩,⟨Z3194,(R (R Z6719 u28 28) u70 70),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z727 15),Z4168,(R Z7657 u28 28),(R u15 Z727 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5013 u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2634 113),Z6027,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3321,Z6848,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,(R Z6884 u70 70),(R u65 Z27 65)⟩,⟨(R u79 Z755 79),(R Z4212 u84 84),Z7746,(R u79 Z755 79)⟩,⟨Z1788,(R Z5062 u84 84),Z1788,Z1788⟩,⟨(R Z2694 u100 100),(R Z6066 u70 70),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R Z188 u84 84),Z3618,(R Z7025 u70 70),(R Z188 u84 84)⟩,⟨(R (R Z991 u24 24) u28 28),Z4464,(R (R Z991 u24 24) u28 28),(R (R Z991 u24 24) u28 28)⟩,⟨(R u104 (R Z2081 u100 100) 104),(R Z5243 u84 84),(R u104 (R Z2081 u100 100) 104),(R u104 (R Z2081 u100 100) 104)⟩,⟨(R u104 Z2888 104),Z6230,(R u104 Z2888 104),(R u104 Z2888 104)⟩⟩,⟨⟨(R u1 Z415 1),Z3828,Z7218,(R u1 Z415 1)⟩,⟨Z1308,Z4706,Z1308,Z1308⟩,⟨Z2330,Z5541,Z2330,Z2330⟩,⟨(R u127 Z3061 127),Z6567,(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u108 Z601 108),Z4032,Z7421,(R u108 Z601 108)⟩,⟨(R u94 Z1481 94),(R Z4904 u84 84),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R u113 Z2531 113),(R Z5787 u100 100),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 Z3234 63),Z6749,(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,(R Z6909 u70 70),(R u1 Z44 1)⟩,⟨(R u79 Z789 79),(R Z4252 u84 84),Z7805,(R u79 Z789 79)⟩,⟨(R u38 Z1873 38),Z5111,(R u38 Z1873 38),(R u38 Z1873 38)⟩,⟨(R u113 Z2739 113),(R Z6096 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3666,Z7069,(R u65 Z237 65)⟩,⟨Z1075,(R Z4516 u100 100),Z1075,Z1075⟩,⟨(R u108 (R u106 Z2165 106) 108),(R Z5267 u84 84),(R u108 (R u106 Z2165 106) 108),(R u108 (R u106 Z2165 106) 108)⟩,⟨(R u49 Z2930 49),Z6292,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨Z476,Z3866,Z7253,Z476⟩,⟨Z1328,Z4740,Z1328,Z1328⟩,⟨(R u38 Z2357 38),Z5582,(R u38 Z2357 38),(R u38 Z2357 38)⟩,⟨(R u108 Z3111 108),Z6620,(R u108 Z3111 108),(R u108 Z3111 108)⟩⟩,⟨⟨(R u79 Z645 79),Z4078,Z7478,(R u79 Z645 79)⟩,⟨(R u94 Z1545 94),(R Z4932 u84 84),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u49 Z2547 49),(R Z5954 u70 70),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3260 127),Z6776,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R Z6945 u70 70),(R u1 Z104 1)⟩,⟨Z864,Z4356,Z864,Z864⟩,⟨(R u38 Z1932 38),(R Z5155 u100 100),(R u38 Z1932 38),(R u38 Z1932 38)⟩,⟨Z2790,Z6140,Z2790,Z2790⟩⟩,⟨⟨(R u15 Z305 15),Z3716,Z7133,(R u15 Z305 15)⟩,⟨(R u88 Z1161 88),(R Z4559 u100 100),(R u88 Z1161 88),(R u88 Z1161 88)⟩,⟨Z2189,(R Z5300 u84 84),Z2189,Z2189⟩,⟨Z2978,Z6412,Z2978,Z2978⟩⟩,⟨⟨Z502,Z3902,Z7292,Z502⟩,⟨Z1381,(R Z4779 u84 84),Z1381,Z1381⟩,⟨(R Z2398 u102 102),Z5702,(R Z2398 u102 102),(R Z2398 u102 102)⟩,⟨(R u127 Z3151 127),Z6700,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨Z693,(R Z4124 u84 84),Z7629,Z693⟩,⟨(R (R (R Z1627 u24 24) u28 28) u30 30),Z4977,(R (R (R Z1627 u24 24) u28 28) u30 30),(R (R (R Z1627 u24 24) u28 28) u30 30)⟩,⟨Z2594,Z5996,Z2594,Z2594⟩,⟨(R u127 Z3294 127),(R Z6820 u28 28),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩⟩,⟨⟨⟨Z150,Z3566,(R Z6993 u70 70),Z150⟩,⟨Z924,Z4406,Z924,Z924⟩,⟨(R Z2002 u40 40),(R Z5220 u84 84),(R Z2002 u40 40),(R Z2002 u40 40)⟩,⟨(R u127 Z2840 127),Z6196,(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z353,Z3762,(R Z7176 u28 28),Z353⟩,⟨Z1247,Z4638,Z1247,Z1247⟩,⟨(R u108 Z2275 108),Z5450,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u106 Z3008 106),Z6534,(R u106 Z3008 106),(R u106 Z3008 106)⟩⟩,⟨⟨(R u79 Z545 79),Z3994,Z7367,(R u79 Z545 79)⟩,⟨Z1433,(R Z4849 u100 100),Z1433,Z1433⟩,⟨(R u108 (R u104 Z2491 104) 108),Z5751,(R u108 (R u104 Z2491 104) 108),(R u108 (R u104 Z2491 104) 108)⟩,⟨(R Z3202 u30 30),(R Z6725 u70 70),(R Z3202 u30 30),(R Z3202 u30 30)⟩⟩,⟨⟨(R u15 Z735 15),Z4176,(R Z7665 u28 28),(R u15 Z735 15)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5020 u100 100),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨Z2647,(R Z6032 u70 70),Z2647,Z2647⟩,⟨Z3327,Z6854,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3436,(R Z6891 u70 70),(R u65 Z31 65)⟩,⟨(R u15 Z761 15),(R Z4224 u84 84),Z7764,(R u15 Z761 15)⟩,⟨(R Z1813 u100 100),(R Z5068 u84 84),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R (R Z2698 u84 84) u100 100),(R Z6071 u70 70),(R (R Z2698 u84 84) u100 100),(R (R Z2698 u84 84) u100 100)⟩⟩,⟨⟨(R (R Z192 u84 84) u100 100),Z3633,(R Z7034 u70 70),(R (R Z192 u84 84) u100 100)⟩,⟨(R u22 Z1025 22),Z4472,(R u22 Z1025 22),(R u22 Z1025 22)⟩,⟨Z2096,(R Z5250 u84 84),Z2096,Z2096⟩,⟨(R u104 Z2897 104),Z6236,(R u104 Z2897 104),(R u104 Z2897 104)⟩⟩,⟨⟨(R u65 Z440 65),Z3832,Z7225,(R u65 Z440 65)⟩,⟨Z1316,Z4714,Z1316,Z1316⟩,⟨Z2340,(R Z5548 u100 100),Z2340,Z2340⟩,⟨Z3071,Z6579,Z3071,Z3071⟩⟩,⟨⟨(R u108 Z609 108),Z4040,(R Z7426 u28 28),(R u108 Z609 108)⟩,⟨Z1492,Z4913,Z1492,Z1492⟩,⟨(R u113 Z2535 113),Z5853,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3247 63),Z6755,(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3493,(R Z6916 u70 70),(R u65 Z65 65)⟩,⟨(R u79 Z793 79),Z4320,Z7815,(R u79 Z793 79)⟩,⟨(R u38 Z1880 38),Z5134,(R u38 Z1880 38),(R u38 Z1880 38)⟩,⟨Z2750,Z6102,Z2750,Z2750⟩⟩,⟨⟨(R u22 Z250 22),Z3677,(R Z7095 u28 28),(R u22 Z250 22)⟩,⟨(R u22 Z1095 22),Z4532,(R u22 Z1095 22),(R u22 Z1095 22)⟩,⟨(R u106 Z2170 106),(R (R Z5273 u84 84) u100 100),(R u106 Z2170 106),(R u106 Z2170 106)⟩,⟨(R u113 Z2947 113),Z6311,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R Z484 u42 42),Z3875,Z7262,(R Z484 u42 42)⟩,⟨(R u94 Z1332 94),Z4750,(R u94 Z1332 94),(R u94 Z1332 94)⟩,⟨Z2364,Z5587,Z2364,Z2364⟩,⟨(R u108 Z3117 108),Z6628,(R u108 Z3117 108),(R u108 Z3117 108)⟩⟩,⟨⟨(R u79 Z656 79),Z4092,Z7488,(R u79 Z656 79)⟩,⟨(R u94 (R Z1550 u86 86) 94),(R Z4936 u84 84),(R u94 (R Z1550 u86 86) 94),(R u94 (R Z1550 u86 86) 94)⟩,⟨(R u49 Z2551 49),Z5962,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨(R u63 Z3266 63),Z6783,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3534,(R Z6968 u70 70),(R u65 Z118 65)⟩,⟨(R u22 Z881 22),Z4364,(R u22 Z881 22),(R u22 Z881 22)⟩,⟨(R u38 Z1942 38),Z5186,(R u38 Z1942 38),(R u38 Z1942 38)⟩,⟨(R (R Z2803 u86 86) u102 102),Z6164,(R (R Z2803 u86 86) u102 102),(R (R Z2803 u86 86) u102 102)⟩⟩,⟨⟨(R u15 Z318 15),Z3724,Z7139,(R u15 Z318 15)⟩,⟨(R u88 Z1216 88),(R Z4573 u100 100),(R u88 Z1216 88),(R u88 Z1216 88)⟩,⟨(R Z2212 u44 44),(R Z5304 u84 84),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R Z2990 u42 42),Z6442,(R Z2990 u42 42),(R Z2990 u42 42)⟩⟩,⟨⟨Z512,Z3942,Z7322,Z512⟩,⟨Z1388,(R Z4783 u84 84),Z1388,Z1388⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5711 u100 100),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3162 127),Z6707,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R Z697 u30 30),Z4138,(R Z7644 u28 28),(R Z697 u30 30)⟩,⟨(R u94 (R u88 Z1643 88) 94),Z4994,(R u94 (R u88 Z1643 88) 94),(R u94 (R u88 Z1643 88) 94)⟩,⟨(R u49 Z2598 49),Z6006,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨(R u127 Z3298 127),(R Z6826 u28 28),(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩,⟨⟨⟨Z155,Z3578,(R Z7000 u70 70),Z155⟩,⟨Z941,Z4422,Z941,Z941⟩,⟨(R u104 Z2009 104),(R Z5224 u84 84),(R u104 Z2009 104),(R u104 Z2009 104)⟩,⟨(R u127 Z2849 127),Z6203,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z377 u24 24) u40 40),Z3767,Z7186,(R (R Z377 u24 24) u40 40)⟩,⟨Z1261,Z4648,Z1261,Z1261⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5471 u100 100),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3018,Z6540,Z3018,Z3018⟩⟩,⟨⟨Z562,Z4002,Z7376,Z562⟩,⟨(R Z1442 u84 84),Z4858,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u49 Z2509 49),(R Z5765 u100 100),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u94 Z3212 94),(R Z6730 u70 70),(R u94 Z3212 94),(R u94 Z3212 94)⟩⟩,⟨⟨(R u79 Z743 79),Z4186,(R Z7682 u28 28),(R u79 Z743 79)⟩,⟨(R Z1736 u42 42),Z5044,(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨Z2657,(R Z6038 u70 70),Z2657,Z2657⟩,⟨Z3355,Z6860,Z3355,Z3355⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34834 ok34834)
