import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s39226 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3260741) (lf 8707809035685718540300) (lf 57349)) (node (lf 1400995) (lf 837755299040804892) (lf 107759119401016) (lf 1400995)) (node (lf 1695823) (lf 9298276019115222040654) (lf 1695823) (lf 1695823)) (node (lf 7852679219) (lf 1099000917779185732) (lf 7852679219) (lf 7852679219))) (node (node (lf 9597722763) (lf 3342697) (lf 7969939277134040809492) (lf 9597722763)) (node (lf 11745452175) (lf 1080969471201902636) (lf 8707854102468317904964) (lf 11745452175)) (node (lf 103367511432038939215151174) (lf 12818645000) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153058410315284696) (lf 891789696731021320) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 46731190509587) (lf 10939531348) (lf 891802893152731172) (lf 46731190509587)) (node (lf 1107989974220161190) (lf 8043618185729653817398) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 16980353181) (lf 1004423673115541524) (lf 16980353181) (lf 16980353181)) (node (lf 909407) (lf 1098976173398310920) (lf 909407) (lf 909407))) (node (node (lf 85837127663781805736230924) (lf 8855301925681393827856) (lf 1062942977796014122) (lf 85837127663781805736230924)) (node (lf 11806492703664705568800) (lf 8043708263219759530048) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 15503777959) (lf 891817740988891178) (lf 15503777959) (lf 15503777959)) (node (lf 3326229) (lf 6567779557548658819084) (lf 3326229) (lf 3326229)))) (node (node (node (lf 1204363) (lf 3211601) (lf 7231862348601457147924) (lf 1204363)) (node (lf 12282355879) (lf 1117002669220626460) (lf 990910671452045368) (lf 12282355879)) (node (lf 184724396556304) (lf 9298140915524447191126) (lf 184724396556304) (lf 184724396556304)) (node (lf 68727597867109) (lf 118753631862858) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10537246859) (lf 3277173) (lf 6936741473815424745508) (lf 10537246859)) (node (lf 1974417) (lf 119852807913516) (lf 9002984000946279481426) (lf 1974417)) (node (lf 53332287348821) (lf 860280996711710732) (lf 53332287348821) (lf 53332287348821)) (node (lf 16980598971) (lf 945837291111350280) (lf 16980598971) (lf 16980598971))) (node (node (lf 3691175955) (lf 7895909104260166680592) (lf 9003001990056021557284) (lf 3691175955)) (node (lf 103916399648923) (lf 9298086854736732602422) (lf 103916399648923) (lf 103916399648923)) (node (lf 942181) (lf 882810541331480612) (lf 942181) (lf 942181)) (node (lf 9445859000902036996286) (lf 990895278289027080) (lf 9445859000902036996286) (lf 9445859000902036996286))) (node (node (lf 8117414157133615939724) (lf 9298086833846011674640) (lf 93465468289066) (lf 8117414157133615939724)) (node (lf 11953940565910645915652) (lf 1116998268757999680) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16040960235) (lf 1004411580500721714) (lf 16040960235) (lf 16040960235)) (node (lf 3326245) (lf 7969741114352389636108) (lf 3326245) (lf 3326245)))) (node (node (node (lf 10000375941) (lf 3424599) (lf 6936741465019331723284) (lf 10000375941)) (node (lf 90068884532266470469812234) (lf 8855419025868775440412) (lf 7748524327043827548220) (lf 90068884532266470469812234)) (node (lf 133605361344659) (lf 120959097626716) (lf 133605361344659) (lf 133605361344659)) (node (lf 1135043461982863588) (lf 1062964968028889170) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 9731956871) (lf 3473789) (lf 7969795170742057713700) (lf 9731956871)) (node (lf 133602945163411) (lf 1117024657037197356) (lf 133602945163411) (lf 133602945163411)) (node (lf 51133398278171) (lf 945832893937762316) (lf 51133398278171) (lf 51133398278171)) (node (lf 114852675792889672658288700) (lf 90166933094408) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 118757994446996) (lf 1080943082922672144) (lf 1062940778772758566) (lf 118757994446996)) (node (lf 68723839311931) (lf 8855301948771138011194) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925315) (lf 1004423674189283364) (lf 1925315) (lf 1925315)) (node (lf 17249018049) (lf 115454224449544) (lf 17249018049) (lf 17249018049))) (node (node (lf 1319063) (lf 1080943082923098128) (lf 1098976173398360114) (lf 1319063)) (node (lf 127008023109831) (lf 136352864600148) (lf 127008023109831) (lf 127008023109831)) (node (lf 139104396091627) (lf 129757338239032) (lf 139104396091627) (lf 139104396091627)) (node (lf 3457327) (lf 8117369110137863028748) (lf 3457327) (lf 3457327)))) (node (node (node (lf 13355835527) (lf 3375457) (lf 7305757411287486660628) (lf 13355835527)) (node (lf 59926403964941) (lf 100062001020972) (lf 9002983988851651575868) (lf 59926403964941)) (node (lf 51133264076869) (lf 107764957872136) (lf 51133264076869) (lf 51133264076869)) (node (lf 2039929) (lf 129755190755432) (lf 2039929) (lf 2039929))) (node (node (lf 1543675923) (lf 89620667007004) (lf 846766894865678372) (lf 1543675923)) (node (lf 134152365310100) (lf 963865983540953134) (lf 134152365310100) (lf 134152365310100)) (node (lf 1810525) (lf 1004392886789505044) (lf 1810525) (lf 1810525)) (node (lf 139104664395965) (lf 891806189405683720) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 12550627467) (lf 7896026197850478526480) (lf 91266445033510) (lf 12550627467)) (node (lf 139101174472861) (lf 8855419042361449857082) (lf 139101174472861) (lf 139101174472861)) (node (lf 16443613413) (lf 1004411579695415334) (lf 16443613413) (lf 16443613413)) (node (lf 3211529) (lf 1099008059235991560) (lf 3211529) (lf 3211529))) (node (node (lf 4362346525) (lf 1134992876326191132) (lf 1062947375842918450) (lf 4362346525)) (node (lf 50033081278475) (lf 981897974504915022) (lf 50033081278475) (lf 50033081278475)) (node (lf 16175194287) (lf 107764957921348) (lf 16175194287) (lf 16175194287)) (node (lf 3326265) (lf 7969840193544191967244) (lf 3326265) (lf 3326265))))) (node (node (node (node (lf 548869) (lf 3211591) (lf 8707836057283482812428) (lf 548869)) (node (lf 1315106069726666786) (lf 900825489059872796) (lf 972886377069330488) (lf 1315106069726666786)) (node (lf 7449731143) (lf 119853210615892) (lf 7449731143) (lf 7449731143)) (node (lf 16846332147) (lf 1004418178912763974) (lf 16846332147) (lf 16846332147))) (node (node (lf 11476885643) (lf 3260781) (lf 9002956945263654748180) (lf 11476885643)) (node (lf 16040452239) (lf 13422460972) (lf 9003074065242245660740) (lf 16040452239)) (node (lf 135804250415315) (lf 129749620613128) (lf 135804250415315) (lf 135804250415315)) (node (lf 140754200477912) (lf 76972793364488) (lf 140754200477912) (lf 140754200477912))) (node (node (lf 1243039678521843730) (lf 119857706958938) (lf 1062939679261278244) (lf 1243039678521843730)) (node (lf 66524816023607) (lf 864791189650931766) (lf 66524816023607) (lf 66524816023607)) (node (lf 778331) (lf 1062972117538930708) (lf 778331) (lf 778331)) (node (lf 2105583) (lf 4966514696) (lf 2105583) (lf 2105583))) (node (node (lf 121508719730843) (lf 109960827142160) (lf 846770195413827626) (lf 121508719730843)) (node (lf 1153027620231151776) (lf 9298086860234290741312) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044900) (lf 972870984376451114) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3473693) (lf 7305649320498383061004) (lf 3473693) (lf 3473693)))) (node (node (node (lf 7158066364012550996100) (lf 3342673) (lf 8117306064141126238228) (lf 7158066364012550996100)) (node (lf 15503646887) (lf 8043708243428550230044) (lf 120953259130936) (lf 15503646887)) (node (lf 50033618231379) (lf 9150666042126304673878) (lf 50033618231379) (lf 50033618231379)) (node (lf 13724936103172250681444) (lf 6980100170) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 10537246853) (lf 3375481) (lf 7748398213060121411620) (lf 10537246853)) (node (lf 63225878437907) (lf 138546787287084) (lf 9003074072938827055186) (lf 63225878437907)) (node (lf 12691900407449987498068) (lf 122604942196748) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16846250171) (lf 1098959680723648520) (lf 16846250171) (lf 16846250171))) (node (node (lf 1237139) (lf 9150287701274697891856) (lf 765703199876530214) (lf 1237139)) (node (lf 102816351084699) (lf 963870382258569270) (lf 102816351084699) (lf 102816351084699)) (node (lf 942187) (lf 891817740586237988) (lf 942187) (lf 942187)) (node (lf 8658067553) (lf 107757106135048) (lf 8658067553) (lf 8658067553))) (node (node (lf 270359) (lf 1080943082922999824) (lf 8707809052178392956970) (lf 270359)) (node (lf 1026930679425286276) (lf 9298276011418640646208) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16846250155) (lf 1062972119552196658) (lf 16846250155) (lf 16846250155)) (node (lf 3309863) (lf 9002758782482003574796) (lf 3309863) (lf 3309863)))) (node (node (node (lf 13221798021) (lf 3211609) (lf 6936777493816350752788) (lf 13221798021)) (node (lf 129204361715851) (lf 1134992876326617116) (lf 8707755018878469062716) (lf 129204361715851)) (node (lf 1089990970752647314) (lf 81370235961352) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7986798647) (lf 990910671653404760) (lf 7986798647) (lf 7986798647))) (node (node (lf 11745222791) (lf 3383707) (lf 9002812838871671652388) (lf 11745222791)) (node (lf 12685041813) (lf 837765194645454894) (lf 12685041813) (lf 12685041813)) (node (lf 50033349713947) (lf 990868890211549196) (lf 50033349713947) (lf 50033349713947)) (node (lf 139105067245805) (lf 91263223513096) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 14496825492) (lf 7084333429808762830864) (lf 846767994377306150) (lf 14496825492)) (node (lf 35738221912093) (lf 109963645812794) (lf 35738221912093) (lf 35738221912093)) (node (lf 8929278100447367282850) (lf 1062954526426628132) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3187075) (lf 990907372917112840) (lf 3187075) (lf 3187075))) (node (node (lf 1269911) (lf 9298239956233342550032) (lf 846774593460338738) (lf 1269911)) (node (lf 7896134315035445444742) (lf 1117010368754810966) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 16175177957) (lf 122608163569724) (lf 16175177957) (lf 16175177957)) (node (lf 3195187) (lf 846753699786588172) (lf 3195187) (lf 3195187)))) (node (node (node (lf 891803995751956615) (lf 3490145) (lf 846758100785922068) (lf 891803995751956615)) (node (lf 59927477723149) (lf 109963645501484) (lf 1062952873401057340) (lf 59927477723149)) (node (lf 48933972254741) (lf 108858027065352) (lf 48933972254741) (lf 48933972254741)) (node (lf 70926621122665) (lf 134148204068959) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 5570453523) (lf 837769590745808950) (lf 846766896878944292) (lf 5570453523)) (node (lf 31339772796967) (lf 1116988373153251374) (lf 31339772796967) (lf 31339772796967)) (node (lf 68725718605909) (lf 1004400583371014164) (lf 68725718605909) (lf 68725718605909)) (node (lf 9445872513900345000124) (lf 93465468026888) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 1286173) (lf 900822189719633936) (lf 9003001991155533185062) (lf 1286173)) (node (lf 516155) (lf 1135009369001033786) (lf 516155) (lf 516155)) (node (lf 16443547813) (lf 1004423674323501094) (lf 16443547813) (lf 16443547813)) (node (lf 3326217) (lf 6567707499954620760076) (lf 3326217) (lf 3326217))) (node (node (lf 6510092321) (lf 783712103512260636) (lf 891816085010481208) (lf 6510092321)) (node (lf 12175328519691862294538) (lf 1135020364117213262) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911023) (lf 945863680263340100) (lf 16040911023) (lf 16040911023)) (node (lf 3522875) (lf 9002857861673805905932) (lf 3522875) (lf 3522875))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342663) (lf 9003001976861882023948) (lf 77978150488493595035746308)) (node (lf 1351813) (lf 8855301932278463594524) (lf 1098987168514752568) (lf 1351813)) (node (lf 122059683840142) (lf 131948912312404) (lf 122059683840142) (lf 122059683840142)) (node (lf 16577880243) (lf 108864469794886) (lf 16577880243) (lf 16577880243))) (node (node (lf 24740957888523) (lf 3375473) (lf 1062930883168501780) (lf 24740957888523)) (node (lf 8781505959233624260750) (lf 138551887888428) (lf 9003002008747719229510) (lf 8781505959233624260750)) (node (lf 135804116164807) (lf 134155384815624) (lf 135804116164807) (lf 135804116164807)) (node (lf 8389615723) (lf 747678904554258440) (lf 8389615723) (lf 8389615723))) (node (node (lf 10537312403) (lf 138549404860512) (lf 8707809048879858073636) (lf 10537312403)) (node (lf 171531867521081) (lf 109963377279030) (lf 171531867521081) (lf 171531867521081)) (node (lf 1827031) (lf 860280998322323492) (lf 1827031) (lf 1827031)) (node (lf 2056431) (lf 6979780616) (lf 2056431) (lf 2056431))) (node (node (lf 121508719763613) (lf 1080973871396290576) (lf 8117450191423830261802) (lf 121508719763613)) (node (lf 680003) (lf 1116998268757901376) (lf 680003) (lf 680003)) (node (lf 1621361844068098148) (lf 105014769811498) (lf 1621361844068098148) (lf 1621361844068098148)) (node (lf 3408159) (lf 8117306059743079727116) (lf 3408159) (lf 3408159)))) (node (node (node (lf 2483101701) (lf 3277139) (lf 747678905762365460) (lf 2483101701)) (node (lf 8486322024707295297670) (lf 981870486714220572) (lf 134148204068920) (lf 8486322024707295297670)) (node (lf 50033618214931) (lf 9298239996915272777818) (lf 50033618214931) (lf 50033618214931)) (node (lf 13724936103172250566740) (lf 129757338239050) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 3154255887) (lf 3506553) (lf 8707628904894762926116) (lf 3154255887)) (node (lf 11289920815357025861650) (lf 1135024762163740716) (lf 9003074076237361938520) (lf 11289920815357025861650)) (node (lf 136903762043081) (lf 1004410478438940684) (lf 136903762043081) (lf 136903762043081)) (node (lf 68727732084845) (lf 90163711868936) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 12282159251) (lf 837748699420786704) (lf 9002812839971183280166) (lf 12282159251)) (node (lf 7010609527555859234970) (lf 1135007169977778230) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 90166329425956) (lf 1990885) (lf 1990885)) (node (lf 8658034753) (lf 1062957271447273480) (lf 8658034753) (lf 8658034753))) (node (node (lf 221207) (lf 963849491537641488) (lf 990885383489945642) (lf 221207)) (node (lf 12027736546106338197510) (lf 113263120220238) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 68727060930605) (lf 122608163455032) (lf 68727060930605) (lf 68727060930605)) (node (lf 3309867) (lf 7305676342096147333132) (lf 3309867) (lf 3309867)))) (node (node (node (lf 2617319431) (lf 3342681) (lf 891794094777892884) (lf 2617319431)) (node (lf 1053937981793255562) (lf 837765192095219756) (lf 1062952873400811580) (lf 1053937981793255562)) (node (lf 64327403610195) (lf 91263693275144) (lf 64327403610195) (lf 64327403610195)) (node (lf 16712130775) (lf 1062968266563772504) (lf 16712130775) (lf 16712130775))) (node (node (lf 1187857) (lf 3506559) (lf 90164919992356) (lf 1187857)) (node (lf 16443138197) (lf 9150449847353957941294) (lf 16443138197) (lf 16443138197)) (node (lf 138003542139091) (lf 122604942589964) (lf 138003542139091) (lf 138003542139091)) (node (lf 139105067049149) (lf 990883183660941320) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 6107144219) (lf 7895990169053459496976) (lf 8707709970787567370278) (lf 6107144219)) (node (lf 12953559227) (lf 927843783457488954) (lf 12953559227) (lf 12953559227)) (node (lf 7047258181) (lf 1098968476817285156) (lf 7047258181) (lf 7047258181)) (node (lf 3252619) (lf 118754235842568) (lf 3252619) (lf 3252619))) (node (node (lf 1237135) (lf 109961632120860) (lf 9002893911361545863218) (lf 1237135)) (node (lf 119310502125765) (lf 1135026966287581274) (lf 119310502125765) (lf 119310502125765)) (node (lf 1957999) (lf 105015977771068) (lf 1957999) (lf 1957999)) (node (lf 3359031) (lf 972854491232010252) (lf 3359031) (lf 3359031)))) (node (node (node (lf 145136138895364) (lf 3195235) (lf 8117450179329202356244) (lf 145136138895364)) (node (lf 11068532865973856059404) (lf 1080966172666970156) (lf 7969939303522319876164) (lf 11068532865973856059404)) (node (lf 64327672045589) (lf 14965882888) (lf 64327672045589) (lf 64327672045589)) (node (lf 66528305946681) (lf 666609712007053320) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 14161191059) (lf 131954818023459) (lf 7969876235535350530084) (lf 14161191059)) (node (lf 93696104730989123407855654) (lf 1080959575597514798) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 53332555767837) (lf 882786897200971796) (lf 53332555767837) (lf 53332555767837)) (node (lf 1056891) (lf 846774590507466760) (lf 1056891) (lf 1056891))) (node (node (lf 51129237020685) (lf 9150422809263519252496) (lf 9002812842170206535722) (lf 51129237020685)) (node (lf 1564859) (lf 927851487286640704) (lf 1564859) (lf 1564859)) (node (lf 7986815079) (lf 1062972118746890278) (lf 7986815079) (lf 7986815079)) (node (lf 3293453) (lf 7305577262904345001996) (lf 3293453) (lf 3293453))) (node (node (lf 1319057) (lf 819740899725983772) (lf 990895278289027128) (lf 1319057)) (node (lf 15906414733) (lf 981897974907617358) (lf 15906414733) (lf 15906414733)) (node (lf 7584211049) (lf 1004423676336767044) (lf 7584211049) (lf 7584211049)) (node (lf 3440961) (lf 891789696999931916) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 6272631656766815633428) (lf 1335429)) (node (lf 56628540203047) (lf 109961632448540) (lf 129749620441144) (lf 56628540203047)) (node (lf 6510206993) (lf 1135039055815114836) (lf 6510206993) (lf 6510206993)) (node (lf 9224480056519836713138) (lf 1062972120894373958) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 9887652990688889487364) (lf 3539313) (lf 6936723459416915230756) (lf 9887652990688889487364)) (node (lf 12953444497) (lf 1080977167783411756) (lf 1098999263142838346) (lf 12953444497)) (node (lf 9076798002144061571222) (lf 738667311078342668) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 8255135803) (lf 846758097832804360) (lf 8255135803) (lf 8255135803))) (node (node (lf 1286293) (lf 7084252365015470014480) (lf 8707836070477622345764) (lf 1286293)) (node (lf 94902964506261946789871642) (lf 1135017069474971702) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 6510321697) (lf 1004400584444756004) (lf 6510321697) (lf 6510321697)) (node (lf 2023647) (lf 891816085010481160) (lf 2023647) (lf 2023647))) (node (node (lf 121508719730829) (lf 7896134284241535614992) (lf 8117459198623085019178) (lf 121508719730829)) (node (lf 1613893) (lf 8855419045659984740416) (lf 1613893) (lf 1613893)) (node (lf 7315742763) (lf 122607492333618) (lf 7315742763) (lf 7315742763)) (node (lf 3195173) (lf 6567788564747913576460) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630618117) (lf 3424597) (lf 7748380189865518874644) (lf 4630618117)) (node (lf 32438747504683) (lf 1134992876326518812) (lf 8117450201319434911804) (lf 32438747504683)) (node (lf 102158438020455122562727954) (lf 1135043453861691488) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 139104933028069) (lf 990907373118521426) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 3154239495) (lf 3375485) (lf 7231925407792333471780) (lf 3154239495)) (node (lf 12550824083) (lf 1135026961187029036) (lf 1099008059235991656) (lf 12550824083)) (node (lf 136354006221000) (lf 1004411577950584844) (lf 136354006221000) (lf 136354006221000)) (node (lf 68727329235005) (lf 90164919828488) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 14429905047) (lf 79170474704912) (lf 91264431620134) (lf 14429905047)) (node (lf 9224227823600260169882) (lf 7600923351756606799930) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1004418176631062564) (lf 1990887) (lf 1990887)) (node (lf 17249050873) (lf 990900775847247880) (lf 17249050873) (lf 17249050873))) (node (node (lf 516111) (lf 981863890047156240) (lf 9003074050948594499626) (lf 516111)) (node (lf 113812943986823) (lf 117661166649428) (lf 113812943986823) (lf 113812943986823)) (node (lf 13429734148749317144620) (lf 14965882936) (lf 13429734148749317144620) (lf 13429734148749317144620)) (node (lf 3506477) (lf 8707628891700623392780) (lf 3506477) (lf 3506477)))) (node (node (node (lf 4764917767) (lf 3244381) (lf 81370840236052) (lf 4764917767)) (node (lf 24741897609229) (lf 864791188308672556) (lf 9002956967253887303740) (lf 24741897609229)) (node (lf 51132995624981) (lf 12818251784) (lf 51132995624981) (lf 51132995624981)) (node (lf 16577781975) (lf 122610311299164) (lf 16577781975) (lf 16577781975))) (node (node (lf 9731956877) (lf 79171279937552) (lf 1062939679261130788) (lf 9731956877)) (node (lf 16443023509) (lf 1080973873409556526) (lf 16443023509) (lf 16443023509)) (node (lf 999920078253867162) (lf 1098955282677751820) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141304224653501) (lf 801734195516096520) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 12550643867) (lf 9150368766067990708240) (lf 8707745999584586399782) (lf 12550643867)) (node (lf 16980091067) (lf 102261024522298) (lf 16980091067) (lf 16980091067)) (node (lf 7315693605) (lf 122606687027238) (lf 7315693605) (lf 7315693605)) (node (lf 3326211) (lf 1062970465587003400) (lf 3326211) (lf 3326211))) (node (node (lf 1826959) (lf 981870486713892892) (lf 1098976173398507570) (lf 1826959)) (node (lf 118760746303684) (lf 1117024662405972080) (lf 118760746303684) (lf 118760746303684)) (node (lf 7449731119) (lf 1099000917242314812) (lf 7449731119) (lf 7449731119)) (node (lf 3211577) (lf 1098955282677432332) (lf 3211577) (lf 3211577)))) (node (node (node (lf 2885787659) (lf 3211625) (lf 8707754996888236507156) (lf 2885787659)) (node (lf 11142328850567594852390) (lf 927847081589604396) (lf 8117540277710028996676) (lf 11142328850567594852390)) (node (lf 1761367) (lf 120952453586952) (lf 1761367) (lf 1761367)) (node (lf 113643749955258445950812216) (lf 801717702841434120) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 14161240211) (lf 113260637192270) (lf 9002893903664964468772) (lf 14161240211)) (node (lf 100617327796375) (lf 9298239972726016966702) (lf 100617327796375) (lf 100617327796375)) (node (lf 12839366271999406669852) (lf 122605479215124) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 1007735) (lf 972875381952888840) (lf 1007735) (lf 1007735))) (node (node (lf 85837127537679366701088780) (lf 864770298930003984) (lf 93463454875690) (lf 85837127537679366701088780)) (node (lf 11806208975238779568160) (lf 1080973874617516096) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 16040911047) (lf 1004406082405629994) (lf 16040911047) (lf 16040911047)) (node (lf 3178773) (lf 8707529812508821061644) (lf 3178773) (lf 3178773))) (node (node (lf 352291) (lf 7084387479601361141788) (lf 891820483057057848) (lf 352291)) (node (lf 15839297676) (lf 1117005965339394126) (lf 15839297676) (lf 15839297676)) (node (lf 17248952557) (lf 1062957271447494724) (lf 17248952557) (lf 17248952557)) (node (lf 3547567) (lf 76972793872396) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 90117) (lf 3293509) (lf 9002956940865608237068) (lf 90117)) (node (lf 1466531) (lf 8855274910680699322396) (lf 1062957271447273528) (lf 1466531)) (node (lf 5302214727) (lf 981902372551442516) (lf 5302214727) (lf 5302214727)) (node (lf 8255332435) (lf 108864469549126) (lf 8255332435) (lf 8255332435))) (node (node (lf 10403029131) (lf 3178861) (lf 8117513229723985657876) (lf 10403029131)) (node (lf 16040452267) (lf 1116998268757737516) (lf 9003002007648207601732) (lf 16040452267)) (node (lf 103367511432038939215151126) (lf 6980100104) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 140754200477940) (lf 76970780098568) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 46731190509573) (lf 13087014996) (lf 8707755005684329529380) (lf 46731190509573)) (node (lf 1107989974220161174) (lf 8855274924974350483510) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 138553297944732) (lf 81370840555540) (lf 138553297944732) (lf 138553297944732)) (node (lf 115457138689183988937637950) (lf 103358120001544) (lf 115457138689183988937637950) (lf 115457138689183988937637950))) (node (node (lf 86322065875085) (lf 9150449830861283524624) (lf 1098971775351849002) (lf 86322065875085)) (node (lf 12953559201) (lf 927847082797678656) (lf 12953559201) (lf 12953559201)) (node (lf 1108016365720617126) (lf 1004411579963850794) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3375389) (lf 738667308461096972) (lf 3375389) (lf 3375389)))) (node (node (node (lf 1335435) (lf 3244369) (lf 7305649324896429572116) (lf 1335435)) (node (lf 11745419399) (lf 1135017067730141212) (lf 118754235842616) (lf 11745419399)) (node (lf 184725470298128) (lf 1080981565830070358) (lf 184725470298128) (lf 184725470298128)) (node (lf 68727597867093) (lf 120952655151178) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86321394720901) (lf 3309941) (lf 7231889378995314442276) (lf 86321394720901)) (node (lf 131954281660560) (lf 6443139116) (lf 9003002015344788996178) (lf 131954281660560)) (node (lf 66526426882133) (lf 765688908842614796) (lf 66526426882133) (lf 66526426882133)) (node (lf 16846315739) (lf 990873288056143880) (lf 16846315739) (lf 16846315739))) (node (node (lf 5838659603) (lf 8043483056850111528976) (lf 1062939679261524004) (lf 5838659603)) (node (lf 138001394393267) (lf 100062001266742) (lf 138001394393267) (lf 138001394393267)) (node (lf 876647) (lf 882795693293994020) (lf 876647) (lf 876647)) (node (lf 2105473) (lf 103361072824328) (lf 2105473) (lf 2105473))) (node (node (lf 8117414155484147122316) (lf 963849490866536464) (lf 1062942977796161578) (lf 8117414155484147122316)) (node (lf 11953940565910645915652) (lf 1135012667535917120) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 16846266603) (lf 122607492481074) (lf 16846266603) (lf 16846266603)) (node (lf 3162407) (lf 8117315066942334484492) (lf 3162407) (lf 3162407)))) (node (node (node (lf 11074117765) (lf 3490135) (lf 765693307493105684) (lf 11074117765)) (node (lf 90068884532267569981440010) (lf 9298140883638609985564) (lf 7969885255928744820796) (lf 90068884532267569981440010)) (node (lf 1089990970954113218) (lf 105012755791880) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 2023543) (lf 1062972121699680338) (lf 2023543) (lf 2023543))) (node (node (lf 13892722831) (lf 3506557) (lf 8117369123332002562084) (lf 13892722831)) (node (lf 133603213598867) (lf 1135039055815114796) (lf 133603213598867) (lf 133603213598867)) (node (lf 67626206978123) (lf 1004418175020449804) (lf 67626206978123) (lf 67626206978123)) (node (lf 114852675792889672121417788) (lf 1062939679260966920) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 118757994446996) (lf 1116971880478507024) (lf 1098969576328593446) (lf 118757994446996)) (node (lf 33539064438813) (lf 9150449853951027707962) (lf 33539064438813) (lf 33539064438813)) (node (lf 1925283) (lf 105014367158308) (lf 1925283) (lf 1925283)) (node (lf 17248952513) (lf 120952453677064) (lf 17248952513) (lf 17248952513))) (node (node (lf 1319055) (lf 1116971880478933008) (lf 7231970451485188653106) (lf 1319055)) (node (lf 118211393151111) (lf 138551887888468) (lf 118211393151111) (lf 118211393151111)) (node (lf 16175177963) (lf 134155384815672) (lf 16175177963) (lf 16175177963)) (node (lf 3506479) (lf 801717706465624076) (lf 3506479) (lf 3506479)))) (node (node (node (lf 11208417415) (lf 3408225) (lf 846758098772656148) (lf 11208417415)) (node (lf 33538124849165) (lf 1080963973643681836) (lf 990895279094595644) (lf 33538124849165)) (node (lf 64327672078421) (lf 107758515421192) (lf 64327672078421) (lf 64327672078421)) (node (lf 66528440393833) (lf 129749620686943) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1812111379) (lf 6442811427) (lf 7748479277853414228004) (lf 1812111379)) (node (lf 1098981675118133396) (lf 981880382318870574) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 53332555817045) (lf 860278798225293332) (lf 53332555817045) (lf 53332555817045)) (node (lf 139104127525053) (lf 93463454760968) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 14698111115) (lf 819734303461523472) (lf 9002956955159259398182) (lf 14698111115)) (node (lf 16980091037) (lf 9298140900131284402234) (lf 16980091037) (lf 16980091037)) (node (lf 15906676933) (lf 122606687174694) (lf 15906676933) (lf 15906676933)) (node (lf 3227913) (lf 6051198665889813790732) (lf 3227913) (lf 3227913))) (node (node (lf 6509830173) (lf 7084333436405832597532) (lf 1098976173398753330) (lf 6509830173)) (node (lf 12175328519692063694914) (lf 113256140800078) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16040943823) (lf 107758515470404) (lf 16040943823) (lf 16040943823)) (node (lf 3359035) (lf 8117414146134136815628) (lf 3359035) (lf 3359035))))) (node (node (node (node (lf 90119) (lf 3227975) (lf 9002983962463372509196) (lf 90119)) (node (lf 10773348923200854310916) (lf 7600923335263932383260) (lf 990900775847247928) (lf 10773348923200854310916)) (node (lf 5302181903) (lf 1080983764853276756) (lf 5302181903) (lf 5302181903)) (node (lf 16443662547) (lf 1004421477447696454) (lf 16443662547) (lf 16443662547))) (node (node (lf 765696608578928779) (lf 3309933) (lf 8117540251321749930004) (lf 765696608578928779)) (node (lf 96218744414351) (lf 13422559276) (lf 990900775847280710) (lf 96218744414351)) (node (lf 119311441748119) (lf 129757338238984) (lf 119311441748119) (lf 119311441748119)) (node (lf 140754200461528) (lf 1062926485121237000) (lf 140754200461528) (lf 140754200461528))) (node (node (lf 1243039678052057092) (lf 131948912312355) (lf 1098968476817113124) (lf 1243039678052057092)) (node (lf 171528109367350) (lf 864791190456238134) (lf 171528109367350) (lf 171528109367350)) (node (lf 778327) (lf 1098983322371915796) (lf 778327) (lf 778327)) (node (lf 2105567) (lf 115454224302088) (lf 2105567) (lf 2105567))) (node (node (lf 88521223348365) (lf 963880281084444688) (lf 8707709972986590625834) (lf 88521223348365)) (node (lf 565315) (lf 981890277923520576) (lf 565315) (lf 565315)) (node (lf 1621357445551800420) (lf 990896932791222314) (lf 1621357445551800420) (lf 1621357445551800420)) (node (lf 3490077) (lf 738667309669056524) (lf 3490077) (lf 3490077)))) (node (node (node (lf 1089541) (lf 3162451) (lf 738671709728833556) (lf 1089541)) (node (lf 15503515783) (lf 927827291588378652) (lf 1062970465587003448) (lf 15503515783)) (node (lf 63227757764691) (lf 1080983764853325914) (lf 63227757764691) (lf 63227757764691)) (node (lf 13724936103172250681428) (lf 14966128714) (lf 13724936103172250681428) (lf 13724936103172250681428))) (node (node (lf 702640716170477700) (lf 3408249) (lf 7969759141945038684196) (lf 702640716170477700)) (node (lf 11289668611578869858322) (lf 117654187327532) (lf 990910672257384536) (lf 11289668611578869858322)) (node (lf 1549291054346977364) (lf 1004406080392364044) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 16846119099) (lf 747687700647411720) (lf 16846119099) (lf 16846119099))) (node (node (lf 1237127) (lf 9297861653864642740240) (lf 9002776811174164250662) (lf 1237127)) (node (lf 138001260109995) (lf 9298140897932261146678) (lf 138001260109995) (lf 138001260109995)) (node (lf 106994141370981130044981282) (lf 891802892548751396) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067521) (lf 945863679390810120) (lf 8658067521) (lf 8658067521))) (node (node (lf 270351) (lf 1116971880478834704) (lf 9002956957358282653738) (lf 270351)) (node (lf 1630279) (lf 113263120121934) (lf 1630279) (lf 1630279)) (node (lf 1126030764565946538) (lf 1098983324385181746) (lf 1126030764565946538) (lf 1126030764565946538)) (node (lf 3326247) (lf 765688906225369100) (lf 3326247) (lf 3326247)))) (node (node (node (lf 882795696851353733) (lf 3227993) (lf 9002812830075578630164) (lf 882795696851353733)) (node (lf 129205167022219) (lf 9150666010240467468316) (lf 9002902924058358759484) (lf 129205167022219)) (node (lf 8929206034056095482002) (lf 122605478772744) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 7986667575) (lf 1004423677678944344) (lf 7986667575) (lf 7986667575))) (node (node (lf 13892706439) (lf 3408255) (lf 846766893926121508) (lf 13892706439)) (node (lf 16443220147) (lf 900825490267832366) (lf 16443220147) (lf 16443220147)) (node (lf 104575551798932480008470554) (lf 1004423672578670604) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 139105067245789) (lf 846767993437601800) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 1269787) (lf 900815592649768976) (lf 7969840207837843128358) (lf 1269787)) (node (lf 68723839311917) (lf 1080973874214862906) (lf 68723839311917) (lf 68723839311917)) (node (lf 1876069) (lf 1062939679261450276) (lf 1876069) (lf 1876069)) (node (lf 3195139) (lf 115455700910088) (lf 3195139) (lf 3195139))) (node (node (lf 1269903) (lf 9298275985030361579536) (lf 9002857882564526833714) (lf 1269903)) (node (lf 8486430125394151096454) (lf 119860189986906) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980517101) (lf 1004418178241675324) (lf 16980517101) (lf 16980517101)) (node (lf 3277107) (lf 882782497342423052) (lf 3277107) (lf 3277107)))) (node (node (node (lf 1188959098322862084) (lf 3514795) (lf 8707709960891962720276) (lf 1188959098322862084)) (node (lf 11068316684945203691532) (lf 927843783054671916) (lf 1098981670956892220) (lf 11068316684945203691532)) (node (lf 64327403610133) (lf 122608834625544) (lf 64327403610133) (lf 64327403610133)) (node (lf 70926621122617) (lf 134155384815720) (lf 70926621122617) (lf 70926621122617))) (node (node (lf 10134659219) (lf 113263121031246) (lf 8707709969688055742500) (lf 10134659219)) (node (lf 31339772796951) (lf 1135002771931168814) (lf 31339772796951) (lf 31339772796951)) (node (lf 51133398294557) (lf 122605479067668) (lf 51133398294557) (lf 51133398294557)) (node (lf 9445872513899808129212) (lf 1062942977795899400) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 15944730714125) (lf 837748701165731856) (lf 1062940778773151782) (lf 15944730714125)) (node (lf 516151) (lf 9150666026733141884986) (lf 516151) (lf 516151)) (node (lf 15369543845) (lf 105014501376038) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 666609714423037964) (lf 3178765) (lf 3178765))) (node (node (lf 1319069) (lf 8855220867485170778140) (lf 103359059558456) (lf 1319069)) (node (lf 99740291233317385788735498) (lf 8043744299713359953998) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040714415) (lf 1004418178778546244) (lf 16040714415) (lf 16040714415)) (node (lf 3350935) (lf 7748515293456293724172) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3162443) (lf 1062926485121990668) (lf 1106053)) (node (lf 1876133) (lf 9150449837458353291292) (lf 118753161986104) (lf 1876133)) (node (lf 130856783569038) (lf 136347495694420) (lf 130856783569038) (lf 130856783569038)) (node (lf 16846315731) (lf 122608834904134) (lf 16846315731) (lf 16846315731))) (node (node (lf 24740957921293) (lf 3408241) (lf 1098959680724336660) (lf 24740957921293)) (node (lf 1581231) (lf 113255335444524) (lf 1062958370959196230) (lf 1581231)) (node (lf 118211661586583) (lf 666609717040283660) (lf 118211661586583) (lf 118211661586583)) (node (lf 8389615707) (lf 765693303332175880) (lf 8389615707) (lf 8389615707))) (node (node (lf 1220755) (lf 702640709660016656) (lf 9002956954059747770404) (lf 1220755)) (node (lf 1531963) (lf 981894682144096310) (lf 1531963) (lf 1531963)) (node (lf 1827023) (lf 765702102982148132) (lf 1827023) (lf 1827023)) (node (lf 2056415) (lf 129749620293640) (lf 2056415) (lf 2056415))) (node (node (lf 103914386137229) (lf 1117002668415320080) (lf 882798992432857130) (lf 103914386137229)) (node (lf 1614019) (lf 1135012667535818816) (lf 1614019) (lf 1614019)) (node (lf 1925227) (lf 93465468461098) (lf 1925227) (lf 1925227)) (node (lf 3490079) (lf 738667311682322444) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3342675) (lf 6936723450620822208532) (lf 4630585349)) (node (lf 1368229) (lf 85768350105628) (lf 1099008059235991608) (lf 1368229)) (node (lf 63228026183699) (lf 9298276025712291807322) (lf 63228026183699) (lf 63228026183699)) (node (lf 139104933028083) (lf 134148203995210) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 5301739535) (lf 3539321) (lf 9002776810074652622884) (lf 5301739535)) (node (lf 12550856883) (lf 119853210615852) (lf 1062970465587101788) (lf 12550856883)) (node (lf 14564384969) (lf 891789696731439116) (lf 14564384969) (lf 14564384969)) (node (lf 70926889558125) (lf 846766893925957640) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 14429642899) (lf 864770297587662864) (lf 846767993437749286) (lf 14429642899)) (node (lf 9224227824150620029098) (lf 9298239977124063477814) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 122606552956964) (lf 1876163) (lf 1876163)) (node (lf 8657969249) (lf 1098986069003108360) (lf 8657969249) (lf 8657969249))) (node (node (lf 221199) (lf 8855401004873196158992) (lf 8707854088174666743850) (lf 221199)) (node (lf 12027736550504384708614) (lf 1080977173689270350) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 68726792429613) (lf 107764957872184) (lf 68726792429613) (lf 68726792429613)) (node (lf 3375405) (lf 7969759128750899150860) (lf 3375405) (lf 3375405)))) (node (node (node (lf 4764803079) (lf 3359067) (lf 81368826970132) (lf 4764803079)) (node (lf 1053944578863022218) (lf 95663149137964) (lf 1098981670956646460) (lf 1053944578863022218)) (node (lf 48933972369429) (lf 122606686879752) (lf 48933972369429) (lf 48933972369429)) (node (lf 16712130743) (lf 1099000919121363032) (lf 16712130743) (lf 16712130743))) (node (node (lf 1140957193) (lf 3539327) (lf 972867685371543588) (lf 1140957193)) (node (lf 12684927125) (lf 927851486078681134) (lf 12684927125) (lf 12684927125)) (node (lf 121510733439131) (lf 1062954524816015372) (lf 121510733439131) (lf 121510733439131)) (node (lf 141304224719085) (lf 91266444738568) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6107389979) (lf 8043564121643404345360) (lf 9002857875967457067046) (lf 6107389979)) (node (lf 106115557187741) (lf 927843784262795322) (lf 106115557187741) (lf 106115557187741)) (node (lf 7047258149) (lf 1099000915631702052) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 1062968266563715080) (lf 3285391) (lf 3285391))) (node (node (lf 1564823) (lf 927827290380140572) (lf 891810589734125618) (lf 1564823)) (node (lf 118760746303684) (lf 131954818023520) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584211023) (lf 122608163815484) (lf 7584211023) (lf 7584211023)) (node (lf 3424567) (lf 990868890009927692) (lf 3424567) (lf 3424567)))) (node (node (node (lf 145136608681990) (lf 3309923) (lf 882786897804951572) (lf 145136608681990)) (node (lf 11068532865973856010252) (lf 1116994970222805036) (lf 8117513256112264724548) (lf 11068532865973856010252)) (node (lf 64327135043605) (lf 122609640030216) (lf 64327135043605) (lf 64327135043605)) (node (lf 70926621024313) (lf 738667307118723080) (lf 70926621024313) (lf 70926621024313))) (node (node (lf 12013723795) (lf 131954818023491) (lf 8117450188125295378468) (lf 12013723795)) (node (lf 93696104730989123407855638) (lf 1116988373153349678) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 68725987057693) (lf 1004410478975811604) (lf 68725987057693) (lf 68725987057693)) (node (lf 1056887) (lf 891810587452260360) (lf 1056887) (lf 1056887))) (node (node (lf 51131384569877) (lf 9297996761853464100880) (lf 846770192461004842) (lf 51131384569877)) (node (lf 1564855) (lf 109964048367680) (lf 1564855) (lf 1564855)) (node (lf 7047274567) (lf 1098983323579875366) (lf 7047274567) (lf 7047274567)) (node (lf 3326221) (lf 7748299120674179547148) (lf 3326221) (lf 3326221))) (node (node (lf 1581217) (lf 819740900531290140) (lf 103361072824376) (lf 1581217)) (node (lf 15906611341) (lf 8855419053356566134862) (lf 15906611341) (lf 15906611341)) (node (lf 7584194665) (lf 107764958167108) (lf 7584194665) (lf 7584194665)) (node (lf 3473729) (lf 891789699013197836) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1138823) (lf 3293515) (lf 6567779561946705330196) (lf 1138823)) (node (lf 56628540137479) (lf 981894680399265820) (lf 134148203823160) (lf 56628540137479)) (node (lf 7583948817) (lf 1135043453861691476) (lf 7583948817) (lf 7583948817)) (node (lf 2007157) (lf 1099000917913403462) (lf 2007157) (lf 2007157))) (node (node (lf 9887652997285959254020) (lf 3178869) (lf 9002758795676143108132) (lf 9887652997285959254020)) (node (lf 16174669969) (lf 1117005965339246636) (lf 129749620686922) (lf 16174669969)) (node (lf 9076798002144061472918) (lf 1004392886252634124) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16980599027) (lf 882786895388639240) (lf 16980599027) (lf 16980599027))) (node (node (lf 1220741) (lf 900805697044971536) (lf 9002983975657512042532) (lf 1220741)) (node (lf 94905178124558541550665754) (lf 927841584434233398) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 122606552809508) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 2023615) (lf 103359059558408) (lf 2023615) (lf 2023615))) (node (node (lf 6936696433977169445004) (lf 8043708236831480463376) (lf 891806191687614506) (lf 6936696433977169445004)) (node (lf 1459221260487139394) (lf 9150566950839874437184) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7449960523) (lf 860290894866645042) (lf 7449960523) (lf 7449960523)) (node (lf 3227941) (lf 747674507715854348) (lf 3227941) (lf 3227941)))) (node (node (node (lf 2483200005) (lf 3490133) (lf 8707610881700160389140) (lf 2483200005)) (node (lf 25841543503883) (lf 963856088607408156) (lf 882808888037507132) (lf 25841543503883)) (node (lf 102158438020456222074355730) (lf 9298276037806919712880) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16980582645) (lf 1004423677276291154) (lf 16980582645) (lf 16980582645))) (node (node (lf 5301723143) (lf 3391869) (lf 7305712384087305895972) (lf 5301723143)) (node (lf 16308986035) (lf 131948912312364) (lf 16308986035) (lf 16308986035)) (node (lf 1794139) (lf 105012756299788) (lf 1794139) (lf 1794139)) (node (lf 68726792364093) (lf 945846087204503560) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14563860629) (lf 963849490866208784) (lf 972868784883171366) (lf 14563860629)) (node (lf 1548349) (lf 864793388674187322) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 972867685841567780) (lf 1892547) (lf 1892547)) (node (lf 17249050865) (lf 108858631045128) (lf 17249050865) (lf 17249050865))) (node (node (lf 778255) (lf 8855419019271705673744) (lf 891810587452309554) (lf 778255)) (node (lf 127008023060679) (lf 119860189937748) (lf 127008023060679) (lf 127008023060679)) (node (lf 13429788193594314407980) (lf 122609640030264) (lf 13429788193594314407980) (lf 13429788193594314407980)) (node (lf 3359023) (lf 9002776796880513089548) (lf 3359023) (lf 3359023)))) (node (node (node (lf 4765048839) (lf 3277149) (lf 1062930883168108564) (lf 4765048839)) (node (lf 59926403964965) (lf 109963377033260) (lf 8117540273311982485564) (lf 59926403964965)) (node (lf 64327135158341) (lf 14965735432) (lf 64327135158341) (lf 64327135158341)) (node (lf 16577781943) (lf 1062970465587028060) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805715085) (lf 79171280199696) (lf 1098968476816965668) (lf 10805715085)) (node (lf 103366039732372) (lf 1117002670428586030) (lf 103366039732372) (lf 103366039732372)) (node (lf 9224371956933029675162) (lf 1099000914021089292) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 141304224522429) (lf 93462246801416) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 14698127515) (lf 9297942718657935556624) (lf 9002893904764476096550) (lf 14698127515)) (node (lf 139100906021021) (lf 1080966172667183162) (lf 139100906021021) (lf 139100906021021)) (node (lf 7852564549) (lf 860290894061338662) (lf 7852564549) (lf 7852564549)) (node (lf 3350935) (lf 1098999263142838280) (lf 3350935) (lf 3350935))) (node (node (lf 8191210140627507527822) (lf 85768349777948) (lf 9002956961756329164850) (lf 8191210140627507527822)) (node (lf 14497161414) (lf 1135039060915486832) (lf 14497161414) (lf 14497161414)) (node (lf 16175194347) (lf 891820491177246788) (lf 16175194347) (lf 16175194347)) (node (lf 3227961) (lf 7231970430594467725324) (lf 3227961) (lf 3227961)))) (node (node (node (lf 5033271307) (lf 3228009) (lf 9002902902068126203924) (lf 5033271307)) (node (lf 11142328850567594852366) (lf 105558753935404) (lf 8707836088069808390212) (lf 11142328850567594852366)) (node (lf 48934106587207) (lf 120959097602056) (lf 48934106587207) (lf 48934106587207)) (node (lf 113643749955258445145505848) (lf 76969572139016) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 14161436819) (lf 113256140750915) (lf 891802891139465252) (lf 14161436819)) (node (lf 135801968418983) (lf 9298276001523035996206) (lf 135801968418983) (lf 135801968418983)) (node (lf 12839492374438441861148) (lf 1004418175557320724) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 1007727) (lf 990889780730806280) (lf 1007727) (lf 1007727))) (node (node (lf 85837127663781805736280084) (lf 7896071233846752313360) (lf 972870983906426922) (lf 85837127663781805736280084)) (node (lf 11806492703664705601592) (lf 1117002671636545600) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 16040911015) (lf 882810541734133802) (lf 16040911015) (lf 16040911015)) (node (lf 3195157) (lf 9002677717688710758412) (lf 3195157) (lf 3195157))) (node (node (lf 417827) (lf 900822190524940316) (lf 945863679390810168) (lf 417827)) (node (lf 15839494284) (lf 1135020364117311566) (lf 15839494284) (lf 15839494284)) (node (lf 140753663541484) (lf 1062972120760156228) (lf 140753663541484) (lf 140753663541484)) (node (lf 3178821) (lf 1098955282677579788) (lf 3178821) (lf 3178821)))))) (node (node (node (node (node (lf 155653) (lf 3342661) (lf 8117540246923703418892) (lf 155653)) (node (lf 1351717) (lf 9150422815860589019164) (lf 1098986069003108408) (lf 1351717)) (node (lf 7449731147) (lf 117654187327572) (lf 7449731147) (lf 7449731147)) (node (lf 7718199347) (lf 108858027098182) (lf 7718199347) (lf 7718199347))) (node (node (lf 11476770955) (lf 3195245) (lf 945837292588253204) (lf 11476770955)) (node (lf 11745419407) (lf 1135012667535654956) (lf 1062957271447568452) (lf 11745419407)) (node (lf 103367511432038939215052822) (lf 14966128648) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 1153058410315284696) (lf 945832893064773640) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 1243008891726479364) (lf 117658683703382) (lf 9002902910864219226148) (lf 1243008891726479364)) (node (lf 1107989974220062870) (lf 9150422830154240180278) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826911) (lf 122605479460884) (lf 1826911) (lf 1826911)) (node (lf 2105595) (lf 107756703383560) (lf 2105595) (lf 2105595))) (node (node (lf 103914386186381) (lf 9298023783451228373008) (lf 7231970447087142141994) (lf 103914386186381)) (node (lf 17248559293) (lf 8855365002464456196160) (lf 17248559293) (lf 17248559293)) (node (lf 66528037642341) (lf 105014769565738) (lf 66528037642341) (lf 66528037642341)) (node (lf 3391773) (lf 6936714439023520940044) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1597579) (lf 3260753) (lf 738671707715567636) (lf 1597579)) (node (lf 15503581351) (lf 927827290783072284) (lf 1062968266563715128) (lf 15503581351)) (node (lf 184725470445584) (lf 1117010363385905238) (lf 184725470445584) (lf 184725470445584)) (node (lf 66528306045013) (lf 122610311200842) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 9731940485) (lf 3342709) (lf 7305676355290286866468) (lf 9731940485)) (node (lf 1466419) (lf 131948912214060) (lf 1062964968028962898) (lf 1466419)) (node (lf 66526963769431) (lf 1004396184787566604) (lf 66526963769431) (lf 66526963769431)) (node (lf 16846315707) (lf 81370839941128) (lf 16846315707) (lf 16846315707))) (node (node (lf 3691175943) (lf 702640713149677584) (lf 1098968476817358884) (lf 3691175943)) (node (lf 103916399583387) (lf 1080963973643927606) (lf 103916399583387) (lf 103916399583387)) (node (lf 942183) (lf 1004410480049553444) (lf 942183) (lf 942183)) (node (lf 8658067577) (lf 1062952873400696840) (lf 8658067577) (lf 8658067577))) (node (node (lf 8117414157133615890572) (lf 981863889644453904) (lf 1098971775351996458) (lf 8117414157133615890572)) (node (lf 15369576645) (lf 9150666030031676768320) (lf 15369576645) (lf 15369576645)) (node (lf 15906726059) (lf 1004423675128807474) (lf 15906726059) (lf 15906726059)) (node (lf 3211559) (lf 747674510937079820) (lf 3211559) (lf 3211559)))) (node (node (node (lf 13221601413) (lf 3539287) (lf 8707628896098669903892) (lf 13221601413)) (node (lf 102816082649227) (lf 1080949679992864796) (lf 8117459208518689669180) (lf 102816082649227)) (node (lf 981902380672499858) (lf 76972189384712) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 8121147479) (lf 1098993770618060882) (lf 8121147479) (lf 8121147479))) (node (node (lf 11745222795) (lf 3539325) (lf 801730900605157412) (lf 11745222795)) (node (lf 8929061901273685835922) (lf 1135043453861691436) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 51133398212635) (lf 972854491702034444) (lf 51133398212635) (lf 51133398212635)) (node (lf 114852565098911132447113276) (lf 1098968476816801800) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 14496743572) (lf 1134986279256424464) (lf 7231970444888118886438) (lf 14496743572)) (node (lf 68723570860077) (lf 9298023806540972556346) (lf 68723570860077) (lf 68723570860077)) (node (lf 1990851) (lf 90166933577764) (lf 1990851) (lf 1990851)) (node (lf 1157563659344281792) (lf 6979928072) (lf 1157563659344281792) (lf 1157563659344281792))) (node (node (lf 1564833) (lf 1134986279256850448) (lf 7969840214434912895026) (lf 1564833)) (node (lf 127008023044231) (lf 117661166731350) (lf 127008023044231) (lf 127008023044231)) (node (lf 16980484331) (lf 882810542942093372) (lf 16980484331) (lf 16980484331)) (node (lf 3522863) (lf 8707664920497642422284) (lf 3522863) (lf 3522863)))) (node (node (node (lf 13355901063) (lf 3440993) (lf 7969840197942238478356) (lf 13355901063)) (node (lf 59927477723173) (lf 1135007169977434156) (lf 8707854098070271393852) (lf 59927477723173)) (node (lf 51133264076821) (lf 122608700391432) (lf 51133264076821) (lf 51133264076821)) (node (lf 66528440393785) (lf 129757338239080) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 3422724115) (lf 131948911886371) (lf 7969840206738331500580) (lf 3422724115)) (node (lf 134153036398740) (lf 95663954755630) (lf 134153036398740) (lf 134153036398740)) (node (lf 68725987057755) (lf 1004393986301149204) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131228) (lf 945849385739436040) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 14698373275) (lf 9297978747454954586128) (lf 8707836071577133973542) (lf 14698373275)) (node (lf 1135012671898730652) (lf 1080966172667281466) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 15906676901) (lf 1004418176765280294) (lf 15906676901) (lf 15906676901)) (node (lf 3260681) (lf 6124985642184786214924) (lf 3260681) (lf 3260681))) (node (node (lf 4362346513) (lf 900815593455075356) (lf 9003074055346641010738) (lf 4362346513)) (node (lf 12175256455500754599946) (lf 1080977167783460942) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040943791) (lf 122608700440644) (lf 16040943791) (lf 16040943791)) (node (lf 3391803) (lf 846753702739410956) (lf 3391803) (lf 3391803))))) (node (node (node (node (lf 155655) (lf 3260743) (lf 990868890815528972) (lf 155655)) (node (lf 1315106069256880132) (lf 864776895999770652) (lf 108858631045176) (lf 1315106069256880132)) (node (lf 131405532684431) (lf 1117012562409111636) (lf 131405532684431) (lf 131405532684431)) (node (lf 16443662515) (lf 990900776048754758) (lf 16443662515) (lf 16443662515))) (node (node (lf 1155085) (lf 3342701) (lf 9002983966861419020308) (lf 1155085)) (node (lf 131403384971431) (lf 131954818023468) (lf 1062958370958950470) (lf 131403384971431)) (node (lf 135804250415303) (lf 134153237331976) (lf 135804250415303) (lf 135804250415303)) (node (lf 2056315) (lf 1098955282677071880) (lf 2056315) (lf 2056315))) (node (node (lf 10182981046450943836164) (lf 131948912312387) (lf 8117513238520078680100) (lf 10182981046450943836164)) (node (lf 1405189058732695606) (lf 9298023804341949300790) (lf 1405189058732695606) (lf 1405189058732695606)) (node (lf 778319) (lf 1099000914557960212) (lf 778319) (lf 778319)) (node (lf 2105535) (lf 118753161838600) (lf 2105535) (lf 2105535))) (node (node (lf 103914654638221) (lf 981894679593959440) (lf 9002857878166480322602) (lf 103914654638221)) (node (lf 581699) (lf 105559559405632) (lf 581699) (lf 581699)) (node (lf 1621361843598311524) (lf 990885382885965866) (lf 1621361843598311524) (lf 1621361843598311524)) (node (lf 3522845) (lf 7748371178268217606156) (lf 3522845) (lf 3522845)))) (node (node (node (lf 872488965) (lf 3195219) (lf 8707601874500905631764) (lf 872488965)) (node (lf 127005338427527) (lf 8855364982673246896156) (lf 1098999263142838328) (lf 127005338427527)) (node (lf 47834460741651) (lf 1117012562409160794) (lf 47834460741651) (lf 47834460741651)) (node (lf 13724918087124272316500) (lf 129755190755402) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 1171471) (lf 3424633) (lf 8117333094534983532580) (lf 1171471)) (node (lf 11289920815357227327522) (lf 1080981565829988396) (lf 9003002018643323879512) (lf 11289920815357227327522)) (node (lf 1549304248956297302) (lf 882810539720867852) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 9298289549712696230074) (lf 765702099425329160) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1499287) (lf 783705503087034384) (lf 801731996895559718) (lf 1499287)) (node (lf 138001260109979) (lf 1080963973644025910) (lf 138001260109979) (lf 138001260109979)) (node (lf 1892581) (lf 1004411579561197604) (lf 1892581) (lf 1892581)) (node (lf 8658034801) (lf 990899676335603720) (lf 8658034801) (lf 8658034801))) (node (node (lf 516129) (lf 1134986279256752144) (lf 8117540263416377835562) (lf 516129)) (node (lf 56630687883271) (lf 963883583377424462) (lf 56630687883271) (lf 56630687883271)) (node (lf 1941613) (lf 1099000916571226162) (lf 1941613) (lf 1941613)) (node (lf 3162411) (lf 6936741460621285212172) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1105927) (lf 3277145) (lf 846758097833099284) (lf 1105927)) (node (lf 837765199679471754) (lf 9298239962830412316700) (lf 990895278289141820) (lf 837765199679471754)) (node (lf 51133264076883) (lf 105014366601224) (lf 51133264076883) (lf 51133264076883)) (node (lf 16712130803) (lf 118754235899992) (lf 16712130803) (lf 16712130803))) (node (node (lf 13892968591) (lf 3441023) (lf 882795691481956388) (lf 13892968591)) (node (lf 12013838485) (lf 864786791604420654) (lf 12013838485) (lf 12013838485)) (node (lf 104576584825608357357961242) (lf 105012756545548) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 139105067180253) (lf 91264431472648) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 1946378251) (lf 7600842263873569800208) (lf 8117414160427787976742) (lf 1946378251)) (node (lf 68723839311901) (lf 1117002671233892410) (lf 68723839311901) (lf 68723839311901)) (node (lf 7315726437) (lf 1062972118612672548) (lf 7315726437) (lf 7315726437)) (node (lf 3219847) (lf 1062964968028782600) (lf 3219847) (lf 3219847))) (node (node (lf 1564827) (lf 819740897712635932) (lf 882803390479368242) (lf 1564827)) (node (lf 8486466154191170060422) (lf 1080983770759037018) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16980484325) (lf 990896933999181884) (lf 16980484325) (lf 16980484325)) (node (lf 3309875) (lf 891789696731381772) (lf 3309875) (lf 3309875)))) (node (node (node (lf 1188959098322862084) (lf 3539297) (lf 9002857866071852417044) (lf 1188959098322862084)) (node (lf 11068532865973856059428) (lf 102260219002924) (lf 9003074060844199149628) (lf 11068532865973856059428)) (node (lf 64327672045637) (lf 12818399240) (lf 64327672045637) (lf 64327672045637)) (node (lf 66528306077785) (lf 1099008059235991647) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 10403094675) (lf 13423108192) (lf 9002857874867945439268) (lf 10403094675)) (node (lf 65424767508531) (lf 963865984212058158) (lf 65424767508531) (lf 65424767508531)) (node (lf 68725718605853) (lf 1004406080929234964) (lf 68725718605853) (lf 68725718605853)) (node (lf 9335178535360133824700) (lf 1098971775351734280) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 18143888187405) (lf 837748701971038224) (lf 9003074048749571244070) (lf 18143888187405)) (node (lf 516143) (lf 9298239979323086733370) (lf 516143) (lf 516143)) (node (lf 1099008066820014244) (lf 122606687420454) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3195149) (lf 6936642381429482881036) (lf 3195149) (lf 3195149))) (node (node (lf 10805813393) (lf 6863008536317934354460) (lf 945859281344233528) (lf 10805813393)) (node (lf 15906611397) (lf 963883576398102606) (lf 15906611397) (lf 15906611397)) (node (lf 8855513644349823500462) (lf 972885278027612228) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 3375425) (lf 8707745985290935238668) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1098955282677825548) (lf 1138821)) (node (lf 1368103) (lf 9298023790048298139676) (lf 120952453677112) (lf 1368103)) (node (lf 1071978770998018190) (lf 138546787385428) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 16846315699) (lf 1062958376529264710) (lf 16846315699) (lf 16846315699))) (node (node (lf 24740957888517) (lf 3482023) (lf 9003074038853966594068) (lf 24740957888517)) (node (lf 1433745) (lf 963883575726948396) (lf 9003074066341757288518) (lf 1433745)) (node (lf 9076798002144061571270) (lf 1004384090159480844) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 8389615675) (lf 801722100888010760) (lf 8389615675) (lf 8389615675))) (node (node (lf 10537312403) (lf 6420169578360718196752) (lf 8117540260117842952228) (lf 10537312403)) (node (lf 33539064487979) (lf 109963377377334) (lf 33539064487979) (lf 33539064487979)) (node (lf 6510321753) (lf 1004396186398179364) (lf 6510321753) (lf 6510321753)) (node (lf 2056383) (lf 134148203675656) (lf 2056383) (lf 2056383))) (node (node (lf 121506572181645) (lf 1135017066924834832) (lf 8707746001783609655338) (lf 121506572181645)) (node (lf 1630403) (lf 963875879816708160) (lf 1630403) (lf 1630403)) (node (lf 8255283307) (lf 1062954526829281322) (lf 8255283307) (lf 8255283307)) (node (lf 3522847) (lf 8707601870102859120652) (lf 3522847) (lf 3522847)))) (node (node (node (lf 1409392645) (lf 3375445) (lf 7231871355800711905300) (lf 1409392645)) (node (lf 1360036) (lf 1080949679992766492) (lf 7748515319844572790844) (lf 1360036)) (node (lf 102158438020456222141603906) (lf 1117024657037197408) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16712114419) (lf 134155384815690) (lf 16712114419) (lf 16712114419))) (node (node (lf 3154239499) (lf 3187075) (lf 801730897383931940) (lf 3154239499)) (node (lf 12282388627) (lf 1080983764853276716) (lf 1098999263142936668) (lf 12282388627)) (node (lf 16711885015) (lf 891817738975625228) (lf 16711885015) (lf 16711885015)) (node (lf 68727329366109) (lf 882795691481792520) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 12282159239) (lf 109960826814480) (lf 882796790993584166) (lf 12282159239)) (node (lf 9224227824150620029082) (lf 9298276005921082507318) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 945860936114782244) (lf 1876131) (lf 1876131)) (node (lf 8657969217) (lf 108856617779208) (lf 8657969217) (lf 8657969217))) (node (node (lf 778267) (lf 9150548910053085855760) (lf 9003001993354556440618) (lf 778267)) (node (lf 118211393167559) (lf 1117005970708299854) (lf 118211393167559) (lf 118211393167559)) (node (lf 13429788193594314408036) (lf 122608700391480) (lf 13429788193594314408036) (lf 13429788193594314408036)) (node (lf 3391789) (lf 8117333081340843999244) (lf 3391789) (lf 3391789)))) (node (node (node (lf 2617368583) (lf 3391835) (lf 972858889278521364) (lf 2617368583)) (node (lf 8633913991695749628042) (lf 95663954444332) (lf 8117513251714218213436) (lf 8633913991695749628042)) (node (lf 51132995625029) (lf 105014769303560) (lf 51132995625029) (lf 51132995625029)) (node (lf 16577880279) (lf 120959097700444) (lf 16577880279) (lf 16577880279))) (node (node (lf 2214731785) (lf 79169333854224) (lf 990882084149461028) (lf 2214731785)) (node (lf 16443220133) (lf 109962840408110) (lf 16443220133) (lf 16443220133)) (node (lf 138003407855771) (lf 1062926485121916940) (lf 138003407855771) (lf 138003407855771)) (node (lf 141304224719069) (lf 1062940778772611080) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10537361555) (lf 783705506442493968) (lf 7748515307749944885286) (lf 10537361555)) (node (lf 139101174472891) (lf 8855364999165921312826) (lf 139101174472891) (lf 139101174472891)) (node (lf 7852630117) (lf 1004400584578973734) (lf 7852630117) (lf 7852630117)) (node (lf 3293443) (lf 1098997064119549960) (lf 3293443) (lf 3293443))) (node (node (lf 1826967) (lf 85767544471580) (lf 9002902918560800620594) (lf 1826967)) (node (lf 118760746303684) (lf 136352864600160) (lf 118760746303684) (lf 118760746303684)) (node (lf 7584210991) (lf 1062972120223285308) (lf 7584210991) (lf 7584210991)) (node (lf 3522871) (lf 76972793724940) (lf 3522871) (lf 3522871)))) (node (node (node (lf 145136608681988) (lf 3342691) (lf 9002893894868871446548) (lf 145136608681988)) (node (lf 1433647) (lf 1135009369000722476) (lf 945863680867319876) (lf 1433647)) (node (lf 102762974708232082422267924) (lf 118753631862792) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 66527500640313) (lf 747674506507681800) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 14161207443) (lf 131954818703472) (lf 882795693897973796) (lf 14161207443)) (node (lf 93696104730989123407757334) (lf 1135002771931267118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 68725718556701) (lf 1004411578487455764) (lf 68725718556701) (lf 68725718556701)) (node (lf 1056879) (lf 97861501337608) (lf 1056879) (lf 1056879))) (node (node (lf 51131384569869) (lf 900825488254566416) (lf 882798990016839722) (lf 51131384569869)) (node (lf 1564847) (lf 981894682815184960) (lf 1564847) (lf 1564847)) (node (lf 7047274535) (lf 1098969576328912934) (lf 7047274535) (lf 7047274535)) (node (lf 3457297) (lf 8117234002149041668108) (lf 3457297) (lf 3457297))) (node (node (lf 303139) (lf 8855256896282189807644) (lf 1062952873400696888) (lf 303139)) (node (lf 15839494340) (lf 9150566958536455831630) (lf 15839494340) (lf 15839494340)) (node (lf 13577380161132323242088) (lf 107759119622212) (lf 13577380161132323242088) (lf 13577380161132323242088)) (node (lf 3506497) (lf 8707754992490189996044) (lf 3506497) (lf 3506497))))) (node (node (node (node (lf 1204359) (lf 3342667) (lf 738671706507608084) (lf 1204359)) (node (lf 10847144907794593103878) (lf 109961632546844) (lf 990907372917112888) (lf 10847144907794593103878)) (node (lf 7584096273) (lf 981902372954128470) (lf 7584096273) (lf 7584096273)) (node (lf 66528306159701) (lf 115455096930378) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 86321394720907) (lf 3195253) (lf 6567806592340562624548) (lf 86321394720907)) (node (lf 1581201) (lf 1135020364117164076) (lf 134148204068938) (lf 1581201)) (node (lf 9076798001593970114710) (lf 747674510333100044) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 891794094777597960) (lf 16980599019) (lf 16980599019))) (node (node (lf 10537312389) (lf 7600761199080276983824) (lf 990882084955062308) (lf 10537312389)) (node (lf 94905178124558541550600218) (lf 8043708257722201391158) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 843877) (lf 860290893927120932) (lf 843877) (lf 843877)) (node (lf 1958111) (lf 945859281344233480) (lf 1958111) (lf 1958111))) (node (node (lf 8117288054694580748428) (lf 927820694518611984) (lf 8707755008982864412714) (lf 8117288054694580748428)) (node (lf 1459212463387459588) (lf 9298140903429819285568) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8255266891) (lf 882810542271004722) (lf 8255266891) (lf 8255266891)) (node (lf 3260709) (lf 6936723446222775697420) (lf 3260709) (lf 3260709)))) (node (node (node (lf 4630683653) (lf 3359063) (lf 9002758786880050085908) (lf 4630683653)) (node (lf 58827831894059) (lf 8855401011470265925660) (lf 8707746011679214305340) (lf 58827831894059)) (node (lf 133605361377491) (lf 122605479125012) (lf 133605361377491) (lf 133605361377491)) (node (lf 16712114405) (lf 115455701016658) (lf 16712114405) (lf 16712114405))) (node (node (lf 5301985295) (lf 3416479) (lf 801730898591891492) (lf 5301985295)) (node (lf 102816619585683) (lf 136347495694380) (lf 102816619585683) (lf 102816619585683)) (node (lf 51133398278219) (lf 76972189892620) (lf 51133398278219) (lf 51133398278219)) (node (lf 114852675792889672658419804) (lf 972867685371379720) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14563942549) (lf 981863889644126224) (lf 990883183661088806) (lf 14563942549)) (node (lf 35738222026797) (lf 8043645209526441345082) (lf 35738222026797) (lf 35738222026797)) (node (lf 1892515) (lf 990896932388569124) (lf 1892515) (lf 1892515)) (node (lf 17249050817) (lf 1062958370958917640) (lf 17249050817) (lf 17249050817))) (node (node (lf 86441664369572614215221262) (lf 9150566924451595370512) (lf 990889780730855474) (lf 86441664369572614215221262)) (node (lf 118210990497927) (lf 13422559316) (lf 118210990497927) (lf 118210990497927)) (node (lf 13429788191944845590572) (lf 122610311200824) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3408175) (lf 801717703244398604) (lf 3408175) (lf 3408175)))) (node (node (node (lf 79187223900077411688054791) (lf 3293533) (lf 1098959680723943444) (lf 79187223900077411688054791)) (node (lf 33538124898317) (lf 927841584031383596) (lf 972880880585080892) (lf 33538124898317)) (node (lf 46734814781461) (lf 105015977410568) (lf 46734814781461) (lf 46734814781461)) (node (lf 16577650871) (lf 1062972122370768988) (lf 16577650871) (lf 16577650871))) (node (node (lf 87970662170764) (lf 1134986279256350736) (lf 7231970443788607258660) (lf 87970662170764)) (node (lf 134153036513444) (lf 927837186387722286) (lf 134153036513444) (lf 134153036513444)) (node (lf 1126021967399051418) (lf 860277698713649172) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 139104664527069) (lf 846770192460890120) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 12550627475) (lf 900819990696345616) (lf 891803992664358950) (lf 12550627475)) (node (lf 12953559197) (lf 963872581281824826) (lf 12953559197) (lf 12953559197)) (node (lf 7852564517) (lf 1004406082137194534) (lf 7852564517) (lf 7852564517)) (node (lf 3522823) (lf 129749620686856) (lf 3522823) (lf 3522823))) (node (node (lf 1318945) (lf 1080949679992438812) (lf 9002983983354093436978) (lf 1318945)) (node (lf 14497161412) (lf 1135043458961997944) (lf 14497161412) (lf 14497161412)) (node (lf 16175194343) (lf 891820484734795844) (lf 16175194343) (lf 16175194343)) (node (lf 3277113) (lf 7305757406889440149516) (lf 3277113) (lf 3277113)))) (node (node (node (lf 5033287691) (lf 3260777) (lf 81370840383508) (lf 5033287691)) (node (lf 11142328850567594819598) (lf 963875879145439276) (lf 9002983993249698086980) (lf 11142328850567594819598)) (node (lf 65426781003847) (lf 120952655151112) (lf 65426781003847) (lf 65426781003847)) (node (lf 136905775554777) (lf 846753699786227720) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 7748434236364146507923) (lf 113262784675918) (lf 7748524313849688014884) (lf 7748434236364146507923)) (node (lf 135801968320663) (lf 7084387493895012302902) (lf 135801968320663) (lf 135801968320663)) (node (lf 16980353243) (lf 1004421474092253204) (lf 16980353243) (lf 16980353243)) (node (lf 1007711) (lf 97863514603528) (lf 1007711) (lf 1007711))) (node (node (lf 85837127663781805736280076) (lf 8043645186436697161744) (lf 990885382684344362) (lf 85837127663781805736280076)) (node (lf 96718788228421268288241696) (lf 1135017070146060352) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16577781959) (lf 882798991828877354) (lf 16577781959) (lf 16577781959)) (node (lf 3277077) (lf 6125057699778824273932) (lf 3277077) (lf 3277077))) (node (node (lf 1351843) (lf 7600896313666168111132) (lf 972885277557686328) (lf 1351843)) (node (lf 129757137633420) (lf 9150666037728258162766) (lf 129757137633420) (lf 129757137633420)) (node (lf 1990771) (lf 1098986074036666436) (lf 1990771) (lf 1990771)) (node (lf 3195205) (lf 8117513225325939146764) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3162439) (lf 972854492306014220) (lf 286725)) (node (lf 1315075282931302404) (lf 9297996768450533867548) (lf 108856617779256) (lf 1315075282931302404)) (node (lf 5302214671) (lf 1080981565829988436) (lf 5302214671) (lf 5302214671)) (node (lf 16577896691) (lf 122608834658374) (lf 16577896691) (lf 16577896691))) (node (node (lf 11476787339) (lf 3244397) (lf 8707809040083765051412) (lf 11476787339)) (node (lf 16040452263) (lf 113263120072748) (lf 1098986069003403332) (lf 16040452263)) (node (lf 119311441748167) (lf 129755190755336) (lf 119311441748167) (lf 119311441748167)) (node (lf 136905708437720) (lf 990868890009567240) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 10182981046450943836164) (lf 117660831187030) (lf 90166933405732) (lf 10182981046450943836164)) (node (lf 9076653868811560468630) (lf 900825490804703286) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 794719) (lf 1062930883168428052) (lf 794719) (lf 794719)) (node (lf 2105591) (lf 108856349229064) (lf 2105591) (lf 2105591))) (node (node (lf 121506572230797) (lf 927851484065415184) (lf 8117414162626811232298) (lf 121506572230797)) (node (lf 17248559265) (lf 9150512907644345892928) (lf 17248559265) (lf 17248559265)) (node (lf 13282196226605860044900) (lf 122606955610154) (lf 13282196226605860044900) (lf 13282196226605860044900)) (node (lf 3440925) (lf 7231862344203410636812) (lf 3440925) (lf 3440925)))) (node (node (node (lf 1335443) (lf 3293521) (lf 7748371182666264117268) (lf 1335443)) (node (lf 12282290311) (lf 7896134290838605381660) (lf 1098997064119550008) (lf 12282290311)) (node (lf 1728595) (lf 1135024762163822678) (lf 1728595) (lf 1728595)) (node (lf 112434676557187077582389332) (lf 12818645066) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 10537279629) (lf 3252619) (lf 765702101572861988) (lf 10537279629)) (node (lf 32439284424723) (lf 136347495596076) (lf 1098993765584797778) (lf 32439284424723)) (node (lf 66526963769429) (lf 1004400582834143244) (lf 66526963769429) (lf 66526963769429)) (node (lf 16846250203) (lf 1062930883167813640) (lf 16846250203) (lf 16846250203))) (node (node (lf 5838921751) (lf 8855139796094808195088) (lf 9003074047650059616292) (lf 5838921751)) (node (lf 138001394393259) (lf 1135007169977679926) (lf 138001394393259) (lf 138001394393259)) (node (lf 843811) (lf 891802890870972452) (lf 843811) (lf 843811)) (node (lf 8658067569) (lf 1098981670956531720) (lf 8658067569) (lf 8658067569))) (node (node (lf 270363) (lf 79171280338960) (lf 8117513241818613563434) (lf 270363)) (node (lf 13490495621) (lf 9298239982621621616704) (lf 13490495621) (lf 13490495621)) (node (lf 16040943787) (lf 122607492726834) (lf 16040943787) (lf 16040943787)) (node (lf 3260711) (lf 8707610877302113878028) (lf 3260711) (lf 3260711)))) (node (node (node (lf 13221666949) (lf 3178841) (lf 9002776801278559600660) (lf 13221666949)) (node (lf 129205167055019) (lf 1116978477548699676) (lf 891816087292264508) (lf 129205167055019)) (node (lf 1089988771729391762) (lf 122604941836296) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121147447) (lf 1099000918718709842) (lf 8121147447) (lf 8121147447))) (node (node (lf 13892706443) (lf 3359103) (lf 8707664933691781955620) (lf 13892706443)) (node (lf 12685041829) (lf 819750795330633774) (lf 12685041829) (lf 12685041829)) (node (lf 67626072694859) (lf 1004421473555382284) (lf 67626072694859) (lf 67626072694859)) (node (lf 114852675792886373586534460) (lf 801731996492808200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 14496825494) (lf 6862972500923845558288) (lf 7305757421183091310630) (lf 14496825494)) (node (lf 68723570860061) (lf 927851486883987514) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990819) (lf 122606553202724) (lf 1990819) (lf 1990819)) (node (lf 3162371) (lf 134148203823112) (lf 3162371) (lf 3162371))) (node (node (lf 1826977) (lf 9150666003643397701648) (lf 8117414167024857743410) (lf 1826977)) (node (lf 8486466157489772093634) (lf 1080981571735781462) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 139104396091621) (lf 1004410481660166204) (lf 139104396091621) (lf 139104396091621)) (node (lf 3162419) (lf 9002812825677532119052) (lf 3162419) (lf 3162419)))) (node (node (node (lf 13356032135) (lf 3473761) (lf 8117414150532183326740) (lf 13356032135)) (node (lf 59926403915789) (lf 864793387331960876) (lf 9003002003250161090620) (lf 59926403915789)) (node (lf 64327403610181) (lf 108864469516296) (lf 64327403610181) (lf 64327403610181)) (node (lf 66528440295481) (lf 134153237332072) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 5570207763) (lf 131948912074796) (lf 8117414159328276348964) (lf 5570207763)) (node (lf 1499191) (lf 1080959575597416494) (lf 1499191) (lf 1499191)) (node (lf 53332555816989) (lf 1004396185324437524) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345131196) (lf 990885382684229640) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 8043618171440365453450) (lf 7084387473004291375120) (lf 9002983976757023670310) (lf 8043618171440365453450)) (node (lf 532543) (lf 1116994970223116346) (lf 532543) (lf 532543)) (node (lf 16443547845) (lf 1004421475300212774) (lf 16443547845) (lf 16443547845)) (node (lf 3293449) (lf 6272559594774731063308) (lf 3293449) (lf 3293449))) (node (node (lf 6509830161) (lf 783712102706954268) (lf 882808885621522488) (lf 6509830161)) (node (lf 12175328513094792527882) (lf 1117005965339295822) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16040911055) (lf 945863686705791044) (lf 16040911055) (lf 16040911055)) (node (lf 3506491) (lf 8707709956493916209164) (lf 3506491) (lf 3506491))))) (node (node (node (node (lf 155659) (lf 3293511) (lf 8707854071681992327180) (lf 155659)) (node (lf 10773348923200854310916) (lf 864776896805077020) (lf 1062958370958917688) (lf 10773348923200854310916)) (node (lf 130856783569094) (lf 1135026961187029076) (lf 130856783569094) (lf 130856783569094)) (node (lf 16577880275) (lf 1004423676470984774) (lf 16577880275) (lf 16577880275))) (node (node (lf 24740152582155) (lf 3285391) (lf 9003001981259928535060) (lf 24740152582155)) (node (lf 131403384971407) (lf 136352864600108) (lf 8707854103567829532742) (lf 131403384971407)) (node (lf 119311441649815) (lf 134148203995144) (lf 119311441649815) (lf 119311441649815)) (node (lf 8389615731) (lf 738671705165299720) (lf 8389615731) (lf 8389615731))) (node (node (lf 1243039678521843716) (lf 136350381572192) (lf 945846088681275428) (lf 1243039678521843716)) (node (lf 171531867463734) (lf 927851486615552054) (lf 171531867463734) (lf 171531867463734)) (node (lf 1827035) (lf 1004393987374891044) (lf 1827035) (lf 1827035)) (node (lf 2056439) (lf 120952453529608) (lf 2056439) (lf 2056439))) (node (node (lf 121506840682637) (lf 109960827240464) (lf 7969876238833885413418) (lf 121506840682637)) (node (lf 614467) (lf 1080969471202066496) (lf 614467) (lf 614467)) (node (lf 1621361844068098150) (lf 1004423674591936554) (lf 1621361844068098150) (lf 1621361844068098150)) (node (lf 3359007) (lf 7969732107153134878732) (lf 3359007) (lf 3359007)))) (node (node (node (lf 1409359877) (lf 3227987) (lf 9002749779680795328532) (lf 1409359877)) (node (lf 127005875298439) (lf 9150512887853136592924) (lf 129749620686904) (lf 127005875298439)) (node (lf 63228026216531) (lf 1135026961187078234) (lf 63228026216531) (lf 63228026216531)) (node (lf 13724936101522781798484) (lf 129749620613194) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 1140973575) (lf 3449251) (lf 765702103586127908) (lf 1140973575)) (node (lf 11289920813158002606098) (lf 1117010363385823276) (lf 1062968266563846232) (lf 11289920813158002606098)) (node (lf 1549304248956297300) (lf 882782499154460684) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 2072701) (lf 801730896981164040) (lf 2072701) (lf 2072701))) (node (node (lf 1761431) (lf 819734300642869264) (lf 8707664934791293583398) (lf 1761431)) (node (lf 138001260044443) (lf 1116992771199860790) (lf 138001260044443) (lf 138001260044443)) (node (lf 1925349) (lf 105014366912548) (lf 1925349) (lf 1925349)) (node (lf 8658034785) (lf 107759119400968) (lf 8658034785) (lf 8658034785))) (node (node (lf 778273) (lf 8043744265628499492880) (lf 8707836073776157229098) (lf 778273)) (node (lf 12027736550504854511682) (lf 981897981886939214) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 62129722662957) (lf 105015977410616) (lf 62129722662957) (lf 62129722662957)) (node (lf 3244331) (lf 7231889365801174908940) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1543577607) (lf 3293529) (lf 882786895388934164) (lf 1543577607)) (node (lf 1053944579064422562) (lf 9298275991627431346204) (lf 103361072939068) (lf 1053944579064422562)) (node (lf 48933972369477) (lf 122606552645640) (lf 48933972369477) (lf 48933972369477)) (node (lf 16712130791) (lf 122610042863704) (lf 16712130791) (lf 16712130791))) (node (node (lf 7600842263877932630150) (lf 3473791) (lf 891802890870915108) (lf 7600842263877932630150)) (node (lf 16443138213) (lf 864786792409727022) (lf 16443138213) (lf 16443138213)) (node (lf 104576584825607806998102042) (lf 76972794044428) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 139105067180221) (lf 945847186716147720) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3959660571) (lf 783705505637187600) (lf 846767996390572070) (lf 3959660571)) (node (lf 68723570745373) (lf 1135017069743407162) (lf 68723570745373) (lf 68723570745373)) (node (lf 7852597349) (lf 1098983323445657636) (lf 7852597349) (lf 7852597349)) (node (lf 3227907) (lf 1098993765584617480) (lf 3227907) (lf 3227907))) (node (node (lf 1826971) (lf 864776894657429532) (lf 8707746006181656166450) (lf 1826971)) (node (lf 8486466157489704943750) (lf 1117012567778066522) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1135039063399416036) (lf 1004423675799896124) (lf 1135039063399416036) (lf 1135039063399416036)) (node (lf 3326259) (lf 76970780459020) (lf 3326259) (lf 3326259)))) (node (node (node (lf 1188959098322862084) (lf 3162467) (lf 7748515297854340235284) (lf 1188959098322862084)) (node (lf 11068532857727317475340) (lf 102261024309292) (lf 8117459212916736180292) (lf 11068532857727317475340)) (node (lf 51132995510293) (lf 6375948296) (lf 51132995510293) (lf 51132995510293)) (node (lf 66528306077753) (lf 1099008066416705644) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 12013707411) (lf 13423370336) (lf 7748515306650433257508) (lf 12013707411)) (node (lf 65424633159703) (lf 8855401021365870575662) (lf 65424633159703) (lf 65424633159703)) (node (lf 68725987057749) (lf 882810540257738772) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872510601273245884) (lf 97860293378056) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 33537050976269) (lf 8855274904083629555728) (lf 801734199140040746) (lf 33537050976269)) (node (lf 1581247) (lf 9298276008120105762874) (lf 1581247) (lf 1581247)) (node (lf 1892455) (lf 1062940778773078054) (lf 1892455) (lf 1892455)) (node (lf 3244301) (lf 7231790286609372577804) (lf 3244301) (lf 3244301))) (node (node (lf 12953329821) (lf 900819991501651996) (lf 972880879511109688) (lf 12953329821)) (node (lf 14832672909) (lf 8855401038958056620110) (lf 14832672909) (lf 14832672909)) (node (lf 1974385) (lf 990899676537126980) (lf 1974385) (lf 1974385)) (node (lf 3408193) (lf 9002893890470824935436) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 9003074034455920082956) (lf 1204357)) (node (lf 30239724199943) (lf 927851484870721564) (lf 6979928120) (lf 30239724199943)) (node (lf 7584096335) (lf 1117024657037197396) (lf 7584096335) (lf 7584096335)) (node (lf 16309182643) (lf 1062958370959122502) (lf 16309182643) (lf 16309182643))) (node (node (lf 9887580933094851559428) (lf 3506545) (lf 6567788577942053109796) (lf 9887580933094851559428)) (node (lf 1974447) (lf 113256140750892) (lf 120953259130954) (lf 1974447)) (node (lf 8191327264458147414166) (lf 860277698176778252) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 8255266875) (lf 81367618715656) (lf 8255266875) (lf 8255266875))) (node (node (lf 10537312389) (lf 6862891436130552741904) (lf 972867686445547556) (lf 10537312389)) (node (lf 67623924949035) (lf 1080973873946427446) (lf 67623924949035) (lf 67623924949035)) (node (lf 8657838173) (lf 860285396368900132) (lf 8657838173) (lf 8657838173)) (node (lf 2023663) (lf 882808885621522440) (lf 2023663) (lf 2023663))) (node (node (lf 121508719730837) (lf 927820693713305616) (lf 9002893906963499352106) (lf 121508719730837)) (node (lf 1728707) (lf 981890278326222912) (lf 1728707) (lf 1728707)) (node (lf 7315742795) (lf 1062942977796333610) (lf 7315742795) (lf 7315742795)) (node (lf 3178789) (lf 9002749775282748817420) (lf 3178789) (lf 3178789)))) (node (node (node (lf 2483134469) (lf 3391829) (lf 747678906970325012) (lf 2483134469)) (node (lf 1400875) (lf 1116978477548601372) (lf 7969876248729490063420) (lf 1400875)) (node (lf 102158438002440724053245970) (lf 1135039055815114848) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16980549875) (lf 1004421478253002834) (lf 16980549875) (lf 16980549875))) (node (node (lf 5301723147) (lf 3219847) (lf 6936777502612443775012) (lf 5301723147)) (node (lf 16308953267) (lf 1117012562409111596) (lf 9003074078436385194076) (lf 16308953267)) (node (lf 16711885001) (lf 891789698409218060) (lf 16711885001) (lf 16711885001)) (node (lf 68727329366077) (lf 891802890870751240) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 14429642887) (lf 927820693310373904) (lf 891803990382542886) (lf 14429642887)) (node (lf 9224227824150619963546) (lf 900825491073138746) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 945846088077295652) (lf 1925351) (lf 1925351)) (node (lf 8657838145) (lf 945864778902454280) (lf 8657838145) (lf 8657838145))) (node (node (lf 188431) (lf 9298122862643030704144) (lf 1062942977796407338) (lf 188431)) (node (lf 127007486189767) (lf 1135020369217814606) (lf 127007486189767) (lf 127007486189767)) (node (lf 110016824881924623630630956) (lf 122608834625592) (lf 110016824881924623630630956) (lf 110016824881924623630630956)) (node (lf 3457325) (lf 765688909446594572) (lf 3457325) (lf 3457325)))) (node (node (node (lf 4764852231) (lf 3490139) (lf 990873288056438804) (lf 4764852231)) (node (lf 33538124898341) (lf 1080959575597105196) (lf 945859282820808764) (lf 33538124898341)) (node (lf 64327672045651) (lf 122607492284424) (lf 64327672045651) (lf 64327672045651)) (node (lf 16577880247) (lf 120953259155548) (lf 16577880247) (lf 16577880247))) (node (node (lf 10035172900632860393480) (lf 109964250185744) (lf 90166933258276) (lf 10035172900632860393480)) (node (lf 16443220117) (lf 109962840506414) (lf 16443220117) (lf 16443220117)) (node (lf 1126021967399051474) (lf 1062972117002059788) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 141304224653533) (lf 1098969576328445960) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 10537361547) (lf 8855220860888101011472) (lf 882796793409601574) (lf 10537361547)) (node (lf 12685107357) (lf 981886979388637242) (lf 12685107357) (lf 12685107357)) (node (lf 7315693637) (lf 105014500982822) (lf 7315693637) (lf 7315693637)) (node (lf 3318163) (lf 120953259130888) (lf 3318163) (lf 3318163))) (node (node (lf 1564815) (lf 963856087935975452) (lf 97863514800178) (lf 1564815)) (node (lf 13490503876) (lf 138551887888480) (lf 13490503876) (lf 13490503876)) (node (lf 7449927727) (lf 1098983325056270396) (lf 7449927727) (lf 7449927727)) (node (lf 3178809) (lf 1062926485121597452) (lf 3178809) (lf 3178809)))) (node (node (node (lf 1138699) (lf 3178857) (lf 891794097059708948) (lf 1138699)) (node (lf 11142112669538808283150) (lf 109964048203820) (lf 9002956971651933814852) (lf 11142112669538808283150)) (node (lf 102762974726248130400518164) (lf 122610042732552) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 113643749955258445950943320) (lf 765688905285599240) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 12013756563) (lf 113256140750883) (lf 8707745998485074772004) (lf 12013756563)) (node (lf 93696104730988573316399126) (lf 9150666020136072118318) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 12839492374438441861204) (lf 81370236403732) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 1056863) (lf 945853783786012680) (lf 1056863) (lf 1056863))) (node (node (lf 85835946946058649289785356) (lf 7600923328666862616592) (lf 891806189405798442) (lf 85835946946058649289785356)) (node (lf 1581121) (lf 109964048465984) (lf 1581121) (lf 1581121)) (node (lf 6912794663) (lf 1099000915765919782) (lf 6912794663) (lf 6912794663)) (node (lf 3490065) (lf 666609717644263436) (lf 3490065) (lf 3490065))) (node (node (lf 319523) (lf 9297978754052024352796) (lf 1098981670956531768) (lf 319523)) (node (lf 14765555852) (lf 1080977167783559246) (lf 14765555852) (lf 14765555852)) (node (lf 16175194349) (lf 122608700686404) (lf 16175194349) (lf 16175194349)) (node (lf 3522881) (lf 9002902897670079692812) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1335431) (lf 3178833) (lf 6936714443421567451156) (lf 1335431)) (node (lf 10847144912192639614982) (lf 1080973872201596956) (lf 1098993765584617528) (lf 10847144912192639614982)) (node (lf 184725470445646) (lf 8855419057754612645974) (lf 184725470445646) (lf 184725470445646)) (node (lf 68727329415253) (lf 122609640030282) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 9731940491) (lf 3228021) (lf 765702100364902436) (lf 9731940491)) (node (lf 1974465) (lf 117653516222508) (lf 8117540285406610391122) (lf 1974465)) (node (lf 1777753) (lf 1004393985764278284) (lf 1777753) (lf 1777753)) (node (lf 16980599003) (lf 81368826675208) (lf 16980599003) (lf 16980599003))) (node (node (lf 1237015) (lf 702640712344371216) (lf 8707854084876131860516) (lf 1237015)) (node (lf 103916399648939) (lf 927841585239539766) (lf 103916399648939) (lf 103916399648939)) (node (lf 876645) (lf 1004406082002976804) (lf 876645) (lf 876645)) (node (lf 1958079) (lf 972880879511109640) (lf 1958079) (lf 1958079))) (node (node (lf 8117414157133615939732) (lf 9150512881256066826256) (lf 9002902914162754109482) (lf 8117414157133615939732)) (node (lf 1459221259480481796) (lf 1080969471202164800) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 7181262891) (lf 1004410480989077554) (lf 7181262891) (lf 7181262891)) (node (lf 3309861) (lf 7305658327697637818380) (lf 3309861) (lf 3309861)))) (node (node (node (lf 4630814725) (lf 3408215) (lf 765693304271880212) (lf 4630814725)) (node (lf 90068884478223274941366282) (lf 981870487116922908) (lf 9002893916859104002108) (lf 90068884478223274941366282)) (node (lf 120410953375891) (lf 14965882943) (lf 120410953375891) (lf 120410953375891)) (node (lf 16980549861) (lf 122609640210514) (lf 16980549861) (lf 16980549861))) (node (node (lf 9731956875) (lf 3441021) (lf 7748434241857140441124) (lf 9731956875)) (node (lf 133603213631667) (lf 138546787385388) (lf 133603213631667) (lf 133603213631667)) (node (lf 67626206978131) (lf 122604942344204) (lf 67626206978131) (lf 67626206978131)) (node (lf 114852675792889672658419772) (lf 990882084149297160) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 10738647188) (lf 79171280011280) (lf 91266444886054) (lf 10738647188)) (node (lf 35738222026781) (lf 864793389479493690) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990891) (lf 990882084351082532) (lf 1990891) (lf 1990891)) (node (lf 17249018097) (lf 1098987168514752520) (lf 17249018097) (lf 17249018097))) (node (node (lf 1319067) (lf 9298140877041540218896) (lf 97863514652722) (lf 1319067)) (node (lf 127007083520135) (lf 131954818023508) (lf 127007083520135) (lf 127007083520135)) (node (lf 13429788193594314358828) (lf 129749620613176) (lf 13429788193594314358828) (lf 13429788193594314358828)) (node (lf 3440943) (lf 6936777489418304241676) (lf 3440943) (lf 3440943)))) (node (node (node (lf 11208351879) (lf 3318163) (lf 7231970434992514236436) (lf 11208351879)) (node (lf 59927477723179) (lf 100061195714604) (lf 8707836083671761879100) (lf 59927477723179)) (node (lf 64327135158293) (lf 122608163454984) (lf 64327135158293) (lf 64327135158293)) (node (lf 9150697582724241866934) (lf 1099000919389798492) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 1204243) (lf 1134986279256612880) (lf 7305757420083579682852) (lf 1204243)) (node (lf 134153036513428) (lf 927837187193028654) (lf 134153036513428) (lf 134153036513428)) (node (lf 1126021967331868826) (lf 738671709124853780) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 139104664527037) (lf 882798990016725000) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 14698111123) (lf 819734302656217104) (lf 9002902911963730853926) (lf 14698111123)) (node (lf 16980123837) (lf 8855401027962940342330) (lf 16980123837) (lf 16980123837)) (node (lf 6778560549) (lf 1004410480183771174) (lf 6778560549) (lf 6778560549)) (node (lf 3178761) (lf 134148204068872) (lf 3178761) (lf 3178761))) (node (node (lf 2214830097) (lf 1116978477548273692) (lf 9003001997752602951730) (lf 2214830097)) (node (lf 58829979639883) (lf 963883575726997582) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175194319) (lf 1004411581708681284) (lf 16175194319) (lf 16175194319)) (node (lf 3309881) (lf 7748479264659274694668) (lf 3309881) (lf 3309881)))) (node (node (node (lf 5033517067) (lf 3309929) (lf 1098959680724090900) (lf 5033517067)) (node (lf 11745452199) (lf 105559559241772) (lf 990899677141106756) (lf 11745452199)) (node (lf 47834326425623) (lf 122610311200776) (lf 47834326425623) (lf 47834326425623)) (node (lf 141303956283609) (lf 882782497342062600) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 1220629) (lf 1080977167783411747) (lf 8117459195324550135844) (lf 1220629)) (node (lf 855784546461073558) (lf 900822192269770806) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 14832853149) (lf 990873288258060308) (lf 14832853149) (lf 14832853149)) (node (lf 974943) (lf 1062947375842476040) (lf 974943) (lf 974943))) (node (node (lf 85837127663780156267462668) (lf 864770299735310352) (lf 93465468141610) (lf 85837127663780156267462668)) (node (lf 11806492703664705601568) (lf 927847081992372288) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 16577781927) (lf 1004410480452206634) (lf 16577781927) (lf 16577781927)) (node (lf 3293461) (lf 6272631652368769122316) (lf 3293461) (lf 3293461))) (node (node (lf 1368227) (lf 837755298235498524) (lf 990899676335603768) (lf 1368227)) (node (lf 129757137633420) (lf 9298239990318203011150) (lf 129757137633420) (lf 129757137633420)) (node (lf 7852679251) (lf 1098986069003329604) (lf 7852679251) (lf 7852679251)) (node (lf 3227973) (lf 945832894541742092) (lf 3227973) (lf 3227973)))))))
set_option maxRecDepth 524288 in
private def p39226 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4f9628884b8a7c717742ed8548a7c30dcc09682fea7bf141c397937f0cee4f7643288ad915e22b29edc50703c613c428d53d99e463a240b78ea4a7af4f5c9ec817302ea39c29eccea302de3a1a9ebce991cfa05c479053d584fe093a9e9d08f2506117495153bb8e0e1c3c3725387871600f408593870741111e30b8446940b4eec5098a05067a277a8b1c5110cb20eec24d515ba07a458c22e915aa4b341b492c845d247d111e07d84469fbf3f7c7b6845d1fb54f4628387370a364d3c1bf53bba7762a0c19f8a72a79f01042df433586e20cd29e6c1bf039204fa9e5cecb1d2205bc73a53c9838e075409f53c7a77a07ac0e4819ea78b03c422453c3858a00a41228161066d4f06287851108854efe2bf857b0e410abe0fd82aea77b07ac09f53bb86860d245a14ab7955e10a455b53b9872e03c422353b78d420cd29dad3b3204e115481453b388de117488648878e76221a9d8c73d07114ebe1cb8446a75b15cc029858d275701c49d4c87f0ecf217c3b34ffb9fee100c7fd53a786de07cc1af8388a74b02c413e433786e20cda9d1c3710d420cda9d0c5510b194e7e2f485e50a910e761c5839ca73b07e403c8240a737270c0498a46a73315441d053978e1e1c1434453958e4e1b029c9c12f09311ec61c7859f0f624e329c8c1bf271f07240a0538d83f201fc12043a38aae0e8a401c85f10054e2e0df81c9028d4e26989810a8eff217c3bf5387900a1e063f58780a70b3d247ad845b1e594e0e9c1847108b23d3a9c1cf4908be3d6a9c0c5370a721ab2116c7150e2208b4148537f894e146a9bec73d0dd54dee2ea836d016209ea9bcc72b06f94dde03c9342a6eb155435b85bca6e715642cc81f900f2083c11f92f70f2d4dc6300846b01ca042c157936f8f8e1de29b6c69b0e721c829b5c3950a2614441e7536988d6042a9b3c07f047d1f1e45a87c6829307c406180dc828b05140e08148a6cb03ec22542f386d60bca9b1c033073e4d86036935f8b6e1ff29a6c36726994d76019839ea6b70e5403080cd079d0b0601492d705820c0a9acc7ed0f7723243dd5357838a075c06e535590c61e1645e8784a6a707cc9a8c12f028d1a6e34e869b0a91104e28980cd08254d3e3fa886990d621a29a6c1e907014cce02080eb00514c9e09681f3028d4c7e34c81530635489e1b886a9110f176c39041a58a1e0dc435587208347068c0df81a4841b154c10647618aee016c1d94757841601bc3a8c7990b6f22dc3b04025a446084c012823481db014c03840259e1a084c86993330a961d5c2b1922501da082c3cd8751110e1dbc9099327244e00948bd807f0b6e1ad491083ef26823f422dbc5970be616da012c7570ac6489490985350a5e09fc12883a5004903b629a852f04b64c7c076917a8eaf3c3410990d303ea4ccc2a5820d1e1a47f49999213071e152c3cf875710060e7a345c1f50f2e0832343c68b0e0e1a1a999c03300624ccc8fe534b8e761b929a4d3350f354d1e98085b4a68b07d41065343805a4d060698098804b165c012533f8d6a11c4317420f83ea00dc133820ea67b165c2dc533b8b3209842dc53398d6e16ea99bc7ff266b229c44353338ad6434a998c6b70c5d4cbe2f9858aa64f4c9c2b490d30ace47f401f81f50a960832996c1f1028d4cae401875726531e7c10553278f3e1d5c401856921a6159c8fe803f0716152c1cf47538ea6228431748138cba04e4181474990261d243cb820aa64b204c45a87faa6471ffc3a88887264317cc2dc40258ac648942b590d3263e488c2a5852d00ee0e3c2f980250b724b8c1f3531f84b6099c8bd80851fa10096012801b0802100c1e59208a63b156c01e847307454c6e22f80e702194c662ae820ea62f197409c8498a62b078c0de851b0f1e232443053138f3a1df6447877ca623204c45a876aa61f16942a4802504a54c3634f84da8b7f021405545bb8b7e147c2dd530b8b2e16f2984c62d0a4a1632983d04d05aa4172982c2d5058e412a981c6a906654c06291858aa5f7001c0029300a5f30214076c27f04a103ae07680eb03b54bd62ba92fb0b1a1e8e97c87a2a5cf15cc97a92ee882717ac20950a784be42b2377d0a704be4382376c6ed0e0a1bba004c00900064b9a980c601055d4bfe096813e8f57144c209475b8eb61eaa970c7a9101f217c40747ada5c21eb297ec8b51025201e3a48806a5f7001c000857504394be645a8876a5ef22d43d652f5901e16343ab887ea5e7202440a52f1825e076a3f0c75b0fc120c63a98830a5df002400092ed8ae60ec2975c2331f3921e62c6874d8e9a21e2974c58d0a4a189a3e5c7530f9520263a68808a5cf165c1f352e5902e229c41743a987260ea23d8c3e710361ec2971c81325c322d444147a5916e1e9240dc75710354b7e3db88950f114b7645a87a28f5f229c3d752db8aea16323bac8950ee94b66099813700514b5e09a813100514b56095812900514b4e2878412837306e40d98695063a1b0c968c7e3119222e21bfc36706fd4b3e04980d6a59b07fc145824ca59726ac4d384a513454b260e081c90341487e2368455243d082e0fa820a857f07fc29c82bf04614b1e386870502b20cd2962d1f30be647d2961c05f00c6076a960c38b08d20e7295fd2bd257e00b40188f62a57f4af474780371ce14af60178035007639ca95dc1e906f9) (ReplayFast.packedGroup 6 0xdfc36188a10fdd50fe08b943ea8a708e418e54518d3e50daa27c74d110951369a2944b8f422012a24c1d1027d4d7635584de8c93192c09384848baf1a540a7836909e61ca40f1850710c2218c3f1878511420c7418d817b02fa1b0c360935d00f2166430080e50b72220c97b87c70f2a08fc15786490bae21baa23c12d06050b0e352815d05860ce2a22c16509b9510e361878d8f1a2312a20c1530d320c727d9cfb304ce46baa1fc111005150f60e181d1028150ee0968304a873093c12685c301420fea2f0c5e10bf550a6a14837ea6ef1cac1bf47778eee1e2c9bb80d6a86f056c26e54358b020f32a19d3490b79506e44887bb0fc6506c13d41b98d2a1b0c0dc88b90f7609eaa18c1650d561372a17c3b5082150b60f0942b8e6a0dfaa14c7770fe9509e1bf8273284b1edc3f954238e6e0dfaa10d35502f9507e0a7817ca83b1a7c26e48998fee2262a0dc1b3063950660a88693282f10a426654158bb209f2a09c83110014fbe34984cca7d7210424153df83a2051a9eac51b0d864f0e4508862a74b021c3d553998eaa1e3a9bfc1bd10e54de62ef8414a6ef06cc0be53738ab6502a9b8c5df0bf54da61da849aa6cf1ca4279851aa6c71ed4136535d8d821554361533f84064f0a160c37305814c562839314a5d3153c97453198c8a4fba987c4a727bd4c160fd9370a5f30e2c9b152ed80621d5a967c02f26d14b06397937ea577080498748d38aaa4cfa468c1df259d233e28493ea919b00cc9cc48878d3a221a3d8c07f0f61232e0ff93d491930db49d248bd86ce4de21d1c38b074522ee1339372916f0e2c9ae48b58b3e4d9a457c26126ed229e1c692ec912b00ec98c420d83ea0832435c2d32609217e10092f8855707ec155420783ea081a1c0c367070109ee1b6827a848307e4120424383f2090a11fc1f9047d0fae1c783ea875f0e341d743b3871a0eca17ac36b05e9087e0fb821e843b07dc10e427d86da09f213bc36d04ed0f9e1c783e685ef0dac17b42f186d60bc213cc36d04f108260fa8208856307ec15842ad83f60ab242bc36725750df61b3837c86f70d9c1bd437986ce0de21cfc38b073d1fe601e92c087370e2c1cd4437872210da1d8c38d076110d61c8843488770e4421d44cb8a12132a3aec7f90eb901763fc805c8fef1fe43fb47e98ff21fa23eac7f90fa91f163fc87c4837b21ac0de483b90d620ea3c5c86b0f151fae43588568eef21ac3bb40118fd600423d0c7eb0f411dce3f587728ed31fac3b447cf8fd61f3a3aac85f0ea9217642f885c909f217c427482790be209a3b8c85f0ee11f0644a87c08f6f22543db4839915e20e2420c8af1081228645e88ba90ab22f442a4837917a20da3f2c8bd0fc91ed645e87b490df2324437475991921d62429c8c910a520f6464883c8fc723243f147d191921f42447c88f1141216e447885a909b223c42647dd911e1f7242cc8a710b1208e4538822902f229c40b476f914e1dba424c8b71091208645b88208fb322dc3ec4795916a1e523a3c8b50e8d20ae45a882a8e07233c38148c791a61c0a43ac8cb0e0521ce468870290e32334381486f918e1c0a295c8710a551e56437852a8f2721d4295478f90e614aa0dec79303791d763ca81bc8eb31e3c0de405d8eba0172008c75900211d563aa80108e9f1d3c008474b8e9600423a3c74700210c661b4831886370da418d431d86d20c72267c509099d133628484cc8903142c24044838a16120a242c50b09090f961c783e487d30e3c1f443e3871e0f8a21cc3910871146e283851aa80f0804a03515583d245529f3c37127cd4c36287930ca7630dbc9d853938a224e4a9dbc371276d4f161cb93c4a69b1cdc9a6538d8b3e4e32116c0c904594d9630b9364a63b0e2c98e420f8ab2083a98fc369263d1d861c68760a6070dc4981429186ea0a42126c201049909461008250849f080412744d78a1e135a208c5130821103e289840e882b144c20a430186e60c02182c37306090c1e1b9830688870e5c221433986e20ce2199c37106650cc61b88330846307fc11842538402094a966c0872599112e1cb844a888b0e5c22243cd872a0f3224ec5110939126e288849a8933144424c42ff86e60bfa181c37306050b1610182c484ab080412a43cf872a0f3a1e5c39507950f1e1ca83c687930e541e44449872e112224ac5110929125e288849687130dbc1c454118bbe4b4a26fc50f09bd136e28784da89b3143c26c44dd8a1e1372a01c39528054fe625993f8a7830e5c9e053178a224c5a409c37310254dbe07282af26de0432894cf9b2282098489447918f2206f2a07c03d0741210e43588428fa722bc3e9540d80be076aa05c62d0742502640188a2a2b703949c35035a06a456aa03c281010e0942a02c77f114515fe2bf86828b8f17042e38548a807019c2c083cea8030324062802887430e2c1d053ff86e6194c0968302a2ab141c39b851aa0730cfc9fd4447872e111a81ad035207211cc8aa503588be116c81a53fd86924fee27893d0a7f304bc8b153f783c20cfc9fac14f02f54fce22f9272a7e311cc22f9274a7df1cbc28593eb0852214c42a88c9117a218441f937f0352120a9f6c72f094e13c49ed81e310da05ec3c6c7f90f194f460f493d0a7d7054c34c842909994fa60f8813ea7cf1a8419953b5a76a43bc810845921e5)) (q (ReplayFast.packedGroup 6 0x3642ad6cce32abe3844029851d1c4e100c03d95a90761569666688a7190200c41058ce32abe38443cb92fd1c4e100c03d83e6ab17229c018839ea5e71dc49a14d298b2e389a453c8a72b6a34a2004c40300124bcc9774d29ab4a0004671955f1a8634a4ac58d212b5a56daadfc81710f556f6ade8033005a32b2adecc610072310aa8fc71f0e1a547aad2c8a72b4a338caaf95952b6a350c6948d211a22313402995acab7715cc2c555b9ab2a338a453cce3114e56d4adbd5951a2156d61198ce2914f338c11988a6ab671dacad8d2fd07cd56be62180531969229e671955f1a8634a464b80791a5e100c2cf83e7102a20244538053189956ae2cf95aaab5b0fc46978d490b2e100c03f95ab914e56a697983e6ab4f004c1d455a599c656941198d42ab4b1544671955f073e1ff43a688050ed21fec40382331a523134abbc0530ae655daad1c60b275d568635d9558ab3f4d14a25839eab1700fcac5559d8c161522acdc53f04a93916073837106e635ac162860d1c89345e07280e71a2e35ac69a559980f637829b0c03326c20e82acbc80f0f1d55c60199570ab2b0dc41b983752ab7093caad824cab271d9c0765591ab22154c2a88d20ab2337cc2af8d42ab1f0dc41b9958d81de0b12ac5c0331899456e2b086dd0c813236239915a98b332343378c58ab1300eca80558780a65402ac2c45d270d560e0428254ab0301e404c557f8f42082aabec71506e21c7c1b983752afa14dc2d5823100360932abec37106ea096c1278c54aaf755c41cf557980665592abbc8a700de106c2c5556580a65592abac03100a655ce3af8070aae32014ab7c76900e155b6018820caa2f545c469556ba92e1632ab4d4670b15559e2cc8794a80b167c1f352cf81ca5584a0292ceaac3153cab044378766149421b54698aa651a410655658ea201c2ab1c751041555863009544aabf0dcc1ba955d8b02019c118555b8a6e006c11855598ab2082c9a4930aa89b51341d055578f424d12aaac5b9111a1e8410455538f2e1e7c3cd92fd0ee24cd41f38099083616e2aa8c07b2a9f1e7c3b8809aaa9b15cc1d7554b80fe167c1f4554980f6026aaa3c19906c95516336846b0c59550e0b4836494cf0d1c53355418f3a223c3144ce399c608d2a98c363139d35ce30586409ad70dc41b98d5b81f6185c1624d57840e54c404c4ce39aae0dc4386871b06de35acaa08ce305b20b4c6b986831ab619bca9e554181fe54daa9fc37106ea54b2a9ec119140954ee1b8837528b5546615795190f9954e608594050c5954de0e981c5027d54d6a38809aaa6701e404d55318ede1e6aa97c5f30b2154b6042824caa57042c989820caa5315cc02983b2aa4f081411a552580764e22a91d313268954862b993a0aa3f17eca8ec37506de0a8aa8dc48727714e269c49344aa331dfc0855517911e1e72a8ac60b2789544e1b4869510dd1f463e887ecaa235444a898bb10836263aa89c41d082e261aa88c991176610645e9550f807e4cac1cd546d8c2a51b2a86c6950d85542e0e187aaaa131d1c3bc810aaa0f072426f5505825e0502a81c0310aba540603894ff8ea24d12a7ec051006601c49af839ca9f7059435584daa95f1ca4a5754f9817e0304014431b829e1a5418d545f869e08e4a2f54f789e605f2a21c347288553d6a708028a9e74b5c01482b506054cce0428201266553c627684eb182953be5ec8417176953b620b8a1ea9d7078c0a884e72843508428d47e783c61f9a17ac64705e953a6a74922f0ce24ae2a74c66d0cea48caa73d4e71572139c4f054e789ca13cc4ec54e58b621b1aa71c6450cf1538607c80f503b5537e0ac8357033553761b8815903b5521606585df2909536e0ac8336a9b32f9c20c89aa97eb10645c349bd97ea10644de4bfd84a2178c3d5499f933e30d44e3841917f9267e4cf841d08362fe24cfc9c3082e267aa6bc5eb019a1052a62d4c5158153560ab80c70115510619e82392881534e20e8bd4a9a30a8ca67c1ef06c24ec2a66c31d29920dfaa11c239067a1a640a9942329970c74a64c7e50fdd531e04294c2a98b2af420e8942a92b52541cf54c38b4a0942a60c5d5067a08e413887b30f6e1eec3f9827b035650aaa5fc1e92845514627e94508deb08e419e82710f661edc3dd87f304f61bd41bf54bd97aa264c20c8bb4a97705649db54b98396501c19b47e7829e1a64273831d0fce05f2a5bc051043d52d62d48252a9671a4c36154b1825e126aa57c51b27861b020dcc239037152b611c937aa957058c26e54a98e0a1c24a53c4dd294b072c3d554a38f1a05f23f3c78b0fcd52863f287bca887053c34a944302f9527e02885752731527602080aaa93704bc9b4549983961372a4bc74d0a5552562c694938e9a1ff2a48d3c30a35523e1a4947ca91b0ee4208548b8f0a05f2a44c5cb0bf55116a22824ca90f2104432548587721052a41c3b507a5520638885faa8ff2154431547d86fe05f4a3dc78b0fe951e6097849ca8ef184432f545d829e51720aac15502ae00a2a2ec34728b951d630593b8a8e71c1c38786eaa8e31dcc446546f8caa1c82a36c6110e4151ae2ec827aa8d31634a33c74d0f3151963548336a8c70d3c7f35377869a4dda2ebc3470bad518611b937aa8bf053ca2ec6950639516e2d2824ea8b3159c1d452f18a224bc2a2bc72b28ab) (q (ReplayFast.packedGroup 6 0x29e0ec8511038e144c05385af2bda2fbc20c80dd136557b60ec8511038e144c20b841d01ba26622d7c1d90a22071c2898bed1846106c06e89b0814f307c28885132bda2fb4611841b178a26c40538c85180a28ec2758e5907e60fbc7328df707ae16bcaf855ed8a22144caf68e5907e60fbc7328df71c56155cafa8417083a2eb4af983d6abe3500caf855f58a22144c5f784190806384caf9d403190a57c66b695ef80a24be2af6cc1f0a22138c60385110a26105c5ef4c1f8a22143c2898c1d183e105c5f55563aac601d2af5c5110a1e17f42ff8cc301e2112aaf4c5110a1e5792aefd5df0066311aaefd5df19a1579e30593c0abcb03c422255e3872e4d92af0c6e3032e140aaefc551073e20143b495deabbb577465c55df8a22144c62380ed00e232e402895dda806327aaedc7290d8d576651c95d789ca28c2aeac6ab02ca0cdaae9c55b1136228c3e3880325f60e82a2ac72b0d265152a1ac06728694f7628384ef0c464b049ee8678aba30d649db54eda9da285aae7c73f0d115736a49858aab9753849d755458a9e5512ae4c31304a5571e02d821c98db01ec63655c584b23baaae1c5290871554e105807b0b2e554a994c771265157061f2841909f156e638b85faab6f19b425455b582de4c6aad8c69f09ad56be13f94c2ab5b154c10555ab80f60262ad2c00d00e14c862cb9320ab2b15d4028821cab2301ecac5558f8ae6014c1d8558b8b2e0f9a3abc5730ead4e762cc82612739560e35086e6aaff15d4a5b557d8ae61632abac7a50e95551e31f86e6aa870f741e35523806e00c473f55198abe00fc9a2547d8e620df469a8678a89b15743009345055e1f1c3cb544ba6ee508e3ac87ec9ccf0784a3e4e458abe00fca264e03aa4604326a7c0e91a9d36562af803f041535ae2af950e9a9f181421c4d4981ca04126a1c00f056134f62cc85bc9a6b1fdc4594b6396c62da42738a068f270ac43e787929a5f1cc433c88b30fee0e02690c731070134761a68a749a2f14bc688c53f0c81337625e84389977039401e9518992f14941574c4d86e20dcc6b58cbb1a8639146908c971a6a345c6a782d10c1a0b2c66e82c51c06117400b80211a2202ac3a480d11b2a3132688cd11038a07341f9819e9a23337468e953f1a2235242cc825f007a0dc41b783a1100a1ffc3c09335021a16f41a683471675345e65d8e451a42350c64b8d172b1e337401e837106e60b1406f8d6b1a6a116c98e8d29900a1e040854d179ad634d422d85ff0a7e34a46888e671a92345c1f98d3d1a5e01fc2cf84bd08724b941f44d179cce35246b58d3508b617fc0028d1719ba0b2468e94231002223c31786b907e634f2a11cd3508b60e82733c53f1a5234442cc8d6b1a6a116c2ff8e6719ba0b2468e86b704be18bc44f933526e9399e6b58d3508b617fc73388a30c5e1abc1b8836f0d6e1ad468e95471a794cc637383f30dd1399e401931c9cc31a0c3378a049c8b074c0e282cd027d350e6a1854f0ab637ca6a1ccbb1c8a15447338551059e350a722cd21059e37f270ac45d01ce00fc9c44e118b3216e2701c0df1c89365602893609b1701440354d858b3216f41a3938c9b03117c2ff93309a530dc41ba958299c701440384cd388b63336337862c9977081465ac7491943085411a4c8784ce082a636c4bd07d1310e0699580914f4d242dc475780a633323a4c8a70e92154c6368c431942082c3cc874d18ce34a43ab83f11c22321a650cd290eae0fc46218c6d114e1d242a98ce32abe38547018c7b8be6165c62ac5b92afe22323abc757188631b445387490aa6082c3cc874d18aa319e2b9932e98ab310c4538c6d0e92154c671820b0f3e1dc43b3955f18ce32d49a180d3001601ba3abcc55188631b445387490aa6338caaf8cd31c2a1d5c6434c559a520fb46218c6d114e1d242a98ce306e20dd41b793572b2a315415185ef0b96082c3cf87990ee21d3465095332a8631ea650c8a70e92154c671955f2b7632d263dd5812a66034c63d817518b931566218c6d114e1d242a98ce32abe32846c08c550eaf014c0698756988734a44538ce32abe1c5438f81d7039a0dd41b795951886398465d825904ce36046ca83ed09ba362c20a93571b0a0a8c06984030b96266c4ce84e5134132ee67195950e92557c65a8ca12b5e32ec201807f2b5539863a488a71a52310c671959518da154caaf871f0e1a0dd41b783f10bf60a8c0688e1104b636042b980530be638b60378e27a752162a708c749114e338caaf8e152aea38b42b980530806201c1d84c43914e338c7088c4307e255f46434e1199c65654453825918a9376e33a858c9b23512c1064d2998da34a445387490aa60e7c40287a118da229c10687489a53338caca88a70e92557c6ed8d7b1bc2083403f859f080656c43cb4c6d914e00fc01b8031188631841f888a700621d24671955f18ce321c0048c6c999b100c1d8474999c6557c70888a70e2a0dc438f81d7039a0dd41b78c8100623334ac887491cc20fc41f98df309ba105471383d72b16100c5698baf16e22d1c5d8880503d21e84a11820a8e9334a4666959119c6557c7088c81114e00c471384032b72364403f825b07ce1d244535591914e0814ac8855907e23982666cc81199a569428f95acab4b3334ada95a52b7236442cf8e26ab6b229c67182592b2a) (ReplayFast.packedGroup 6 0x36e26b3c70b0e321a0a642ce352bd2387c22b808d03b2071c2898c1301ba5362601c5110a2615d42b98be99abe500c6ef487990f222725efc70b0e321a0c5d6c50f18192a8628885131ace500c7054a31897a30242528c0293b314442898d772806386a4d1c4bd181910c62048e5f011a0fecaf48e3b1c4a02340ec81c70a26268c6f880470ac60ea42188e4b07a20374550443188a210c24d1c08d07320fda28bc5110a2615d42b984c19ad2500c70744099bee1024aff44bf8b4a173a204c40908ff07540e38146886301ec1c785110a2611fc2188bdf1c1d10c604681d90a22071c2878513280635a406e8c7f03ee01445d6802d01a601bc4d2875f08621d1a23fc08d03b2071c06e8be918fd102e25e81d9038e143c2898be11812106406e89a4881302341fd8567008e0ea4af381d90a22071c282851307a203745188c3f1c3e38946388e0713b2034c26084bf190a269c4cb89a30a2e1464204840b08fa11fc9bf4c858a2210a427189b0946302340ec81c701ba159c02383a907a2579c2898a311c762a8663f8c851c1d28c604681d9038e03742b3804707520f44af3851313b212f46398e0901a6100c4cb84e31339276604681c7039e143c5188aa105ae06844ec4aa18a1e2a842878da6946302340ec81c701ba143c5188093137213c44d24a31811a071c0e7850f1c2628c416b81a09c2702340ec81c701ba073c28785131c260b5c0d08a29083228fa709c1c7039e143c49189b9034213bc36f89be9bef579c04681d9038e073c2878d0119f2067467d84bd1bee384c62580dd01a6248a709ccf91a02579c67d84bd011a143c0ba809319da384c60484f3181e1b7c1fd4e1383b2071c28784f101ba26e26fbc4bd0a1e2a844ec8da789e22aca6b6c5531a8f00dc1054d05897a353a668c2d91a6521c633b88ad10e132160698403020e265a5f4c0d3134d2f7e23d840317bd2a5602d857707610f862878513080612f451443ad8a22143c22293c1003a14e49b541078a22143c28989990852266a02bc0570e8d01b608383ad1bee155c2d6871d0e16144428785fb152a33441f0806d1c7e57a42228d0501be4e1a036c06d0862321408383ad1bee155c7158597071e14442898033116e1fec97e83e70806384ca018d6d03ee01443a343e1952a041c1d68df70aae38ac289800b07c22f8c5f2841d25f2321254ac107075a37dc2ab8e2b0b2e01b454a8d052bd238fc2148c85006622dc3fd880525fa1da41f4800b00e10eb65f483ef0e3a041c2d6870b0bf60eb471f806d1a8e10a40ec81c70a26369c5f18c11083603744d34da78e3a041c2d6870b0bf60eb471f806d1a8e10a40ec81c71b4e105c20c80dd1351369e0ec81c70a262f9420e80dd132d351e5f483ad1c7e351c73581070b5a38ac38e81d90e16071c38c850f0a2633442288e4f0d064f941e88e130bf6100c5f88bf307de107406e899a99a3144c2878be118121c7438585fb2be12fa61d68e3f1a8e39ac08385ad1c561c4c385850f1cb21b9422b84bd0d6a303a1d6d5e91a0a38ac288850f088a4f0400e853926d6384c1d684031a8e39ac08385ad1c561c4c38585132b2233441f78e590dca11c435a8be8875b143c2888445003a4f0429c936b1c26351c73595e91a0a0e4c9b28da701ca18040fd81070aaa38ac2cb838f00da206440d8817111e1e3c46983ad1cb20fbc668807b006a1d3a6a3ce651c9e4f242b38c85020e011c1d483d11c26351c2ac80312b0d39960ea81c7093e051a6a3c2d91a8d1d4e3a98800820f041c6688e650a22143cada8e3f2bd21114af38d0501be39ac1f98e5908e20fc46fb95fb8ab64e1aaf8c417181556d60838cd11cca0fcc72c8e65020e334471584bd2b6a11541f88df6ab6b143c2898c0917c2106420b89a50542302a083ce65011a041cada83f72b6a39642b0808d1c5607640e3850f0a26579c71f84bd2be2341402383a92bf6113472783d1190a037470995f581a6100c4cd55f1811a071c0e7850f01fe05c40ce84bd08b228c2adad6012b6a341436e80350a1e140c54a81692be2043aadac6dd2be9041e7328e6b2bfa396408395e91c7e17fc28783ed1bee00e42ad845b07422004447862f1ba71abcaf941079cd6341401a96051c7e041c3be8801263a5802083c0e72c0600d428781072b6a05a46e986e30a055816b0185110a1e111406f83ed021637dc3be88012639580e239960187da37daafece65279257f427095ff811a0fdaafece6b0ac6011caf48e3f0752115cafdce2b097a143c2898c0917c214542018e4f07a2384aafcc6eb05ae1b92afbc50f1472303c2738c14abeb143caf9c1190a0557c63be8801073957b63708502abc71abc28140bb803602aa05bc0b701761d1aa35c5110a1e578a610c2d90dc926be1818305056e262e11485488edb02f4a3540a787e60372036d5ed014e1c7438585fb0b9601b41f9876d1cb1212642487fc8edb1444287876d183a309c2748c048edb14442878bad09c613bc610406dabda262c053871d0e1617ec2e585130a22143c6688c8501a600b44d889af136e139472c83ed0a060f5c7158169280601ec04b8d6d0eda01442db806c975b14442898bdf0832268a4c5c5130a22262c5e28419175957b615080a6952b11cc22e8e6b2bce38fa2d7c76f0ec5029e2888513014e2ab455584171529)))) (q (q (ReplayFast.packedGroup 6 0x266008810707be01b4389870b038e073c38c842f013237541318d4d05b239bc6e08683071219bc16683352a790266af48e4300da0264046871d0e16143c19d8197176639bc2ff85030d5e17ec2198d4d0a9e3704106866f2a812f7e3d0820c9767065c28795ec93470144ab8442f87be099c134842f1a660b4c6e4442f84d2099c2174697946e024c4d5442f8b2e004408383df011a01b438e870b0bf610bc03685f30a9a144428785130866347c69681972806140c68786af0aea16d4a27858a886701b40ec870b038e1c6428982d90d060b4c06e8dd91b6219bc4cf442f8a9a100cac88815024b1d346334099805a00dc627802d05a6322c1348c5e80230f7c08383ed0022026403683ed024a10bc21982d9059a0e7c11987fb10021ff496e888f0e9a1a5c6e18dad1aee3244174957e8d2f01b41f681252bd21a5c057866f08b63564a7e8c5a8d2f01b49d085250aea18b422d8d648867143caf0842f086657a469c806d07da049468f825d1a2a1a5c1cf8d531002116c2ff888f0c5a19bc68d46978b4a1c4c0e786dd0ac20b442e78335052e093a219c42f00da0fb40928713039e143c12c826308661b742b082d10a06065c1cf8d79066a1ff42d288cb0e9a173c6ae85ef0c3b15d42c5443384c610bc03683ed024a143c1cf84332bc23762219c801111e01b41f681252bd218746e584331b61187628795e0885f0fb4af4850f1bca0e3c03d842f1a4a098caf08dc6885f37ac10282cd0466367c5ef8d5f18ca07ec07487cd00a21d52092c5530249004608383df07da01b44d18099002204962a8854f1a4a0b647004099807200b46324011820e0f7c4d18bb3100a01b4008877317de0fb4af4861c8023268c5d988050ee62fbcaf483ed085e1fec3e38bdf0ffa1d34400888f011a1c4c0ec870b038e073c28782d30aca0cd41c4823301ba32140b485030ee6321438c87130c320e2c036871d03b2141435785c50b960a8c1488253257601dc2b780992742162c3968cd1015e00446cc866f1b5902be723866f1b7500460fd81df0f8e03a43028011055e0ac43ca80af06d604943238697029e166c9bf4cd19c3e38d46d1860508b618ba642c09b2a6601dc03d8d87187b16941294bef8a1e1b742818169013601ec6684bdf9bd634946cf80e90c0a08cc6da82af05d2357a5d9c9a307da023403681d90e16071c38c839f1a4a0b6470086831b6a319406e866f01a6250a4d1d5e9006e01b42a989a3156f4cac1cf49a3806e01b42a981f5085e0fb46f28deb1806367c1c7807b01d218146b687970f8e1d1c3ca82b10b26167c1898d7f1196357c0288c6491ff15d42b9881b9a1e500c696442f85a251ac1f6806d085e0b3430ec5131a4a354c69c8d330aa200e422d807b07422a4c55188050ee6106404c442f85a20fb40368553006e082c3ce888f0f3e200ca35870b0e321a0c1cf842e886717fc669442f8aa614442878e011bd636d42ff866f156e18b2204c1e90e6e0e049a7915487bf041c0368cf907be1024679855100720e7c3fd88070806563c6254409871e01b45d6871d0e161444287851308060fb468485fb0a9a165c2f99591176623fc5f98bef102a4bf440d83a50e9a220c3c78be50b0e16d42fe842f0c3a198435793c10c8242221efccf9020e01b467a83df081233cc21983ed1a111a061e881408867144c288940319ca312c028802d075a33ec0fb807b071e2eb42a68597086619a643b932e88671d1c21987948863034caf743df87be33cc204c06d189600e42a885130a2233d4a018ce500a255ea1efcc4b011a01b438e81d90e16071c28783ed01ba34242fd80d30be626ea083c08d00da14440e381cf0a2610240838d0119f20674686854f086233cc01c846d074220143b4868107be33d4a018ce519c6312a1efcd0d1a0233cc236854f00720e843fd92fd00f602340e381cf033a127c1ef866388060f921efcbad08da153c01c83a11002223c3fd8807071e30f428885050a1e12f42618cfb072e4d9467481fb0c02268c33186690f2a166c1ef887310862f7c240848300b20ec25efc5110a262fb42738a26975b144428985750ae63394a018cf49347180431646819a1a3404679846d00da1c2c38c850f19fa1a0433689a3181910c6686806d0e161c642188cfd0d0219b42318bad1347304c2738a36886310c467d84bd011a07640e3850f1346312c06e8da69463143c2898403175d268e04681d9038e143c28983d119ea312c06e95f488630e4c03d838f0a22143c9b28ce9278211140fd853901be00749b58c4b19ea00b420180530e962024ac74107881202340ec81c70a1e144c21895ff2bd2321451889a31ace0f4406e81071c1231cc20180d3132e2674271899a820f102421895ff190a28c44d18d6717be115c0834d678e161c6434193e4820f02340ec81c707a2386c06e8c910806034c0834bdf881210c464284bd14622f7a4d1d5e90e161c6428786811346359c25e844d1819359e72384630a2a304a4d1c50f1ca638dc22b89a2946310c420495ff190a57a46b38a309b4f034c4c64a318a22143c6d38e531c8e11345184da7811a01b43368e3708ae102a6b3c6612bd2023403681d90a22071c287851309720f4406e8d671c8e324470d84bd2be9359e28785130cde36ec6db8457097a100c5f04c8580da38d46b38c850cde) (q (ReplayFast.packedGroup 6 0x30c628e852519991c669e481d50e320c0c2ba85730a3a15bc07f8c3111fe314c01893450f2e1e7c97b876718d63584655851300e201d402680d104620a5ca884cab8aea15cc2b780ff186223fc629803118d635840088c9f0a4601c4005804d046209d413f8d83047e096c21983f107ad31ae9b5804d00e1314e288851318d6500c6294ca78a3a4d143cc874d2a5d329628885131b6e500c6ac4c9f8a22144caee4c95a5ba1d7a648c0510b1a1e8c10e48ff8a22144c47f429b966a001c008806d2bd20a6c69c8c9b07e20fcc6998d251a82154422a839b0ff620ac6828c4b85a23462619c08504a12c761688b349463169442f440b87ae500c11a43078ed2204214dc06d0aa62eb414d8b352bd21584008806d060e28c402383ed07e2332c1d48cbf19860f44663844d081528c62a98d5f18ca0f8601880512a010c1e14d8b352bd200441838c4b146237aa183cb352bd200440ea87190a1e144c1f683f119960b4465f8c9f1972330c2018ca7060e12f465482e916390a6e59a95e9002230cc14d8cc307e237aa14dc5130a22500c6198b350022071c0e7850f14620a6c65c8ccb197e0b5c20184bd03422fc45f084f107c128c61f88de51bbe0fcc6f884bd07ae28c2619cc3300d9312eaef8cb0966b004464a8b351a1201b40038ce118660fc46794c338aa62eb601f959e966b001c670806d166a08340188c4a966b17cc2a98bad2ad11e3e02283a8800f01b40038b3518622eb461995e707de33ec679855107e6342467c859707220b3c67481fb0c0a1e3c40188b7189530ce0368c311a1a153c5d68b35000e0fbc1f98cf31a1230846254c31966a001c1f98007166a065416c87130e16143c6688502984322dca49932e97df21dc2c34b35800e004464a82d916692dbe1e883a8966b32a40368233193e15d40fb829b19ae1534af48cc30722336c33795eb0b1a21dc65f85970f290a6eaef83ed196102be0fc854d2acd001e389870b000e0a6c610829b000e02bc16c82d3166a39bc72f86bb1bb12cd659a86b50d720b4c6ea4b359cba1adc1698dce815f0a6c036870b0e320b6434180af1cbe36f433782331b7a075438c83051ad22cd417482cd1b4902be16980ae96c70144595d571116d02be385871905b21a0c0368b2b2bd22d8c5b780af1872138c60d4b6f897a01b471a866f08ae306a5b1cdbb097a36e25abc5f315852cae0e3870b07120b642878c33173a57a40578b2b1b86115c6074b2b83aa1c642878309165608cc18247939c6212f4721429b9a02001c684829b1a1a1ad4389870b0dca01b438c879316ae138c67586830cde306a5abcd0d00da1c2c38c850f19d61a0c3378c328f273434036870b0e3233ac341866f18710e2e6188a4c8537001c6848011192a010c68087130e16071c0e7850f059e0b546748335033e33b437586bb16c60c546738085049a0a542df40078022001c64a8cf905360e2c3c98d0d00da1c4c38581c7039e1c64163819f19da0cdc67583891cc11e4e0368d0d0a9e339c2cf81f9071e2eb467486010a561d34675866f0b190e2e0088c950536339c6808713039e0b3c16a8ce9067233b418a838a8a2f03a430287928717143c67c83f12bce33cc67d8455097a2d5a14dc0430aca1c4c0e785a5010a094c14d8335059e0e2a14dc5a5010a094ca61835906ae173c14d85be87171694389870b038e073c0cf86e90b7e0a842e740078aca1c4c38581cf05a6001c2d282cd05b20cd4374824f052e173a003c0071a5a0e2c16981cf0e260cdc036870b0e320b6416686830dd20fc46528cab19b6329c5b78ca887170fc4665400785a601b41c5855117de001c002803305b20b346488e251b1e145c6e78e5f1b4a167c30083150f2532462a88c912bd202bc22a839b0ff620ac6a7866f0bfe33746dc4c9199221544236839b10021ff4447874d261134b616981cf0e260cdc036870b0e3235fc6f88dc705b20b3470086830dd2367c6da8b6f8d720c543378b6e97df0b4c0368bef0ff620043fe882b111e1d3416c82cd1a5a145c6de8e5f0cde4e82696c5511a5a57a46a780af08da19bc2ff862f0d7236c26a7ce351c8e36b425e84551a9d34b62a893a12a4214942ba89d908da502a68fc4191539345612e8d0f82ea026a67ec4ed19eb13cc6044ce5a9264e82642d493073d31de2a69323073d317e2ff862c8867144428985750ae610ca618cc3109ce30da217c0e905610f7e2018a948133143c3cf879b0ee20262083c54d265d026699a809b0b7a05a4af14011820e0f7c008809918be10bcaf4808d00da1c740ec870b0a22071c28785fb01ba31dc6428e1f0be6034c4d489bb085226ca669c2d919a30b4c3734c8580f615349909471268531de2a6851118e231cc03d85970be64c84441888b25fa1dc4ac883e92b56106460884291845317e0168c71006e00b401c842f011a313c632802b00da1c740ec870b038e1c64289856b075217ec62d80dd001231ac1e88c770d1219d44cf442f885e38c25f7c551073d10be03d838f085d2ece288851300a60144219ce19280635c2217d5e91c8601b428885131b8210bc16c82d11a9a36a40fa80371ada03a430287970e8e1f1c15782e91ae2500c70c8053191510be6e095e91c8601b42878e6f0a9e17fc337842f1a9a35b43ce888f1ba618a2217c7130e16143c16986e72be5) (ReplayFast.packedGroup 6 0xdc9949580a7bb0544a5194b283030c7c170417f82fe069c0c053c18076082a9d3c7110e12551a9c4c4731ad54e1e26f8502a6ef0c7c1b24b25982e2e3c1848b24973328446438b98a6d7020c984536583320fd29afc4fd0dc94d3e0b28338a65f4d7c03a532b949613c460b53238aea56543d1c7a30b152e165c28419173d19ee1be8d350cf54c863238d64a6331d7c03740bb802602ea984c18501554b063d4880f0ec14aee38487170c7a1a0a735c02f1d69399619282529cc345549a788569cb34ea40374e4f8cde4ac2725c0210155390e110943a9c7f191c33d4a9988322a62718c159066938ae4018d76851b0a342f64e198c02384e07282b09c1757341cf4e03821a003c04d4df7811209426efc28d049d37664898931068e251228bc3910a2d37562a894949ba71564aaa4545abce572a160c545058133362a78ccc9a2b01e468a4d658e4a35926e5c72729c937260f194f69b8f129498c4dc188ce35b2696c1e31a5932ae2738caa99c315846704c678a9a319a6dcc54d264136de1af95309b63139ca784dad83e604fa6d4c4eb2831369e28392c09af3157c6bc4d4d826a35326d1c3492859368601895ac9b3f00fca91431b868e0c6a6ccc1e126ed361e27e941c9b0713fca1b48b583f222d244ac1f51129215e39b88569aff1cf49d34d79807e0e7a6bbc551116d35c62af846f2a1d35b62ad83a09acf031c2084d65894e4f72179c64705e5358e5e5898d08322eba6b0c15b09b5357e03283c89abb07240e0819c9ab313fc2244d558af20f2a6a7c06103b5353611383049a7303946234d338aea0872696c4e70a351e4e25287929a3321644174d0d8a0e142c6124d0995e602c44e14d059422105c5054cfb8bc6152267cc1e30e6e523a679c60d0c8133b6042825299cf1c2438886e499af07bc1c44cd1a5aa04fa513ca27082e28f2655c15118e5322e0f1817a98e7078c0be47938e5e538a14dc601055d00262729454800f001c3c980091bf632ac14d4c478076380a618c193279d002600388bb0f26349404c8c3100123792618c55318ce2f7c44047939956026462380531176579c287851300220a6c6188c731a9a335c01883ef1cba38c43c984032b1e2fc45f98811083a1da40374c73988e22ec2a6809918ce21dc44088070f42563c201854d1a6631c60189344988f579c04c850f0a2631cc6558011188e0fc41f78c31191631fc63885f3080612f45f94aa1abb228ca4eccaa1188d04962b085a519c1001e04c8125195615440038b352bd234e401f89d8824b22ec09280991956154414d8d4d007e4d143cf876701da322a643c72f29d5312e5f28c11083226a2092cc5304660264625812498af021413f824c824b315c2a883a1024a1ff2625c09919562cd46258c57806600fc6274c4b8aa20e342198c8719a2201c62b879503ea07ec6254c57886610ac30283b300a60b4462b4cd18ff60e7a643c5510b2e34cc9a2957918e1314e65580070469308625e95c318d92a86655801093b3561c63948cd805e03b238cc0d3012d026604c8719117732ac003468183aa071c34083a8903715ac0248b6e8e331444289881a813322ec59a80992bd21c6204cc8bb0022327c62980310aa607d42198391013227642ff88cd1ac22a8460fc7950d152a862c98cd11c0d23361c888bb183e004464f8c530a22144ca018aa118421e7c40188cc984355b462948cd919a0fc45f44aa1813227642ff83910aa607d42198d7115421e5443b8c209543165c6b14099872222ec60f8b350022327c02085110a1e144c6438be907e2159c1f783a918620264a0183d11ac635a455084bd0a2a302204ccc530062154c2878e190132381c25e85f31815321e45d8c1f18a6154c21985110a26233414d87fd0e9a3084a01932f1c3130862a98433265e35c25f4c5110a262fa260fc011193e2cd42a98c530866144428995e90e32321ca018ce7183e377c14d8c211c31307e0088c9f166a57a438c85130a22154c64394030722314c01881f508660e641f880991c32381c61884bd0b2e307c997842b292d339e4ec845708b6383c1f78dde990f2cd4af487191ac2321c4ec845108b62a846af83d11acd321e59a95e90e32004464f804118a610cc6438d5f053630846b84c879ac2159c1f783a91ad20f442268aa09177314c01885530a22144c6768aa119e622ec38c845f08ba11644ec80992806357c1e8856711ff569c1e440999bbe383c1f783ed193e381c70c8267190e01ec2cb80989177339c288850f072e4d94af38445278223fc4ec801d0a7211c4a26847326d6383c1738ddf1ac20fbc11883ed193e09d413f8e191176360a679ccf319cf039c0728ce70e32185c47f4cf398a600c4a954ced81fe071c0ea849f028133a6ab4934499cf144428780df01ce112c38c4ce18dbe173a66ec193293933462cf885f1b05331e01d93449987039c229810a9973117c3164ca78f8e07ec3ca82b10b26572247fc5110a2623fa652c5110a260f441e3477b8b6e1dea635c03b01ce4e22618c71d0e1617ea601c7ff163b4cd42da48ff9b42500c6aa4433995610ca38cc5110a263594a018e08886710cc58e8718886715d42b98ca518a61c64a35851d0ade27643378cab0022001c64f88ff00624d14653879f0f3a10cc3b3888f07e231ac6188c0308b63822655c0ff2791))) (q (ReplayFast.packedGroup 6 0x44c669823503fe00a4033964307ae0fbcafc56438e2e12e424e96432d2a13f41fa5695a78a059c29f9694ac870ea4208964299a71c443848cd2ac9f04b4b2756bb90ee319a6c8c0331b2235dab5bd6b7141d5ae676d825b1d61581e8ba825b2199536e10994958c7e15b20f6d6b1141229dc1a18b368147053c11c8318813b0a541b185412c0e07b4a6d82a1023259a49e681d1025604b40cd9495014602740fe853b2bf95ade59f834314fd273618489ccad6b0b5411a56b397b20c2458b56b1ad620d2419f8a68ad63274419e89faad5f053c73356ad89724e2ab55c1fd042200a2b54c13f028a04bc25c56a786b20cdab52d22f04ce435aa4ac7110e121b9c16d86372929536ea6d82d129755a8e7f2826721d15a867f3918b04b243aab4fc71f0e3a5a76a708444ad1f5a3c4ee833d14055a6e11c876ca0e3420c22d9070991705442738c8a96e32ddc5b88b78ad33154c9f256178e221c5cb0b568b8e6a0e02b20c6452c812ade2af8ab6acbb191c1784b0182a2053c58054b9847209e22a0c7170b42173414a82a10a765a2c0f896932972593cb34813f028e5974089811b09721504a7cc1ff03fa08d22a0c5a10e3e1c4438e94f901ba076c1f9809f02ce135c243843d0a8215ec2a44b71882e2dc2b4bc2e906315a561ac82bb2c2559c608c82e4acbb1c5c2d08295054214ec2e6968b03e21c7c388871d2972593c09f81470226046c259814907e20fcc04f80d907ae076c2bc81670bda54041dc85472bf905260f8853b02920374b2e94f8ac9f593cb428235013e0294b3854b986b252e2b46d68d14020cf44ed54b98b9a0a54150853b0b421c44a5c80a70e3e1c4438e870906b21ba4b0982bb059e080c2a493bf04695a4e38487172d2318ec34148998e6a17d444c942aad1f0d2419f8a70ad1b0d2419f8a6ead1726bcb059685013e029496b49afac1626ba4c5d60b0272523caed898aa7cb09649f25613a7ce584c9db5689a4425864955568784b24452b42c1c103a20372a20cb491796510456b44818c8a1202b41ca8d0692287ab40d68106820d34500568196d20cfc52446c38d2a053c361478d8d26054427684cc8d871e343615495a92a0b12a77d4ef17a956b60a595acacff59cc4c2567d8392074404592d4acf7188c25384ef295d59e620c8b70acef016c10f5673ace624641a38966a2c7458c2a4565f8e62597ab3ac0b301622b7ab39c341069a245ab38c1fd25a959be3498b3ca81b1c7c38e964f281a08c2a4dc4b3293559b607d8448acd704b4b27566982324ef2b33c50307e9589615996250669599632383090cf5598e1e1806892c319144b05661877201a2217c601085d561e38887172b0d597e3928ba2a92313cca4854958e3e1c740799494acbb14f42a185ec8a770e5429d565b941e2cfc1a38ba2acb315e41e7453b8a76595e0618410acab1cbc3988b9e8cf71cc433d5653818201a2b28c5592b11593e031962c9a9b3534a79564d89ce13c45dd564b8af20f1ab21c52d2c85592600f801b0026089c96b8068ac8f2e9c50883471681572eaef95caac8b1cd45ec4b298c8a2ca2b21c52f0bd959063238b28ac7f155c97c54f5a8f605da2a0c71f0e3a1c5c034849d072e53d229dc53b0a8158b638f87110e3a1c24b16563d810602040ed563b808a02aab1cc013002a033ab1bc061079558d62d38250ac670f5c1ee84b3079d58c604481daac5f12cca58562da77e08c2afed2d52bfa00a29f5c865084e4faab15c2c7067158163229604ac5304649e3562785665744b12c1c90605588e15d934eac3319bc95655338e221c5c21e9618a62b139c0a893149b9313cca998dc8ac43169c127561f90861fd23adc75b2b29587631b8ce6ac235844158561b808616fa998c7110e124cc2718c357057638c2b0cc2bb0c31585e31b8618aa87550c1e955fd822604fa69ac43d0c3122f60f0834d117a34d4afe56158a7214fc2f654db82b2536a6fbc3331bee0cd2b09c16104a155e627a95788a8315042f6451783f6145aa6dc71106ae536cb04819aac2301bc3b387ccac1f16842e7560d82b20d5c1598334ac1707fc1018300ac13169c61956078e221c241b186e6ac0b544c34a83472c0722e436048758a1636a4349885510e933ee2f38cfaac030aec19a55fd8e4a188c33c55f5844601a2af5c2212bd557ce3848717096e1a22af5c2b70601578e38487170c6a1a0aaf0c499092a04dc1e555df872e0e5424a55dd84060e5c30b8548abb70adc1814e3f861238faaecc2b7288d572e96c849aab93056c0ce55c78c461b02ae1c0cf03b556d60f18918ab5b109c26f4133893604cc24a55a7810e0942acfd3af09bd561e26f81c9093955e6360878d8f1a05eaab8c7e50f215246a48950caacf0d344ed5563863e093aaaac021003a033aaa3c2b310255506a4895daaa7b049c2414937883a105c49b5533a6aa146aa98c30700dd4b06960944caa5f1ca4277851aaa5713cc1a68e60826704cc224552380de1d2e2db874aaa1f078ca0fc343283d540626e84d702be4eba455c8a1115553fea0183d6a9ef27341a68a64a9e353fc03554e58ae651a272cc0531cb256eaa71cb1716f20c245ec54978062558aa4ac0f703b5334635d86b7245914ce29a853319a1523e09c8304956f00fc55b544d8aee571aa0cc1192939502e64a9594a7cb) (q (ReplayFast.packedGroup 6 0x39047288e172ea7121c602574f8a16141c233866d0736212425457458a62152c28685072e8a0e6c3fe88212e9d5d462a5850d0a12141c40588071046205c3fd841f073e17cc00183e51c5d5d16298850d0a0e5d14ba7c41f0be639046838e512a36385aba2c5310a961434284881f10424bf43fe839f00060f9467b97451c3a546c702574d8a62152c28685071932159466a85f3083e207c41088070ffa37fc98e839b08ce116c44a574b912608142b6974b0a9600fc1cf87fb25ba4bf4297850d0a120fcc65e83e5001601dc03f8ca304a209fc13a8d3319395d2e2a5803f073e5cec3fd80d325fa5d0e6378d518a1a14246a848939126323a44bc195293922566608c93196e546c66248938a961c042868509036a06bc37b850719065d2c72b846d116e1ffc3fd880510021ff406992fd0f42216c410973909ee13e420f97430bea1ae444b88930f161ed40bb8e29112a0f9403f8270ae97152cba4c50d0a1238a445b87fb25fa39b41f28e6300f60fcc66757478a12141c604574588ce3882b9cc5090a0e5ce2a09c45b28255d0e73185651a89504e1d094132e83142428585ff08691ffe286850708421ffc1cd573f87c6167c6be4d198a12142c2ff84572e7e346421a573f8a12141c35a845709ed5cf600e93aeae731ad427b554d81a65cc28b1c0810f5539b628685090b2e0f8a734c06f1c671da44144dff8a1a142caa64bb9890e2ee26a8c07b07c9323e7348d511bfe38cc8b1881f0a1a141c6478e6d19b317cc20f4c8f9aa237fc7199163103e143428383f119b210840698c8ea2c7143428492fd07c60f942cb807b1cda0fc466c4d7587260e948b14d519aea3544647850d0a1235e43fd92fd2e72002c1f28e32ae7714342838d790ffe1082b8fc50d0a0e5c7a6bacc8f1cd235dc4d182331ae95ce62af8b2aae6f181415757358cea1642b99c59707d15cc6016806ea74b177c9d294c2ae5f58843d5572b80ce5caab96c6510d054b0e9618230ae5716041e557298cb2126aa5ac32729695c9e309860f0e415c9632a87210c261272877c45721dd5c8e236972188b64432b8fcd790ffe107a968c7250d2a517496886c08fff208c3ff571d8c12181c390571b83be0d3c049817cae331a4c27486bcae2f0794b8ac34b06fd5c4e08a811d2801505605e9414ae23118c235817eae1f193c3268548ae1b169467657078e825c1a2e3c73f0b8e19343198682ae170ed49b481d108294c46ad593112b215c2620982a2ae0f0d7466b4075876a535a039c6510935000603a800100e55c162be8720ae074e440ce570187f60fdcb7fc56307515bf62b583a88223045c08883752802076c0ab943eadf707fc1484d5d9aba59a2b7cc061079150a60f2837ea62700ec9a293130209035e0f2942901ad34462b08d110b9d1f963f2840eadef188c4c252a7a54e4a1aa66c52d0a6e173a9eec25f21d138561e387e5879a01843d547bd83be0d3c04993dc863b168c2e741a7867a08e439a85d5034e09ec0d581b32999069e3de87bb0fca1fb418e81a72855001e003806c821f157c70a4109821e001408456f3872a5bcab40c3411499596eb40965aaddb13c42718a40ad972f5c5bb834d1439362e0178d8a9b0315546c04dc789c6371a146c5a705195af62af96caacbf1cbcb2f56a78d425a9ab2ac72d2ca9576e32b95daabd7195caf556238d4a588a6efc5a71bbd37060198dc0abb3195caec4e318d4a38c2a47c65d291d52ee3538d8286b70d6ca5d4d8584be36125e4d6ed2d7a2f542508bc8adeb0b6c36f82e0ade715e42a456f184ce427ab77c72f0a35355e01b8d56ad433eb4b5056bdadda129cb5e56ed977a2f042528bb89f5f3ebc133826121453ebe7d7825b1f0d3eb6b768facab8b448cae29012addb09a412f82651efd3eb6b6f8f8504b63eb2b6fc2672dbd5bae5c68a0d09ce2e2a5d6c55f17593fae22f8feaa54f4a9c22e9092add305c408696b7801e025a669ccd32d6d0a362bd828cadcf435c12d917ea2f3165c2cc9178adcb2a345458417150d5b8e2a9805329e15b8686c8fd704b24602b6fc26104d2428273bd6df1ced334e66990ab04c23e3ab6fc26104ce3ab2b5bd1af2012096488c568dad1a5adab6ec07f28095b6e22984652545420e235846308a2420ab6cd68f150129b653d89d5067e29b2b6bc46d08aa3d3a9ccc05b27315b5603c8171012d5b4e5528aa3082e2a4ab68d2d527d156160739584ad9f0fbc37556cd8aa64ae2b65c5570aa2448ab64c5530ab2157c94256c78926137ab62c4fd02cd5b0e2ff86011ded3a6eb618e9b1d42116c75456c3ad8611cc22e8f4ead873ccc22f8f2aad834bf41f456bf8bfe18bab5ec4a3178951e6a3c84b8ad5f18fcb5753a78e221c2437393a72d5f18dc9f15695867e5abab35c1e1113139de73b825b1ce5571612c91b69f673a2cae28ec28a830144a78409d852a02742a081f12cd6051a669c25b1f6515062a0809d19a559b616b8144ac9f1564a78c03129e148f687b919504ae48f2b21d2d5028d4cbe45b8033265d334e11a8cd3028953be33794eea6e700f42399372813b5a4c04e55f98c2e59b26abc07904b2355a29dc03b1d3505262ac9344813b0a8414a809d0a76044c08d81488a7707c4b42813e813b02740f882a1052a150438f87110e3a1c2404f80d9014a14ecb27813f03b6) (ReplayFast.packedGroup 6 0x12b43ad8c8f0a9e143428483f7101a20b441784fb1bfe202c40388170ff60e7c001803907ca32f2417cc8f0a9e116c417849f0a1a141c1d58487109617bc20f88210ffa0e7c45b80391889212e647854f08b620bc239843510965d5c649889501e214fc22284fd0b9d212e6478473086a36fc67b85cf01e213f4222482f99825d5c70e480d8eb62034416ccaf1bc6354440a88211b2e318a406c4ad191e153c285850707361fec403882b1bfe5d0427d880d2ea63302406c39b0ffa20843fd92fd258113ee65b97571c0912b63ad8c8f09f6153c2858507101a19b4ba78caf1bc6354440c884d095913ee2a783f3105e5d3c6f78463105a010c0208d2309f633c2417c54f0a1a14246f68e211c9211b4ba3839b28621fec97e83e51a5601dc61e8d88905b153c28685072e9e56dc6f18def108e212c97e882310b234ac210973f1afa0344bb2481f883e13dc2f786af0b9d20366f68cc52eae38823adcd9319120fc41f6875b198a38846a888151042365c63a475b886a323c406875b103e201c97e882d1aa23324238882e905b142c7118c6f08e254a467b8e05008e2dba3adc435101a323c41684710eb62054404882f1b2e312402383a907a237fc634482f8a1631146499529008e2dbc65b475b8a1a14249608cbd188a324c1f28d2b008e01dc65183a907a232dc6ff94c32b5e204413a875b193920b66648d9718f9203621a8c8f101a5d04416882f1042205c42c8bb92583365cba14bb98a1a141c985480d8a1a142c28392c119822ee465b8dff101a202c42d8823102e4c2e20f85ef2ec14b0628592c11aa238746378d97103e201ca948bb91c094b0640c881510b620846cb8c7d0a12142c28384f902e2312402383a9096630126cbc50d0a0e5d725dcc3d1177135be28685090a0e33b4619943108262fc2644cd931ca210d428685090a16322466a8045075238bc1e88e171bfe202c40b83e31a56164c6cb885f1ade30cc13a92c099133224286850701a6108440f92fd1aa238ba6c9cc8f0a1a141cbb18d9308c6396c1f78cd51c5e354440a88212615364ebb18c8f0a1a142428395b7108e212c97e882310b210840688d9319aa01141f78e2f1cb634ac27c8d972ecb05a42df576387e20fb4647850d0a0e5d8c2318cc91c46354440a88210842034c63e5763886a323c28685072b6e211c42592fd10462164210841f0bde5d846a880d318dd5d8628685090a0e332465e84f707c61abc2c985ceaebf208c405575d81a61082babc0391aa24c941cf4dbf88ce11cc22d8dbeae9717dc3904dbf8a7e38747028e212a3633da695c50d0a1234aa428c50d0a12142c2838c1d076a2fc227dc54f08d600ecadb955710a110d621a856b191e13ec6df97572e9520a62f9850d0a0e107c41487a12ad95d6e28685071cda107cbacc82110295d5e2f9850d0a0e107c40f882925fa1e84736956d1a615d2e27d8c8f2e9610d2baac73f0bf55d362868507083e388440f92fd1cd95d2e6df85f30a1a141c20f881f25fa39b463757459bfe5aee40396baad83209c43f85909b7f15ac2b18d4b0a9614247178c89006236fc33793452a0651a43cb800b0a465b02b9fc5090a0e5cfaadbc50b0a0e56dab9fc46309f15c8e3cf876700014ce60698000a61710846c9c0d31911224e28685070be6107c6c9882889f710d427d856b1a8a158c4494d938f42083a5f5c5090a0e13fc5e54893999e00dc73182670a1a38a498880d3190513ee21a856b1a8a158c731854b191e14342848507008a0fbc72b8e290d6a39b440c881525fa216c410888309f61084985816901a2096c2df8d92886b10d44498beb1bc61594691854b267235441f98caea67320743d083f3195e00dc9a24beb912614342838df917d6207c20f8d198be637d2689c26526e92fae97e8e6d1bc520ce1349338886b224c6fa8893086a323a254c45708e237a4a8d8cf0886b37bc2a5850b0a0e10d46f6866d08c612a4423884d25fa21f428685091bc60f8c291858c886b14c46f78beb1bf21594691852f0a961434284850b0a0e34646f485ff08ae10d4419882d105e1e84410881710b2108427c8d132e8a32bcb91973f1bc55d16049820a9a3334641fb4d37901237fc6ee4d199bc634642988def17d637e42b28d230a5e152c69b8cf12e4634ec6be572399da50c4ba34d3b80761434284807f07ca555c40e4d379bc614c4297850d0a1203c4a8d84491bba50c46ff8ced101635f440b8d2b80fe0f9268cc5311bde14bc286850908e233c49e2951b1bba37fc40588171bc650c46a883e5195e01fc6768d7c9a271434284800307ca378a5f5c50d0a0e17cc68c841f1bd2207c412880710b637fcb9c8ddd08e2118c678951b1bd9224e64788932e8a2fac1fa4cd98a1a141c66c4beb8aca152c28685092e961fec97e972307ca01dc03f8bad0a1a152c2b2974b0ff6201c6ff974f0a5e14242858d3b1a5634dc689848704a60944a18841317d55d2e6bc839b08da34fab91c5652e9534deb91974d1a6d5d2e5d68d30ae8b224c2a5850d0a0e5d2cba28039073e1fec3fe92fd1042354420f85f31c5e15946985745991e152cba2845b2e9b5d04418880107355d1664788932e965d341f99744aea3202c40388170ff60f94001839eae8b323c449854b0a1a142c28397511bfe5d3cba28473263a1ff4410841f0be6))))) (q (q (q (ReplayFast.packedGroup 6 0x141c484453d9bf23944234844f1a0e4f1472044f9a5a613e421a890f0c161c5caef85e30bce14f42a444f9886a159c2b486130e02378c27c8df48e031c047368e291a6217ccb8f4701a5fa1fec40a882119b235e46a24613886a15842b485670a9638bc6fc8e511cc6352c23484611af25cecbab8d071cb61fec40280d119aa065497e87a1279e34acab68eea8a7b1c4429e81c92d8e104229ec7170a0e4da447644ad8e121c1cb8544a98a7214f41e08902886b12b42548c8f17721c0448886130a16141c5e28435122212b42858507188910d6488882f086a142c283839717d62444309850b0a0e2f125f5cc05087a24044814bb9895a24443098bb917d5311624b8c0497d7142c28383db178b0ed46024bb99772323c21a84ad105e24445e2861309522fac726846b1a052fae1c9850b0a0e011c0788beb10b20ed41dc890500521a8ca554beb8a16141c27e84f7184e188c3438d0c89ef0ed427b949a9773323c2548bb9095a12a47264bc59222184c25683b707b524462868507095212b4417891117c6323c7268c831c52118c72b83ef07da333c27e8e6301a600b45fd975b0b624c425dcc4511c792dbe0af8028922312b41ee861291271ce4342485b869e2a5a380c8931c99184e283850d176220bc2548435191e1c0428281af0dee141c309839710b610f44768bbd19f6240c24883c10d46152420987ab15ae072c0eb80c309ba1c844c7891117a62fac6c38bd70c462f543a08b772d962264a1485ad0fda16ac3dd94609223141428388870e7e2f5c3118bd4920733ec20746138a16141c48184a9086a323c3098c04920720bc2568903121f1c5c38895070931240e09784ad105e1264387885190624b4a417c4ad0a1a14242858507105e30745f8849710a22f2a24bc497092a074438b841486fb51ec1be482f8a12141c4178bca9127119c6fa482f895a141c284850d17e221442858c1d12120e5c6b3882f25b20e9c1ea482fa6d213de38b840e895b1424285850709ee12b460e46139c7a116c22f86129033103c20887170eb7074424e44f78952323c40c875b105e13dc20784110e2220c60e584de905f2064418840f103220c442c84fd105d20c63ad88310952323c1e88df51906156c23697491cad20be1cb875b103220c421a8c8f0a16141c4178905184e33ec31195e31a1920be1cb843d096233ec487862312211d6e40c84350a16141c4498903072e2dbc3ad8c27122220ba3adc831095210d464784fd0eb52dbe28585070f56103c0e584871b0e309a481c8191126213428384fd17ad224e285850711262f1244ac70f0e0a1a0a449cc8f1062188c28384b517a9216e28585071789216620784110e225262426c4d709b21c44a5248198a1a141c2858bed191e20c440c8bfb0c4612d45fc484b82ca4d7240cc4a9086a323c27e85070a1a142c40c8bec906310d441688310a0e2ef2418c50d0a12141c5f189011812240c1da88292b0e20be21e8cfa905b142c2838c049053103c3d584870782072c35184de904f561c20746a38d461a9c2a448258bbe1eaa40fc55d08ae1ae4b5f481989661434283875b17c5203606184148eb7395c23684710c2737d468184fb808e0ea227bc3d1190637d471e80330ab6504a256c4b3179512a627b8c8f095212b46f184f98be65d6a27bc4f909f613dc254843507a20fbc1d480490c2617ccbad88931a61184e6228829193113e6309875b09f613dc1e884a9086a0ea463e804909f11d6e27d84f707a212a42f98c8f086a1434283875b1052107c412885b2e7211c41d480470092337a3adc4fb09ee0f4421a8c8f0eb611c41d4804718911d6e647854f095217cc35a973910b6217444488a30b6a14a43174613991e12a42568def191e12a435a85f30a9e1434283841f1042209c442887f268d13ee25485f32eb63814ba284a889ef323c25485f30a9e143428384f70cda5b0420f44f9905234fa27bc4a90be65d32256c5f30a9e3364bad88210ffa22dc63744a9991e153c3ad84a91bf25d3c72884ad08da11cc22d8e5b1a0e390427b84871c2e37fc4068e2e89ef03c42858507088a13f45e28c27096e188c61244ad8a9e37e4ba78e510a16141c1cd87fb100e20ac6ff97411c2e5d4c72044a989f60fcc3ad84ad09ee37bc6f18c8f0a1a142427c86130b2614fc1f184a91a6e2052309c75b095a13ec27b8c8f07e637bc27c84571bd211c467880f11bc610d428685071ade35f46958815101220846ff8421083e377406885ef0952121c2e78613088a5144a55949c89f31d6c27d84ad09ee0fcc21a8c8f09f237bc6f1850d0a12141c6b78d7d1a56206440a885b1042207a27cc3f31bde378c2a7850d0a12141c2c9853f0b4616941f18d7d10322054418885b10122084ba084f91bfe10846f481691bba0344243951b088633c469d94ab1a461ffe02180aa89ef0fcc647854f086a14342848507105a0e6c3ff87fb100a20043fe80d1100e20ac3d0885b104237fcba0841f0bde20bc7118e051c3a13e427b848702d21abc2e7831d0a7e110c63794ab2ada02ac0218d30905f14342838c8f0a9e20b41cd87fd1042107c2f7880110b61fec97e84350a120f8c69585931ade173c6c686af09ed20b62a7846d08e6116c7118cff1c7220346ff8e0d2a3614fc6b78c7d1b1a22dc9928d2a901b1434284975089f7) (q (ReplayFast.packedGroup 6 0x19041d393f90e1e152427e85c5295613741fd86eb265a4c22361c50b0a0e143436143d38a0e030c286850b07a62fb2361c4b317d906ee061850d0a12141c5f884ff0375050609781eb028106ee21a80c30a1a14242838bf10a162fb447c88fd092606ec37a815b0d860ea402384d08d8723e436188fd29764fe42a446f5a9761b0c02280a128a24b641d48641096235d20ddc1bb086a030c28685090a0e2fc41ff86f516a61bfc1ab81a28dff1aac0ad82d705a20cd237ac50b0a0e14340618bed11f210d42848bf10d86124c47e94bb0a9219642d6815b0dfa141426882d7034207140f78b830dea2fec369869f0b961c845fb8a97273e069c56f46f5886a186c37e81af0dee0d0429ec8ab0d7d13460f5819c837706ec2d683f4845b0b5416783348377023421a80c30a1a14242838bf10d86056c24988fd11f2142c5f681af037652ec05080a90a922a5ca28943709b250c421f8b5304a619040149707045a2e0c37a8ade892710d42b0856701861434284850717e2186c37e81b5035e1bdc1fa83f909fe138427e808d14562fec42d843ba9461b021cbc0c30a1a141c5d840c3886a06d437b850701861c1421d84d10dfe12b41cb85670ac2124c39d874316ee52a42708d8307f22874b65808d1ccd124e268839701861bfc256850717a610d42b0856708761c1430d86fd036a06bc37b94a909c21b545de853d17ae360c1fc8e510d7a37e450e808d118611a43c58178872f134406186ff095a10ec1cb87090e0a10d428394a91b061b5420787ab10a2190424981cb03861d045de8bd70a0e134406186ff095a287438284350c361bf40da81af0dee1d6c07f82d105ae2066abc83352cb51d6e26881428dff134421d80c30e121c1421a87ab10a2070c0e8947502851a9e39f873b0c81134621d839701861c2438284350cfe52a436a840f0f56214432081c3018e121ca8d93af002e14ca254c5670c8110ee283850901862f2c28485070a163074383949a872f141c21d850901861c1c38484350c16142c60e8821072d10ee21a860b01861c243828850872f1d6c20a40c3886a141c061843b072e182c3538818872f10ec0618507105a0e5c254890109a233ec41444d18a0e030c21a86ff105a15849b88c11086a15842b384e10c361bf40da81af0a0e13fc27e83f9146630540468905069e2a8a254c43b018610d428384a90ace520c5de44a9887620b41cb80c30a0a141c48084a8872f0e5c1ca8826895333ec25489030d461eac0eb84d10e4120b606197468dff030c2848507181210ec061850710b21a9e1da8bbc8877030c416440d861222f2061c0c30cc2103421a85090a16141c60e88c508761a9c51d86c30c82159c2b083f48d8718243058d608d4f142c2838c270a0a13d462086c30bbe5c7435386408d87142c2838509183a1bf40da81af1846309c30d9431109a2d7430583470c8224142b395fe887710342858507118a309c2848c1d0186198421a861b0dfe1bf40d786f709c223b42d6915b0d7a17f4304860b117e22e445687e3106228ec1f683f309be212c0e58b5d28220d1ca2186c30636308c21d846908ba19dc70e85852ead20c630485090a0e142c41848ed881a142c28388c5184e142460e84350c361bf40da81af11da159c9b88c2309c213fc1fc8a3b011a241419d834716ba0a660b2884b088e0a62482d4a3272923b627080c30cc210d4462840d0a16141c6138509183a186c320860b082613fc4258aed14762d741a392d104722aaa462c5090a0e142c2068c1d086a13f428485070a16307434f95010c16213227cc16505331aac19a40c38a16103428384f91476343421a863b184e13d414c80c3069a2e54380c1f30711030e2068d0d0a0e142c27c8a3b086a18ec61384f50532241c31a89050c7a33ec30d86fd0dee1b0446287f70f56070c0618389136250a45ca42998a16141c21a863b184e186c37e81b50dee0cec36088c3117223143c587e30fee36645ca835115562d74b8d945f13620a6457644f98a0e10342858d0d120a241c2848c1d086a186c37e81af0dee18ec613863d0c6a5c1c67d8b9509f21c04455c8c50fee0dfa418cd8318391c0648289070d821afc27085ad1b06103c1fa83fb0d4601141db83a889f3142c2838c2706962aaa24bc65109624da2206c5070a1210d427c840d17960ed40e184b3092e5454a8243d389660f4a353c5610bf5134638784911061103627c81d70a0a10d4206971d03a2072c2838d87081e0e541da83c10e0212d4328872109321a9c268801907ea158447685488e0310d432085610bf610d42b085690ace141c5e9853d1bf22eb46a5453d886a15a42b385f30e0237d2206c4f903a21c5c206849b096a1c5c27c81d1081a127421f84350c160e5c42c80cb018e070c0e5915b1b0e20bc32080290ace0fe402083d72d5113e629e92d309f214f420883c3091e121c21a88ab0e22137c0af8163037e21341ca84fd105e00a408d813e915712d427c482f8a6a151c3204613915619da00cc567075200642a4453d89f212cc2848507179510ee284850b1bc637a465780e908764b946a844f9886a13e441787170a7a182c9c9453d8e2e577c2f1843502660ed429e856707520064b79453d8bbe10d4284861319f615a42b0853d0e0234645e6482f89f21424283841510430ed45e546138a12) (ReplayFast.packedGroup 6 0x354622d8e449a9712f4aa54d458aee59da6a1c119028935063418d3f8e1e1b9a0dcc345037134ee27981e30e5212846d4947f0a3534de1ca8d0c9a630d845f54d2b837e0e22216d25724c6115491d4123824610b42414d23a53e49e422d92ac9a33343c932918704b6439a687cd0f214e447a687c25704ca46ca686c5df081d341e0f58119033d340e14b82509a031a4c6d487250c46214cb01418183020b9267fc1eb29b933de0f595c899e70d04b3d4cf1825e12d40a14cef8c7a1a1a672c4f1035d33861a0950c99270e541dd959d1925337e2d085a30e413366b1e95c299ab10744914ccf869224aa665c7050c313326b238cc914060d345b64cc9867e5a0254cc94115322aea662c0fb262d33063058448997b1c5c3848688996f031c3d54cafad925af487b854d21e918e631986390a9132b688b866f2235329e72792ae91db1d044764ca38e7a560a64ec039073d326616c86869927194424c4c8f99e60b6a644c03d073d320e2ad8551246131fe30082b098fb00e463ac5510aea382a637d0d70cda436a635c3151a860902634c5df2cb1318e0978651096a1262379c6010de531866728d76989b07cc97f4901a46624047ec4c498aea376a622c581102608c2620d7270891307e25b8144983b116424147ad8ca650ea2dec25f0b7a1eb49c64beb8e821c025e2c24d018e5cba5dcc55d08ae31aa5b7c6b714c92d7603d8d0e84371f1c0fb860101ca1e543a3821b05352c16288946e95db51b41624319829e0c62178c7d305e124462ff80e72a71243e0e483349213146c23b883710c5241e395815109da399a482c33f285a053ca6549038d4a5802480c261230523f69368261231923e612680872c6123b632986889063156441848e99ffa469c12c910c81d303a4b9b48c58f9e220245ed0130cde405a453c66f1fed224e7ca82571f71216e1348f8290ab57e4a8a82dc909b155c2a8855b257120c601b82672aa520b610096fa856b0ad417f47cb9f5e465487b82591fd91e9eaba821c8eab55d4abf42ad83a607140a342a9996a1d244168d9d1be631846d9857500a20ba410f87a70f960aa415582ad01ca180467782d91bf90aa63aa953f1af61d246f98575105a36746d982e918c2014410f87a70f960aa418a8dc505aa0a6c6fe47558e9237cc2ba882d1b3a36cc1748c6100a2087c3d481f7195a56f4acc883105521d541c78de085531d246f9882d1b3a36cc15480e519de0b646fe866f0a9e1bca418ccad2b3256f43a48df30aea20b46ce8db305d23184028821f0f5207dc1b8870d06e61c6c474875501ca33bc16c8dfd0d0619bc582482d8e920dc41b98d5b189a0b3c1668de72b3237f4677839101ce117c01a8c61105307dc0289508904f00d40b7809a90331564453820e8e9f18ec44946f78736502466646f38aea0ba42c6887725ba1f1c10f800d055d130626088bb1a8107e60fc80790e8d1a0602496fc8abf07dc9cc44c180da157c3408df118fe36843cd9335098238946dc83f11cb913062608c7e8d17034c9f244c18d161444289805100a61302345ce2519960e3c03d86f70de61a2a37bc0370abe07d43a7876f26811a2e0088cca8d032adc2afc68b18fe157c02880068abf1a046f8855f18fe22dc4028769007e01c2340c68b0ace1bdc72e826504ce373c66580451032383c16b86809043220408348198d161bdc72e82651b9e156440c82d71a01206663f86fd80a6562237bc68b2bce38ec1c881f507e2332c01b825904c6363c6e785a519c238942f7806d000e004403d85530866162c3798877105a1d1a345c68b1b1e38942cf838f1cbe1bdc2ae81f518fe00c4413468b9cbe389437e88191042332c133807b1cba169401d86f30dee15740fa868b1c4a0e3c3e387471052232c6b4882d80a231fa414c313063e0ac46d248219cbe206437986fd1c4a0e3c37b855d010a20a46d2882d1042329a416c03b0aba1a2a414c085007638941c786f70aba07d418f82530b26209e60f8821886601b240cce5f00da38941c786f70aba07d421980111996206472e85970f2a21dc083481987e22eb46f846fd9cbe15746e7826304ca332c72e8085298e56bc13a8d6900da10cc6de866f25ea51a2379c0e701ca1bca37bc6010bfe1bce6d2946b1c751b0e3949540892b00fc01e901a892713cc0f194ae887f13a4467443586aa4eda1e9c65109290e5e37986f10852120c26681bb90aa20fa0dac3750bd21c820d7c1e32841030e286850701862f8c1cb850b17da10fc25884930a122fc447e88f907a60eec35183bd037628ac21a861b0dfa06d40d786f70d8603fc1ee804702c618ec16882d717f64d4c40c46c3887e142c283850d01862fb41cb84b1028910fe1e9850b0a0e14340618bed072e0ef447e88f90a122fc421f81bf02c61b0c08d9504887f143428380c3092614245f888fd11f2142c5f683d3072e0eec3518435087e136c27e86410c0e1d6e2599392887f10fc1e9850b0a0e14340618bed090e0e5c1d383dc887f143428380c3092614245f888fd11f2142c5f683d3072e0eec35183bd087e10d237fc48707b910fe26f860b087e190401486f589fa52aa0b1c16316dd0f4e286850701862ec428380c30a1a142c5f6843507a6181cb1743d38a0e030c286849311fa23e42858bed0a122fc421a83d30d8604bcb1780730e0e))) (q (ReplayFast.packedGroup 6 0x69e03689a3000d02660d384e10e261c2c04c86e4834f4f240d38cfd2bed069e28788f5034e138c2748a48834f143c47a8a4309de28fa04cd3c90a1e02641d681a703b2100c177847d098623d427885cb1855130e2878a1a88fb138c27484eb1492172c52241d983b213ac23e41a79c6a115c0d3447d8a1e144c51484f117e10eb604c850f0a260eb427584f117e22f2c23e840305df0bbc22b844d08aa386c72983d11c0111f671a8cbf08da0fc46f243ad81324f24288850f03b2105c51d8a3f143a10a417784031c6a069e70f95e9034d0bbe177846308da069caf48e371c120f446f542ef9c8e0eb470d41d98a1e144c51584e31451069e2388b3481334f242898cfd2bee172c0d38099284628ca04cd3c919fa57dc2e593f50a262f8c20185ad279233f4afb87130e16138437485cb1822143c2898be30ba60cec04c966b2dd60a7425589a681334f2467e95f70b963044551850f1812130c262809905de2e340f081d885df144c5f1841b053a269a0ecc2150a262f8c2e98511180a14141b38da30e6a1fd43f687f7080e21bc177864528262c8a0d3c7130e1613849e48cfd2bee1ba419d85cb0b5a1c740ec85110a0a143c2898c3f287e2a8c1af835914662f8c6048c0518222e345ac81510ba6368c0f087350d32241444c87f50fda069c11b87eb10de2b94267847d272933f69e4850f19fa575c5194cfd8a1e33f265fccbf02e20042a1fc5cb287e4fd627393f4a87f172c9e48513284728d420b8a24a84310645bf53c982324f2271dc367016638ec0f29422a83702f42ec8e50a8271eb4609540da63e5284a0a4ab989de138c55c5409897a3022a00c9a509de26fa9fac50f0a2657c45f053efaae2514a9cac291042a026221bc053086d23ae25393da8d0b23ac2fd45e38e2e1c242f385e308f61a126eec8c30fd622fc4208ddc8c97192ca9e4e4d9a56589418187051c99141e3948507272a22fc45c88ad10de17c433b53e58bf25d2a9f1d01704b246e29e1c5c30b9215229d3c50f013a18ec39c869f0dca1c84423c5c50b9a4c52255c4190836304223dc63d0c6a152221bc47b01ce12ac4238807105610da635c03d073918be30085550d6e1664317889b25ee1f1c63543a38ab611b435a875307454e7e16282cb2ba94ba640087fd111e1d34974539984f61beca2942ef85de231a9afc69f26bd4e3e1309126a5c734f4971954a9a9f01946a747bd89da1ef29b6c4b72b9d4da60aa819ca6bb1c14a40535983d64f340cd5347819600a29a0c1e72cf50bc632382f0a67f565c1d8533381ce10e2996c0690051164638b87090d05163e2c8851d0b1d4c9601780708c7315e4b8241bb83760e521c9c3930c7100661c980188d470e4c35141638726058a0aac39302a9171e1c985c6a62b0e4cb87531187265c4a088c39302214c2e1c99642a6130e4cb6852f587265aba96cc393274d4b5e1c9967c935f0e4c4d7498b8726262a96ac3932d554b461c996489a9b0e4c6a652c1872657f267dc39319f549ce1c994f2a34f0e4ca1f519587264cca8c6c393273d456e1c993e2a22f0e4c99f510d87264db234dc3930d3543d61c992d6a14f0e4c96a4fed87264b62014c393005115261c9854899f3139c67c4fb98ae6145a7d9c74918a6076a0e7c1cd039d33863958ce09cbf078c72f4d6f83c635ba7d7c1e5070138963958e249beb118c6fa4c4580ce3112064c0c92be90b062a382c0856b154c663413182620ad273bc085296932de2f18cb69cdb0e4ca7c94009cc700d4b744e5f8e5252422a2c60b0a890b0632b82c09cbb11acb6d4e5b8af6503272bc0cb2cc138fe3988e3e9ca352fc9ac827c85df0bbc0de4e4f902e5b72285c50b0c8a21ba726c1c1071139260f993b09c83080c0ff93e09c7b129ca974e3b8e565c5a71cc73b291138be0f2968a9c5307441484e25868250a2416c0cd0bd620b20ddc1bb119d388e39d93708de30ba47e246c78bca0a42362c6c70de21b12710c2390baa506c2fa4d2b8e1e1c1c1a88d2b0669387601982e91a8a564c3d44e17890e50d2707c335066238362d48c329c0b19f433f87209807148c6014dff97ae28742768bca9bfb11bc22e921c9bf3193c2c14577ad863c043028f4e8abf15dc2af4df588ce11449394da588c61184226927691eb13ac27a84f1185d23be0f181e103be25fa46bd6b91e250e56325839487270e4c46b88ef0542369447a48d78726235a6f9c73f0d0537c639c96909bdf39dc7d947d98fb21e626f6c7110dd137a61b381512895379e394851a9bc70d4c66b4de183e61cf41aa838891af235c4774ddd8852120c0d893ee9bb7212c2814dcf8c8e0c2433c4dc98e1e1ba2670cce127864552679c69503d233ca6e2c0532a4536fe28596048e971d2c0384395885254f21c9c393072a0f5a69bc729069645549e194b291d716b4a2b48d791ae106420e88eb1a6e23d26dec4f327a136ce1a393f49b530cc419981bf0e0a0e226d2c395082e595c4754907869a241a6cec1eb271e066a424c4af10920e726cbc6930e561b026c9d4c90635363e0498e66839f073c3904d8d84ce43926c4c2671fa135f617480e90f921e946a24d7b81ce4c4a02bc07d00ad35e639493149aeb00c462ac55918a935be3948dc8921f0acc18082ff0e1e243a4d1c9a31aed35a62a88d77292656ea6b0c6532b9d) (q (ReplayFast.packedGroup 6 0x54ac4d64d658776160a37cc1e726821be46b2560189d22e5a4afc95f12f1325664a807092bf26ac184895e973b138c2778b9ca803500427184e5135957fe1c9859085870b0c19c95fd8d521522afbc2c306721aac22155f586ea18e49ad4997932e105c4d34ca7a9d2329a69ac6a31a6957c622e8473200557a661f95e793b24eba7b7cf6f1ef6116c7b955df8db61c82aebcfd10cda3f52ae7c325030a0d92ae6c1050ef60002ae3d5c72b9357242378471240957268ff84732459571e983904f2b8711b482b55bd9826306c2798a36ab6f293c2778a46ab3b18e41e5465ba0ae48b422f921c8caf196c32b8548ab333d74774825b1d81565e351958982c61372ac3c2530a7e0b12ac1c65f0e4156062d28548aaf31c8419c8be90cbd55d61928089187955c619281daaaa753e41ba86d90b8a173461f8548aa9f1b3c36c8720aa8318543564de5838607446f2813eaa7b17948c68e3104a554e604e960eaa53021c0674b4194220d0c5a054c9a99254a4935867124b954a6337867524c154360f5819aaa1319bc91f4b1d963a21eaa83cbbd2c9a2862a79c73f08f6538698a8682a9bb024c50454cb827604f40ed54c9a3ee47cc33691ee8de719bc2a786f2a9731ba438785830d3552d61eb848f07b952ce19b86a90a2552bea41870f1be152a60428e0f0499529604180aaa947159425f546d983e12dc64c51e9aaba47a2667cccf28d95266236926aa9271544997540fa81e3f92a48c2150e922fa417d8c650a91522610a874903b643d460254838c761ce43735481909a4cba289d4f90426144aa3fc1cb0386067aa1fd47f287e2822a3fc34b0692288aa3dc18f030e076aa37c4b70cbd28e6a37834b069228e2667c34b199d51be5c9834f141951b648c834f130951aebaf8422a8c3039c623545f83d64bc2491d31512454ba63698c209b8319b423392e91b81514e48d834f1329512e870840321bd512623c8760a87f0d3c5be5423891e0f22705c5511c15504e2a895cd193938b602885751c59503e3378fe89ac31cfc9cb8d61137a08c2977c55108064bbc1cf53f7ab9e1a1c2b09314a7eb03bc01453e581b603640ed53c98942369ca43848088770544349843aa77f4efc7ca854d1f254efe2a98559202503f60e581d101f94e564ae8993061225d2497c933125e0c244a152c3a58624d29bbd37705c14ca600e844aa60b1a8c26b4e03806a1dfc3b88e02840f553c10352c3a5862a1a96dc71509b94b0e20c8a8aa44f1574663519d806e4ca4838519596ee44361848b14a1131694ab15071806e56aa837c2670b2e20620fcd58103f21daa217c7c7085d387e70f906f1fea09648ce506f84b6099c7d8500989aa073a5a3c969168e10645a445bd8b3216f2737c95d08322c3a734d67912e9394e4ca8bb708323052726c2e926091c4e35184dc84ab0cbc12a410d81ce05c401a87130ef20432723c2651c6f098c8044e3582c6022a70fcf89220609848524e1ba15a3e44130911e9c2f096c8674a1b89e6139450d4e0982c2381e0ae80289c0b070ca244e0186e604b40ed4dfb8baa52e26f5d5d52bf13796089811b1cd9370e0698f269b770acc1a88e4c9b6b0f4470b4da380ee025a6a9c4f510f1354631184f50d89353e8c68d259cda0a4268dc06300be076a67fd6b7020933f62a792da99d7523c2234cdf99be33ac844846d20dd33ae22a845720e9337e838908e99b71a841aa86e899b3177c3d584132b4d32fe04481da99631a541a38492995307bc0ac8353033532962ac8208800f001c6a74639800e18e264fc00727c9326e0038e04991b001c66c4c65800e337a620c007188131860038cfe91f3001c47c4aed800e2bb20dac0070369316e003969c98a7001cb924111800e0442627c0072c7930fe00397269843001cb8e4c05800e4b0a5f4c00728d92ece00394dc966b001c8ca49d9800e5382443c007110d26f600393be9247001c88648bb800e489a075c00701d51c86003872083b7001c0ed48798e4a571a3fcc14f0d2a10ea1bec1e1067e0df49fb454183d65c0a288c41317f9130620180531cd2108a23fc00703fe1b2436985c5277e1522219c54f10f218b20ead5d10c81071e01780d32da905ae071816b0219026629183e680db17cc99d40118a520f9a003c00700da31945d6801080db001c04c84c107de2762003c011175a071c0038e010aba075404c84c101a601b41f98cb083ab53c42a0805317d101b60088bad038e0fe44de806c838f11fc0038011013213041f783ed0a22248c00880310aba4d143cf87672a060f840768bb3193e20c470341a7801a4c4a003c007002301b40ea81c7027e22ec62787f90866026426080ff0022326c1f78d2518c2069c3378d52937b10cc04c84c118ca55b43cc874d020e0fcc6fd49239c6a336c4188e6e920b00c4a3447f983aa071c3fc80ff027d1fe645d8d1b18b633ac3fc8db5120a370c003c06d000e1d463a8956c920b57a46a88dba91ff156c646451392061522288c5110a2632941e8852d11fd22661338ab68ea31d440188ce28ff30264260801107de32a238ec02104a51c4e97e882b18411c2e12d8d3c8a1f0ba40744505807a34a43fc44cf937a30b2262c92b1246139449244c3879237e2255c551281d0eb62558be281330264003821518a50bbe5198a35083a247a0ecd6ed1855) (ReplayFast.packedGroup 6 0xb0ab55c6a309b54f4e0c6818503b549de38b96aa97ff272461b841917fd03de07980f696835a3c5a096d899bf4f4c66f847124ed5e8e38d870d0d055e062b08c650d92173a057c601015d40268049780af431ce4341579fac2a3082bc8d79112712b7e20d8adeaf3b1ce4a704aaf955e29dabcdc7390dd1595e1b99656ab370ca4acd82c4af3316a464d57978ca649ca520c2e514820b82bcac4f109de288abc9d43106c95e46551841d15495e2638b9788af1f1c5c388861919f55e3622a92a0af1702746fc8922a9db53b450e57898e221862bc3c5310b9d5e1620e841b16a528b651689270832291221ec43d10a938ee04e954e95272a8c49c8419152511fe2e6847e80db1534036450d8a1a38ea488c45f122137762748ddca7bf070c9ef4057871a015a284c1e10a1104460f58110aa730a84a9c416b806a05aa385c5590e15373e3988dcea73f18349cf4c6b88de31aa4c5c65d13155b0e3529784a7871cb4b61536783c64d9a6f4c12d2cd1336e39e8cda91d71cbc4754615a9f24f0a064c12b01910cb630a832c992753e42a449bd842a26f2039cc9300e520a601788288f4f07dc3d346f78ab61bda284c5091bd1363e1a48d8e9a0313ac680481984ce2062939d60b24e54b66a7c92d89a53162cadd8575226d29f6bba8a8293af275c53e439d807a34a41ce53f3a9f24fcab6dd65f0e522ea287ac3032c1643d2b23d6db03fe0bfa93bc4592c8e49da07bc0f703b55e1615d8332ab5756aca38933cad0f183419a54b1825e52c438d9686ac8730fc98253f3a2b65b229e9d3d32c864fcc66f57839fda121c034578193b23102bbfca8f14ee0c2452d577d989e5b02bbdd15b0e415816b0287209cbf0d1c72f577993a22a44545952b14ed2ac65588a7eaeef2a2454584a7151d5dd64ef834d1589347619f8d1cae071a84b8155678e221baa558d567157d275e4eb834d15615db6398872b15892abe548834d13a12a7e54f8aaf157a128c5554aafaeda12845574a9f954e2a7c55157738236044c01457719cc206bc4e7573982aa5ce22e3c5c70c9e37c22eec5db0bba11ec2c854fba9f65dbe223934e937b1d244de576d894e2a7e2528a9e920f276c4838ab2aed7153c716576996760d0c50643bb87760ef4acb52db82c61362856c1cd25b53e467c8825d2159290e13182571f6911f623e88f514865d32086c45902195d9e8f790d304c63f42bb2c32b28b55d8e0e4808b21e90cb619680f705895d868c38fe304b2439abafc5610c815d76355959eaeb71584b94575989e628629eac72927a9290e2778a42990b15446428586aeaf0d5c0d28502a363447412c91b0aea70d94ba8c2b3288d5d36ba6847d11ea28faba6cc152e9a3022ba7c3d70c7258caba6c4e509da11f4519574ba74a530cba4c01b079d5ca66108640ad9f13cc361568798a65ca42a446598cb2160a8d6c5491acb19646b25005a35a5a1c802444188824c329eed3dd04ca5b3ab26c54d2c995b3e9ee825b231159de39d85fb0e225b3ab26c5751c4d3bae7758ec29bff064cb3b4a1b9bfe286cb268a228e3f1c3438f85faae8f138c521572780ca04bc1e747a38aea1e8cabf4eebae4e3baa8b9d1732196096c8fa55b98e0e56e2ba2c36505660ce2ba1c30707bd5d0612d82671f6d394605e8e50ae7f0d2ca1356a18aa65a82b9dd73b1d5a097c759573b84b6099476e53dda7ba42ba59bd43f02b22cdab50c0311cb159de164967691275a84449825d04c642c27c7c26704d2437a723cf8f1c8e3f82b9cce0906c95cde029963e9f573eac12f8fc8ae5f14b429c8640ad8f5b1c9854911805e2442b93c2571e495c967b0845b1e9956a620184232eb25b72a35c3df080651aa90cd141241e486403fc59f00fe100cad483de968b460412b91f4942b16a41274a07968a281c4fc834514295c7e9018fcb04c245d22afc38d0abd5c762d48720ae37100cac89759084538de92f8e3722315c5e73d8eb104ce3c4ab89c2631fad5c3e13282671f915c2e7c98261215d508e003942303b55bc6b78826904ba4602b78d1f504c245ca26acedb04c23c4a24ec1c9093a135422456e1adc25c2c13096f0ae173e0c12d8faa9b1348946c490d2ae0b04bc32f56fd83e25b049f44a07867a0d2c5034b4586920d3c1a18b44966f5bf45be8345166d5c0e39d86e6adfb0d2c19e8b4eadf7185416e4e279c4e0002b79c1fd04224b02b74c7ab2e555b6e32b8302adab195ca2356d1808e5bfab15d62b06c939960448e64ad9713fc67b56c98b561522b63c04102895b0e3978725186d4c26052809f261157f619c86a52bf95b0608d92c094830acc1b2438b871613cc2728a40ad7b19746a64cc5998a204ab18c3710e4222ee45d9630ad731c6c0e9849aad6f551caae56ab8e1e5aaaab8d57111f15abe63285ce8aff15fc3418653046159f62d4967cad5716ac32b534f8d564d3a2a1c2c7067205840ae92d48a6b150c29a85cead3b16fcb48c08506ae0932b40d55d102650d2b3ec327049d59e661f93aeacef0ce41b2566ba00e19bc80556618a9a3ee2aefc9bd18091036323840c8da31b44aef565baa02110ab2bc6570e4105062598140ac93194c6f84b9997322e92b23c46f19bd590e66f847327a558f62d196318d4a1522b02cb050cb21522b01c963061225fa69bc4e51a6d247e48f8979134e)))) (q (q (ReplayFast.packedGroup 6 0x17e42d684b307ae58ccbd396790afa136466f943b14be257c6948c1318123054519965f0f7934a6bf7895e87230e44a7e982d1c150de615082350ffe0204041961b053e23fc2f7913d06f20b4c16697eb066207b45038ab107ba539c85694ca86f317bc64382a111fe44f411a87ff0106081414f8e4b011a0514a9b849f06f2286cb6c943106ca5faa1bcc29f0bf217dc2d682a10bde12ccbd3967909b2337cbf4974d2fee079c1bc94e6990f23fc1fa4aff971a2c8c1848c1291ff23fc1f9871f053e0a849e7935d00825294a4e97d90102532c1ee823505b20b4c19b81ed299252f247fc2a1221a0fcc19d8145093e54dc70293cd09c202349ae95b9104a50ec72580bb2b3e23fc14f82352c3648d427e96a715fe2dec5048b75190e2dda57fd3d115fe2f5247fc29f028a4f34a9b82a1221a0fcc05d8e05104a4d74725959f2b7217bc11a97ed2c360b5491a91790d5e1cec27e959d28f257e447f854d0b6a22143a68d28a21b0fccadc943b1c0a20949ae98310e8654dc9e6814509c20a8472580bb2b3e08d4b0d833722192bfe398830913de5a5457f5833a5b238e2886c49f03da52f4c0093d1221960c63a195371c0a4f340a282a10bde392c05d83f326ba2094acf97eb03da0cdcb0d8234ab3f12ccba796330e7614e4acf8502ac631cbc33b4611a9f258c4afe870f091a1844be44c53825e314a5b7c2e916dd60be53f8abd06122982c16c03d00663a62c15c69b0dcd2ae6224850315724e126edc4891bb560a696b813e8c4b18949975827999e24bac12c6572875608ec0b9668b0430a5c619581f86ca0b249a74a5f94be2a9c1848a7ab03b04649ac581ba14e4ef29a4c4f1081132fe0438cbe994b379414845bb8b764d246524e4b802e392ac0cd5a72ae1605e0548cbb8142429a512ccbb012628cc20c8a24997732ec738581582764eae627949c9fbf3f7c9d544c3854253e43ff80bb29e6458c26158138cde153c4884fdb9fb63e747f289a31cf9604624697c8ae9332dcba44aafa87e2ababf9c2a129f248d4bf9836486f328e4139942506f15fde5068b8b09da2e4a2e3d4f90b8d3f1615487492fee37427e0d0171f4e1bcc7e24fa39f823e8c80686f32021603e2ee85faa9bb53744ba4cd18f56381c06583cc8d73334491986b9245514f6395853c976f2edc4ca841917ad60364c284191711602ea7c98098bba5d5265dce791cea39fc742860505d2117465d5807a94a383c503580593b6244c20c89d2adf727441a38a689dd75cec77555c9826e5722b31d6fb2b1931562cc8c54ab93032cb3155c3ab92413cae1905cb0071c248b158019cd22ddab73d6e7245d5ffe12d8d74a66f4cdc1cf57fd85fe5d8e0e89762aff30ee465b92d4afef268c62e54fd9e46453ca7e923a9f975fdcbfc8fcaaff717e4b3e86392e955fe60698f0518fa3b22bf4d401134d3f2e73d8fcb00665fa47cd57f79e22034c7ea57e98aea5fa2bfacbe918420b7abf4cfd51c163f2a89ed1ff24523c3cbf4913c8a87150c1b257f38e1e5fc62c19630a46b010c9b5961b2c5520a64d19150872348d482f8f17228a0e440738828afdf2fec20c94d916370c2458d57eda45e480c8a096f118e95fae8f98f0323ce44ccbf4c03318e9300e1cf8c031c15300660089cb083230e2517c929083228babf3c033007e3ac2b89d607240545ce8ff8bad21a92d165a2971322e55f9686597e3975a479abf0d1e729fa44ca9d5cfdb1f3a53f473e52cba756162a4dacc3f0885128e96589b51362128c4e1558d85ba56341724bab93122ef420c8baaafbf16646ba49b5894e12844da532d81164b5c99657dd803a5f1a3ecc3110fb24d12b52d6a51fa91d0e0f9874307115f6e2b38d72afb3177c150916329395f5e2cc8818afab0e14b3e8720a1530ef40344f8da1523e341309110afa7092414857d18bae4d9abe0cabd2f82250a804d00903b55f3e2f9858eaf9b195c1824e2bab2a38ac3d446c78bd61b1abe5c0e50555463e12d918e8d8f03341484247848e1b1abe4c7210c72197abe3c01b02ce346abdac65706014e3e7cb938f21655c4e12f8265213d5bc6019803d1d2d23fe82c9201246223fc8df4ceb99d6356a7d5d6f11f563f5a5a2cb4521b118ae31597b52e264362be2c1cb05214b361c283832cfa556cb1092cd0e420bf4ab8570f81ee0b1242dc167000d18c61dd93c48c575ed4b87885a8a4318c4290862aaf8716c439387bcaadf0e74402800d2add5f0620c8a9aabaf575c7ec57bf810a5ef61419634af7713b44dc4cab812632aabdccf0f0d6a3c4abdbc74119ad5ed67e490cb04ce47d2703ccfb081d09161998335048a381abd9d3f120d15a2eb4583812f63595461a574791ea13bcba34e379c6e2ef2bd7c26320255eb6b51926889a7134c1fb57ab9776286c5e1945516e55e1e29f97869c8f5eac1e64e3788122dca6c6ce371b1a391aa10c1711c0533a62a9857519d12ffe8c682908d8f39b43634bfb92f250845c649a197fe26844e2841b17f5268620b841d13412c2e5858b97172a06ec59f4d8d84d236327d6c55d2571224e7d6889298d331a42fd49d594722aa453d834d13a95eae9c08638af531b4c3649656acb317acb2c57a78bf21724b9446ad8b861ab464f57a5883229e2bbcc413280506260c8818903b55b66a1f97788587058c26f415d82ba) (q (ReplayFast.packedGroup 6 0x5572951d3b92bca14e4389527d890e111a691c4872805066e0e581c303351c6e9c9871b1a4549c687490e50cda43b24bbc417083a25da92dcad7282a2ec292cc41b17050e2e20e838aa4734f0c394873318753fae7f58720a32b031c9a350ef80be10526f6c7091bd9428607b8aec9fdb1c242c14dc98e0e372248ec417123934be3238d2e9fd726f42f64fdf81163fb26facdf51fbd3cae34d86e89cab3cac72a8feaa0e7034c7c24a9d987e4ee2227ca9d089d3fae87790f89e67526491d4f2ba2425c848794da5adae3cac22b8f32953b36947f5846d15393fae6d2978d24f92eee2728bba9beb37d42308463247d37d6930846d246d348e097849903431c1c0d0444f9a4637d4941844f25453f7e92d926708ce48e27edc96d12c626e40dd89b09f97056c26c4fc5ac022e8a7d1ca4909d228fa6a7c2b91a9d3dbe20e8b8c83431c3c38b960482af06840ab91a69cab11b422a91129bf34384b6e90a09bd74b846a24d5f8a2a2122670cf8b2a963dfa643ca2d124a106c5154c7d8e1e1c5c38d9604953b115c93846ad9bd6356a2eeca9d14f20d0453545c7a66e16e21c8c343069e2d3a0d2d2a727e2421422d9072811f0694047873f18fa171c1c8829f06ca391cb3481d30232171c64394f90cfa18d435698172d950e460478c7d0e7e0e442618e468723023c63e94f90bba1cfca9b97f5072233843414391811e0a84a7c85dd2a6e1cfcbfa8e0517d6069463e85c70b5a321c25b84b5093e19f430a86ad1bf250446af83c9277a007405d967903da0a842f78fdf07224b0c5d580d3131e395448d41a5834a023c63e873f2d6a391a0d2cc7d011e1cfc0d28e478d0637763268ce18c9e18520d2c1a509870b6411a41a598fa023c39f94f9279a0694341889505ca193c19b85650b4a53ca0d2c08f190e0a84a7c85dd06e21cfc33e81a518fa31942b093cd046a0b3c19884c319c24d62261c08f29f2177463e85c7190e12dc25a850309860fda6edc35117d51c765198093134d0cae2d4832b0e3a2bb2670d4f93046586a643cc87046932ee35184de993312dc1ee4c879932051263ed4f93012023a50bd8172779023e50b808f176b53e41b196690232605c9ac4b0f9eb6034c8084a17811e046450b4ab9a32a2f5250bd4f9011e4ef40f58a17279a605c0ce4a17811e0464047953703d64f3470292f1028a12e404781eb142e54dc70293bd02560fcca6f84ff104a17e4ba793812c6528965128f6e956316bc0004a25abe23fac7f74a1787f208d404794f9032a010c4f7ccbb2779275e8c3826124c925765da8309161d247eadc943a90b7059427c82b92eb90de650e8419142d023e047837910b523fe02885752595216e2e583f88f7b3774b8c461195722ac223ece470036007442d440d93de0c24510408f811e23fc14f840d046a0b4c0a285f90bee0de41b284b907ee376cbab440d881a0a7c47f808f06ca0dc415094f90b92170cc1285f90bee0de41ee83d709665e9c23e8235052e0b4c16397fb279a34a430889b50a060edc66f8a5f12be034c512447d91fe0f7414f808f06ca0dc42fb97a709660f5c20682a129f217242e198250bf20de42f78235052e0b4c16397fb279a34a430889b50a060edc66f8fa312be5fbcba6440d811e0a7c15094f911fe17242e1982506f217bc7e58235052e0b4c0a2849f08fa26544ae8993123625d4206898888fb0b4c0a2849f05aa0d941b8833b05420f5c259891f2ff6571c6948502811f0a7c15094f911fe17242e1982506f217bc3de823508fa023cbbf9395287e034c1c8408f86f223fca7c85c90b86609414f87bd046a17e42fb83dd07ae127c25983ab011e275c50383712f4e31f416684f90a060fda63eca0706e25fd416f97c9088e508a047c8ff07ba12cc24f8379054253e42e485c3304a0a7c3de823508fa17e42fb85ad0bde3f14bd3839101a60004497895f190e1d8c0478823059a044c2119679080231f44258e551256246448b84ef19c139569fe89671cbe603263ec5032802499c8e3842d0de645321c8cf231d9631f478b408f9f8a53e42e485c3304a17bcbfa82df0c2a111c2b78e55011e034c74d83909cab0a842f7895f24b23a6c81a802d2ed65eca23ecfdb155e3f6c2fc85f70bde0f741eb849f09660eac4eb8a0706e25e9c23e8be9088e0b34a1197c893af3954c1789d7150a273c52c9367290e192223eca07147213e4281847d1f45508e5038a390d56140c66f47bd854217bc7e597eb199e1ef291ad4e904d2532289ec671221b19d480a4e55aeea0c24a7b4d2986ca1aac4874c87ac06270a55ccab917460d3c5074ab986960d24524490f85a64f34b1548ff86f20fe23dec933128a0d344894379990e172c64385ad11fe023415085f7053e08d414b82050ffe586c02180830102458c1bc87bd05a60b641668331121e02ec72583dd2c6604f409d94cb0a723ecc15490ad1f8a601cb468a6d29ce2ae44d18e548f7b321c2fb82a1046a1ffc8b1808101060a7c2e480bb11fe17e42d681452a6e1ef4694833b06ca0b54bf994310792508c24381dd19be5eaa694c7bd06f2321c2fb82a1046a1ffc8b180810106081414f85ad011a243e69481ed287e243cbbf4d29a97a597c96198010612509c0ee88ef1c0227ba3dec1452a6e0de464385f7054208d43ff916301060a7c05d8e4b11fe) (ReplayFast.packedGroup 6 0x5802527d43504691426bba834b0692293a05ec0bd0a11571697695c50ab24adaae2c55d25d9566e7ad91212c9e4adaac1c5530a9e15348935581ad861522abcc2691f2554f6ae2970b2e825712a05d40b00013eb69a281491f590c1e183958e82bb076c07b815c9653539cbd9426fac1e5334137467bacca2ca433d49618c8e2582a94c25b1f755426bb88a7f1cce276a8c2c25b230953563118d1f957e347c4a252598ade0f3a5c2c5510735055e0f5815692ef25dc5c2841d24b15246bd28a7e99e724c449f8933128a33cc4a140cf8102033aa46c093149d52262d1981118c9508e22c91faa803268431183ac81174e2c9ef808a9fd731947f55311a62260929fac1d12bb50e4e1c9931503694f5e4de8230a74f0f44208535baf0a2d927f6c7071fd91af639286bca67f5cbc6b98cbaa66f356c11495dca6230914b6a428b851654a296fd3151be5323e64782e481fb0a4407e8d24945b28b41d65041a0d2407c8208e991eda154c34552c981ce116462350358aa6311a7d1c7672b493e4620d8b1e89db0804276443788a610da74dd4f9262134cea6b940082bb0224acd4027804e057207cc44701f118be12f862e9947032ca464aa181425352220c15f088128963959714818b0314be9485b86aa328a147c5a7051d1b3610193f48cb70804ac0437186e255e2321c0132f0518861c6933e893b1c3c24e44edaa7a58d221dc4ed087514160ff9488848b080ca48411788d21412088c4fd274d01ce258807281f303e4afb40c981920fc41f981110aca08cc1088c872c5216fc05d9761194a58cc1518e492999044606483f302220dbc0f99629302a0b92088c0c907e24cda064c11707a20fb42b18c87081e0e9c2598111046658a406482931c925e9cbc3831d2a022a641d6891d134223d41a785e68193127c08896290466321c20794f905460dd40648ca51bca1694a5189af304a37242c185490d36069461e802101121114a658a99075a24744cf93d70c423dd432d80d314490446643840f29f208d412280c904fe0894088959715320eb448e8a430c4313c42758f9084df5e1c18e87452b050916643840f29f20a8cbd381f31c924b5c09f9787063a4ee426b962915320eb448e88f5148505e655097471f45045e1fb817903e64ec4bc394cd07121c243828707052612cca7c8117303a140c42d958d28b61594119821125ae36b49dc88512932013454c83ad123a267c4d08621069e188ca84940f24d63c9c01c9422822f12cc626943b288e4ee407794ff10a251dc08b850282f305e41fb41a585760912088d3c7259204420bcc2a306ea09d4259849f0b5a53e4270841329fe4cdc102856507ae5b642e285010dae1b3427e98252e9e18e4026801b003a152422281a5046e0a0c61e87212fea144c32180ff02962a641d6891d133e23bc0bc809312ee28941a491330cf6590c71591e682f309bc96f8178944b25dc18493fd12c506969ad9617059a0eb40d28a25206a3a6c699802d19295b662b282a32db21d1418e95f4a66f12cc99b82a29fb7024c7ed57b3957e2acc27689da98975ef4b65499788262a621d6cc4b075a265abd5d55d07b55e9ea2d8cdb097d5d8e2f59476935f50c434f94ab1879195e32b89ae9c5324741a794c8860b5d8cbe642b7856e195c182918d1c515e361dc94f2aef313cc5514a99953224de49b893f08362a5abb0c56507e61ffc6439162ae9b0fdc1e8840e8c430d3cba68f032266479c7e486210c46014404993609f2330ac4dc841b17e1290e5218f912ec145a63379168aebb0c741998a069fbf07240e88fdeaddb195c18149ff867a27fa643cded2c1d28b648e84f5134124765168c87083a24720b9d6d702ea05cc7b5491d945a24746434ffdadc63c8266ad6ed09e2138c66a4f759eea404422f8ffc9a9f0aec6a757578d5a1694aee43ad883a0eb2ba6cfd923ee09748c14207806e081a941cebf1d8a11b475a5169a5063d6c4d19168adb35b641515721a81e3f22b8cc22505215b662b282332946583c14856d7a09a47c40b88fc8a40b487c9024303aec60c0a99bd33704695426a84923aac271694b09945aad970cac3904be7982e26ac20d8be6a6b70f5c9ad82a2ab4f0884151428f851e569ab53c28905455a5669282a29487290cbb0567f8442523ab39c66f19f926bebb189ae98fb1c1c63e55b583ce56d29c2c56307b928deb1e8336941b27c451b8309141936966d29384ac873c54782845b1e1558061188234abe304b432b89ae967b48b4910866d24512c065808151029e0c2459e55c7a5ae051aadec3d72b6f557411a559facfe59cc4b9833f12554d6e9ad94030521179e922924d230e01fc8a643b7876e179c20750ad8a7242b4b214dc39b863fa2585cb0b171956763d584110bce0f32abdc61701f653f68ca94f799f61eaaa00c40f0822017cb16508ba1164ab422f929e845f4c1426c822f02c54a9eb958413254d4fc6a0093f0a013122c2449008a9e7465420a549982c632eaa3bd1950f5538ce2be947692ef25dc4c04421800238cc210497792ee25fa988d3110335521e5988649184d2d5620e841916a9508e2a8957aa7e3269c4e284e913714f0eade9347ab6e13c427a8c3882af53e40ab8540a66f5de41eb52e1806600f474752cb8b4a08042c0955d2c7a595a171c447153a0b8a953d435262e))) (q (ReplayFast.packedGroup 6 0x31746408c5914090cb60f882a10296073419687452cf210b43088a070bba3322216d3e1054203443c384e1278622743c4842d1b4a52048e14789854203449b08aff061203023c3c2a1147229e43c48787305d1e2691c93d1035e34123c3c787141e27cc1848a468f0f05fc3c387890f0a21043db87ef290e09cc6cc85b1173d29e68f691f708b6479a51cc2a101a24d8457f93d1018127c609d83d10466044c04f965325a9277e0fe93088b6f541c5364373817e02742db837307ae03640f889cd008204ec62780eb046a0dd60ff806700510dce1ba83732b7927360f892ff052a56f2483cabf09ea276a44ec89d120e13bc27989f0920f2c8420b8b32913b2cc459184f513e516de04e83d1017e12cc25b80d903e2034414e823503fe08543a48a790276532c62783a507de044cb7e804d045616dc19d889d28ea0b44982816727ce5b0c320489d86760b7437684470c224c1444e890714fa539c2bf959b0cde375a483ca392e8e343a44ec6ed168a539c78795c521a916de11a80bf052a29e409d82150e9207c406c81ff189e5bf4115811307de02741d294cb053a4e9c1e884b3054203442db889d120e51d4168930502ce4f9c5f0490785ba1bb4223930517c1227692292631ffa439a2dbc235042a1d2405f80d9052a29e4a65814b07de02741d281f10276313c0ff829d274e01141e884b3096e023424f82a101a2044c16b82c900525864026822b120e57949dc9679097653ecc0f85fd0e461abc5cc85b7305e297c67289df139a36da2dbc0d11ca222745c78bcb220e42bc760954b000216dc40a4f59a20e4404760840308412f2eb27825b1dd12e3e95c8f5d2a06448a44ec2a101a2560c84f8519113a17cc5c7866f26552e3e7ac94f104b63bb244ed583054203445e5866f0c522e3c44e94270e9a540c2c685731e79427e150909f0be62e7c61a83091659427e15080d1179619bc5798b67186a53045d04e51854203442bf959b1bae19bc2f98a4b1cce2e925cccb991e26235c7588edb1e1215649714b9980021d7c2db92fd0f322e6484f954b21a12e66018956d1f59241e0a582a1260a059c1ac890717322f860bc8db111ea2b8c6058be118125fdc2ea8e5097330a84068857f2b36375c33785f3173230d2483d22b120e48e4a739508a45742cc0bc8db111ea447e6058be1082e3022859d17d21aa096c91545dd882e17727d9d2411e3a438cb7192569eb342cc88595a92209375eacd8555223a53c47ab4bcba24e3d84b7192948aff3d6488f928f2dc64aca04ec09d053a02fc06c808d03e20a842bf94af093a03fc09d811317960b641668591112a5e8c19994cb189e059c0a592d31ba32abc6d74bcb817e036414e809d096a15fca57849d01fe53e404682a1046a0854a1a87492996052c5578daf082a578c95d8cfa8aff027425a8295053a02fc06c808d03e20a8419d8bcb01fe010408982d305ae08d42c897a3286a532c4068111829615fc0888daf96e253b40f081770f0a1fbca5f8d99285a30da088c1ff06b20444be34bcb853a07c409f93cd2a6e04a40958d9b03fa08cc16a821317964b5444a91632c5616ac1e4978a9b3708d453cc1ff26111276a7c9308813b0a7405f80d903e20a84b5484b90276027411982d905a60b3424e92f11f6659946e88daf1b36375a24ec113059a0b4c16c80ff011a052c04196f3065a57245578b7129da56049f4432d8dda4f9cb62409d83e25aa409d80bf00820a84a7c84b9053a03640688235042a1d2462793e501d65b04b5e804d0456019c24e832d1e5a32bc53c809d155e590cbf285f329c50276a4a809d0c6e1a6cb644f2d8ace13ea196c2a101a20b74356832d28f21c1c38b8aed0dce53cc0b28aaf1436140c8f8926329de566a24ec23503e25aa409d80bf042a1d2462782a129f20364b608067045601349f2814b008212e4b5e80eb01fe0a7404680d105ae1274657856d29ea607c50d85032b0e3afc5d68f2ca9eb019c10a874903e20a841ac809d0d365f1ca7984fd29e9127616b833b029603fc25c808d09f60fbc6998531093a53d4c0f8a1b16e253b4ac08e66a9eb0cec372872316e253b49f4c1e129ea0dfa51bd4f9146d2e3e5c38417174903065bf8417171d02fe0f880dd018202fcb4293e929f25b02bb8d1ff1bfa415a8e7c841072945668e79289250a45643799202aec339d473c86f31d1948fe7658f271e061bcc77851c3a28a48fc8e186f323cd5d06426854d0aaa4a1a28bc5750a2d43de1348eb294f329e45d694f11e6129e676192f921ed29ae10a874925fe4f3460249d394f2274c19f8a6aae73523c3d684b8acf3579cb0a9678ae6f158436f82d706ca533429a93cd2e2b0b2cafe570b861229e2b22d4f90d365e6a2bfc1ff0afe1ce4b9c5587a65e53c48794d9b8de6366aa83d7690692283271bd5071c6d03de04480f70652561aac0d6552c894d8678191e723ee156c9b05303a6065602b7dd7e11e05241e53f8907157d5b669d48000accb07b49db8aae814b027c05290a697334f445cc5135a5f2480490191352c9b17ccb264bcb8e220274b154bb1ac2612fa1c8cbb10722288c1a289fa97635bec54840bd96ee2ec456b8a1d179602f45eb564ba86a0a44363964a8ea7156c3a95643a4d2491c91d97371e4558d638787052f01586693b9446abef19d4b0c55db8a72) (q (ReplayFast.packedGroup 6 0x74448946898ca212d4344432f8d0637742fd41d1883a2774150980513a252142ef88e10f56070c0e880c72d8204fa0d0c8f9065e06842d38df68483166412048379ece3de412d8f629053364c6cc47938e12559a3c4c36901624fba3c3c46f1c891c8e10090a704a609447368c60898f08cc047444b987e581422543eb8b3a131c99992e507d51c5628081a28e1b557487782308def2a3449a86e7883a2a2a321c707199516a62d482508c4b5b642c745dda9520564a9645b787e20fbc376451996ee0d2450e4517a99a12fc51b45098d6a2f0a24ec50917520d3c50944918db21b3c2e29604891717cc716448180420ae461e433d93a612044fe833d141512061a18349167111d66c394cd0e2510be24595e6885b299c542442180f601e48d14333871a3712196d329079d0ca62ba821e818312442be860f0cbd027604e8119018107c65358234814b1c2438886e6813b02740f881472d0a53e40524255a4863c7c8e291ef246e38748a541d5920607520ecc07f1f49073e29684fa834302240e785a904a9036603d9732817f241c27884ef13c1027624f80bf01b20274a9f842d0276532c0ec84b5096607c406c953f166a01340758041010a0804150829d052a5af4a9694c718662ff4ab880f7062605942c9853f08ea4f141fa84e1065208cc16c81a106590ca615080d1046a0dd40d085b683b307c405f80d9013a54fc21694cb02760a54a9694c718663834ab881650a5e076425b94830f1e599a0ecc42d017e0274a9f80d929960a54a9681652bca30cc2c98329062607c4a638b35009a034425c81d904660b644f883f50a061abc1999741084212042178f5f1da63cbc7a58efd05d2116cae996be885f58fc000928724ea4734217875e890317cc2da888b110a1d9c3a680010b16163c2ba866f1dad108689a8ec91e223c2c28b8eee8667456442692f91eba3c4cb928f610aee1bda196c0d114720cb419991c32c7e48fa0ecc4b9085a02fc04e953f01b2532c14a952d02ca5794619853f0a5e164c194831303e204ecab8808517fa531c14e8b35009a0a8406882dd0c821abc240965325a253fc1f785b7084214640ec857f21ae443c8838f59223a127425e84030c8515fe2a685f3163a319a0ecd0cf220243ec87e90ff093a17cc25e81d88a3315fc76191112212440c00084bd08061d7c97e83e2884314642bf85dd093a1894949929b254a3d7420184bd0842190e2788a288c4b154ca788f4d1e7a3ee477f45dda45e483cb718f128b6f3ecc2db90df21d642dcb3090e88b6f16dc2ac964f1e463bc47dc8f188b6f3c9493496e32491146613285592866082224eca0d2dd60d2452f448180ce08d223ac681087b3cb416e442d817e0274100930887032e4c593830918350cce91d963f1e450cb68ac9725105249a2137cb7316220c245e041ed97ba2df41848b18822356741e440c1893a02fa053d0f304b6464204ec0bf01b2023424f82a1013a16b41f8811103fa08142b2829d046654e43d581ed096e12cc196930905b20b349f080a707e65334137963326060134060861119925d742ee40c18542373419996552785029e08880bf013a07f406c930905b20cb40f880a7017e027408881fd01b21594a9c80430f560fc40f683d726120b3414e84b709660cb49f3823327c2044c16c813b01fe0eac14a82050b5a023424f81f105420344a658c4f07e6059c9608dc90d3e56c40268721084e1c8c1998a052d1a10b428c80c109e2289c3228481107e211441e88370fee22a41c0846d0cee1e4c2a892f91dda3b5c21e8f00870311d41c0866f232647348ab843d862a0ba44f64381870245d44e789e3047227e2060d68d2da60304b47833d082e2d42216ca0505420344216843d0b6e45a495a86251ead16de64192f91e1d10f693f916923fd10b62db840901810cce9f080d106660dcc79991c3292648fa1b9d1f1238e453493386f324c50cce15096fb14725b4c57f80c10a32509a0f6c0bf01b2027408881fd03e20a84196930902760b6408982cd03da12d4bd188952996313c19983f302ce5e6cbc3950083db02fc04e811103fa1594119973901b20a74a9c8043065a4c24166813b03e20a8425c837307e65334bc387450b9e027c98192c12ca6190ca44930503da286c6e64373817e027408881fd04660364021832d26120b3416c81f127ce0dcc053c70d0e2a029c3744373822604ec05f80d903e2532c62783f32582059c32195b0865b07f4169930883435b945b8834929d9044605f809d07e207c414a823503fe08543a4811107ae56f44e68067025a5df2088c235042a1d240ff829d017e027406c808d03e20a84088849d01fe010409d80eb2996313c1f9802906ea052c968822b1a6606846e8863b0b9a59120d0c0ff1ba212e410a874903fe17142e681a10a9210f4a3c4111846a08543a48295053a02fc04e80d9011a07c4150833b2e6e0cb425a8591286a20346cd80ff008203ac08894ca865b02fc06c829d046a08543a4833b013a02340f882a109725aa409792f101fe010407582c9189e052c1ba88131a6636bc10a874903fe38ec2e285cd03410aa699887aa813b0a741b980d1017e036404e849f096e12cc4ef89f1042608cc14a82cd05a6044c1eb83ab05b204ec07f820503fa023404f92d5009a395c1df9303065a532c154884d265e) (ReplayFast.packedGroup 6 0x2d5e5ab921d08b647fa5abd21f08ae47ea38fc71f16a30274a8e43a380660e8a38fc749042a1c7c59cc3f1011d1ae635c91f723e21ad48fa4b3584526092599c1eb2722067a593d33d00f654d2591c40f051e1042590c27f0469299e08c94f903d6299c5d9981729bd2c76069940a962308d4340808e94f34d941fc4a75813a5442533c1191c0928e63408234946f027449c4a2983920734ab849f993f2099c1328f9c93f345441318fa68ccf17cc86b45f5818616c439685d5068a1a542fa86671c4122462ea85b1037117d634a872d2a26224445c85f50cde1afa4cbc549231a031245ac6e12f4122762ff8cb880f3156412c803700f21e6c10547af84c600dc201807b16ba1dac3b892fd0f3e0f9c28f820a8e1b50d4a6b870c8ea3159c3c7470bae460ad2225c16f03a10d6e2ae8c70864b55b43cb879f0ece00c43e380dd19420c942b7852500e2003402682af05620b9c189823128b644ac12c8fa8864b55b4482879f0ece0004ab68797100e1e7c3b3855300621e643a6957701a608d444e8ff7175a31147f783d128690a56a2d85a5013a0a8c1928234847f5e9c15140dd81ba43248f1823f22621d44780423fa3c61c2c13f917104ea037486485531e024704149829504420d6c7e387af04b2351c3cb879925ee1d3411f85230b1a19842254327827a22d2192c327064a0e0c1c29819025a577a385cf0123c60374864956d0f3e1d9c8e082dd0e16265c0688000932f265c151470ba3c60374864956d0f321d343cf88030e163f1c2a985ef2e6a477406996e323aa3274622943507a247424cbd1e301ba4324ab6879f0ee21c2c7e38dab06a2265c966917101ba432401b8c42932f0374864826704b24794a2d91708e17478c1adc35b20961c2c0b48f0101ba432401d85532ada4c4c445cfa30f3d1c2e44580dd013a472c8f190c91e0255b43cf879b10064cd46bb91d1008a0fc41f785bf23ca477c8b886bb0e150d6e04e888b2396478c06e90c902324f3c8b891d904ae074478080dd2192095c2a98da10f2e1e6c97b93351b0a479455b835a9117478c06e90c91b564704445809d132e064c0208cdd279e529404091712996096c8ee868723ca19d41f983f123be0f7428a8bd4932f037417048b5813a6052445c0dd05c2478c10a8f0103260cec06e90c91b421e5c97b92fd013a4f3c8b891d92a965b7445a940d27191ebe03d91d88f4f014464a95948b5f0274151419581a622bc2d7973081bb478c78080dd23ca06547e382332262122e016854d01a6122a0cac2332262065406e80d123ca478cb268f00832b06543d3904a832b0464b0d9171032a03748f28f010f4e21ac8e5825f239608cc8f19131134647441f785b723be1aec5ab47a781ba1e9a0cac0dd032a412c3d3d1e51e0200bc11991e322620cfe2ba805100e24ea4083419585a6472c02180dd23ca07f46d5833f0306062c0ca81150142477c01486bb000e47548ec85970afe478a19fc29f01ba479416991cb279e45c412f81d10086529419880dd23ca0b4c8e5825f0f4e0fbc2db91df0d7627e419f8a848f4f03748f291cb04be16642f791d10aae478c2dc888b100635dc78040dd81ba3f1c1ad8f01046644c44d191e286b70fc48e8415788de00bcab78c6a81bb03748b8815704ba472c4358f0101a6478c00087630ed21dbc40281c723be0fb46bb91d082af055c04e82331e02478c89889a323a21e9c435835b054609d4aca87a90ece034c6c5435b86ba07441f6835a8f4f15940ab8f0123c608cc89889a323a2027410880dd23960b7c1f691df190e05d40e881151a4a0a8ca6780dd1b520b7c8e58f01013a08440ab856503fa583c0698a991bb20454a3b415782ae037404681fd042208ccbfe4157853e055c289c73f1c8d055e15091c1125e034c78040dd8aca47040fe85a502ae0374150829f04663c0496f97b50897034c497435b82e2477a06ec0dd0112159425f95d128b6055c04e899681bb055c0468565298630f41ad84bf2ba206fc0e580dd132d0d6e14b94c282af16940ab91cb1cca15941ad94c3187a0a5cae884be86b73c04119913100a2478c2ba8157239621ac2d28e65005a15940fe8dab00ee00848ec838f089609d414b82831c561e9c25f91d101ce0fb436c86cf283a0d6a225d1d9004208cc0ab91cb10d61694732856503fa36aca2d967d2ba2173c04785f90bee0fb48ef84dd021a0d6e22591da82af3c042d2808d0aca47040fe833b0466478cbda835b00ee006c04487af1762516cb0982a1011e0a7c2fc85f71bee144c1f6832f0e1e160c0699395199e0f440ab47af846644c4780802d04ea565471587a923a20fb43b891df02ea1c621adc2332262478c78085a5280e1594a618c3d2f7a09d414a82971c5612fc8e883ed06b6477c3d58175123901e603c87af0ede4cd49ce809b068e34f2513c54d0b16513c99d49fd8b32165c8d249f98b5a1aec3768a748eab014417487549023555c40849f1a32a50ba4f6c73b0bf5278e20787ab07a250f24f0c7071a7d277e8bb8e17241d2776b2594d68447088c15140a7814e4a024edc2a313a70a1411a49cf83fa0a8c1198bfe885f10bc0ed46e5912a1b924e6c0372aa2351a489ce4524f1241e63786750ce24492470c2fb0461047608e804a913b575c886900a909b0544a0b483fa84a09b20e8c9db013a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12c41ed45e18e7e1782664ccc9247934d68ca841099fb0144992866d19f934ce028866d2e6233f69d48cfc9a43097c1348fba9a1f1294b774753807a11cc3a943a187421ff43a68801111e18b429293a09a1717cc06995aa9a0b09a42cb807b26ea51c44134cd196aa4d6a1efc3df1cba11c422c92a099970784690406980d24b523a9c7531ad916f67b69069172640ca18ac3150b793326664826523093326851825f21b932e6b10836e98c339cc87b8ec284fb175413e47a980a61ea2514c0050415222e01d922711165492011c02318c1224636f8890932f008c4cb471f839628a2193c71f064d317672095f0909b13ac426401f803e317232ac5470ca90cae382832a8b5316a4a224c95818e1052145c05f0515320e2d29406818b17940624c81a9f208543a4873b2ef50ade0f4809d2b69080e10182b6980715346014c7199f63342637d34d2d1531ae1018d4e834b53e40d24303ac160c0a117c1ff045d171e2ab85c686df0dbcbea4c61803638d262ec0132f1926be27e89ae98b3080cabd4b9d973a3f12629c71f2755195629c865486571c441954c1ba9f260aa5ffc5612f5112b62ef93f909660ed4a4d84ad2d72314c30a95b8952b37ac54a46c18ce21b02381c36b0e4a191c3814bfd9c960fda5f0cf7517c2034422c900297c3115c2388f729767115c7504ba9975240bc22c91129753115c238902695535c345548c3c97335c341fb432d890e0cb20b9c1732dae3f4c0b7905695530054b804891aa764ba430682832c250e4e39c83932f391f9e11c83430fcd17b639388908b4316842f640bf83a202fcbbc8aa896bb17cc6ba4b3996721cbc3988b7696732f5439b8b7a93a32ddc20e8b7890d7096c8c1480faee60b923b5c3ad134213bc27493f117e2106c61543df9cba422a192d397197a16aa068c0d120ea0c9475482332126268c81e432581a241d45d6902e852b09fc8444181897a4b8a068cea920fe424c068902f052a36843cf877103022f847bd429581a240bc5d48b39212a06047bd83251a160964131904720da09fc14a40d1a12606047bd8b39212a41740168325046641fc81e807b00a20f7c3b5908d0cea338c3af87650ec64b743ee876f2afe565418882e904ea0ddc43582a320da03441a480968ed71dac83d87a980f600b4069809926311dae02483d12dfd0f7e0c08f7b16724254119903d212641741ef907b028a0fb41e8908f1ef600b43b5886b20da068c0ba89d08ed70ba4abf87a90ece338a1efc233207a41fc3b5906d10d60ba4abf87a9101e0f7a3b5d07f046640f45cc802d0ed62d741f6908e9733201c1ef4b39a12615340c08f7b005a0c9406985f31cb20514716907b207a0f445fe8b98904331249d48ce2830306045d990928303424c82e8181046640f42ba83f107de425483f908f0a9a041c2cb887710f64b7499a957f0b6a0ba435d882083032ce481783f1212a096c8238b21030254b259cc325151a2ce483d8bb187a2051259cc09d21262ec4192854d2b7621dc403958f08022a623b9d47126750c9619290931d52131c8178d9120e90c967548b391ef60c9484a85ef20fe165c40c902f0466424c81e905d0a9a1dcc134906d10d61e8e17487a296732ce482382a1008a021405583ef052e5a449e34b39864a42542cc8ea90bde2ce411997ff205d2ce681e8b39175240ba59ccea9064a42542f7909320ba153430e887710f64b7499a957f05d221ac836825f1b7241fa192c3251ef62ce414b90931d5217e42fb8233205e154c5ff907b0b025574ab6879f1006306a621c1eb14d5306e75482e1048a158c45b907497ff424c75485ef2b7621dc403958f080641fa192c325205e15948498ea9005a023415094f90bde17dc2fc80d317fe40f4028857500de504c3af876920ea4b74440821f0b1e0a7c173866120ba4e5449782e9028a4f3443583ed07a241b4a8694b9199d2ffe5cc8325864a2ea25fec5f304ce2a32192d09317fa0234102825904c6411c836827f212642241928ea897fb154c6a3879f0ee241fc5f0d07101a63aa25e5c5530be64c0440c48118aa620441ef4241a5ee0902410c86b20d91dce03d88210ee64d0a410d03d0aea20825d9c5f317630fc484a4ba9a07a08146504b99846640ba5c9c0d32ed52e3e2ba915e8cab195469a4b058d2613949ea419d8396070c0ce43cdaa164da21e5c813048a523a1d8c56100ce16041e6848d0796557c0ff867f18ca1524304860d160a17ac6224099a5fa201c029840301320ec24f8d4350d8e5be4b2549ddaa8e50d4180433189e65eea088c71f02320c9c0884255a8060c02088c23305a6046416c81110b6e1a04a4e80810082529410983ef059a586c1988e4b29f2277412a82912f1246324eec68729f24a8c9a989f113b9095608c949d0082529416c81110d0e0fbc16985b7059a586c1988255053e5f644eec9dd0c22567c20c833c84ab0a8c12a81f330060e2212ac9a1133e38a454c41118232527408881f30102586c05d8233011e0a8c14886c70bd20954b198d5493bb53249e1837284ab0f64a88411182320104a5282cd05a6586c19882d926a2044411989dd07b21a1c6bf8bc9072209524eec119293a0204119808f02220f649a8961b05462774a884111a6a20464a4e808101760f740884b71a432460209ac13505fd2d5e5ab92052459) (ReplayFast.packedGroup 6 0x185411482349ef7144c33e8f758c12327a7b9c34b30013db66ee8364865f1cfc1974f6787a251626cac2651b293cce2b086d30b8a18e42a44dbdac1e326c6884cf78dba326cbaf4aeb83260c9a574c09d0221075e1e881d68743156c1d04ae78d2a59ba423c24f197223e429b853f025a5c120aec8471be1018e031822702b92b9603d809895c74d749a54ae1896e1a1a0cfc15906a6067a56ed4d705452b562018f32959b4e049eb4ac783be10ea256c4ad15a9253ea368234895b02744a784ad15ce107457244ad895a1cfc56395f30bf52b1e25684b729f2294e2e193f693cf18f41ec44ad9eda3d9c5728ad51eda294c574809d129e53e420c8add0bbe12b471c8ae115d61294a95840913ce138427281192cd22b8cc0b8cf694a73db456a8ae9013a253c7b98acd06122b1c6f48ae513ce106456e85df095a294c71c8ae106922bac2528dbc9ee70a7c7b6cae715ca027420e894e9ecf0a7c5664f638be6300a7acc20504d527fe1bb8a6d069227fa491d5ff12453cceac780532a6127e64fc8f7c982753646094f2fa92224ca780c28705453aa682887a920a538ee90d87a924210f7e71d83df2106034274cc83704c2099c80c4e77841a3eb2732c2d304693976106956d006e39ea72bce4705453946009959c9c8f17a4b8c4bb3a70603445d98ea29c8307440f081df126538ee1ef908b01a2115c8404e35aada00c4ab24d6d8dbe38820e2c1c51ad938c60e2970e834307140d04cbf838a32fa715c1c5259912460e284909c5307147f540f7838a03da710c1c52eb505760e2815c989707146254e1d838a402254ec1c515390b8e0e282e29c2f071485049b5838a26d223ec1c508f9384e0e2947a865707141954e0d838a5f720c4c1c5031137ce0e296ae9bd70714b1a4ddd838a4f4a6ecc1c52f3d375e0e2954e9ba30714b024dcd838a5ca26d8c1c52e9d1b460e286d09ac30714a654d1b838a577a67cc1c528bd248e0e2892299eb07146b04ced838a346a23fc1c508fd001e0e280068c73071431c4c9f838a327a64dc1c5193532360e28c8c98cb07146324c41838a310247cc1c511f12bb60e28aec98b7071462d4c4f838a313a61fc1c5187d30860e28c20980b07146024c0f838a4bc22a2c1c50a892fa60e28be893b307144ec4887838a221a075c1c501d51c860e2872083b707140ed4a8991262a6247ac1c52bd11c8e0a88cf88cff26245448093143110be0e2842e8c7b0f6c3c740db838a08c460280db0175169e1e883f48ad30b0c28144ed813a0214a0c84ec82f305e46d888f519ea303a276c09d010a15a4b0d84ed1a2e37322b4c4ed1a2e33b404280a90e460d5c71882b90c8215a416d44ed838a0214100863d0b4e07acc0b8a67023213b40a1979904a5169e329809d279e586c0a2867f0cfa07146e885a72e3937460e2863d0c6a0214100825108f646340da96cb1cee0b6a6e6cb2104a1372616983889b8b0714b0a8c3e9a3b2a340498a1e8ca704b49ff865303e62fac3d6c2c9027d194e32993ff1b8a1eb41678df28f5b1eb41148d1d27fe37143d68dc905ca1cfca7c95d90c7a456c12285fa9b93194c6e293ff05a237ca6e2c7ad140f0274ad3442d940e10b268ed3ff0596194c3d6809d1be6569a216c1d11a3a10b245dc70f11750df6231837c9b6f18dc31f8548857b005c15e90f49b5f26ac60b8dab883a304a6d4c3131c25368613493749b23557498b94029b0b5c541b245bda0d2368480f8e992ada36842de906b203e2f2c7b68da920ce17cc2ac8d8520be1e6c3cc93350e9a319c08390610a4616d46c886b507a21d440684bcb9796519c1074da98b7a41ac2f98da1203e361482f85bd20d60fbc831906f1ed9368683485bd20d6361482f8e991b4236a41e8906118ce21dc403875720c536a62de906b0be6361482f904d1d32153483286752e6a21dc43f887b25fa1d9c42793350002034c7b6823307de40cc83190671042165c28a80030b6a12bc27483e89b433614340905e9b0b361474c4d91a0ca16f4835904d0be65cd22dece990b7a3db41f8905f1b0b41a46c28233134640ca2dec5bd203e41a4119903300a2413401680d300de1d7c3b492dd110255fcb3982e901a20b3c82445bd840a0234820809d190636840688d910ac6418c3d490610b7a12fc1f68ded20ce1eaca8883ad07a2118c83245bd990600b404685ef0bf217dc41285bd280609fc2c083cb879655726d0c0d320d236442b18553040a00b404690411b4241843d490629b4307148348d9b206638b42f79635097e224436986390cb5366e2d294f92b5e160446580890a9258f4b434d91a0d2364482f4d859d32364480f4d2188365b72662ccc51a4243b4133926c9a43098c1349126998b3e5c80b82651fd132d669091b904ba405a656c09d1311241e4838cad21a52d4666283748a430ad43ce888f0cde11c435a8520911719bc06841c5838a32d23a4c79d111e22720e2c1c50d022d42156c07b0b2e527a0ebc4fb0a62546a0e9c55d111507166c281c507e22d420e6c55907c107169ab874916a20854a8f8235009254eca7c8b510e9208540e981d7038a0734156813f02260f449964d9380a206526c2c09d2a3d2d4665a84c716a132762a88c9c9adb15849fb915b1935355624395a29a9f19bcabe4d3f9a7e099412b90449a7f40b412f90189a7b)) (q (ReplayFast.packedGroup 6 0x5a0490496bb0ead0cfe9098025244a165c04e810722760f742f9823321a636245ae8d75008a45ec132827f2d3a47ba012c10722760cfc7e880d30d7202741ee83db004a45ecb4c823321a50096033858103fe009432d893f074e0fb449c92212b2e19f232dc581004a196c2d2806703fe08cc13f95af1906232cbb3955d01120afc12a964710264e943d581c107da11d4092969f2f1d1ae619f8fd101a600b4083913b0466434c2a986b922f62c8404e9213126a2b54bb3920921125a0235cc68b1fa10cfe083913b0466434c2a9833f07e247f40188a3122f635dc3fd88050ffa201c97e87690e9a55dc904972b08025b74909433f87e20f72083d213020e489419f86b919420fc48fe8c751aee106c3fd92dd25fa5654b6e8275298e45ea35cc0330d713286028921300de0cfc08392250ed220146bb86b987e247f219fcca12426041c91280511fa200b4069807b00de1d8c3b4876f100a025c64e91fd067e0fb4910433f82e205d420f82d323dd041e2cb857500a2041c43f8767067e55347e8433f842a08d42ba810710fe200c6bb91fd0a9a17cc43d93350b6a16b419f802f083e0fbc16c82d30d71409e37084ec9bfb5dc46fe9422a03f00fc9704e6b807a00ec735501d81661d6274cc7310e5630ea41bce99106e40b412c9044a023545c9135009a45e2e4c789500397ee50545784ffd9f724aa423890869fdf3d1c2018f3e9ed7444c12d91aa9d5300ec13295a098ab096c62a4e9784ce240a034c23300d127fe4ff976894fb37ac3698c211e65127624e8a7c9b370d340e84d338e1e5402690c9b5187e46b226cd2a309b134561648144813f027c04280811cad325e72585bf1a492ec63af8afda5ba1f1c64b94b68f730dac1b3836915f91dde049826b0eee1ee240bc7c5118d107e40b8f6b1762413c1f88d15203a416482d854d0be6205c7b58bb1209e107c297856701a20fbc82990570b2e1ad42da88850e9a348442f903f16ba3a5a690d05920b615342f9861d2061107e5d8904f20b2205c7b583ef083e1e3a68ad05920b615342f988171ed62ec482782332062187443d933507de414c82b85970b6a1ad435d9306902f3a5c40b9058847f104c11f481781a62ec4827881720b6158c68a901d046a154c69996a120a21a2c690903f052e17dc2fc92cb28b534ce2f78d219a2a40742a982351762413c40b905b0ac61a2c81f809d1642516c25f82a307da0d5466d8d9b1d5134565d8904f01a608cc8188d151a66415440d8ea89a2b2ec482782332062034c02897310ebe4b74aca82750ec61dbc40b905b005a0234068930707da0b5482b81731a2a025c81f80772985205e069802d0be62f2c2a6901d1c5a205a5d8ce9720b215447f78bb11ed6034c8044bb1a0b215447fe905b1d2e22dc3fd92fd25ba3fbc5d89003201240fc6909052a01308ccaf79030a0073a5ca638a3104ea56548184ffd976217cc82c4bb197623fbe5d6901c97633a5c82c803318ea205e1199030883f415c82d905307ea107c5d89050883f17cc2a6840307c6202c3ab8e9687c7165c4118817266a107c1f184e50b693fae259946e966b53e4296853716693f1e0fe9808833f07bc0cf4e4f8eae100c727880a96bb167c12d8b5c9a8f00e4019803f1ce5240e06985591a8e4bb43cf800b25e515f6216816112061524125946484ab204c1e7857d04a91b562fb92d88d971b2c36a8720826b089c09a4d1b829e08e49cc4c5f8df609ea3c8d48b0f2128a64a7938b272e346a491c5cd0b8a248a452c705070a0cd244dd1b520220964890481f88ae317a21cc55d0bfe207c25e889b114a20ac3d08a2908710af605480a105790f4e9eb823482670f4c3058132819f017c06742bd857a00a27e2ce8b1ce6099473e4d89a1a648946c48d749f7753e4a3b49bf8bfa152229dc0310a7521462ef8851090e3432262c1eb2d510cc62628331137e139c4e24fb988ae116406842fd85fa076a031c05f00c5147e03d89cd2a92147cad9437986f2246a7d9c28104993eb604e94d09f471b7436f96289efb53e48ad480d901a2b727bdcd1b04693db6a7c918c8e070a0cb1040c381861c0a3c4c0c30f113196061937e90e3030c4384a538186544a3c8c0c30f2106f606181bc8eb3030c3ac475d81861d72463c0c3118d21ce061887290df030c43746e58c6e18fc67d46858e721b9233ec4e3127918ce2e595108b83027449f45458186049c1b5886510c221043ac95ad0c95144e96182a12dc907160e28bd7143a13d45de41c5af2a5d645e140bda9f2144c05e86330b821b240e240bda9f2294c289873f29f219f41f98c651ef618540e284b50d0a02f405085451f9651d4c0d454594ce4e0205ec6850a26158439f867d18ca3dec30a83f1054253e4263823504560fcc2d6915b038a0a5c14f8f7d0b0256f468684b51c96568c96d80ab155e020405e8c4f03ba1a3424f82a114361512342c2a10b5a144c1f983f11ef6185414b829f098e531c7be82350b0256f468684b5002e01040549639155e02f43429431273e3db416d46858a26158439f867d18ca3dec30a82a129f207142d683f3052e456c14f83f1098e3df411a95bd0b02343425a80a92c722abc05e80410d1a127c50d813f03ba1516c00868527a22f5a05ec49f0c36047c0e481c10a8a136405e8a1b056e1b0c9e88b7c9efb) (q (ReplayFast.packedGroup 6 0x3b2489680d3259e3964012881b226d13562f7823303b20a7c14b807f083e00d47e387550f2a0ab42aa89fd08420b1c0fb88c506260d940b48a1304c22b447888eef09aa15d430e8601049e1d347848593071e14aa568c05101a6122c037917f0ec609343b78da2918b00d44628f11237e014406980e50c025842156c2ad228523164ee861d1dde039430088c50561284e26381d9053e08cc14b807f1f8e1d542f7841f006a1e540b481451036107c01a8a13227e3b248a191370a9e034c72c4a13883e00d450982ad855a3c52509c555164e485c4ee8f0893fb107c81e833b02de229e13487e7a6b207423cad233201245023aad35d207a0b541678d171bee10849ac842c884344cc8f98f03091647d2156d233091648c20ecd03d1fae07647ea854d1cf608cc7cd807f0426131c2f78fc70c3a21dc7e78807207a07dc2ba8fd70a9a0e3c3ab87951f9a17f440d8641004a3f6467e8601083e0b347de41d98b2e3f3a03fc21304220a5c2638233053e53e4357873b26e227b436a92f519ce3df4169836306b24d7c27085fd0e0601fc0ddc49f028901fe16382d3207a06ec20f802510362dc48bc81d900fe481c8dd8f07226e48341c781fb01ca0ab203fd1790afe44fc90b807f22fd07667ea857f1f9906eeadc82c706020b4c19d86811f8e40f415094f9279a051470284b310364cb406f81d9084206ec9e88755150506ee57f8b2f185a30940dd8b668eab4f445098ad116861f9c5cd442188424f44509898301262a0a210d39b305d0766adc82c706020cec81e82a103b210843aa85731f6d1d563aa866f171d1d56949919b04c2229a210c5ef08421d54949915d2336364c79d47558cde4a54513919e88430b1c19d82a1071a3edc3378dd901ba00d44fe84211ec21d548b64fb7914e3edc130929b00fe45aa7dbcee90f524682453ca93305e07449fd8f2e83b322f445389fd1ff207647db49fd8cde27f42bf48a7914e3fca822d4f90e7e02f4c07503da07a028402182a102224106a7c981aa07f1cdcb6d503d853e010c15094a50b7e40fc81e962b098e0fc49ae503da07e0b542e5903d098d40fe81f85cb306540fe02182a1015652942df8111098e08cc1f883ef26ba52ac19b842d028a40fc1e881790bcd40fe2b58043075140f61f78ae2a067113cb6883de8e871d0cb5142558da609527d9c5df1f753a6608c8c1e91771c1445d4137826e42a26a7c54f1a9d38ae13f8e2a8a8f151c8194023802a008a706c0151c19387639a8e98810f021c7d9453b807e14ea38fc1bf0e3d03de0e580f6803f007400f46558a6219526ecc2d305aa0342637cdd90a9106860df81a08eab07dc3aa482f905e4cfa5c9c37718dd27760168b928c070acc4ee43eb8c060faa248c5cd09211a96a7c9302834b1a940d248f59c3a23d2819c531215903de0df80f6905b20b4bb142ff85660bfa818c36506460b82405c80b13253dd63038f74a05f55a415a4cf78dba5e1c6f58cf68ccf199c86c502da10e17cc842500f88e2115c0bb81b109053f460f996a89f8b4c9cad34f87852608c2786c0852c7531867e28c6104ce098c7924e0d804202146924dc5804a11a420f4d9f86fe50ac74c4d9d86fe50acbd84d97a01e09648d9443590b60b4421a4d8988c6142269ad4f91a6935ae6a38d9f1d6a00b47c34d2387ee0fe433e850299c7159c3068f7c98631eec3f18d1a96a3051410288d71e26099478189d9813a30c2455d48f16a2572a410cdc508911f66aaa89d88c1f183c64f47d18152012a3a4c6f700ea2a62366c7310e5a2a022b8c72b1156365a0c1d4f9279e02140c1818b0d9a00a4a54828101d50c0e93b830287c31d2491342f79fca153c7e4861b281e20847c282dd054a39f41ad8031120a540c1f0879f0f3a1e643ec8571009e1d9c3ee874d00020c3cb9a81e505ee1f44a15482199c639f42de8fc91fca153c017882099c73f241668fbf1cfa27fc9754add8f8e4b74174829b001a0ca2410c82125d529b6bd687432f5e448a3a1c2652af110f60f9838929f210f456e87090e860274536930a95bb0054b63443d887a04646ce4a6da2c6544221ecce3004a2b740f983890e0a1d0c724809d052605149ef938b028e4c9c095843d05b20b341199261238a4974379914a887b576c8728a6d066e38c45d6843d246d29b69e78235180a53345364ce383e64d445f58bc895bb1d0c724809d15ba1d0c650c09d0ded2b7656e9453083a28741a78bd695bb2f6c1a78a1e94db363437b42ad805a153415649ff8ce20ba418787d70fbe1f1c3b392fb19c51b8e33794e48b43099c6b5457b93fe29b223fcd2308265572114c6df1c922b720ffc29d052607fc2bd85a083ff0a4c119822903fe158cade951084ab308423f41ff852608a4a6781ff0e7a39241aa86e30d9e0e0c4de93d71c1a171485685488453089c11485c50b4209543678e4884ab07fc39e87212cae0bec2b1825507ae5442345c55d0d1524e636396369017534c5ec46d785f64f5a33ec3ed0cfa0f7437186dd0dae1714a7c85cd29c2172c32d867c8d73247454c834912ed19f604e86e30b96392419f465b813a03221f1c2b711de283a19fd7092a2100960128f0c848b0f8c4054107870a0912012d223004a48942f9833f020e44ec11990d317963f44909859716ba35d48bd8265010a09fc8f7824d063e) (ReplayFast.packedGroup 6 0x17663288a8d013a526c54c45898e7218ecb96457787060a8a2a0c3d70a63104406383a729f210440e18ca3258114ae29897870cfa321a287c5651be5136632f8df289ab1f6441044c1808a3c34a52833888a702740df81c918a64f32225d4f9304506ee08c81bb080b53e450b432f8c762b8a183c1191ab906ee08c8d5d303a0d5c08c81eb09c20c1c678865309fe06ec5854307b03a13841b18ba306ae2cfc34a8b8d067604645d0887911861fac27f8b97119e2e5409793bc860304642a042f78a6e5d22176c68107b60a7c17b82c701ba376402e82d30ad60a9c1f685c318ba40f417685cb065e00bc18090151fee3fec18380ec865f3d6c6ae979302f10c0601a82a10bde034c497895f000235743af87650ec60d943be882328623524212974701224a4404c929885ef15ac153805d07da170c62e8681207a0bb42e5829f05ee3fa4793924b0f52494a17bc2a105ee58a425989d5085a184414c9747161d0bde4979629199d0bb61768fd885e753e49bc85df29e6044c70242ed9c763c52175c1e5131d0a9e2c8832e82430a9c09082f2845b386c6cb825b04ce3ed20ecd4f909b24fe438941d5813a2a6205bc19707f501fea748ca7004901be7f482f71fc101b646693a92b75017681e85ef053e08cc263807f03b20174036806f05a60b54163976105d6153405b82ed0cde1bcc7b2802f259e4eb47d0881b1f3d01be0368213207a17bc7e381d51d1639d473e854d0c3a21dc43e87c7111e0c04746806f04590c061678d731cf2143c742422d9ce2153473e82df1d1a19bc35b8d81093a18a474281a30bfa03ec6ac41d5845a0bac2a681d5080a153447f802f01a20c042de44059f523e74180c66f26b212720eac213059e0bb43d18f9d26b210b49e681d485db3e647b4802f11fd0bae7bc8fa7005e014403888ff0ebe153c96e901706520b3c378422d85b20b347e0854d016e01bc7ce86f31f7d02de7d487a301b901be3378119093901b681e85ef20263a247d2805100da3f94adc935d00de3f0c18082e9016e0b6480a86b714ca2c341a4811913ed02de1758fe480df0b341678f77202a00bc2aa86b700e21d8c99a85b50b2e3fe2036c05105a60b1c7bb8fc3005e0ba40728afd2ae501ae134844a80bb076403f821304220a5c2638233053e40f415085ef2b724d74c05805d00d601b405b802d00a2034c24589dd00de1d7c3b1876925ba208c440957f2b2a163c17382e9061219cc497898512be580c27784230bb206e44b3822d05b20aae16680dc845b4f349ac822d199e49b205bc06d207a17bc05b82ab080a0bb47b08ea7059e35cc01a816f1dfe3d3417486051afa4dbc79e84531ece3d4a176d03d0bde153417644058b7a3c9c01a82cf1ae63bc478e82e91afa03a478c87cd1ece1dfc6618f1e85db09a417582cf01a200d40b78b271e8d0bae16f93cd26b208b421642ab85b20b347938f610602037413482e914ca296408c8d9a816f15d4337854f0b1221dc43d8add266a02dc1668ef110663bfa05bc54f0b1221ec99a887d111e186c16f80b7113a0aac7a68f250c2e03ec24e8d5903450aae2a7858910f64cd443b92fd10663c7430b80fb08923c6c25d80d8816f3a9c41985bc80db15d42f782d305aa0b1c05b806d1bb23a54337854f05372b745f7406d8bde0a6c06e8f6101ca0ba42a6861d01ba21dc43d87c7266a0abc155806d0bfa15dc1898eed06ca0934a1c80211ab10a6e2ba81f7054217bc337854f0b1221dc43d92fd15ba4cd477f8ef5071e165cac8956b0b6a100430f8c12816f00b402880d313ba034406e829b00dd01ae14f8233098e01fc0ec805d301656e4150806b1eba034c05b926905a60b1c84891e11b160a6e07282e9176102de05b9091059a0c044978119199d02de016816f1b161d943b1877d0ede33fa035c29f0466131c03f81d900ba56e481e806b016e3c8c134829b27b21f9a14dc2d9059a3d7c1808b6f1df902de16982d5058e3a947af8efd006a03943008e4d05d23d4415787c90f4a351440d8f3a80d7131c14f823300fe076402e980b054217bc016805101a6247c497806b0ebe1d8c96e92fd0ede02dc16982c7028a206c14d946b1a8a0ba48eb429ba0ee474c0fdc0e505d22bf205bc26901a600b481e83fb249e01ecb998097097605a4281405dab720174a1d916b1da6034c016980b054217bc4978269229e0b4c0a291610982206c8ae405db01656e402e80b70a9a08442f781fb1dae00b40698e5922be0a842f7943b00024e543b483d111025cd48b341fba07a0b5416782d9060207ec0698ecb2796229a0fdc2a1125e09a476580010a9a17bc01680d31cb21d8c3b493351102162c29185b9028a09a47b39146816f45b476a82d5059e0b6401680d322a244bc81d816f01ca573202ec5ef0cde017476a80d30c4901762a7866f0bde163c43b887f10fa21ec3e392fd0ece223c99a883326723b2c62882d3058e3a447638ecd006a07ec072860105360e3c03d95910c520bb41758747016e101420186b30d62017446341d980fe08cc15085ef03b2135416c8e6508421e5429591411d921d548a14795a46248bc788875584d21adc06989448a5714ac919848b1e2914ae2a789dd0c3a3c4c43d9335106513562f7823303b2131c14f829700fe107c01a8fc70eaa1e54156855513fa108416384d5227e)))) (q (q (ReplayFast.packedGroup 6 0x3c447878f090ae601ec201820d0f2e201c97e83af07ca11e425d84bd2bca3c2a1f4c84d006e158c27d83d107da0fa47af8f3f1e8e204476b84e917be2072274cf470ac613ec1e88fef2dba3bb4ad78c83011235821f4c0370aba4d143cb879d25fa223c3718f3b1e723cd4337807b28d2148c29283e9199a13a431446e3806e15749a2879725fa201c3718f451eae01ec20183e707ca148c25d84bd075e3d2c23c95e4909b0fc42b18e8d1ce639ec741855d109a13ec74483d10cde3a0420192e70dc521361f88e8d1ce639ec95f83ed1d0e39c42388e890aba4d143ce888f0cde333429294688dcb53e43728a7d0451202e04e880a907b1a5c5534833a8ea111c16e46098306018c11a46078c8214fc304860d1bed12666b986410c0e126237ac69f0de920867578eff1cf220c477a41cd9e42453493281cd21cd1f9e0f281e9127d1f6675a82651e611f3669f85bc8f932eb422e8f8c8f63432c72291e68f4b37f420f47a39cd640823cacd610226059a3c0c0530e951df61688eee8e9f0d64b8140c7977a53e41d684b70bc6007c06387aa863308dc18c44098e9e10245de474f885210742048988885302741d684292e11031e0639773287910a62148a35080b04641ae8405303910a6608874f09e6139c60c842918151d3e0a1878118222efc2048c170efa1d3a3c0c34f1afe30623a7c09d1352024c608950f16b6077c6398cab0362052c60586ab0e9e301c26f86451a1e12949f5477d8f0a218c04e89a903be0eb45df8409182e343c27b8c06881312dc32984088e9f02743a783ac8853361c27e869f1b0602744d494f908322efc5f28ca3085256223aacc310fd91d3e27b8bbe8e934aec7b6472f99d6337a38ad1b120191c4e623946101ca3bda379c487078d087603d83e707ca148c25e821d1d9d1bc62ba8dd4879b328c1e646b389d6024c4dc46259cde2c52280c7391a810cbe698833f0a02172c197414182320502084c109196a3fa2234c1f32b8d0ece1c38720870321ac9194109996a23f201ec7a12a3200f43c08105001a042423484731a921da41c083b300e23d521d9c0711d7a0b3c77c43818f42546401e8781020a037c006810908ba35243b48625076600f40388ec11d761544ad18d5508f20e0475b43b38ed21e04084803d1a920414006862501be117416786b32b46355423c80711dfa0ecc77946b380e23bda312c45d08e600f406e862500e23d3a312c03d088e11e424380711ebe3cfc1d9c551070315cc1d988070ff63222179c119279d09be57f809d12be297c3128b25052e0bcc506809304dd0bce3128b2505e60a5c11a955d0702027408c8e0526f22fea179c38116120dac5c8872f14be1894592809d12be079c108903d05e6024c50681192cd23574c0e8357028a047c09484e109fe2cec24f8fb30a362e2c5bf886102a64072358c3ed00b90e061798a5f013a257c0f386b1070228943fa8869011a024c50681191aba0514270849f22a91ac652f809d12be1ac41b18a0d01260bca358ca5f013a257c179808d0126283408c871485e71894592829704df02744af841904de1ac411a95bd2aba0e9c1798c1316362fea358c09d12be09bc20c81e714be081481e84c7042601740b185ad0b9617e42fb83ed070240fc6e6973f17222dfc33a866f2e9a402a339c0ff0289189604e895f083a2bfa30fc14f19c9176652e970b1535175e9bb82e489c74e3c133952889971d04b9644b18ab25b32039c073087d125e143955c890758aca59443f89621a1a1e4d4f91e550f1e1e383c90a725cf21cbc4b3088d058e7ea81631eee0b6416690151f860e5c803881b1fe608cc7d282e9152a100c7fc41639faa03fc2418fc3087e401c1cb81632029120e1679015072e401c21fc2331d123e9401780510d020f447fc80712e863fca0b1cf7701ca08cc7448fa500a20ba457e875f02c50e5e24f8145059a3f0c7ea82331d1227fc7d2416385b24c947bb415ba6aa36ca0a1cabb154a02744a08143155a079c2508163158654bc430886d10a61fdc1cb81d1090629c421f8e25156a2a0427f849702b5120e1cb8a6703a10e5e552809d1282079c0a18aad0942058c561952f10da1fdc47388e5072e366455a8a810bae29c42ec829882c7027454c86f729f2138c0e88397156a13f46c38ca302c610a61d3845307ed0e5e55284f1013a2a644a0841902862ab425081e702a210a4560865314c6049c1ca8397107a21849ed442982a2050c556842909e2128447586451b8e4f244328861075621043dd885329ae120c265884d14ae06dc3d88c5e89c7027454c86f702862ab455284a11282079c0f584e328a23eb42808ab529ae033421483ab18b64f2494f84b71581056e5f58ac1157604645528143155a067c6838a7102b6371c55a449786ba17640e844098e8207cc1498a2882872aec0a18aa5092e0744278861f0c4a2a043398ac1094e102481c8a632c4e29c2339c4b50e9d18966bf81428c3f13c40a1865d0ca2298c56084091afe2a02204c3090811125e04e81430e923eb20a1caa51586050c0e88ca1092e2b04253861e892f04bc04e84971531187e259936710da1fdc6cc93531501050e0f58119013a04bc0a184b30ded138e27784e31586514455a45d991ce2394be8835114e1102620485d9155a128455245d98812176456084a71549) (q (ReplayFast.packedGroup 6 0x430c84e85352f0e5334124847b1a965b74aa590bf0802100c25d90bb2a2a0cb480d8495218211bc33a8d5e88f7154486190bd102a4bf440487fb073e4bbc5c2802b092a42ec22a80f1217d092621181c71f020fc485c8561097e427485e824925fa1fec6bb8eae84935b74200840303ea42ea0e3c1c707da42e464e87fd0e9a1fec97e8551217a158421190b52c1e12fc67b909d21825b7462484010806425c85d83dd2e55071e0e3901b011a108c1fb8f2d049234420e3ceaf0846034c0008769100a35dc0e390b882eb1b7436f90c302ea42da211c5cb08f63e0425883ed218642f42118eae896311ec7c085f90bee42d485c8551193a1ff43a685ef0b1e162c337856f01ba308430a447b8bf217dc2e585ef07e202f41f990b9217a430c23d8b850ff64bf4757808f006628c4705909d0ade352c30a8c3f217d11ee2368e2101b9108e069807b0f5242ec21187630001108e069802d054217bc411876f084a108c38c8515080213c427990c107a2394a0e3c563097e42741f883ed1f02430c0698ab1038d07f60fe8565262a37c42e743d3828e04f41248f2d0d0d09260a381c329f209242b3863529ee0b64089813d008e01cc1ed8235272e0dd4a0194ab278a318a124c147027a1a1a0a3c4b1183e12d40758047096212dca7c8687197a159ca3b82d717d60f4c23d809d29f2051c985972713ce022c12482a287a712c425b868705b20f4c9ff93f907ca0f6a25ac4b1096e4f7a258c4b1008e012402281451c0a167425a8a75149e10522cec0730e2e1c242c8856707f637c46f944b187a64ffc1d4868128b214b434384b50b220274a88870d04690f4e25883d305a22b82258c3d3008e0b34077809d29f213ec67792bb096a544452794f287a7381409f812b028a12d425b809d2b3a5442192c55d096101ce1e984b70d0e32f42b3859d05a20fb41ed93df0f560b6425b94f9046a500c622827f025e0c94039459d983e0f4e1e986871e5a05121e9c4b507a6167470281cf0b223944a2c459d89f63cb429685910fc90f4e1f68681013a53e4a88873f0bc25d549ae82a719c6176ca2c85672daa004c1e941cf8f561f940e78e04837b053c0de459b979212e4012451f8c8e21ca274c4e91d3a00b47b844e9805e00d474044cd8e6a1b345414063827604f465f8063258110ce04283eb813a52721f4c5630c823dd468840f181e218c49d743e5846a0a542c09403082608c214ec29d08110f8608c8326878f0a14118429580ce0f6a11fc09d0b7d0876b9584132d01081e149836484035cbc118416d85ce0c2a0b5c54d2645043604680d31bdd0166315867514d9015e6f585611b790056002820c80230fb41f8884d07d24afc0088057002a15749a2879f00b20434771825902d5043695f855d268a1e5c97e83d102da080412c8ee702e211c40868d391dca49f476c4201939a05c477396dd080207d6b95823482db3a8c74996dd0b3e100463680d11d4105ae7a18e9f08e2508202cc3f107d24afc008884d00ae00542ae93450f321d343ce888f07a20fb402c972b01a22ecc219816b1e163b3cb398f4a82d717fc0b5810d09d2107a0b5cf0f199a3d5a068c3d10de501662d2809d07da158c66c823e802b0f441f68f5b01a23d1c0b8810d00f6081c7a78259090e3bb4b7f83c719060054288405780220fc41f492bf109a0fb42b180571eb63cfc0688fef1e8e05c408687af0a3e3d3c79382591dda08042d28b232aea3d7c2a98573205e20442f78ed70b9e0a3423a86d9092226d202bc01107e20fa495f884d07da015c02c8f4308e23a7a02ccbb30aba4d143cb92fd0f8e01ec02c84711e72167420196dd07ce0f9477385930976232cafc83131c323bea02cc07b176615749a2879725fa3a7420183e5097657e4170405787e20fa495f80110aba4d143cb92fd109a0fb414a843300f6015c7518ea11d3a12f4331405780f60e3c2ae93450f3e1dfc3cb92fd25ba07d40b5821d1e1e31e479c8f490806039c98d83e107d60f9c3a3805702da1994335859b00b2319210ec55d02e204346238e030e263cdc006826304b2100c78e8ee5211209d413f821c88673d0c74f8bb91e810a561f883e9257e00442ae93450f3e21341f682951e863a7c0b88d391c063bd412c95f91dc650c42d288cb19d50a5695f855d268a1e5c97e92dd00f60a54266859d0866107c74884030f5e51346a296dd0b7a09d41748e9321123a522ced2fd25ba3c3c76884031a8a0f9417484bb2bf23bea266cf391d3a05c41038d3904c609647798f191dc20c7c675429580f615742668f391d3a05c41038d3904c609647798f19052a3b82266c07b084e4afc2ae93450f3a223c3cf877f0f2e4bf43148f0f18f23a8c0b5840307ce0f94294859b0b3a133431687eb0cca19ac439462980f64afc2ae93450f3a223c3cb92fd0866107c20183e70a5213a66668ea4886701ec95f855d268a1e7c42e87710efe1e5c97e81711cc60b84afc84bb2b8100461f4884d07da3ae47478ec51d7e01ec0868ebb1d820fb475f8e8f08e23ae42a78eb10cde10cc75b8573002256fc2c644339b6a08d2008c5730806004421943e9909a0fb42b184fb07a20fa47588ec11d6e3ae47628ebf0cde153c2b9807b0806163443b880725fa0ebc1f28479097612f4af28eba87d3158c27d83d1109a0fb401b83e91e0e) (ReplayFast.packedGroup 6 0x23bc1bf942727fa1fb43f780930f6a580c4b1896d04da107c323817110de0c5c8de414b8e1253e41ed85791b6e03241e441158ac653e4372854119f614ac1e880c985a60512060c3ed07e205d406585c5022a07f42b1820507da0fc4060814b02e60b640644173893e2a644cf83ad29f216b40d1891d02e603245ff8d7f12ee595447786b927fa509c04996028297127c4cf8a99075a08142e294f90b5a0cec16382d309220d8c1af83592daa24744bb965511de4f349fe9427283a09247ed40c181960eb42e2811503fa158c1f683f129f20f6c53e823302960b1c1698dd72f6a03041ef414b933e53241808e490d710456065819d01961714a7c85632f3a04541f681cf05ba0cec36786d909220d8c1af9657153a56c40ff83db081e03fc1d68a99133e24744bb965511de0dfc3fa878b13b635840a5817b049205da0ffc3d107c9073e06585c529f2158c08a83a701de51dc0e783db046a1604a0195dd0e35073e06585c529f2158cbce82c90191045606585c507da53e42b1825d1c0a0674bce8114833b095411a4115a9f21eac1d681150b8a032436786d91bae07fcb2b8be916420a441128fea822b17141ed823514fa1604aee83de8033183400c8cfb1c0e0f040e740cb820e5444b68868104ba0fb408a83f10ac6583c18e84bf0dee529c0658a1b0596290a08ac3ed0ac6583c08383f12da206743d59510820f041c1f883ed0ac6583c08a8175ae9a05d208ac11507e20fb42b184bf075a268454c891d019613d452181c385960b5c12e411587da045416c82cd05a60eb44d08a99123a0d3c27a823306e5045608a946d1a2104561d689a1123a13d454c834f040a0fc41f68563097e5e1c18e83a729f20454570899f2802499c1c19828822b0eb427a8a99069e16b4477897728aa289439594270fde024c4508d51133e10fc3439501093e4ff44dc41078ac612fcbc383f107da041c08c81a3033a0d744e741078ac6583c1d383f107da53e408380cb153251dc08a83cc820f3a6468840cb8ac60c741f68107286e0fc425f85cf2c1e53e40e187ab196e032c8d3819c838754443b5889b28023a644cf410787da158c18e960f020e05e4a538a2c820f158cbc384bf07da0fc41968409299a583c44d8a43020e5bfc22889e30759041e2b183a72a22104c3d581cb0386276c11a8107180911461f883ed0ac6583cb7f84512e9a31641ef4451a8022b844cf4409a9f2011c07794fd075a268448e82c909ea290a196c3f107da158c25f9787063a53e412e832d008e102400883d101e21a1c26b817911364014474867108a236ba008c25d07da027419683f108120b7422a82a71a1a116c236801111360a7cc0f817880230fb405f92b52522448433a8e3500224ab2236c66f08da5354549446d853e607c0bc871488b73434236845b180111b65178a4688b734346099347067616b41ed849f053e607c477845b0d26133a22dd3d528ae2e8222ac25d07da027429883ad13422a6448e84f5113650041e9899e8813158c12e804707da53e419683f10812115416e83db1cca116c905917d242a48a47278f0e88b705e4c0f8859070a0a7c149831d2f0e38a426b84892a0111561e88235052a1604acb817921aa48b47e9917d0d163c3a204c56304ba0cb416e85a5097e55d466c8409046a0a5c211cc45280510266418d6107b50cb6b68825c83ff0a8c0ff823484bb0b8412e832d2dea307c688432d84ba0cb4b7a84b707d10ec62018f0887373f2c1ab9380865b53e42e185cb27ee0fa212ec32d04ba17dc2fc82db1ada0fb436f82350762326c346833b07e2186c14f85f7081e0a840f0c5ad30022edc29e81e103ca07a46ae8924865b0b6c36f825d0bf217dc61094f90b864fdcbaf425d8ac60b6c36f8deb2c1e344464d81448493247466a86b2838f0b7479682da818f031c8624175a7be1eaa063d0b50846031c2e285cd013a53e40ba81c72f3a037416e85390cde1b64367899f0c72381a0e3c0c7084642d4a7c892302ea037416e866f133e104c1af82a282eb071c85c83f11f02031c2118fa30dbe05d485b81d1123a097420996132139071e063867d218617342e2855129f2071c12485490c1642fc22a839b11221fec84e92fd1a9642f2124c0c7038e1b4c36489bd212e268c75741c7a9f21544063867d218617342e286af216a037416e866f08da1b64367839b10021ff4447874d0c4e26fc4de9673212d031e12480c7216a071c06e866f2da242e419683f31f0232743fe874d2ce6425c10e952121750cb606381c704925b4485c80dd216a19bc861846d178222545e181c5177a360c5dd4249838e0b82063c423299a5e1c29a81c7065a42e42b1960f05c20fb486183f10ac6027485a80dd0cde108c063846308ae430485f83d12e9a4ee469e899e818f42f4861809d216a037433784230852092485f9305097a2694606841d018d0cb60e3846f21860b842119787065a3e0404e90b501ba19bc20482dd032e20f41cc846708b6430485f951b07ad102617080dd013a108c21f93b9217e116c2049709075911be0e380dd08da42d4211866f013a11bc25b8dae88df02743438dae865b03742a790b50cde0fcc861846d170a200444782e1065a207c85f432da16a03743378423049302749dc84f7087e2f9a0e3c423216a15840e38f8107e20fcc25f90b9217a))) (q (ReplayFast.packedGroup 6 0xcb6008935c862f570cad187a4860b00449b840e1809e03843a34301a9f25624a1b80ba8317062c30442ed80220172175c4012c650a9e13f955a853711cc7224291829e1a541a384f50e52128428d81af092621944308863012621043f18785063636cc152845f27fe192c52d425d8d2a354a117d2d5059a04d20f0c213059a5ed209cd2d5058e04d2051c08f013a028c4e88974811f032c59a808f0542028cc0085df0fc9023e0658139011e0a8459c80a316f625d45bb8e690bbe4d744f68b7d2cd228240f08aaf03da2dd4a758671158d07b6a08885127bd0786150822e8147028c04e833e8147032c096809d1672023c14b95b92876511c10a82a52cd20784b58825d0146263c5a48a1d15162b5c0f6942881475ac4a5f87ed0fc60a444b4894b1236028c49a4291ad62023c20c829103a22a1c53488290bbe27b45484291a97e1fbc45087ed0f761fd4434829113ca23ac2564291811e232405886fb0ba209dc4f68239169e27ec27986c126cd0976b588bd5169a264c5478adb144252fc0f6c0b10ea90786065808f2b725d42065c09d272a032c0f08ab9083a1064b59895d011e388a0f0c1ed1572032c0f0840d1b321fd43c5834d013a4e5427993d1093e5dfc049867302fd0786065811903d62ae42258307303a138419d93d1093e54145e440cb83c22b2c065829716f108bea6e8a768453023c9b88e6883c32ddc04e80cb16f2023c13a8e6900ba56dc68641c386c660ca065c09d272a10745bb40c18ac2004436f8125299a361205ec0c1017a004436f85c5013a53e43648e4905460e4c2e286df29f21b4c25c8c7d0d9237440088e4928f25a9c78082a30506182c4e7823481830f5c008809d018102f61ed801114ea004404e822880230044047c0bd0542023c065802529f2170c9fb94bd03c218942e485f90bee070a065c5c9011e53e42e193f70bf217dc06594b1179107861508309022b0a7cc0040bd819617dc20a93df011f0a7c11781e1093e032c68683f3017a02342e582a10b5a023c14b821525862edc08a8b39300209240f294290fda1fbc3dd87b504e2496c20c8b05175e2b4ca188239168d09264c789872836252a117c49f045e0a7c18385cb01960a842d684e109fe34346b192c3176e600408a8d370d260baca2b422f845e032c2e582a10b5a09242708d0d06f24b0c5db834f053e600447794570d1a327a124c1e107ed08be2e185c929f231f498a84b883c3172427d85f70bf207845f4868104b9078630a85f9053e172427d83ed07e20784024970083c3172c15080cb1a1a04541f683f10b86172411a825d137a1a340f0861b05ca40c41919337073507f62ba829a839f046426241c3966a4c420cec0672c65045608a8bb682eb12cca0140cb8022032ca1a808f019650d451c40cb81962c4208acf732585032e2e4819c8023004426382970bf217dc2e185c929f2023c1eb95bd0b024c42031cfe5249e3c8c3d49246802353e42e185c900224c549b6401180220a7c0314011874e0fc41f685cb0b86172415094310bee17e41f485470c2a045414b83d128b605cc00882330cb234cc2c1401187a250c4a7c80cb002256341828397045d018e08a83d107da172c14b817302f2070c031842d28b63c84931924d248a393c8c3417387e20fb418340638386172c0bc83e9052e17e42fb811507a234341d383f107da170c2e482a129f2317425989b502ea08d464782dd00c6290c0b985d9305e106449741758b960fa414b85f90bee04541e883f107da170c2e482a129f208ccbf8870f1bee0b340b9826f17c22ecc0ba80d3304d070e08a82a1019504561d383f10b861724a7c8115039e070c1ed85c329f24fdc1f883ed0b96172414b85f70bf20a7c1f48c9f2cae374431c8e332e9608d4180938b090607f20e7c1c307b60e9c1f685c929f2135c1dd860f2cb5070ea7c83ed0b920a5c0e794310d4628540e141cf874e1724a7c85cb07e2170c08a8711053e4fdc3828dcd07da073caa0830103fb05e41b2842d06e5073e2e494f90b960fc41d385c3022a1c44382829f27ee373414b83ed1176070cb3e9765060205e41b9861113aa1274253968883870f6c1df94f907e205140459772833b16042fb85f9052e0f2a0b9c1731e1d052e1d88f068197006414f801907a234340a582d505da127c15386b107e2032c19d8365286205e40ce8f571d0e3ce47a18f0f0cde100cbe0939b27a22e1a0cec01907a2052c2b185c305aa0a9c3588c5d05a60fc4065833b02e609bc0bac01907a20bb42b185c3054e1ac424f83f10bde53e40ba80d3046617dc2fc8d2117c105d60008763104610949e896f7130505ce90592150f523f4a0a5c3f10032032c2b183ed0b86052c1e881c3054e17dc2fc829f052e08d4183836518ba12cc0b98c9f137a4f5c32f801b17d256bc0084173acfa0c8c008414b846a00642b183a70b860fc4a7c81158bf217dc14a83db0b020a5c2a4823117d2204cba596ec8197172c00cc0c1019618cc20985c529f2158c34096d104ba0064bce82e50aee5aa2060c0c10a620f4408a80c10a6208d41da8fc507c9030608a80c10e221c2438b8235050e38a208ac0c1019617141f6856303fa04540a581731bda18dc7b68d7f054505ce24f899f15320eb410285d129f216b419d82c705a60d8c1af83592daa24744bb96550f72) (q (ReplayFast.packedGroup 6 0x8d40e38365056655746869800838f00441508b4521963c34bf1402b80220a5c02e830b26ba0cbc0e3802a865f08a414f811505420d94260802b8022017408a83b5053e023c2f782352d020cfc1f490cd00560cba1f4cbad1d6235a4867433fa1ae2eb4900402b80220a842f785532b7622043d0820d2ada00ac2df88d6865f004415089df1e1a47e2185c229053e04541858365076a023c15094dd00225a9411a8f832e2e0cfc72e831f0f2e3f3cb4088070eae3f32185c229053e045415094dd287e0ed40478fc8822b08a414f82a112ea2df41da8b7b011e00445bb8a7700ba0454315833b06150456114829f16fa04541508975065e2ddc00895b90bbe0ed45bd808f29f2458c0548d4d160e4c845b9411585420452197c1e716ed0c2e37c8b7284530a7c150873b04522dda148c0112b71038e5e980e3085202741488a6702320cbc5a58bdb09de0c2c5bc834127a2127c25093df272233e45e3430bae0e038a148cbd3013a26440f380e30852287c18583e9178e35fc6ed8bdb05222d2a1f4c7410d110c2e5e98429143e13c404e899103ce2de439b951106164f441bf849f09421fd45e387eb29f2038c63193df084e16242f18bdb25a61e345e6430bad062de2071c42917b2073c50f80e316f22f4c25393fd0285038e2148bd9039e287c5e988eb10ce1dd443188a10f0a21843dd81e309e2129c47888f3013a26446bf8bdb0c4632c45a58dbb162e191c9878293151a347456c834f061602c4b3d86c502fe038c0a688d10df61654347854d0206527c464430b97b6287c1a7830a87cb17cc78843cb8e72538444a85aa855b0ab47ec430b97a6287c6b78bda848b16c49b1421f9fae17cc7ea420b8be631d20fdc69d0d520d920fbcfe11796497a0ebc91b083a287a0cfceb321ce03c486e90e508c200cc28a8849219619d400c40f183ee006410590e701e2075c00c854d1e5a16f40fd90e3033e439475985f30a2a10dc86f92a71d6600bc00c88ff2131075e00c80f1033e43940eb820b8be607ec078819f1d660fbc7c2907321c2122cb8d9099254e437a0fdc0f1033e439475981fb0b7a3cb493881d7013a01cc1f790731325075e87685ad03ae439a0fdc0f103f603fc17241fb8ace516400b8cc103f6439c27e80731ae507ee2b3878f1f0a03fc0cf90e509c211940b881a31431075e3768d8881e303c400c854d033e439475990730be6432cb6c973481e300642f9819f07b601142d690e529f20fbc87383a503ae07ec2148465089a16f407890e283f743840cf90e521ce14541ed804529f24d74b3b81fb01e2438c26b844d281103c630580f083f72ccc9c884dd02f1075e0cf90e521ce14542d690ed0dda118c35a8c14833f3acc0cf8f8507e20fbc87590e703ae0f440fd801883af067c7c283ef21ce075c2de875121da11c41f890eb0d6a16dc5e141d7833e3e141f790e707e243ac0228eb3003207ec0eb83d11ece438c87685b708ae14220fdc5f30a9a438486f944b048a1d5a0cfc19f03ef0f7c875419f80323acc24590990be615340469073005a4384b8d8d0b21be5b7c2c083d1286a019cb95827f091a2f14301823082af02744954063a86216a450a94aa80330274088806324d200640ab4063833e018c11a419f82ae04447918063013a07dc0fd93dd1e1a021413f83ef049a0f2c0cf82a283f7055c79181f7008a044404e81fb010a09fc2df82f307de0a8c0cf824c83f7018c87485591e4600c4105879b266a1e7c3b3879723124bf4791924f2dba4cf420d800083ef018c8748fe50e86240a0abc06302ad0446031811102af0f9491d411182223c8c031801124d217bc874829702ae46249ee97de82af004493485ef21d2027492785971aea29b42ee8f0c822300449348f230222165c9274111813a0044934806321d215642f780311aea4f745368f0d2f7e0214681967702d24d14baa852f0f360fbc99a92630b6a1ad493582d11ae616f4964925680c70bb40ab856b022207dc0fd84fb07a2018a0fdc1f705b249ac16691c91e4608cc8a791f313fe49720fbcf230466453c0888fe501a647cc2de8d8b0ebe201c0fd91c9059e49ac1f49257028a055c40d84472892491a088c1571e460274119914f00a247cc08885bd005e07dc151841307de01c41d692630ebe11c4206926a83ef055c04e8111009253e44f78f23013a08cc8a7805103ee493c08885bd005e586c3ff807700e20ddc1c78f2323e600bc3af87650e8e1f7407380e50616495c8e482e70d59055e119843f24d23c8c91d809d043e3f9408885bd02ae0fcc931421fa29e01448f980d308625cc428e855b0ebe49ac96e821f05d20b3c8e4443fa47608cc791855716c6453a206c09d022216f41678233239207ec8a743e9881a0fa4791440d813a156c2aa923b24d21026008801887d3117c07383e92bf648ea1f4c3e907be49a21f4c61b07d200bc22f80e70bfe042c3bc877f1146234c931868107de493c1e88fe515ca491a1f4d4c912210f965d690e887bf00441e6c09d00310f2e3a182f3813a0bca0c1c04103050f2625d973287832e244c2841917450efe53f8a83264229ea0e1c01103850eee00892032e3e40f4b0343b58e7e53e4008980e8763260c5fa8ba0873743147e1826723c10dce1b9824e872f07cc423439380225d521b9c88706c90cfe00882ed2dc1) (ReplayFast.packedGroup 6 0x19cea7c94988cd753e48ca4665a9f231f2331c09d1c951966a7c98168c6753e4afe4631a9f232ea316d4f918e118a604e892e8c4f53e47034625813a4e6a05dc09d0175185604e8bfa8c1f02744d042ef813a0bba304c09d12390eb604e83ac8c0753e4aff45ffa9f237422fcd4f92b2d17de04e8cdc8bc702743ff45e1813a586a2efd4f92609176e04e8cce8bb30274a5245d7813a23ba2e8c09d1919172ea7c86a28b93027444b4155a9f205522e1c09d2e1116fea7c92f48b5353e496b45a5a9f235322ced4f92581165604e936a8b1302746844587813a53122bcc09d133d156ea7c869a815702740554551813a251a2a4c09d11b5151e04e88d88a83027446a453d813a237a29ac09d11b900a6a7c80288a6302744a2452f813a24ca295c09d1285148604e896e8a3b02744b8451b813a25b228cc09d1261144e04e89728a1302744b444e5813a254a271c09d1229133e04e892c898f02744ad44c5813a252225ac09d12a912c604e8998895f02744ce44a3813a253224ac09d1335124e04e89c2892302744ba448d813a2652244c09d1269120e04e898c88f702744a5446f813a263a236c09d1361119604e89ac88b702744d54455813a25e2228c09d12d5113604e84a2887f02744d94437813a2702218c09d1301109e04e893c881b02744d34409813a2542201c09d12b10fa604e893a87cf02744b243bb813a272a1d7c09d12310e0604e892686f3027448b4353813a24a219fc09d12490ce604e89c6865f02744e44329813a255a187c09d12f50c2e04e897e855f02744c142a3813a2482150c09d1389092604e89b6845302744c241fd813a26ea0f6c09d137106f604e897c833f0e0486d418b86a64b1c6f1411186d206f207dc19f003201647f140e98b62054202dc05b1e2e006407480fb02223acc1198ecb247e31d416c982c80b70924781801901d203ec77881111d66153402d8f270cde08cc0fe8eca80b7016c07480191e063c7c33a858f11021f8407d8ef102223acc1198ecb05d20c3a0a8c02b01c5016e00c81111d66012478180fb1de23d9c78c8c6710ee4b740f682e900b60ca2074c0190be63c941ef80fb1de200642f98f251e06044475982331d960ba42ba81510b7a159407285ef29f23c5c2a8982d1baa48fc1cf86611bd61fec96e87c71a8a0abc0748f190bfa3c747998d7282a303ec0888eb3003208cc16c923e81f7044475982cd02223acc0a88f25059e3c9c78180190cde062c2f9854d0b7a08a42c3887710fa201c447889d1e3a185c07d814510363c649d78479075e100c78d42299e060064337854d0a4a15cc2ba8f191d965f3c43e888f113a551478e8db51e3d062e00c85f30b7a3c5cc1693730a4a32120a8c09d08123c5cc16801902a2102478b81111d661bc40f64151803204447598f030cde0b3c793407d82a2053403e879082a3165cb9983e702a2101c3c841119e06081404e801902220a841ef8f250be62c8478d8597103239f41f780451e1a3c842ee818b0451044608882a1975a3c5a088c11104930f7c792411180323b742cc85f3040a5cec6e9405997960f7c2a98f2501a6525c1ef8f2501a600dc02c83d124922b549284059811a08141ef82490ed22204449809d07b607dc11a80591642044415193272ab909261ef93391e4908a600c85bd007605243cc874d0f3e213c29087871e4e3c5c02280190b7a319c78c8f671e3e14542328675095d04462f7858f022107b61198eca83874e3c27193e2822b00ac0e182a1022a00449ae83ef01761cec1828db0838f00445714115802227b4a7c801125ea339a047c49f1c6d00ae176802a80bb154c2a690ea805701740f681c700220a5c1da802b06ee023c08a405d83da017401581c7069600449ae8297076a0ddc0478229003208d47818b45219655b4a96879723d65834403875723d108a6114805d038e07b4008829706ae54b40cc808d076a00ac1bb808f0e560d2c1bd87ef0f6a09cc13582352166235c86b86b521b60b2cb4089df1c9e4342114c1ed0332004414b83572a5a06340c9818502d20ed40158377011e017439581c706960dec3f687e30fe222b4adc935d29f22eb411a90b3083e0eec676804501423534ac48029288208a406f84ef206908a6a2084e50a2a2c4c71f8bce83db017401581c706960044adc82970d5e0ed41bb808f054208d410a81ed045218acb5297172ea6557459183790492024c7c18e351f9908a615093cf09da175a0f6c1c7046a08541da802b06ee023c02e872b06960dec3f887d3002256e49ae82970d5e0a84b708b450176114c6ff83652ea6381419c955d2c5a105415294bd2cba18920e3c297038e04640f585131c0a4bfc11a85df2aba10520e3c02b054224d402e872b076a0ddc0478faf0fea21a40e88a8b2eee4d9a08ac11903d637a411a96e129be556a02ec3b500560ddc04780110542017408a899515222f5c5118093176e1c8c9ae8bd103da166a08ac297076a00ac1bb808f29f2004415081151516287428c8bd5131e2b5c66580b10fda30c45a489ed25ea1d3a08ac73b076a00ac1bb808f00220a849a687f510d24dc4a5e837911d62eaa02ec1c3076a00ac1bb808f17ba2f5c9a6811903d61fc497f813f0fa608d458c811f042a0bd2015c29f14ee00ac1508115002208a414f83b5011e0a5c02e830b287e))))) (q (q (q (ReplayFast.packedGroup 6 0x57405e8359002e0d9c39a942b0fea1fb43c587e3018203e42e9841b0a36124c0f6846d0d32142a07cc36306b20cec2d68a2b16a612bc5f8814f01264c7c0bb9427054a03fc10296f4818350ac3fa8869002e004420b86090af21074258849509ce343a05ec01103a901a600883cd06763344049814f02ee03fc17082a50e5e4c7c88f40618e621cdc61a4017802e01a403080bd01820044a6697872a021c3c3828711112a143c32d82e3040d030600b806900c202f400897871bd6540205ec69f00220194bcd865b2716361a032c5cd0c6e1c3405e406180d2005c00880c101f204fc0b2806108260fdc2d7857706ba198c03285652ff2173a032c01701f20fdc1938011082653340f84061802253341e780130036019403083f71bba02aa0b2c01700d2030407c83d6827f03e41ea8011027e4e1418e413f81f24e1400894cd2c1e173ca5d83f7294e02ec1e740f980225e1c2b1831d2a010306034801106be16bc20980c107b6500c7328144818301a400880c1079a0f5a060c49f00d2004436f86d90b8a1734360835f0b5e104c37a835904a60d8c34f833b002e16b4a0195f50c720f4411a8e6519260f3c10282c70bc61104af580650182134c0ed81dd03aa18241d6869d0af20c5c39893fd284e024c3a140c18d3e136cb0b97c480d301a407c80c1087903e6034835f002e0044bc380f90b46540207cc011002e173c2b28235286a21643f34069802203e4034813f046a1b34a1a871502bf105453a413f8022528c2b28d292976173a034c0110b5e01a42e685c501f21b7c360869f002216bc00b82350e2a0894aa996ad09b503e6008801701f21bd409f823504461c5412a86e2827f005c07c80110b5e01a637a8d87135e07240e5815f13e201a207cc0112f0e03e4a5185650d66072c23a40f9802216bc11a8b21140e5754ac68deb09ae356ca3a82da81eb244c88a40c197d612e2011c2b70a760f8a00bc4ff09fa0044bc3802301f2111c9dc80f5002e528c9a780c10de636b41b240c180221594b0794cd07da015c1ee8164802f13f40089787004603e49dc8447003a008400b94cd05c2344411a979705b603041184023804613f40089787275e533415c8057279a18c42b2813e85730514011c4fd00225e1c9d7802305724e2c9cb84de8573008c27e811b09fe0044bc3838b275e53341f98d11040e166cb5684df0722202c051870f299211a41498cb8840f4e2c9c28630804713f408d84ff00225e1c1c583f307da015c09e82070972196c1b282d307ae0ae41dc84130cd61b14423802285730fb4205420789fa015c00894cd096e16440b2c7e514e904fe07c884b09fa0044bc384ff05c20b94162836507064bfa07cc84b09fa0044a6684ff002e008400e8673058615842b2870f24e6598c1b2838302260b84079813e818313f406084ff040d030627e80112f0e13fc0b2838b10960a641a882b9277203e406094a305c10e2e3558165275e4e1c26d433187160cc2400cbd7091b107424647ff80221b4c36c87390cb51ff633e8cda8fef500c1ed47eba64e281a3f4c01119411f9e0088a748fab535c53a41b98baa2f5c5a4872703711f1656b841d08f51bce22393b905bd19c6aeb913d2cd507d659e95f7256a19c4955419b9c2a07d43d58cb707861bcc0cd40578022015a3dcc44d00491ebe008960f0f551e8e0eb8a1c8ebb2744248468d940e1d0a33cc0f121b914f60a283d307b110be445841e87cf17e43468539085d0df61b680b10eb909861308e0510490986008826102263eca130c041008e0fe205ac2611f01015605a80550f5d02d624682a1077608a43988055116621141f387a30c8e0cec05a849f0966398433c824908ca115c32540b585420eec05a83e70f460092090c46b06f901561f387a306761fdc02a822910ae0a8205ac4a708c90156150835d02ae14c41a88513029e0f9c3d183bb0faa04840f987e90f8a0cec14f8293065e131c42382391a3637ec02a84651db64fb4081853d0a6a0a4c26380b52a451e8e1dd830904521e8c3d7c3bb06ba055c43682a111d611923d1c3510a260d740ab814f053e0cbc298833b0f460a4c26347a38fd21f1411c96971bf514ee0f2833e8983407c29d87a2813b027426043cba9f20f2a0ebc09d03ad060e04e8182878302741e043b1813a0ec23d2c09d1cad0786a7c81e0820f02740834791813a2ff23c6c09d2f810c0604e83008ef3027468f40c1a9f203023bac09d0fcd1daea7c96aa8caf53e432b4469a9f211a23b2c09d2d29135604e84d48eab53e4637467f813a19fa3a3d4f91b6d15de04e85768e870274b01473f813a2a22181d4f906051caea7c88aa8e530274a294723813a3c321f1c09d07c51ae604e86b88e3b02747974697813a1a5a38dc09d192d0cc604e8330857b53e415e40cf813a033a2bed4f90af91c6604e8e408e2b02747804713813a1c72386d4f91e650576a7c815c8df7027460946f9a9f2361237bd4f929ed15a6a7c85688de753e48d346f1a9f23822372c09d0ed51b8ea7c880e8dbb0274b1d46cd813a276a362d4f92ee51b06a7c979c8447027411146b3813a273a23ad4f908e91ac604e94008d5b027467946a9813a2582351c09d15251a7604e89768d3753e47ef4693a9f25ed2161d4f905851a36a7c92da8d170274bc8428b813a0a2a344c09d126d) (q (ReplayFast.packedGroup 6 0x440718801069e009c0e2806500ae127c00985ad083a078c9e886c3017a32b2047c0170022038c4008027038a019403a8057093e004c2d6867f011e10740eb872927fa078c36180bd8922188c265880a811f2874049846e80eb004c03284b30fd101a61c2872080cb004c09780170026019403483bd028a1b1403a808f07e2022a047c3dd00c901d60089385097d01a61ed80658026019424d8717081e1f9a032c0652e5608cc03a955d092e01a203ac0110fd501a64e987aa80cb005c0089787299a08d4a51856500d201942d74069a6a6004a032c9390d65009e00b8011004e0d5c0ac85170ac21594b3840278022009c2d7835d00ca0fccb1440658022009c2d7835d3039009e149802709fe0fcc1f6801700225e1c00980651d3601a4a5185650d6501a6b3f8011299a5e1cac6856100ae1904b0785cf0ca204cc1ee819a80cb004c008967f004e104c1f680172f0e06440cb806500d20a040928e3105c101a601383ed0826065c03283f3002601a43e8869a80d3009c0cb83ed082601944e9818880cb004400b8013294615941198211058e583c07e8a750dfe0f5a013c0130282005c0328027050a0a1c009806900ea159407c87e7082a0f0c0aa8cf880eb005c00887af14e901a61f8830680cb004425f85631731009e00b8011194a1c5c384813e802f19f401386cf2c5200440138711002635fc35085c50b9a262c33285af002e1b3cb31855b044a3594108867d07522aa43c88d24804f171400985cd0cca00446bf85af002e262c33e80270e721b6403280750ffe4e4cb14814527f258bc08d8c932bba0ef40d282dd15d201a404783cd1be9023e6bf80130b8a173433280110b5e009c36c806500ea1ffc33e96292c5e0ef40a2811b27f2324c0d2968d067a105c5a04069802209bc2bd96d31f92532434b406580ca009c2e280130b9a19940088d7f0b5e005c04780691926190c16680bd046901a62e6806509f600446bf85af0cfa089403440bd8db21ce42e280130b9a19940088d7f0b5e005c1128285017a0aa438480111afe16bc14280130b8a17343328739044a02f420a8c930db209fcb61801705ba03bc27d898b0cfa03041ba8aa101ea032c5ab40f584de15ec3d840c18b9a13ec06040bdae5651e4af0408f804e1b642e280130b9a19940088d7f0b5e005c0478233044a577416e408f80ca173427d867d00d308d457483f680cb009c36c87090b8a004c2e68665002235fc2d7801713160b7c17282110466019403497570c2e3fb41e2911680d3171400985cd0cca00446bf85af002e1b6416f898b0e120b9411982110e72019469280f70d0219f466f930d04de4e4cb14808e80cb00446bf85af09023292013c5c50026173433280111afe16bc00b867d0bfe1ba40088d7f0b5e17ac53a8d7f06c6008c1ac833b00221c542d785eb0b9a3db42e280130cca005c4c5867d0d82009c16982c90caa0f7c2bc83ad0d3a18240ea965506fe1fd43f688690f161f8c47580690e8607b42759172804f004c2598144802f1b4c36481b50e8d004e00b8173004e005c1ae97070026004403285652c1e533405e80f51c2a015c32d4017802e004c008806529460844013810707e211a2083c01701eb004c00880650aca583ca6680bd07ba385200bc013002201942b2960f299a173c05e8211002e385417b83d10156348a05ec0bd00ca004408383d6817b004453a801300ca00442b2960f081d004e03280112f0e004c03280bd00ae009c00884b70cb60d441ae811d064e03d208ec1f305c238146268e3081eb009c0098065017a015c00884b70cb60d7408380171a45030608d804a817b02f4009801708860194008810700ca005c0088d430a06113c214868702f207d46d5845a817b019400980270ac21904476823505265eaa009c0170886009c03280bd0ac219043a097070a0603049cb88ed046a0a4c9eb801301765c02060c06500ad02f60138065002e004405e84b90cc21d04b83829d1bb607cc281817908fa051c0608da50062395205ec0bd2da2051205ec0f51792019400b81cf0a0605e405e40f5804e019400b80112e0e0a742819032804f004401385ae817b113c07a402780ca004401394a30aca583c1198ca4804f00440138a75149e535a013c027017a104c25b87f6818303045d6911d1caa0e8489040c1a1e649fca72926e817b009c570806500225e1c01387490ac237ac64d84bf0d8e019400894cd020e550a013c027002202f4a1a87d4817b019400887452f0e533411a94a30a1e0304098865e804f104c0088065299a5e1c3a2802729fe281c2b184d8804f004403294cd2f0e1d1401380bd187a0474098865f027f143c11a411d80225e1c060823481f302a408e40c1802215941088e6d0d6502f6209801100ca5334bc3801b132e0f3c2b183d6804f019411a8011299a528c2b2821118d6173c013824680cb02f4032835f0022170a05ec065002239242e140658022019405e867d0b8a173406080f9002e00440a295e5079a113c1d640f98022196c25c40c18c761b02032cdeb00c902f6008833b06be0d8c0ae8023017a050c34e8017002201841bf87f510d21e2c060813f01f215e40fe843f094a34b209fc0110c1103e6655841917e5030600885ad148a10dc04983cd14ea509ca7f95268047175c01140bd86be004434e833b06c6) (ReplayFast.packedGroup 6 0x17bc0cb832d053e05c47fc820f10321e7c2c985990ee24684681807726863d120b8c1150082176407c409b802213841fa809b20fa0a7c2708011008e0cb41fd81150b2a03e204dc5590bde00ec6638dd318aa1e7c2c991a10ee260847fc81710136060e03b8d0282df17bc708933d0b72164cc1091a082cf00442f78f5d2fae3ba20a5cec104ce3a2209dc2ed046904be00882ed2a79038e25994fe81a3345c127406b94ea038c1ed806b01a2159c16882d9002608d4a018581188a04bc24c8b21050e04d63a3855b0b55038e16c823514ea12cca3a813b027a127c03580d10ace0b440238399075a15e408c861b0026044c16b80e30e7e0fbc627859d045633b435285df02cd038e08c860901fe004c2198cbf0b3a0fec2708477106a20e441d87bb10ca22c44758237042a09fc801872d026a590433b85f104f22b7c25a40d185b229d41ee83d702ea08d2035c1f114e900e602d801923e2499c2de981324a9007e01c8f0507be3c4c78880e31d62007c06880450295007e00f806b01c63ac401c8f0507be3c4c78889d902972f2c73d40d180d6038c75880391e0a0f7c7898f110be605bc20f814b0d5e5ee478a80d1103213b473d41818a9a31ea068c0391e0a0f7c0688f12829700e478283df1e2603440718eb100723c141ef8f131e2217cc2a685b5111a1e8440c93c1244e15fc73d8b511e2a3d9c78340e380723c141ef8f131e2217cc2a6801f02de3c3c16982c705aa107c7778f150c025ee4469889f266a16d4068c5971e1101ae01c8f0507be01ac46b8eb11e263b6c2cc8f110be6374a035cedb003e01ac169841e80d7007c0b780391e0a0f7c03597b901c501ae784801f00d60344071c2d51e29034601c8f0507be3c4c2cc855507ca16d2035c01f02de3c3c01c8f051106222497e888f2dba552c200814b097a3c2c068802505aa0b1c78a8f112ac23bba00fc16f1e1e00e478283df1e26016c35d8f09003e3c542aa80e3050201ac20f8edb08e218bc12f92e303023bbc25d95f91e15038e00f8f1500723c141ef8f131e12165c0b78f0f00b61aec7588ea904ca344c20f80e32ab2220c785800325fa0f2442a406b82de00e478283df003e1bb47878f1300b61aec140841f00d602142f0947f207a1444307401f80723c141ef8f131e12165c0b78f0f00b61aec788854d0be616d4442874d07f6007c20f8ea91d62060c76d85e1059e177413f8252830700e478283df1e2605bc787805b1e12007c20f8ea91d623c442a686bb062a0b3c777401f80723c141ef816f07f63c4c78885f30a9a3c24787805b0d763cb45748eb104ca007c76d83150ef9007ebdf81830286007c08a877880d7016c01c8f0507be3c4c0b780ff00d639ea0b7c0391e0a0f7c78983ef1cf63c442a685f304aa107c01a821b00b609a40b78b271e11086e78480391e0a0fbc73d83df1e26097416a821a84ab086c12a82d700b5095601c8f051e123c441f78e7b07be3c4c12a825d90623ac210dc0391e0a0fbc10d8eb11cf600e478283df04ba3c4a10dc21b05032ba414082d300b50a0673d80391e0a0f7c78982551e21086e10d803907de3c1210dc41f00723c141ef8f131e2a39ec01a82811e120e3c2cb807b1a0a016c1638eef00723c141ef8f130aaa08cc7648f11043615d4334428180723c141ef8f131d6209764188f08807300e40098f12807300e41cc828104ba2ba4758829b00b609941cc82a88537097457497e70b5a276476d88d7053900e61198399007109761cc80390466107c2d68f051d620974b8b829b0f0e3c5415b8f0e84bb3ac420f8f05057239ec12e85a085733ac4782841f057235c478742b99d623c1415b93891e290ade78485971e223c1415b8ae91d625f9c16b805b04ca31da15bc5ad00723c142ab841f191220143d082331d62365402d86e1055213b446b42a9956e3c1201ccec91e223c1411a803915d25bc410540399d923c4473d8f050072082a12ec0ff1cf63c1401c855708e611746e28f151e16182c1cf87fb100e4bf41548479090e3c1c3b0825d1d910aa622184bb01b23c2214ec59918ee3c42140ceb11cf62264782425d9e0a39ec11988991d610956134854d0be63c246dc88850e9a08cc129c61d1d91068e2a6802d04a609a42458d0b227101ae0d1806a84a708cc7e485ad084107260e48c1e848f0ebc5078419083a282c1308a10840f18ec343415fad2612dc015863b112a080c39c87212e5a193c10382d31c0a38540af42078c76004c342807329b659241e5820306b20a9c11a42038c76004c28041f187a632620e4c3d307b90476008811c820f072408341dd802231a20ebc29719e9073e1a3825c836b17bc26640ef88be03ba0d2c7fd10b506862599352833700443a7419182325432063c0c7218d05ce00885fa82cb5c44807415d80260fe20aac1df0eed04fe00883f882670d1c3fc4125867615f208ec5cb27e5041e38f81a081fb080c34940f993b237fa07ac343186103be2ae946081c7115c21c40c18cba1caa05ec1192081023e0c483fa80eb20dc23981c280cb0fbc3a886ec80af1c1c18240278cb2384a00bc36b0a3d004e00b80650966004a00bc02700221e8c047801101c6005c400872714ea009c0e2806500ea015c00985ad069e02f423781df0826510c2d78b4909963f441a8880b064e5c8205ec075002e))) (q (ReplayFast.packedGroup 6 0xec0088723002a016c63087791b361c7200ac02b0006004414b803b04c21c8c1fd850309760e941da800f0bde1c7c1b2831f105e0c4c4109583002a3b0c7398eb91d8a036440a874d0139005600780110bde005401b8bcb041a33a43cc8ed50e9a108cadd8f3c802b3a343008015110202762c7866f003d00563e787a1002a0ac203cc173005600ec1da8023000609841d28f7d00f202243bc878d0e3a1a8c0e880bf0c460d346cc857100b61fd41b288692c46369c5594089802237bc77583ef06ca0aec04e407982e63df400882972c425824bde828f01120fec15d801b0a0620bca9981dd07b63584170403fabe60e4a001c00f002217bc03c80031d8600fc05b8c751da902de01583dd04c2038a001c07900560f5c130800f0bde2eb400180b70416382c755856f033902de6a382f3203d000e0088caf0056098401d8297001e17bc7568599018202dc02d973b0ef21c742dc85c70682220c0018240818335ac6f78c76816f0f5c1ee80b7064e0d94260820b1d565adca7f40b787ae06140c9818d0982001c2e88e0b296a496203cc0110bde3cc475a80791dbe004414b8f291d6a003c0158f31179639fc042952d07ae0f742d385c9098206043ec805b063e409c170407984b607c2033d55d027500ee2f78151022a04fc71c85bf038e13840cd87030276085436a833b00221cec9af8bb5004657cc148832d060a221c08a8297001e0e9401d8f7d27ae557400d801d00be0a54b1784450f2a127cb0b92bf054a015c3c6871d0e620dfc9e887f1305e0bc45304057ab065b840e18def1c3e19bc9d6403b874e0e9432b400f80560bb40078ec102760cb414b803b07ae44041d3805700ce01e41138de9220e0b0c3d48f93022a0fbc0bc911c80f33b04118801b017a1b747c987a9220d019e007802b05da443c1d283a705224db486b829f065a14e459a822b137a1a9c640826f224a117c22b902b223a04642b4405780560a4401d962f26da04ec176832d052e111ca23805727ae08c439d85392e5e4ee4170405780560bb40078ec10076440402983d7074e0a44b1780112246006c00e80bd0dba4ebc7c9853f032a340c857403b805604ec14f832d05220a5c13085812aba019c21194031bd258cc259875b074e0e940a2861701820b2464081250031003e008800f0076404c02b8167236e034c6ab40578022003c01d901300f204ec14b8f5d00ae043c06f832d016e1ea46c182612526108c1e895f91b21043e39d830500ae003c0088f5d052e04ec01d901300f20a441968e39016e1ea444389bd2f7a58841d292931926006c15f842281bf015c00780111eba0a7c14b813b0076404c03c82910f524a4c2c0955d016e09841d383a507a2108ca018d9101825774092824b06e6006205bc13b052e00440078f5d0076404c03c87a925265574b95821d05662f1202bc13f0077081408a844b00ae00ec4ec829f025d00ee14f844b0cc600440078057022a0d9405b909100760b2c9a780df07de3304942810f2549037e225809d80220cb404e83f48077003c0089091007604542259045245e081495c8a411cee1e7c401931d250a0fbc959847104dd02de196817080af112c08a8011001e01e400c829f00ae46dc12b842d208a0c4cb61938d25ee1e5c104854b0c820c9202bc011001e112c391820e801f01e42f785590b2e026c00c8dd304b6003c05b8169014202a40c98185031a04ec14b8ced0052037c0a58ced0152028442f952d0a6e08c428282bd00ae033a0a5d313208502de00885ef00f2026c00c85971ba6003c08a829f0296096c05b816113b20b248b74161802217bc03c809b0032165c6e9800f022a0a7c0a580b706ca0a5c09d825b0ab205848b790430566557437e919a82c30814097414b840a56644ec812f89da4dda05bc2a5001e04542f78079013600642cb8dd3053e0d941899045052e04ec05d825b006205243cb879f0f8e1d9c05b812f13b25f6421180ed233504be102904309da0b8205bc2a5040a03fcbe582e105ce0802007c5ef00f2165c6e9809b003241bc2ac8205002204bc7ea829f052e003c7bb8cc70f2e1e6c3e393350b6a1abc05b937706ca0b2c189839b2f960b9c1748fa52aba3a2437e8ff2816f15642f7807920de003c7bb8cc70f3e1dfc01d85971ba604bc04d8019052e59f40b48d831af635247ff95f91f85003e2f780790136006400880b700f2165c2f7906f013600646e982050022058414f82c907360b5c80a855906ca0c4c0a587970f361f1c97e933518fe16d400786b52e66403425d8502829717bc03c906f0136006416b90150b2e374c102835b0295058616b90150ab217bc35785b5111a1e841ad8e888137165c1328dd280f317bc04d8019043609940c1816f1ff2206403c82970b76164c8d0824f04a21adc0b0929d05a20cb419a416f8136006410d82650ab208243cd933502dd060e04d8019043609942ac85ef20fa082401d8dd30f3e1e6c62a85930ee24cd48d0816f00323fe40c188268437004494d409b8022026c94d420f975a4a120f8c5991ba5026e2ac92170136099c12d8ff923420a7c14b81152a5a2764ae78c3306260c7c83e853723ae331c3cb87c72f960b9c174916101b60634602409b8ab217bc04d907d0076331c6e98c550f2e14a42c991a10f8e0a5cab1824f1b52475a04dc09b252e) (q (ReplayFast.packedGroup 6 0x27e001809e8437000c406420f80061c52105c003194108260018a068403000c37241fd80061b320fbc003044507c600186b283bb000c35841d780061a720eac0030d1507360018b54838f000c91c41bd80062e4a0d3c0030c1d067600182ee8337000c304419580060eb20c8c00303a9062600185c2830b000c1464183800659520c0c00314e905d6001858682e7000c2bc4171800616ba0b7c0030e89059e001852082c3000c501415f80062daa0a9c00316c1052e0018bf68283000c611413f8006291209dc003185504be0018b2c824b000c577411d80062d7a08ac003087d043e001843681f7000c21840f980060e02078c003142103be0018ba481c7000c5cf40e180062bda06fc00306710366001832e81ab000c19440d180062c0a067c003185103060018b64816f000c578409d800627aa04dc00313e90266001890c812f000c485408d800630d2044c0031479021e0018a4c80fb000c525407b80062e9a03cc003186d01de0018b6c80e7000c57c406f800630ea033c00303f90176562948d077501662ad803f8b56324a01dc15f040d00de8188a4106e20d92018d0df214a097c881402b817a02aa00acc21095100460dd8a0e80070a7c001400f851633b417e93d680070bb4015803707b60f74001803b05220a5c03b81410eb60ef403c80150e46003c216975100cd003e176800f002217bc02e80f10062016447f8f9d03ae5f6c037401580220a5c14882ed007600dc01583db00ee050403c875b27f200541ee800304c20cb403980450cc61b741d283ef007e0494180861702f2108c0e6407387ba0984176800f0022224c3bc81d11b320e941a687f5017e1a8c02e80f10f1603ec02c81f7292e01cc6b997111b8501e6ba995b680ef00ac01b83db04c2500c09d403f823a112201bc02b04c204ec0718037008a01b41968037008a0fbc18082ed00560f44001803f0076003c008872302f24a3c87f928b16ba466201fc03705da00ac00785ef0756000c1eb803f0aa600c403c403f808a00fc036c0a1017900fe176800f0dba1c8c1938077007e0264727875f119a406201fc00f002217bc81291090a9a01b201bc2ed0006003c2f7803f0aa600c401b8079ab76564c43f403780f2003c01f8553006e04ec1308011052e17bc6598ff500f60a2c7f8809b1fba0fec38f8d6109c23dc415a96510e161e5c02780d5034e4bf403e407b80223fd417685ef1f62387cbef4079801e00fc2a982ed006e04ec1308011052e17bc0698e972d421c2c83c8011251a467470f82630516492438f8d60807f0bb401b813b093e09840088297001e17bc01f802d01a601e48818d270a9a021c852828b21f60e3c685859700f63e3c38f8d612046389c00085270ebe1d8c07092fd10461dbc99a80d92b22109404b85b5080e35e2043c773115d01e600882ed006e00fc069802d001e17bc3d48e590a9a442201fc00f002217bc9df8f892b7621dc40387571f1500de09d802b04c205d200ac02b002a0f7413084b329fe04ea00ac02b007e00ac1308615074a00ec1e0871d0006004414b800f0bde0ec43118015062600dc03c80872b06070c18f80dd011200c473b87970f3e1e643e387670e9a162c29295a5056102267cb910b224e122c3d4909b08464412043d7db06ae212caf683fa80f3181c6624037807600ac13083c10c2a0ec431183a70e3a0cb4008829707de0c045ce80371a3230cc68b9121256e09949334037807600ac1308615065a0e9c1f78301011a0ec4b2f83c10c460cec1ab8023048e10ec0de8b9708322e0200ac03b005609841e086150762188c1d3871d00060cb41488011052e003c00a83ef2a5a0c045ce8d1906ca1654050818d0b4a00dc8da912125322d7495b4037ae5e301409d4015807609841e086150762188c38e8011052e00dc00a8364806f224c0688cc4802b00ec13083c10c2a0ec4311871d00060cb40088297001e00540e1972f05ae310c09d401586760ec430a83c10e3a00442f78237049e50e46c18d1709c2065c5739583257e21e446188b910d21eec00a8b3f17065a6c56740159c7a4d040d58e2d04ee1312001c02b04c200ec00882970006005401b83b501120d5c03c871d078237bc30a824f1a2e02dc31183b080f3005401d802b000600dc1da808906ae0cec1308011052e003c2f7809d1bde093c04394391a2e13840cb80b727a201e4235866d0df5021e00882971bde021c19d832d2872360c0608189185e2da41508af5023e1a640a981e50f11030600882971bde0934010824f0a7e021c0b48261065a003ca1c8d831ab2345c0cb818900f2047c05b80c101de3d341338e8481833ae475d845f17c6103460484c90a1902de7468f6104ce3b1204ec7790eea1e34bb6837f0d461fd43f687ef0c461ab443487bb114238f454b8a5514de59d43b694150d2a035c2ba8a270d7d02261cc82610022016c63087790e3a1dd43c6976d074a0d04351808914de05640c840898c46129c277890901fe323a03cce711d4e2f2c7474037802a000c01b83ef2c5100de00a8261052e04ec06786591bb90056001802b04c200ec196829100220ed403c83a7074a005401b80891bde3bac353866307de176407c84dd2e8a112400f8bb304dd00de01187790f1a1c7435181d1017e0d346cc805b0fea5d4c434801f1b4e60ba00ac00304c2) (ReplayFast.packedGroup 6 0xc0098eeb195e33245958053168a2eb4018820913a64cbc00588b70ff64bf401392f704ea08940fb803f0dde0bacac5403fa21242c42cf96dd0486100418997272cd210b2013c0cb02a2080c074841b007e2cdca1f80271a0d00fe92894052315000e00180210289000e014806902e2104c0014029846600a4172806902e209fc01f811907e201a40b883ef0b6e346420981dc807f08cc01482e500d205c413f82092ce20c9c3438013168a0f740654029846606fc0fb81fd007e064c6ee82e101e602a40508028807f06fc0b881db15d600fc20983ef00821764343819502e606040cd81f5074a076427884eb03da2fc420d813a807f076c57580130082176434385f7037e05c413f822504660824107856d007e016429f80a70da20f7433280a30b35029e2fe86af00261a1c0ff80a704de007c0cf96e71b825c4a053c013047e029c23190f92512096c8cb423f88c2119c5d6912083ff004c343802504de07fc93d918f21e107fe5d69283223244541d1911a83b7198c0df817104fe0894104820f04660514010801305c2076c1b282c515da356c357803b0db617f466f826f083e067c3a9971283b70b8419182bb0b5615b464941bf80d23814119806905c20e0c1c28159052606fc0ed82f91cb6385a0dfc0692799069600983f481b754f43e58d6b074102be482887710fe1d9c057810d2e6102be7ca8f7f015e3e02055c3d70c4e0602040c06903e64bfc22980da80bf017c1e3406980822ba408c85d9015602040f98e0100d214b406dc2350526036a034c119064e010405580810bb207cc6078e0115d201a40d2804115d20ea40ff863c834b0a4c388808103e6380411a955d192a0f640c040698232010405581a5010217640f98e0115d208fc0348709037d08fe08c8041015602042ec81f31c022ba438381bf85263dea0d2c041023202ac0408013047e176405d866315d207cc7248c0f071220cc38287090ad20b0c7dd81791a3206420acc351037e05646f18705066e02140d28043017906960df81591bc61c1419b82f3037e0a4c0ac8de30e0a0cdc61997b7034a345c17241bf837e1c1438042319492107404341bf852602ec11885e1037e08d438386d71a5508c62298336837f02ec2f08c33046a14dcb128230834b0d54350801326fa2ed41aa81a501760a4c9d881bf1c1e4e8cb0485e118661b2c11a853711c10a362d88f60815b219442086490756104420780ad0e221512130d3670942094a12bce3d04a5093e225981c8223077c0884201915222e4b1885f30d7907be1bb81708397334c41b846b0385020eafc881318b64fd4221406da7c250ec16593ba80cb10745d0404580fa024c06f403782321342010c037004200e60c48180806f00840228037014207bc01c81930a661e3a01cc03700420fbc0c080390f56072c68340398e12335a01bc02107de060401b804528b2198c05d86dd0e460c9c2ec8d350cd63eecace8711090e123c26e8c4f14360e0c19b8391007100de022945907de0fc40328ce706c2458c36e4021804201b41e8808304020644724803684030f44010808300da0e941f8817103fa08d45908257041e080438285ab19260f440c880370c6e16da100c3d1074a0fbc1f88191006e156c3754083881e359ca6b87090dba335c0b8402180da0f441d28045051e0644041835f004201142ca81910106361c0ca833b00da127c0eb84b3096e08d401582090142066c01193fb048e04ec0a0812f239e1fc2010c0450b2a06440418d87032a01b41d283f104020d7c0b884b307c207f411a8b210056095c10780210142016414684450bfa3ee45d48ffd205a40447b542018322020c1af8191067601b41f783f1093e05c40eb84b727a205cc11a8b212166082413083091f21020e03683d1006d00fe0b880850142027c1b2863306460aec7b6803e80db0fbc02283f104660a44010808500da0b5410083d11ace020c0c8420199ce0d7c128406d852201b41d2823307a20fbc04280a11ace179c100819b03220d3c0d3406d874a08cc1e8806d052202140508d6703ba08061f783f10b6e51cc3c986370b060162036c3d1008a01b46b3802a80db01b41af835d03bb09940ca406d808a0b542ca823307de0fc40b8806d0bc21c6c3888ce72c5501b6022806c810700dc57483a504660fbc022801b010a020c04080a11ace066c0ca81a7069e13d42f382d5040205c4125838507ce093c5d9829503ba12dc0b94295a36a4ad49488e4f25310806042801b052638343888542806f0e941f7804507e20a3c11a829503ee083c0b88b21044a12cc25b83e100564f342fc816f1b9a028410080371a310a5611a8195074a0fbc02283f10522006c04280830102028419382651a320e141c183e705264bfc1a88acd14d50a46022802a851f0edc6b394d70c4e328c1609600851b04d437c40ed805e04143bd80ec851707740b940e981d209de13b8bd6850309d40b84279812609aa13bc48d02a1099e0a184cf083a2952132c19b09ea069a035c6e70911000e001806a84c7000c198426180061a3212fc0030eb90186001806084bb000c29e41c98006072212bc0030f49051e001814684ab000c4054253800610a2128c0030ec9093e00184d4849b000c3aa424b800615da0a1c0030285091e0018d9c8483000c6cf422b80063872111c0030d71)))) (q (q (ReplayFast.packedGroup 6 0xc243a1809313e5008601185e90bca180c00e804309c217ac38487170026000c111817303ae066ca1d819504261d1c0c1837f26be306c3fa835910d22c044758d8f0e85007602185eb003a008c0eb821300ba007c141800700263eac169841f005e1c5c45a85eb02e61b84480833b000644a427085e504ea03f40ca814508d64f443d384b30cf50076141800700263eac14487110e2e0174001962b1a52150c1b28021003a04dc19082131eda111430c404385061c440038013008615ac7b6961d010a243c7d54085808615ac7b695e3050617a4003801301065b0c216801900b6021408480470c16022c9e6876b02f1022e00989d71fc50216001854f0cde00cc9e1914c81070a0c388890e8087004c00383fe8043000cb5a40078086000c003871b0e221c2405d805d00e2104c0108db0800f104c14980710042010c02e808300ea063c0c380072c66027c015408380e200840d240819c8e58ca03ac02107ad01c6574814480bf04c409c80c50d250176209818080b30d3c03d405781e20c2404d405380860214015404d854216c408740478006130a020c5b100b900fe0ac8ca8807b0954013803b001100ce0b882750aea3242018c2d90ebe1da496e88812afe59cc17482aa80530b1c16a80dc8013060413b80e9040a0544001802902e203342f586c7046e00c412f841d25a60d2c0f48009090500c60a882770e4e03a45bb846f069620fca144029806207140148032806303a4149827702a21f142f6803d02b200c40dc403d8d020572019d7b702323f42014c029070a0a4c1258dc91fa100c620e850880530e1410982d50d06132c326864f0c59009e0018234801f08e413880f50f65003639686230c26372a005c05f1c2d000e119803d001a1984005801300065b84007802906be0e14013953d0cde070c018803f050e0052018c0030016004cb70800d2a7a19bc0e18033004e20dc3e587c9006100fe2b38fd12e5e345c1e883a7051e093201ec00d0016004c00196e119a619d4a9e4033801a1984005801300065b84007802906be00ccbed81c30cde54f2019c01300060fe2006c0330006002c0098027106e5b84007802907060ddc6f792bf06221f5c3ef87dd25fa1dfc3b3879d119a01c40008e1f001a01342c081051f0e024c04184bb19c20834a9e40338066000c0058013004e20dcb70802906ee0c443ef87dd0efe1e7495e810b01ce3e340a491a904b24002018c0130016000ca9e800f0596009c41b802906ba0ff43e584ab1c8a1fec0188f8d1056181499984bb2bd900ce001800b002654f401388372dc2003c014835d06be0ddc18887d70fbe1f7497e87670f3a0ad47c68459045a140c25d8def19c204340004029804e002c009800302e2083c11982852a7a4afcb7080290386015c33780330f9600f40e583d12dd100f6009800b0466000c01380292dc254f40e18def106e604c01e81d31f1900f6009800b0466000c01380292dc254f40e1866f00661f2c95f80571b6a0512019c1c3073201d406d40298006002c0098027046620dc6f7820900521f2c657958516562eb47c6800d00a6045c70f847f19a500a60b88225041e002c0098567026a00a2018d09d016a031a014c20f006205c4112800f0016004c2b38c93005207ec2d54031984218d40b740298ace05c41128c931a2e00a40e081468053004c0018171050a023c00740278016000c01381f70052022c3624029804e003c0058029032e00c4c0f85028063003c0138171050a04f4075800b0026000c16996e105ae070ca9e866f041e00ec08d8fbb02e500a6009800307f5009e01382e706ee000c00782d30016004c16b81c32dc20b24149953d1bde19bc18687df0fba200c43e8d771a9e1f2c70f80472d020e9418140278006003c169800b00260b5c0e196e105920a4ca9e8def2aba19bcac18e1f2afa0e342b98053015d003e007800b804e0a9c005827f02e208cc009802905b613e40c58d2b00621cf408384348063000c009850307f500a6013827f2aba08cc0098003001629b4315817106ee00a41688cc50cde560c63083110fbe1f6c3ee8803266a1e7443e88b72ada55f42c686791f12440c2918da0805309fc005817100521c1c3804029804e09fc0b8800b04660b9407b8029070e1d0439e972f180900a6195827f27ae006c6254027801609fc0b88233004e0b6c17c82fb1b76377c47c8a150765009e13f822702e204b40f98cbf0d89002e13f81711c560c7c12583852cfa26f438f8c050026000c1fc800b043a0f44993400f8026000c1198892801709fc591967d0e3e05c41258185070a003c1b740038016000c0098a790006009c29685390b0202aa013c02704660202013c0130006002c0b8822504fe083c014803114f2009a018c00b000629e40b8827f001600a4165934f000657b41fa402786ca18fc09a400b8016056462b8029001601a411982db0c1a000c0098caf02b20ddc6648b450f9a3bac45b88050fc200f40b4866302da0b12005c233000605c413f80131dd62d146578cc9044a274c10481f7265e2cac45b800b0ff6201497e87a1004e00c4a8c82eb1bf100c610481710466274c13f800300262d147758caf19924cbc595800b116e1fec97e8027006608940fb8bad00621abc01f910921620bacb6e403fa7ba1bbc601841b2b1500c6119817104fe) (q (ReplayFast.packedGroup 6 0x5c40138007303a004c53c405b80b60d4402d8de109661014036805b02b2004c1fd405b9afe016a042c1e3012602c40bf87830f0a03d443196ef02bd016e00684b3080a127c25b81c7010a016c04380d904a601dc04983430c3d016e259800d096e02140e3849f0116107429a83bb0492144c23288eb0c8a0d0c0a7886519ca4fb44208091012a03fc0808dad189a047c02a84850666016a045c405009d0216202849f00f602140ce841d09de0de41a982a306d21a541a286230c8a141a042c5b1069e078c20e8e5f2d9e1144311851c80f7094c277807926ce218c450807b01be073c0b3407ba6ce218c3c281e3069e024c655817f283e07340a980ff023a313405680d080f3058403e80f90d2a0d149a0404f8462055a006c003129e013c00682930966127c03d8343029e35fc57a8c27054201e461c86450126077c05894ad0e5a03d400787bf0f0622a42f9884102fa19dc0b28c1480f701ec0068d7f16d101ee1a884b31bc20564202801307f601b614c8502809f10140068d7f14910036259800d00f61014519813f0b621c9c14989e9067e28ec24f8a470c4619140268a01010a1ef451f404d8baa0db43938695102e52b2006c34f0d5e0a4c2598003093e013c0d581a9035a077c03684b508da043c02687250baa191420684f51aa2003445f88b91182161442087bb10de1edc11a8123090a09f413d86910d1e081411d8273012a157a027c34f096601ec027808d0282043c392809304a613d43118d01026604ec060808586a20a62027c0032a4e0214259808b08da19142a385490b620d3c20280130006127c0478091012a1c4c3118d51117e210411a8123009e016c16a8f60811f021404585b1069e09cc3db88c11aa21032045c0850b62024c1a782930966000c045952704e5022e2d897c301260d3c3d987b70f7623046a884ad181202c4007937b16b208dcbb7884a810b16c403d834f052610140098af30b1218940078b6702b2020e1a88fe680f7000c4a7406d83be12dc249406181da3d943d4903680b3004c001828b0559015e10281eb303a06ec97f833b045609b43db87f306f650a43a184928083043c046813b028204bc0f28309072a587c0de4023804601040b8805d093e000c02b808500c201b418584b709661cd41bf849308da1fc43fa87ed0c8a21043c587e300f6059402c947c80f70c2c1bf87f50f16124c733817f029a040c03d406d82e201b420981d680db01840208023010a015c0b8805d093e106c39a837f0fe21fd43f788410f161ed404184b709662fe45f6864500da06cc0db8d8f183a05da036c64511ee23ec011837f0fea1e2c3f888ad1082004c00180d70116138413281651b9e01b458f40618082008c042805702e2017424f80130006026408780e3012e12dc259824700c202340a087f10fea1fbc3228841115a1e2c3da8083029602cc06b808b09c209940b28dcf025e01b6a1d806d28e5022e0918d8f02fe06c40a681030f021212042c05702e2017424f93fd09e2022c25b80ef010a5bba045c49f27fa1ccc9ed808590c61ed404181d680af094c02b8195010705c400186c7046e3d6459040578f6e1fcca158f6f08a901060b8804108260652020c17100ba015c04984b7008212cc24f80850826020a042c30f27fa11b2041c02301260254048807b27fa075a03dc64502e2000c087830b0a92151ca1587f10fda21043f18123009e007c02cc74328761c5c9f082a5025a0bfc65283190a35013e3a58333009e121202bc1710093104c0cd4043a9ae0f440ae4041893e01143128697008210749fe835280831074157402d800e09d400980030032016c020802d00861e9c8a8404380b6001c00c8041005a09d43d38043000e006402d8041005a004435780031ec64512021c019000e016c020802d0022080c13a87a7008617cc02240438092016c00c80030cea19bc8a591531ece451c3d49148808309d400980031fce3e7400ec54d0be64c8a008c00700ba09d4009800300220104021801900b6015c00e80d901263f9c0b58f9c803b016c00c800704ea004c001801d01f6024c7f38f9d0b664c8a00ec05b0032008c00e800700ba09d40018a250fea1fbc43487b500b2163c43b92dd2b2a3e74a36804480b30814001867526ce3294087823704f1015e021802301e204fc04394bf0fea21a4a36825700f9010e02180f10696021a021c34900b101060208611083a176a020c01100b60064109801d000e017413a800328da05bc6e680411fd22c748a940418026000c337854f006645440208f9c802301740018e65183e015c6ec800304260b1c02f8e652d6a0cec00e8007040a32940a2826f046e127c008804301de188c03d401184de0cec011801080af000c10982c700be3994b5a833b00460074003820500ba307c652814504de08dc24f80570023004412087ef0f6a09ac13680850b62107402a401181060ebc20e80108107004c0418ba317420c2c2d880931179020e0e393db083a218c122822880af001c10282750006010c07180ef00f603c407d862309de040c0aa8093202a1e9c7d44043804608ac12087f50fde21a43da826b010a01149ed8056804304c40f080c5045d0076010801d00860a0c2f485eb000e004c1098f6d2bc6020cb618503085a006404581090cde05ca045c0470c164f3431840858c4a) (ReplayFast.packedGroup 6 0x104c102823500060642023c143005e0efc542404187a20102022c171006a10f201fc205046a000c0a1803500d500ce11a8003028605c42098688803b18a4007c41d305d001e00f80d3043d00060018235001e0014038800f000a0f740038093002605a40b18001000605c413a80111fae3e6c00e801e804719c4011400185260002003c007001e009c16980050289001e0078005028a05a40098093001e00fc02280a5040605c400280470066001c338834900ca03ba023c0031c1a0faa019c003198a31844fc8d8d277e29b43368032808b003c1498028807f003c00280470289005e149800c801f003c01c8e4906be00e2007c05d001a02c401c80930026054413b80e9083a0d3c0078b4902b20d4400b40378b8235fc53f8203157a050c10a803702e20824530982f1c5e1fc43e9965d05ea0a9408f827f2cd24f9cb4640379afe080c0a18013041260bc9624035805205c2018c52f0b8218a49a48a36805f1dd420e8abf157a298455186231a5d00a66bf8000802f024ca314001809206840068001028600140a28d4301fe005c014802f04a613c4018807b01b201dc1a180848063129c25080ce805304fc043807904a5005e0008143000a0514034938b1a8606840f98013002e04fc03e8089094a0d4401440178002050c0028145008e01a4017803100de005c06c4031828600140a280ff1a8606841a784f300620114067817f0f0a218c130403189e6050c1a781e3000a0514023806901fe068401881151a1e218c3c28c8b06a20a640334031800a005a017c001028600140a2804700d2043c0468017812619c2000c01702b2000401f802f14920a8461c8abf012600140a280470ce100be01f8159002600bc00285b1028a011c018834f006a189404140358b620014009807e8063004c03f8a46805f00fc0e88abd03422aac3228727001a17540d08aab001a0db41a88aa3053221d45594001802e00bc000841d02b206841a88a3707d2607414c81d11a76109a000c1a10026000c00285b1028a011c01a841d004a45947a992b100a20004a81911900624aba01ac41d089900be0d081f3002600bc0028145264e4e2c01a841d049212941dd403582b2107402a80298712363416688a4802f003400b8029005e00d400281451a864c9c0238037083a013c02a8343299100de20e83ba806b10742894029801a005c0148035083a146201ac029002600142d88145008e107403f851c8053004c0068029000a16c42f682391a86138428a826300c646ba014c04d034200d40e881192cd24f3401484e10cb200da014ca9f0d2a1ccc2ea805703ce00a451b80590c46294c10040578e6617546f3805710c10166354852a806b013439985d50342078c2798347029e00d40a280ff02f61e0c02bc41d02ea1aa45294035829e0d1c27981e306da127c9b381af10c2218c43687e30f0a0c6ca2e817b01fe039401a8dad023e1d641be80b90a8207e2026c1f3025a4bfc993966901fe127c02d81d1017e4d9c0f1815a802f17540d08017025a4c9cb34805b03a202fc5518abf157a29bc55586230e4e36fa00bc1a10026016400b8a6f16ce00142d88145008e01fa00bc05900c2005c5308b2f2c82013200bc0b10d2a1c9c2ea836d00ae2af44718aab2c82005c06188430f8209f49bd8aa3153e086410b823d0c4621c4324864b0b0a10ac20d862080af001411c804d1a86015c3238a4680c3016424985c1000a17d43dc40598542309c5988b69157e02c409394ad000a1f0c6a181111491015e9bd94a128b900360b8800d00ae099a024c653096e51b4adb825c801b01cc0f78acf00c201240068e4900b101260f78acf00922954045834f00d9022e03081ef159e012425a80b7002616c40ac8fe7012601b64f4803f823200fa030c1ef159e0d44024405980c22bd2024c2671afe012202bc0030cc2022a024c4050006012401e894f00b22bca024c06d0cc201cc02b8af5096a02dc4f481df012616c40249442811f07cc00193e1025a50ec38387ad071100363308af50c76295401e800d0d0d01b6047806d1591023e3308a510006022e4a7803c80b3016457d406d80e605c2030c06100b201b2039c06100b235fc036c41d00e5018602c84c71afe05c202cc0610806133c0b8808b080a03542d886af09c6078c1a78e5f160a01642a884e508f60d44a1884f700d9022e252847b03421022030c061080a05c2030c061083a0272030c17100c2099c20e809302a2068402d8125095a0514252862300d2011c8054061883a038202cc417083a128a02bc72d0e4a01ca024c4f509590106a6b8190805f10742984029957a079c295402380063f547cd8fd90a9e00ca003c171000e00b47e4400580b6008c00281890445008e02d8171000a008c024400580b6009c0b880070966000c08c81eb303a0c1cb348e0505aa13fc0948c5b0422084c163800504a25e240f8400580b605c40138007303a12dc5da82d5060e104c27f84b3093e08dc04583d100b205c4003981d03d6046418384e105aa0cec97f8169005200140eb81a727a216cc02b402984de004c0eb828b034e4f441468040800b0cec0b88007000a058c06981d702e64f443a1400585aa05c40038003005e0014014828b22bd00a69d680610cde10bc0728028800b001403084e8805f05c413a80330f4e00bc217408b80b6))) (q (ReplayFast.packedGroup 5 0x5c0148005000e000420e81508003000c000843d00060d7450e40078006001c002805b1afe0022003c027000b000c00b8143005201aa001c0050502004c01c80032716350c0a2800f006608cc16c8ae9059a001c9db800d0036009400f8019004648d4502401b805a281465382690ce1003600281450226046c01f8190800f001401c814500662ba416c8233001e350c00980030502001c0068025003e006401192350939001e0078005007205140198ae904660a040108d430026000c00d80070c51006e0098005004a00640ea8611094e1272007c005039200e2002c045002600d400e8047096e127c00180370466084c108802b03a2001400d8031005e014c003c0130286003c003402f807607c431b80a480374f84167801a800b01140098003006e0844002802b846612cc01a9669303a02f409580750056010a002c045096e011c0a1849f0e3207440178037008a00d410980472bb2001201bc0450026000c11a820900962ed40238045046a012c01b8143096e127c02481d0809712dc12780470286127c38c81d1005f00c4007802e8037006c9f082c713c10116023820a800b064400286f68033007c00c8fc9034647d2008c27500890036008800c80430084006402984ea00a201ac275006900b6016800c80873834006404184ea0e5a01fc82d001900ee652800c80575964006401d9bca003200dce430019005601f90aa801700fc88c4005819a0032001c003002a00140a1849f046605c400583630076084c16381d100be00c400780050286006c0298006803705c400282330d8e064200ac0c90007005424f82350006050c0b8822100160d8c01d81d10062003c01f86670285005611a81710442002c10382350006050c00e823500060d8c0e88359040e00fc01282350006050c0da814505ae241c86d8a8314e60484553400b80160844021823302e200540208de50056014c00d86c70101010e00a8171000a010c0c84041800a010200ac0c90017002c25b804c801700fc11a800300160b5c027817103fa083c590816f002a012c028818d033223d49da81d480a300fc0b7801505960b5c1b28663269e57b45949029218643cc072839d18824eca025c20f02de005416b804b00a216a4b34405185960d949a795ed07fd013eb36800b846a013c1ab81710412083c112816f02320b840f5800a809f01340b8816f046a0894590820f03ee0d941048003009e15b402882c90c66046c378405186ca0b8481882bb1fd61c82027c3d104360642026cd43046a05c41b281f7164208941ee83a7074a1bc468a8632809310740184047800a00e2017c143008e00bc52c403f807e) (q (ReplayFast.packedGroup 1 0x1e0018017000e00140008013001e19840088351011e010402a80c9001600542d8823902cd003e0018017001b00a401e4009800600a423740018006) (ReplayFast.packedGroup 0 0x18d7f0006005c00280010012001c00584a7005232b2005c00d0005)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39226 : (runProg 6 (evenMask 217) (s39226,get4 s39226 0) p39226).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H3_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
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
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z727 := (m.upC 14 0 [15, 10] (by decide))
  have Z728 := (m.upC 14 0 [15, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 30] (by decide))
  have Z730 := (m.upC 14 0 [15, 46] (by decide))
  have Z731 := (m.upC 14 0 [12, 10] (by decide))
  have Z732 := (m.upC 14 0 [12, 6] (by decide))
  have Z734 := (m.upC 14 0 [12, 46] (by decide))
  have Z735 := (m.upC 14 0 [10, 6] (by decide))
  have Z738 := (m.upC 14 0 [6, 30] (by decide))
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
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1026 := (m.upC 20 0 [21, 22, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1085 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1096 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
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
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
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
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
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
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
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
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2511 := (m.upC 48 0 [49, 56] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
  have Z2517 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2576 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2775 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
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
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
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
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2988 := (m.lowC 57 0 [56, 59, 61, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3109 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3188 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3214 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3215 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3217 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3218 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3219 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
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
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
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
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3987 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 61] [16] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4301 := (m.poolC true [21, 55] [16] 0 0 (by decide))
  have Z4303 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [35, 55] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4633 := (m.poolC true [38, 47] [16] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 47] [32] 0 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4637 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 47] [16] 1 0 (by decide))
  have Z4709 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4711 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 42, 44] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 44, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [21, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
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
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [26, 38, 44] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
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
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 38, 44] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [9] [30, 46] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [30, 46] 0 1 (by decide))
  have Z5939 := (m.poolC false [45] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 18] [30] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [30] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [46] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 45] [30] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 45] [30] 1 0 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 53] [30] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 53] [46] 0 0 (by decide))
  have Z6024 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
  have Z6027 := (m.poolC false [3, 57] [46] 0 0 (by decide))
  have Z6028 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6031 := (m.poolC false [5, 9] [46] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 17] [46] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6039 := (m.poolC false [5, 18] [46] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 20] [30] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 20] [46] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [30] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 53] [30] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 53] [46] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6103 := (m.poolC false [9, 17] [46] 0 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 18] [30] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6164 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6175 := (m.poolC false [17, 20] [46] 0 0 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6195 := (m.poolC false [17, 33] [46] 0 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6197 := (m.poolC false [17, 34] [30] 0 0 (by decide))
  have Z6198 := (m.poolC false [17, 34] [30] 1 0 (by decide))
  have Z6199 := (m.poolC false [17, 34] [46] 0 0 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6202 := (m.poolC false [17, 36] [30] 1 0 (by decide))
  have Z6203 := (m.poolC false [17, 36] [46] 0 0 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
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
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6250 := (m.poolC false [18, 29] [30] 1 0 (by decide))
  have Z6252 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6282 := (m.poolC false [18, 51] [30] 1 0 (by decide))
  have Z6284 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6287 := (m.poolC false [18, 53] [46] 0 0 (by decide))
  have Z6288 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6290 := (m.poolC false [18, 57] [30] 1 0 (by decide))
  have Z6291 := (m.poolC false [18, 57] [46] 0 0 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6316 := (m.poolC false [20, 34] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [20, 36] [30] 1 0 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6331 := (m.poolC false [20, 43] [46] 0 0 (by decide))
  have Z6334 := (m.poolC false [20, 45] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6339 := (m.poolC false [20, 51] [46] 0 0 (by decide))
  have Z6342 := (m.poolC false [20, 53] [30] 1 0 (by decide))
  have Z6343 := (m.poolC false [20, 53] [46] 0 0 (by decide))
  have Z6404 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6450 := (m.poolC false [27, 29] [30] 1 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [27, 45] [46] 0 1 (by decide))
  have Z6487 := (m.poolC false [27, 53] [46] 0 0 (by decide))
  have Z6488 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [29, 45] [30] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 57] [30] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 40] [30] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 53] [30] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 53] [46] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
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
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6683 := (m.poolC false [43, 53] [46] 0 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6695 := (m.poolC false [45, 53] [46] 0 0 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [51, 53] [30] 1 0 (by decide))
  have Z6703 := (m.poolC false [51, 53] [46] 0 0 (by decide))
  have Z6704 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6707 := (m.poolC false [51, 57] [46] 0 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6711 := (m.poolC false [53, 57] [46] 0 0 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 18, 45] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 24, 43] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 24, 45] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 27, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 40, 45] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 43, 57] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 45, 57] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 18, 45] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 24, 45] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 29, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [17, 29, 40] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [18, 27, 45] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [18, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [18, 29, 36] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [18, 43, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [18, 45, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [20, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [20, 40, 45] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [20, 43, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [24, 27, 34] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [24, 27, 45] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [27, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [27, 29, 36] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [27, 29, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [27, 34, 45] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [27, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [27, 36, 45] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [27, 36, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [27, 45, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [27, 45, 53] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 36, 45] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 36, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 40, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 45] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 45, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [43, 53, 57] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [45, 53, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h36 h40 h68 h76 h84 h86 h88 h90 h101 h102 h104 h106 h112 h116
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u20 := (R u84 Z970 84)
  have u24 := (R u88 Z1182 88)
  have u26 := (R u90 Z1288 90)
  have u92 := (R u90 (R u84 (R u76 Z1434 76) 84) 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s39226 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3637,Z7025,(R u1 Z3 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z5134 u112 112),(R (R Z7649 u92 92) u116 116),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1977,Z5837,Z1977,Z1977⟩,⟨(R u49 Z2921 49),Z6568,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3800,Z7158,(R u65 Z221 65)⟩,⟨(R u88 Z1158 88),(R Z5370 u86 86),Z7764,(R u88 Z1158 88)⟩,⟨Z2210,(R (R Z6018 u68 68) u116 116),Z2210,Z2210⟩,⟨(R Z3118 u116 116),(R Z6722 u68 68),(R Z3118 u116 116),(R Z3118 u116 116)⟩⟩,⟨⟨Z466,(R (R Z4658 u106 106) u112 112),(R Z7262 u116 116),Z466⟩,⟨(R Z1389 u92 92),Z5593,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R u102 Z2394 102),Z6156,(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R u63 Z3244 63),(R Z6817 u68 68),(R u63 Z3244 63),(R u63 Z3244 63)⟩⟩,⟨⟨Z697,Z4856,(R Z7432 u92 92),Z697⟩,⟨(R Z1631 u24 24),Z5727,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨(R u113 Z2636 113),Z6314,(R u113 Z2636 113),(R u113 Z2636 113)⟩,⟨Z3420,Z6904,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3690,Z7043,(R u65 Z28 65)⟩,⟨(R u84 Z948 84),(R Z5155 u36 36),(R Z7678 u92 92),(R u84 Z948 84)⟩,⟨(R u40 (R (R Z2052 u36 36) u38 38) 40),Z5856,(R u40 (R (R Z2052 u36 36) u38 38) 40),(R u40 (R (R Z2052 u36 36) u38 38) 40)⟩,⟨Z2976,(R Z6611 u101 101),Z2976,Z2976⟩⟩,⟨⟨(R u102 Z282 102),Z3847,Z7191,(R u102 Z282 102)⟩,⟨(R u88 (R u84 Z1227 84) 88),(R (R Z5398 u86 86) u106 106),Z7836,(R u88 (R u84 Z1227 84) 88)⟩,⟨Z2243,Z6042,Z2243,Z2243⟩,⟨(R u127 Z3154 127),(R Z6742 u68 68),(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z524 15),Z4762,Z7289,(R u15 Z524 15)⟩,⟨Z1479,Z5631,Z1479,Z1479⟩,⟨(R u49 Z2511 49),Z6194,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3263 127),(R Z6835 u68 68),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩,⟨⟨Z721,Z4882,(R (R Z7465 u101 101) u116 116),Z721⟩,⟨(R Z1736 u36 36),(R Z5748 u112 112),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u113 Z2727 113),Z6416,(R u113 Z2727 113),(R u113 Z2727 113)⟩,⟨Z3496,Z6927,Z3496,Z3496⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3719,Z7071,(R u65 Z66 65)⟩,⟨Z1048,Z5184,Z7699,Z1048⟩,⟨Z2128,Z5939,Z2128,Z2128⟩,⟨(R Z3012 u106 106),Z6667,(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R u79 Z331 79),Z3877,Z7222,(R u79 Z331 79)⟩,⟨Z1277,(R Z5415 u86 86),Z1277,Z1277⟩,⟨Z2302,Z6079,Z2302,Z2302⟩,⟨Z3200,(R (R Z6761 u68 68) u116 116),Z3200,Z3200⟩⟩,⟨⟨(R u76 (R Z613 u68 68) 76),(R Z4796 u86 86),(R Z7341 u92 92),(R u76 (R Z613 u68 68) 76)⟩,⟨Z1504,Z5660,Z1504,Z1504⟩,⟨(R u113 Z2535 113),Z6220,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3297 127),(R (R Z6857 u68 68) u101 101),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4898 u112 112),(R Z7577 u92 92),(R u79 Z743 79)⟩,⟨Z1808,(R (R Z5772 u36 36) u106 106),Z1808,Z1808⟩,⟨Z2781,(R Z6488 u92 92),Z2781,Z2781⟩,⟨Z3540,Z6967,Z3540,Z3540⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3758,Z7119,(R u65 Z127 65)⟩,⟨Z1086,(R (R Z5348 u86 86) u112 112),Z7726,Z1086⟩,⟨Z2147,(R Z5990 u68 68),Z2147,Z2147⟩,⟨Z3071,(R Z6702 u116 116),Z3071,Z3071⟩⟩,⟨⟨(R u1 Z408 1),(R Z4126 u86 86),(R Z7240 u101 101),(R u1 Z408 1)⟩,⟨(R (R u90 Z1338 90) u92 92),(R Z5488 u106 106),(R (R u90 Z1338 90) u92 92),(R (R u90 Z1338 90) u92 92)⟩,⟨Z2348,Z6104,Z2348,Z2348⟩,⟨Z3222,(R Z6784 u68 68),Z3222,Z3222⟩⟩,⟨⟨(R u79 Z658 79),Z4832,(R (R Z7374 u101 101) u116 116),(R u79 Z658 79)⟩,⟨Z1542,Z5699,Z1542,Z1542⟩,⟨(R u113 Z2572 113),Z6260,(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3352,(R Z6883 u68 68),Z3352,Z3352⟩⟩,⟨⟨(R u15 Z761 15),(R Z5087 u86 86),(R Z7630 u116 116),(R u15 Z761 15)⟩,⟨Z1886,(R Z5818 u106 106),Z1886,Z1886⟩,⟨(R u127 Z2841 127),(R Z6538 u101 101),(R u127 Z2841 127),(R u127 Z2841 127)⟩,⟨Z3587,Z6987,Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3644,Z7029,(R u1 Z7 1)⟩,⟨(R (R Z886 u20 20) u26 26),(R Z5138 u36 36),(R Z7655 u92 92),(R (R Z886 u20 20) u26 26)⟩,⟨(R u40 Z1983 40),(R (R Z5843 u106 106) u112 112),(R u40 Z1983 40),(R u40 Z1983 40)⟩,⟨(R u113 Z2943 113),Z6580,(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3814,Z7162,(R u65 Z237 65)⟩,⟨(R u88 Z1165 88),(R (R (R Z5375 u36 36) u86 86) u106 106),Z7768,(R u88 Z1165 88)⟩,⟨Z2218,(R Z6023 u68 68),Z2218,Z2218⟩,⟨(R (R Z3122 u92 92) u116 116),(R (R Z6728 u68 68) u116 116),(R (R Z3122 u92 92) u116 116),(R (R Z3122 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z482 u12 12) u26 26),(R Z4694 u112 112),(R Z7270 u101 101),(R (R Z482 u12 12) u26 26)⟩,⟨Z1401,(R Z5601 u106 106),Z1401,Z1401⟩,⟨(R u63 (R u15 Z2417 15) 63),Z6164,(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u127 Z3250 127),(R (R (R Z6821 u68 68) u92 92) u101 101),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨Z707,(R (R Z4861 u36 36) u106 106),(R Z7441 u116 116),Z707⟩,⟨(R Z1655 u92 92),Z5731,(R Z1655 u92 92),(R Z1655 u92 92)⟩,⟨(R Z2669 u20 20),Z6331,(R Z2669 u20 20),(R Z2669 u20 20)⟩,⟨Z3455,Z6908,Z3455,Z3455⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3696,Z7049,(R u65 Z34 65)⟩,⟨(R u84 Z952 84),Z5167,(R (R Z7682 u92 92) u116 116),(R u84 Z952 84)⟩,⟨Z2084,Z5860,Z2084,Z2084⟩,⟨(R Z2987 u26 26),(R (R Z6619 u101 101) u116 116),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨(R u102 Z291 102),Z3858,Z7196,(R u102 Z291 102)⟩,⟨Z1254,(R (R Z5402 u86 86) u106 106),Z7842,Z1254⟩,⟨(R Z2263 u36 36),(R Z6056 u92 92),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3165 127),(R Z6747 u68 68),(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z4766,(R Z7295 u92 92),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1490,(R Z5639 u112 112),Z1490,Z1490⟩,⟨(R u49 Z2518 49),Z6198,(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨(R u63 Z3267 63),(R (R Z6840 u68 68) u101 101),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩,⟨⟨(R u15 Z727 15),(R Z4886 u106 106),Z7477,(R u15 Z727 15)⟩,⟨(R Z1762 u106 106),Z5752,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R u113 Z2744 113),Z6444,(R u113 Z2744 113),(R u113 Z2744 113)⟩,⟨Z3505,Z6931,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3726,Z7096,(R u65 Z71 65)⟩,⟨Z1065,(R Z5189 u112 112),Z7703,Z1065⟩,⟨(R Z2134 u106 106),(R Z5959 u68 68),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u63 Z3036 63),Z6675,(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨(R u79 Z343 79),Z3881,Z7226,(R u79 Z343 79)⟩,⟨(R u90 Z1320 90),(R Z5450 u112 112),(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨Z2313,Z6087,Z2313,Z2313⟩,⟨Z3208,(R (R Z6767 u68 68) u92 92),Z3208,Z3208⟩⟩,⟨⟨(R (R u76 (R Z617 u68 68) 76) u92 92),Z4802,(R Z7345 u101 101),(R (R u76 (R Z617 u68 68) 76) u92 92)⟩,⟨Z1514,(R (R Z5668 u36 36) u112 112),Z1514,Z1514⟩,⟨(R u113 Z2540 113),Z6226,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3318,(R Z6870 u68 68),Z3318,Z3318⟩⟩,⟨⟨(R u79 Z747 79),Z4902,(R Z7585 u116 116),(R u79 Z747 79)⟩,⟨Z1813,(R Z5777 u36 36),Z1813,Z1813⟩,⟨(R u102 Z2791 102),(R Z6504 u101 101),(R u102 Z2791 102),(R u102 Z2791 102)⟩,⟨Z3555,(R Z6971 u92 92),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3762,(R Z7125 u116 116),(R Z139 u68 68)⟩,⟨Z1096,(R (R Z5353 u36 36) u86 86),(R Z7730 u116 116),Z1096⟩,⟨Z2151,(R Z5995 u68 68),Z2151,Z2151⟩,⟨Z3082,(R Z6707 u116 116),Z3082,Z3082⟩⟩,⟨⟨(R u1 Z426 1),Z4423,(R Z7245 u116 116),(R u1 Z426 1)⟩,⟨Z1343,(R Z5492 u106 106),Z1343,Z1343⟩,⟨Z2354,Z6120,Z2354,Z2354⟩,⟨Z3226,(R (R Z6790 u68 68) u116 116),Z3226,Z3226⟩⟩,⟨⟨Z671,(R Z4839 u36 36),Z7394,Z671⟩,⟨(R u63 (R u15 Z1569 15) 63),(R Z5704 u112 112),(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2576 113),Z6280,(R u113 Z2576 113),(R u113 Z2576 113)⟩,⟨Z3359,Z6888,Z3359,Z3359⟩⟩,⟨⟨(R u15 Z768 15),(R Z5098 u112 112),(R Z7634 u92 92),(R u15 Z768 15)⟩,⟨(R Z1896 u38 38),(R Z5822 u106 106),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u127 Z2850 127),Z6547,(R u127 Z2850 127),(R u127 Z2850 127)⟩,⟨Z3596,Z6991,Z3596,Z3596⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3651,Z7033,(R u1 Z18 1)⟩,⟨(R u90 (R u84 Z904 84) 90),Z5145,(R Z7659 u92 92),(R u90 (R u84 Z904 84) 90)⟩,⟨(R (R Z2025 u101 101) u104 104),(R (R Z5847 u106 106) u112 112),(R (R Z2025 u101 101) u104 104),(R (R Z2025 u101 101) u104 104)⟩,⟨(R u113 Z2953 113),(R Z6590 u116 116),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨Z255,Z3826,(R Z7170 u116 116),Z255⟩,⟨Z1181,(R (R Z5381 u36 36) u86 86),Z7793,Z1181⟩,⟨Z2229,(R Z6028 u68 68),Z2229,Z2229⟩,⟨(R u63 Z3126 63),(R Z6732 u68 68),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u76 Z486 76),(R Z4718 u112 112),Z7281,(R u76 Z486 76)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R Z5610 u36 36) u106 106),(R (R (R Z1420 u12 12) u20 20) u26 26),(R (R (R Z1420 u12 12) u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2446 79) 127),Z6174,(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u127 Z3254 127),(R (R (R Z6826 u68 68) u92 92) u116 116),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩,⟨⟨Z713,(R Z4865 u36 36),Z7449,Z713⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z5736 u106 106),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R (R Z2673 u20 20) u36 36),(R Z6338 u116 116),(R (R Z2673 u20 20) u36 36),(R (R Z2673 u20 20) u36 36)⟩,⟨Z3462,Z6913,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3703,(R Z7056 u92 92),(R u1 Z38 1)⟩,⟨Z969,(R Z5173 u106 106),(R (R Z7686 u92 92) u116 116),Z969⟩,⟨Z2096,Z5867,Z2096,Z2096⟩,⟨(R Z2991 u26 26),(R Z6624 u101 101),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨(R u15 Z308 15),Z3863,Z7200,(R u15 Z308 15)⟩,⟨(R Z1260 u26 26),(R Z5407 u86 86),Z7848,(R Z1260 u26 26)⟩,⟨Z2276,Z6064,Z2276,Z2276⟩,⟨Z3182,(R (R Z6752 u68 68) u92 92),Z3182,Z3182⟩⟩,⟨⟨(R u79 Z550 79),(R Z4787 u86 86),Z7331,(R u79 Z550 79)⟩,⟨Z1494,(R Z5649 u112 112),Z1494,Z1494⟩,⟨(R u113 Z2527 113),(R Z6203 u101 101),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3271 63),(R Z6846 u68 68),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩,⟨⟨(R u15 Z731 15),(R Z4890 u112 112),(R Z7483 u116 116),(R u15 Z731 15)⟩,⟨(R Z1788 u36 36),(R (R Z5764 u36 36) u112 112),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2768,(R Z6452 u92 92),Z2768,Z2768⟩,⟨Z3524,Z6937,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3732,(R Z7109 u92 92),(R u1 Z91 1)⟩,⟨(R Z1072 u86 86),(R Z5315 u86 86),(R Z7710 u101 101),(R Z1072 u86 86)⟩,⟨Z2139,(R Z5965 u68 68),Z2139,Z2139⟩,⟨(R u127 Z3050 127),Z6683,(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z353,Z3885,(R (R Z7230 u92 92) u101 101),Z353⟩,⟨(R u90 Z1324 90),Z5462,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2327,(R Z6092 u116 116),Z2327,Z2327⟩,⟨Z3213,(R Z6775 u68 68),Z3213,Z3213⟩⟩,⟨⟨(R u15 Z622 15),Z4807,Z7351,(R u15 Z622 15)⟩,⟨(R u90 Z1527 90),(R Z5680 u106 106),(R u90 Z1527 90),(R u90 Z1527 90)⟩,⟨(R u49 Z2544 49),Z6231,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3322,(R (R Z6875 u68 68) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u79 Z751 79),(R (R Z5078 u36 36) u86 86),Z7596,(R u79 Z751 79)⟩,⟨Z1846,(R Z5782 u36 36),Z1846,Z1846⟩,⟨Z2806,(R Z6522 u116 116),Z2806,Z2806⟩,⟨Z3572,(R Z6977 u92 92),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R (R (R Z165 u12 12) u20 20) u36 36),Z3767,Z7133,(R (R (R Z165 u12 12) u20 20) u36 36)⟩,⟨(R Z1100 u24 24),(R Z5360 u86 86),Z7754,(R Z1100 u24 24)⟩,⟨Z2155,(R (R Z6000 u68 68) u101 101),Z2155,Z2155⟩,⟨Z3087,(R Z6713 u68 68),Z3087,Z3087⟩⟩,⟨⟨(R u65 Z441 65),(R Z4577 u36 36),Z7252,(R u65 Z441 65)⟩,⟨Z1363,(R Z5503 u112 112),Z1363,Z1363⟩,⟨Z2361,Z6131,Z2361,Z2361⟩,⟨(R u63 Z3232 63),(R Z6807 u68 68),(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩,⟨⟨Z689,Z4847,Z7422,Z689⟩,⟨(R u127 (R u79 Z1595 79) 127),(R Z5709 u36 36),(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2596 49),Z6288,(R u49 Z2596 49),(R u49 Z2596 49)⟩,⟨Z3378,Z6892,Z3378,Z3378⟩⟩,⟨⟨(R u79 (R u76 Z789 76) 79),(R Z5120 u106 106),(R Z7639 u92 92),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u102 Z1969 102),(R Z5828 u112 112),(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u40 Z2865 40),Z6556,(R u40 Z2865 40),(R u40 Z2865 40)⟩,⟨Z3616,(R Z7001 u101 101),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,Z7038,(R u65 Z22 65)⟩,⟨Z935,(R (R Z5150 u36 36) u106 106),(R (R Z7665 u92 92) u101 101),Z935⟩,⟨(R u40 Z2039 40),(R Z5851 u106 106),(R u40 Z2039 40),(R u40 Z2039 40)⟩,⟨Z2961,Z6596,Z2961,Z2961⟩⟩,⟨⟨(R Z270 u38 38),Z3832,Z7177,(R Z270 u38 38)⟩,⟨(R u88 Z1216 88),(R Z5394 u86 86),(R Z7814 u101 101),(R u88 Z1216 88)⟩,⟨Z2238,Z6035,Z2238,Z2238⟩,⟨(R u63 Z3140 63),(R Z6737 u68 68),(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u90 (R u76 Z497 76) 90),Z4757,Z7285,(R u90 (R u76 Z497 76) 90)⟩,⟨Z1468,(R Z5616 u36 36),Z1468,Z1468⟩,⟨(R u40 Z2469 40),Z6184,(R u40 Z2469 40),(R u40 Z2469 40)⟩,⟨(R u127 Z3258 127),(R Z6830 u68 68),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩,⟨⟨Z717,Z4877,Z7457,Z717⟩,⟨Z1712,Z5744,Z1712,Z1712⟩,⟨(R u49 Z2707 49),(R Z6404 u92 92),(R u49 Z2707 49),(R u49 Z2707 49)⟩,⟨Z3489,Z6919,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3710,Z7062,(R u1 Z42 1)⟩,⟨Z1025,(R Z5177 u106 106),Z7693,Z1025⟩,⟨Z2108,(R Z5871 u112 112),Z2108,Z2108⟩,⟨Z3002,Z6659,Z3002,Z3002⟩⟩,⟨⟨(R u15 Z317 15),Z3873,Z7217,(R u15 Z317 15)⟩,⟨(R u90 Z1267 90),(R Z5411 u86 86),(R Z7852 u116 116),(R u90 Z1267 90)⟩,⟨(R (R Z2289 u106 106) u112 112),Z6068,(R (R Z2289 u106 106) u112 112),(R (R Z2289 u106 106) u112 112)⟩,⟨Z3196,(R (R Z6756 u68 68) u101 101),Z3196,Z3196⟩⟩,⟨⟨(R u79 Z557 79),(R (R Z4792 u86 86) u106 106),(R (R Z7335 u92 92) u101 101),(R u79 Z557 79)⟩,⟨Z1499,Z5655,Z1499,Z1499⟩,⟨(R u113 Z2531 113),Z6212,(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3291 127),(R Z6852 u68 68),(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩,⟨⟨(R u15 Z738 15),(R Z4894 u112 112),Z7488,(R u15 Z738 15)⟩,⟨Z1798,(R (R Z5768 u36 36) u106 106),Z1798,Z1798⟩,⟨(R Z2776 u38 38),(R (R Z6464 u92 92) u101 101),(R Z2776 u38 38),(R Z2776 u38 38)⟩,⟨Z3533,Z6944,Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3745,(R (R Z7115 u92 92) u116 116),(R u1 Z103 1)⟩,⟨Z1082,(R Z5341 u86 86),Z7722,Z1082⟩,⟨Z2143,(R (R Z5982 u68 68) u92 92),Z2143,Z2143⟩,⟨(R u127 Z3061 127),(R Z6692 u116 116),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u88 Z382 88),(R Z4033 u112 112),(R Z7236 u92 92),(R u88 Z382 88)⟩,⟨(R u90 Z1334 90),(R Z5470 u36 36),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2343 u101 101),Z6099,(R Z2343 u101 101),(R Z2343 u101 101)⟩,⟨Z3218,(R Z6780 u68 68),Z3218,Z3218⟩⟩,⟨⟨(R u79 Z647 79),Z4811,Z7360,(R u79 Z647 79)⟩,⟨(R u90 Z1533 90),(R (R Z5689 u106 106) u112 112),(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨(R u49 Z2548 49),(R Z6248 u92 92),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨Z3327,(R Z6879 u68 68),Z3327,Z3327⟩⟩,⟨⟨(R u79 Z755 79),(R Z5083 u86 86),(R Z7611 u101 101),(R u79 Z755 79)⟩,⟨(R (R Z1868 u68 68) u116 116),(R Z5786 u36 36),(R (R Z1868 u68 68) u116 116),(R (R Z1868 u68 68) u116 116)⟩,⟨(R u63 Z2826 63),Z6532,(R u63 Z2826 63),(R u63 Z2826 63)⟩,⟨Z3582,(R Z6981 u92 92),Z3582,Z3582⟩⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3794,Z7143,(R u1 Z200 1)⟩,⟨(R Z1151 u24 24),(R Z5365 u86 86),Z7759,(R Z1151 u24 24)⟩,⟨Z2189,(R Z6013 u68 68),Z2189,Z2189⟩,⟨Z3094,(R Z6718 u68 68),Z3094,Z3094⟩⟩,⟨⟨(R u65 Z450 65),(R Z4634 u112 112),Z7256,(R u65 Z450 65)⟩,⟨Z1381,Z5507,Z1381,Z1381⟩,⟨(R Z2370 u38 38),(R Z6140 u101 101),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨(R u63 Z3237 63),(R Z6813 u68 68),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩,⟨⟨Z693,(R Z4852 u106 106),(R (R Z7426 u92 92) u101 101),Z693⟩,⟨(R Z1627 u24 24),(R Z5714 u36 36),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2632 113),Z6308,(R u113 Z2632 113),(R u113 Z2632 113)⟩,⟨Z3412,Z6899,Z3412,Z3412⟩⟩,⟨⟨(R u49 (R u1 Z830 1) 49),Z5127,(R Z7643 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R (R u102 (R Z1973 u101 101) 102) u104 104),(R Z5833 u112 112),(R (R u102 (R Z1973 u101 101) 102) u104 104),(R (R u102 (R Z1973 u101 101) 102) u104 104)⟩,⟨(R u88 Z2900 88),Z6563,(R u88 Z2900 88),(R u88 Z2900 88)⟩,⟨Z3620,(R (R Z7013 u101 101) u116 116),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3639,Z7026,(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z5135,(R Z7650 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u40 Z1978 40),(R Z5838 u106 106),(R u40 Z1978 40),(R u40 Z1978 40)⟩,⟨(R u49 Z2929 49),(R Z6570 u101 101),(R u49 Z2929 49),(R u49 Z2929 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3810,Z7159,(R u65 Z225 65)⟩,⟨(R u88 Z1159 88),(R Z5371 u86 86),Z7765,(R u88 Z1159 88)⟩,⟨Z2212,(R (R Z6019 u68 68) u116 116),Z2212,Z2212⟩,⟨(R (R Z3119 u92 92) u116 116),(R (R Z6723 u68 68) u101 101),(R (R Z3119 u92 92) u116 116),(R (R Z3119 u92 92) u116 116)⟩⟩,⟨⟨Z477,(R (R Z4660 u106 106) u112 112),Z7263,Z477⟩,⟨(R Z1390 u92 92),Z5595,(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨(R (R Z2397 u106 106) u112 112),(R Z6159 u116 116),(R (R Z2397 u106 106) u112 112),(R (R Z2397 u106 106) u112 112)⟩,⟨(R u63 Z3247 63),(R (R Z6818 u68 68) u92 92),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩,⟨⟨Z702,Z4857,(R Z7433 u92 92),Z702⟩,⟨(R u88 Z1646 88),(R Z5728 u112 112),(R u88 Z1646 88),(R u88 Z1646 88)⟩,⟨(R Z2645 u116 116),Z6316,(R Z2645 u116 116),(R Z2645 u116 116)⟩,⟨Z3451,(R Z6905 u92 92),Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3691,Z7044,(R u65 Z29 65)⟩,⟨(R u84 Z949 84),(R Z5156 u36 36),(R (R Z7679 u92 92) u116 116),(R u84 Z949 84)⟩,⟨(R u40 (R (R Z2053 u36 36) u38 38) 40),(R Z5857 u112 112),(R u40 (R (R Z2053 u36 36) u38 38) 40),(R u40 (R (R Z2053 u36 36) u38 38) 40)⟩,⟨Z2977,(R Z6615 u101 101),Z2977,Z2977⟩⟩,⟨⟨Z284,Z3848,Z7192,Z284⟩,⟨(R u88 (R Z1232 u86 86) 88),(R (R (R Z5399 u86 86) u106 106) u112 112),Z7839,(R u88 (R Z1232 u86 86) 88)⟩,⟨Z2245,Z6043,Z2245,Z2245⟩,⟨(R u127 Z3162 127),(R Z6744 u68 68),(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u15 Z525 15),Z4763,(R Z7290 u116 116),(R u15 Z525 15)⟩,⟨Z1480,(R (R Z5634 u106 106) u112 112),Z1480,Z1480⟩,⟨(R u49 Z2514 49),Z6195,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨Z3264,(R (R Z6836 u68 68) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z722,(R Z4883 u106 106),(R Z7466 u101 101),Z722⟩,⟨(R Z1737 u38 38),(R Z5749 u112 112),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u113 Z2731 113),(R Z6420 u101 101),(R u113 Z2731 113),(R u113 Z2731 113)⟩,⟨Z3498,Z6928,Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3722,(R Z7079 u116 116),(R u65 Z67 65)⟩,⟨Z1049,Z5186,Z7700,Z1049⟩,⟨(R Z2130 u106 106),(R Z5954 u68 68),(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z3018,Z6668,Z3018,Z3018⟩⟩,⟨⟨(R u79 Z335 79),Z3878,Z7223,(R u79 Z335 79)⟩,⟨Z1280,(R Z5416 u86 86),Z1280,Z1280⟩,⟨Z2303,Z6080,Z2303,Z2303⟩,⟨Z3201,(R Z6762 u68 68),Z3201,Z3201⟩⟩,⟨⟨(R (R u76 Z614 76) u92 92),(R Z4797 u86 86),(R Z7342 u92 92),(R (R u76 Z614 76) u92 92)⟩,⟨Z1508,Z5661,Z1508,Z1508⟩,⟨(R u113 Z2536 113),(R Z6222 u116 116),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3299 127),(R (R Z6859 u68 68) u101 101),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4899 u112 112),Z7578,(R u79 Z744 79)⟩,⟨Z1809,(R (R Z5773 u36 36) u106 106),Z1809,Z1809⟩,⟨(R u102 Z2782 102),(R Z6492 u92 92),(R u102 Z2782 102),(R u102 Z2782 102)⟩,⟨Z3542,(R Z6968 u116 116),Z3542,Z3542⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3759,(R Z7120 u101 101),(R u65 Z128 65)⟩,⟨Z1093,(R Z5349 u86 86),(R Z7727 u116 116),Z1093⟩,⟨Z2148,(R Z5991 u68 68),Z2148,Z2148⟩,⟨Z3073,(R Z6703 u116 116),Z3073,Z3073⟩⟩,⟨⟨(R u1 Z411 1),(R (R Z4297 u86 86) u112 112),Z7242,(R u1 Z411 1)⟩,⟨(R u90 Z1339 90),(R Z5489 u106 106),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2349,Z6106,Z2349,Z2349⟩,⟨Z3223,(R (R Z6785 u68 68) u101 101),Z3223,Z3223⟩⟩,⟨⟨(R u79 Z659 79),(R Z4834 u112 112),Z7387,(R u79 Z659 79)⟩,⟨(R u90 Z1545 90),Z5701,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u113 Z2573 113),(R Z6264 u101 101),(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3353,Z6884,Z3353,Z3353⟩⟩,⟨⟨(R u15 Z762 15),Z5091,(R Z7631 u116 116),(R u15 Z762 15)⟩,⟨(R Z1892 u38 38),(R (R Z5819 u106 106) u112 112),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u127 Z2846 127),(R Z6539 u101 101),(R u127 Z2846 127),(R u127 Z2846 127)⟩,⟨Z3589,Z6988,Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3645,Z7030,(R u1 Z8 1)⟩,⟨(R Z887 u20 20),Z5140,(R Z7656 u92 92),(R Z887 u20 20)⟩,⟨(R u40 Z1984 40),(R Z5844 u106 106),(R u40 Z1984 40),(R u40 Z1984 40)⟩,⟨(R u113 Z2946 113),Z6584,(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R Z244 u101 101),Z3816,Z7163,(R Z244 u101 101)⟩,⟨Z1167,(R (R (R Z5378 u36 36) u86 86) u112 112),(R Z7772 u101 101),Z1167⟩,⟨Z2219,(R Z6024 u68 68),Z2219,Z2219⟩,⟨(R (R Z3123 u92 92) u116 116),(R Z6729 u68 68),(R (R Z3123 u92 92) u116 116),(R (R Z3123 u92 92) u116 116)⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R Z4709 u112 112),(R Z7271 u101 101),(R (R Z483 u12 12) u26 26)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u26 26),(R Z5604 u112 112),(R (R (R Z1415 u12 12) u20 20) u26 26),(R (R (R Z1415 u12 12) u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2420 15) 63),Z6166,(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u127 Z3251 127),(R (R Z6823 u68 68) u92 92),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩,⟨⟨Z708,(R Z4862 u36 36),Z7442,Z708⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z5733 u106 106),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R (R Z2670 u20 20) u36 36),Z6334,(R (R Z2670 u20 20) u36 36),(R (R Z2670 u20 20) u36 36)⟩,⟨Z3456,(R Z6909 u101 101),Z3456,Z3456⟩⟩⟩,⟨⟨⟨Z35,Z3697,(R Z7050 u116 116),Z35⟩,⟨(R u84 Z953 84),(R Z5168 u112 112),(R Z7683 u92 92),(R u84 Z953 84)⟩,⟨Z2086,(R Z5863 u112 112),Z2086,Z2086⟩,⟨(R Z2988 u26 26),(R (R Z6620 u101 101) u116 116),(R Z2988 u26 26),(R Z2988 u26 26)⟩⟩,⟨⟨(R Z294 u86 86),Z3859,Z7197,(R Z294 u86 86)⟩,⟨(R Z1256 u26 26),(R (R Z5404 u86 86) u112 112),(R Z7843 u116 116),(R Z1256 u26 26)⟩,⟨(R (R Z2264 u12 12) u36 36),Z6060,(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨(R u127 Z3166 127),(R Z6748 u68 68),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z4767,Z7306,(R u79 (R u76 Z543 76) 79)⟩,⟨Z1491,Z5646,Z1491,Z1491⟩,⟨(R u49 Z2524 49),Z6199,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3268 63),(R Z6842 u68 68),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩,⟨⟨(R u15 Z728 15),(R Z4887 u106 106),Z7478,(R u15 Z728 15)⟩,⟨Z1765,(R (R Z5761 u36 36) u106 106),Z1765,Z1765⟩,⟨(R Z2750 u101 101),Z6446,(R Z2750 u101 101),(R Z2750 u101 101)⟩,⟨Z3506,(R Z6934 u92 92),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R Z87 u68 68),Z3727,Z7106,(R Z87 u68 68)⟩,⟨Z1069,Z5190,Z7704,Z1069⟩,⟨Z2135,(R Z5960 u68 68),Z2135,Z2135⟩,⟨(R u63 Z3037 63),Z6676,(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u79 Z344 79),Z3882,(R Z7227 u92 92),(R u79 Z344 79)⟩,⟨(R u90 Z1321 90),(R Z5454 u36 36),(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2317,Z6088,Z2317,Z2317⟩,⟨Z3209,(R Z6768 u68 68),Z3209,Z3209⟩⟩,⟨⟨Z618,(R Z4803 u36 36),Z7348,Z618⟩,⟨Z1515,(R Z5669 u36 36),Z1515,Z1515⟩,⟨Z2541,Z6227,Z2541,Z2541⟩,⟨Z3319,(R (R Z6871 u68 68) u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u79 Z748 79),Z4903,Z7587,(R u79 Z748 79)⟩,⟨Z1814,(R (R Z5779 u36 36) u112 112),Z1814,Z1814⟩,⟨(R u102 Z2793 102),Z6512,(R u102 Z2793 102),(R u102 Z2793 102)⟩,⟨Z3559,(R Z6972 u92 92),Z3559,Z3559⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z3763,Z7126,(R (R Z162 u12 12) u20 20)⟩,⟨(R Z1097 u24 24),(R Z5355 u86 86),(R Z7731 u116 116),(R Z1097 u24 24)⟩,⟨Z2152,(R Z5996 u68 68),Z2152,Z2152⟩,⟨Z3084,(R Z6708 u116 116),Z3084,Z3084⟩⟩,⟨⟨(R u65 Z434 65),(R Z4560 u36 36),Z7246,(R u65 Z434 65)⟩,⟨Z1344,(R Z5493 u106 106),Z1344,Z1344⟩,⟨Z2355,(R Z6124 u92 92),Z2355,Z2355⟩,⟨Z3227,(R Z6791 u68 68),Z3227,Z3227⟩⟩,⟨⟨Z676,(R Z4842 u106 106),(R Z7395 u116 116),Z676⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5705,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2577 113),(R Z6282 u116 116),(R u113 Z2577 113),(R u113 Z2577 113)⟩,⟨Z3372,(R Z6889 u92 92),Z3372,Z3372⟩⟩,⟨⟨(R u79 (R u76 Z785 76) 79),Z5099,(R (R Z7635 u92 92) u101 101),(R u79 (R u76 Z785 76) 79)⟩,⟨Z1897,Z5823,Z1897,Z1897⟩,⟨(R u127 Z2852 127),Z6548,(R u127 Z2852 127),(R u127 Z2852 127)⟩,⟨Z3613,Z6995,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3661,(R Z7034 u116 116),(R u65 Z19 65)⟩,⟨(R u90 (R u84 Z905 84) 90),Z5146,(R (R Z7662 u92 92) u101 101),(R u90 (R u84 Z905 84) 90)⟩,⟨(R (R Z2027 u101 101) u104 104),(R (R Z5848 u106 106) u112 112),(R (R Z2027 u101 101) u104 104),(R (R Z2027 u101 101) u104 104)⟩,⟨(R u113 Z2955 113),(R Z6592 u116 116),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z261,Z3827,(R Z7171 u116 116),Z261⟩,⟨(R u88 (R u84 Z1213 84) 88),(R (R Z5390 u86 86) u106 106),(R Z7794 u116 116),(R u88 (R u84 Z1213 84) 88)⟩,⟨Z2230,Z6031,Z2230,Z2230⟩,⟨(R u63 Z3127 63),(R Z6733 u68 68),(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u90 (R u76 Z488 76) 90),(R Z4752 u86 86),Z7282,(R u90 (R u76 Z488 76) 90)⟩,⟨Z1447,(R Z5612 u36 36),Z1447,Z1447⟩,⟨(R u127 (R u79 Z2447 79) 127),Z6175,(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u127 Z3255 127),(R (R Z6827 u68 68) u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩,⟨⟨Z714,(R Z4866 u36 36),(R Z7450 u116 116),Z714⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5737 u106 106),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨Z2700,(R Z6339 u116 116),Z2700,Z2700⟩,⟨Z3465,(R Z6914 u116 116),Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3706,Z7057,(R u1 Z39 1)⟩,⟨(R u88 (R u84 Z997 84) 88),(R (R Z5174 u106 106) u112 112),(R Z7687 u92 92),(R u88 (R u84 Z997 84) 88)⟩,⟨Z2102,Z5868,Z2102,Z2102⟩,⟨Z2992,(R Z6627 u101 101),Z2992,Z2992⟩⟩,⟨⟨(R u15 Z309 15),Z3864,Z7201,(R u15 Z309 15)⟩,⟨(R u90 Z1262 90),(R (R Z5408 u86 86) u112 112),(R Z7849 u116 116),(R u90 Z1262 90)⟩,⟨(R u76 Z2277 76),Z6065,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3188,(R Z6753 u68 68),Z3188,Z3188⟩⟩,⟨⟨(R u79 Z551 79),(R Z4788 u86 86),(R Z7332 u92 92),(R u79 Z551 79)⟩,⟨Z1495,Z5651,Z1495,Z1495⟩,⟨(R u113 Z2528 113),(R Z6204 u101 101),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3272 63),(R Z6847 u68 68),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩,⟨⟨(R u15 Z732 15),Z4891,Z7484,(R u15 Z732 15)⟩,⟨(R Z1789 u36 36),(R Z5765 u36 36),(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2771,(R Z6454 u92 92),Z2771,Z2771⟩,⟨Z3527,Z6941,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3733,(R (R Z7110 u92 92) u101 101),(R u1 Z92 1)⟩,⟨(R Z1074 u86 86),(R (R Z5320 u86 86) u106 106),(R Z7711 u101 101),(R Z1074 u86 86)⟩,⟨Z2140,(R Z5968 u68 68),Z2140,Z2140⟩,⟨(R u127 Z3051 127),Z6688,(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u40 Z366 40),Z3886,(R Z7233 u92 92),(R u40 Z366 40)⟩,⟨(R u90 Z1331 90),(R Z5465 u36 36),(R u90 Z1331 90),(R u90 Z1331 90)⟩,⟨Z2328,Z6094,Z2328,Z2328⟩,⟨Z3214,(R (R Z6776 u68 68) u116 116),Z3214,Z3214⟩⟩,⟨⟨(R u15 Z634 15),Z4808,Z7352,(R u15 Z634 15)⟩,⟨Z1529,(R Z5683 u112 112),Z1529,Z1529⟩,⟨(R u49 Z2545 49),Z6232,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,(R Z6876 u68 68),Z3324,Z3324⟩⟩,⟨⟨(R u79 Z752 79),(R Z5080 u86 86),(R Z7602 u116 116),(R u79 Z752 79)⟩,⟨(R (R Z1865 u104 104) u116 116),(R (R Z5783 u36 36) u112 112),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R u63 Z2814 63),(R Z6524 u116 116),(R u63 Z2814 63),(R u63 Z2814 63)⟩,⟨Z3575,(R Z6978 u92 92),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R (R (R Z166 u12 12) u20 20) u36 36),Z3773,(R Z7134 u116 116),(R (R (R Z166 u12 12) u20 20) u36 36)⟩,⟨(R Z1102 u24 24),(R Z5361 u86 86),Z7755,(R Z1102 u24 24)⟩,⟨Z2156,(R Z6008 u68 68),Z2156,Z2156⟩,⟨Z3089,(R Z6714 u68 68),Z3089,Z3089⟩⟩,⟨⟨(R u65 Z446 65),(R Z4579 u36 36),Z7253,(R u65 Z446 65)⟩,⟨Z1364,(R Z5504 u112 112),Z1364,Z1364⟩,⟨Z2364,Z6132,Z2364,Z2364⟩,⟨(R u63 Z3233 63),(R Z6809 u68 68),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩,⟨⟨Z690,Z4848,(R Z7423 u92 92),Z690⟩,⟨(R u127 (R u79 Z1598 79) 127),(R (R Z5710 u36 36) u106 106),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2597 49),Z6290,(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3380,Z6895,Z3380,Z3380⟩⟩,⟨⟨(R u79 (R u76 Z790 76) 79),(R Z5123 u112 112),(R (R Z7640 u92 92) u116 116),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u102 Z1970 102),Z5829,(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u40 Z2871 40),(R Z6558 u116 116),(R u40 Z2871 40),(R u40 Z2871 40)⟩,⟨Z3617,(R Z7006 u116 116),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3668,Z7040,(R u65 Z24 65)⟩,⟨Z937,(R Z5152 u36 36),(R (R Z7666 u92 92) u101 101),Z937⟩,⟨(R u40 Z2040 40),(R Z5852 u106 106),(R u40 Z2040 40),(R u40 Z2040 40)⟩,⟨Z2965,Z6600,Z2965,Z2965⟩⟩,⟨⟨(R Z272 u38 38),Z3842,Z7187,(R Z272 u38 38)⟩,⟨(R u88 Z1218 88),(R Z5395 u86 86),(R (R Z7815 u101 101) u116 116),(R u88 Z1218 88)⟩,⟨Z2240,Z6036,Z2240,Z2240⟩,⟨(R u127 Z3151 127),(R Z6738 u68 68),(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u90 (R u76 Z499 76) 90),(R Z4758 u36 36),Z7286,(R u90 (R u76 Z499 76) 90)⟩,⟨Z1470,(R Z5625 u106 106),Z1470,Z1470⟩,⟨Z2477,(R Z6188 u92 92),Z2477,Z2477⟩,⟨(R u127 Z3259 127),(R (R Z6831 u68 68) u101 101),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩,⟨⟨Z718,Z4878,(R Z7458 u116 116),Z718⟩,⟨(R (R Z1733 u36 36) u38 38),Z5745,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u49 Z2712 49),Z6406,(R u49 Z2712 49),(R u49 Z2712 49)⟩,⟨Z3491,(R Z6920 u92 92),Z3491,Z3491⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3713,Z7066,(R u1 Z43 1)⟩,⟨Z1026,(R Z5179 u112 112),(R Z7694 u116 116),Z1026⟩,⟨Z2109,Z5872,Z2109,Z2109⟩,⟨(R u90 Z3004 90),Z6660,(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨(R u15 Z318 15),Z3874,Z7218,(R u15 Z318 15)⟩,⟨(R u90 Z1268 90),(R (R Z5412 u86 86) u112 112),(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨Z2295,(R Z6070 u101 101),Z2295,Z2295⟩,⟨Z3197,(R Z6758 u68 68),Z3197,Z3197⟩⟩,⟨⟨(R u76 Z595 76),(R Z4793 u86 86),(R Z7338 u92 92),(R u76 Z595 76)⟩,⟨Z1500,(R Z5656 u106 106),Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z6215,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3292 127),(R (R Z6853 u68 68) u116 116),(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩,⟨⟨(R u15 Z739 15),Z4895,(R Z7569 u92 92),(R u15 Z739 15)⟩,⟨Z1799,(R (R Z5769 u36 36) u106 106),Z1799,Z1799⟩,⟨(R Z2777 u38 38),(R Z6472 u92 92),(R Z2777 u38 38),(R Z2777 u38 38)⟩,⟨Z3536,Z6945,Z3536,Z3536⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3746,(R Z7116 u92 92),(R u1 Z104 1)⟩,⟨Z1083,(R (R Z5342 u36 36) u86 86),Z7723,Z1083⟩,⟨Z2144,(R (R Z5984 u68 68) u92 92),Z2144,Z2144⟩,⟨(R u127 Z3062 127),Z6695,(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u88 Z393 88),(R Z4035 u112 112),(R Z7237 u92 92),(R u88 Z393 88)⟩,⟨(R (R u90 Z1335 90) u92 92),(R Z5471 u36 36),(R (R u90 Z1335 90) u92 92),(R (R u90 Z1335 90) u92 92)⟩,⟨Z2344,Z6100,Z2344,Z2344⟩,⟨Z3219,(R (R Z6781 u68 68) u92 92),Z3219,Z3219⟩⟩,⟨⟨(R u79 Z648 79),Z4812,Z7361,(R u79 Z648 79)⟩,⟨Z1536,(R Z5690 u106 106),Z1536,Z1536⟩,⟨(R u49 Z2549 49),Z6250,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3328,(R Z6880 u68 68),Z3328,Z3328⟩⟩,⟨⟨(R u79 Z757 79),(R (R Z5084 u86 86) u112 112),Z7622,(R u79 Z757 79)⟩,⟨(R (R (R Z1869 u68 68) u104 104) u116 116),(R Z5787 u36 36),(R (R (R Z1869 u68 68) u104 104) u116 116),(R (R (R Z1869 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2834 127),Z6534,(R u127 Z2834 127),(R u127 Z2834 127)⟩,⟨Z3583,Z6982,Z3583,Z3583⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3795,Z7144,(R u1 Z201 1)⟩,⟨(R Z1153 u24 24),(R (R Z5366 u86 86) u106 106),Z7761,(R Z1153 u24 24)⟩,⟨Z2191,(R Z6014 u68 68),Z2191,Z2191⟩,⟨Z3096,(R (R Z6719 u68 68) u92 92),Z3096,Z3096⟩⟩,⟨⟨(R u65 Z452 65),(R Z4635 u112 112),(R Z7257 u101 101),(R u65 Z452 65)⟩,⟨Z1382,Z5508,Z1382,Z1382⟩,⟨(R Z2372 u38 38),Z6148,(R Z2372 u38 38),(R Z2372 u38 38)⟩,⟨(R u63 Z3238 63),(R Z6814 u68 68),(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩,⟨⟨Z694,Z4853,(R Z7429 u92 92),Z694⟩,⟨(R Z1628 u24 24),(R Z5715 u36 36),(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨(R u113 Z2633 113),Z6310,(R u113 Z2633 113),(R u113 Z2633 113)⟩,⟨Z3413,Z6900,Z3413,Z3413⟩⟩,⟨⟨(R u49 (R u1 Z831 1) 49),(R Z5128 u36 36),(R Z7646 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨(R (R u102 (R Z1974 u101 101) 102) u104 104),(R Z5834 u112 112),(R (R u102 (R Z1974 u101 101) 102) u104 104),(R (R u102 (R Z1974 u101 101) 102) u104 104)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6564,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,⟨Z3632,(R Z7015 u101 101),Z3632,Z3632⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3641,Z7027,(R u1 Z5 1)⟩,⟨Z864,Z5136,(R Z7651 u92 92),Z864⟩,⟨(R u40 Z1980 40),(R (R Z5839 u106 106) u112 112),(R u40 Z1980 40),(R u40 Z1980 40)⟩,⟨(R u49 Z2932 49),(R Z6571 u101 101),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3811,(R Z7160 u116 116),(R u65 Z226 65)⟩,⟨(R u88 Z1161 88),(R Z5372 u86 86),(R Z7766 u116 116),(R u88 Z1161 88)⟩,⟨Z2214,(R (R Z6020 u68 68) u116 116),Z2214,Z2214⟩,⟨(R Z3120 u92 92),(R Z6725 u68 68),(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨(R (R Z480 u12 12) u26 26),(R Z4678 u112 112),Z7264,(R (R Z480 u12 12) u26 26)⟩,⟨(R Z1392 u92 92),Z5596,(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2401,(R Z6160 u116 116),Z2401,Z2401⟩,⟨(R u127 Z3248 127),(R (R Z6819 u68 68) u92 92),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩,⟨⟨Z705,Z4858,Z7434,Z705⟩,⟨(R u88 Z1647 88),Z5729,(R u88 Z1647 88),(R u88 Z1647 88)⟩,⟨Z2658,(R Z6318 u101 101),Z2658,Z2658⟩,⟨Z3452,Z6906,Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3692,(R Z7045 u101 101),(R u65 Z30 65)⟩,⟨(R u84 Z950 84),(R Z5165 u106 106),(R Z7680 u92 92),(R u84 Z950 84)⟩,⟨(R u40 (R (R Z2056 u36 36) u38 38) 40),(R Z5858 u112 112),(R u40 (R (R Z2056 u36 36) u38 38) 40),(R u40 (R (R Z2056 u36 36) u38 38) 40)⟩,⟨Z2979,(R Z6616 u101 101),Z2979,Z2979⟩⟩,⟨⟨(R u102 Z286 102),Z3849,Z7193,(R u102 Z286 102)⟩,⟨Z1235,(R (R Z5400 u86 86) u106 106),(R Z7840 u116 116),Z1235⟩,⟨Z2248,Z6044,Z2248,Z2248⟩,⟨(R u127 Z3163 127),(R (R Z6745 u68 68) u116 116),(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u15 Z529 15),(R Z4764 u112 112),(R Z7291 u116 116),(R u15 Z529 15)⟩,⟨Z1481,(R Z5635 u106 106),Z1481,Z1481⟩,⟨(R u49 Z2515 49),Z6196,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u63 Z3265 63),(R Z6837 u68 68),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩,⟨⟨Z723,(R Z4884 u106 106),(R Z7467 u101 101),Z723⟩,⟨(R u102 Z1750 102),Z5750,(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u113 Z2733 113),Z6436,(R u113 Z2733 113),(R u113 Z2733 113)⟩,⟨Z3500,(R Z6929 u116 116),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3724,Z7080,(R u65 Z68 65)⟩,⟨Z1063,(R Z5187 u112 112),Z7701,Z1063⟩,⟨(R Z2131 u106 106),(R Z5955 u68 68),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R u63 Z3024 63),Z6670,(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z340 79),Z3879,(R Z7224 u116 116),(R u79 Z340 79)⟩,⟨Z1287,(R Z5417 u86 86),Z1287,Z1287⟩,⟨Z2304,Z6083,Z2304,Z2304⟩,⟨Z3202,(R Z6763 u68 68),Z3202,Z3202⟩⟩,⟨⟨(R (R u76 (R Z615 u68 68) 76) u92 92),(R Z4798 u86 86),Z7343,(R (R u76 (R Z615 u68 68) 76) u92 92)⟩,⟨Z1509,Z5662,Z1509,Z1509⟩,⟨(R u113 Z2537 113),(R Z6223 u116 116),(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R Z3316 u112 112),(R (R (R Z6860 u68 68) u101 101) u116 116),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4900 u112 112),Z7583,(R u79 Z745 79)⟩,⟨Z1811,(R (R Z5775 u36 36) u112 112),Z1811,Z1811⟩,⟨(R u102 Z2787 102),Z6494,(R u102 Z2787 102),(R u102 Z2787 102)⟩,⟨Z3543,Z6969,Z3543,Z3543⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3760,Z7123,(R u65 Z129 65)⟩,⟨Z1094,(R Z5351 u86 86),Z7728,Z1094⟩,⟨Z2149,(R Z5992 u68 68),Z2149,Z2149⟩,⟨Z3075,(R Z6704 u116 116),Z3075,Z3075⟩⟩,⟨⟨(R u1 Z414 1),(R Z4301 u86 86),Z7243,(R u1 Z414 1)⟩,⟨(R (R u90 Z1340 90) u92 92),(R (R Z5490 u106 106) u112 112),(R (R u90 Z1340 90) u92 92),(R (R u90 Z1340 90) u92 92)⟩,⟨Z2351,Z6108,Z2351,Z2351⟩,⟨Z3224,(R Z6787 u68 68),Z3224,Z3224⟩⟩,⟨⟨(R u79 Z660 79),Z4837,Z7390,(R u79 Z660 79)⟩,⟨(R Z1550 u86 86),(R Z5702 u112 112),(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨(R u113 Z2574 113),Z6272,(R u113 Z2574 113),(R u113 Z2574 113)⟩,⟨Z3355,Z6885,Z3355,Z3355⟩⟩,⟨⟨(R u15 Z766 15),(R Z5092 u36 36),Z7632,(R u15 Z766 15)⟩,⟨(R Z1893 u38 38),(R Z5820 u106 106),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u127 Z2847 127),(R Z6540 u101 101),(R u127 Z2847 127),(R u127 Z2847 127)⟩,⟨Z3591,(R Z6989 u116 116),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3647,(R Z7031 u116 116),(R u1 Z9 1)⟩,⟨(R (R Z888 u20 20) u26 26),(R Z5141 u106 106),(R (R Z7657 u92 92) u116 116),(R (R Z888 u20 20) u26 26)⟩,⟨Z2022,(R Z5845 u106 106),Z2022,Z2022⟩,⟨(R u113 Z2947 113),Z6587,(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨Z247,Z3817,Z7166,Z247⟩,⟨Z1168,(R (R Z5379 u36 36) u86 86),(R Z7774 u101 101),Z1168⟩,⟨Z2223,(R Z6026 u68 68),Z2223,Z2223⟩,⟨Z3124,(R Z6730 u68 68),Z3124,Z3124⟩⟩,⟨⟨(R Z484 u26 26),(R Z4711 u112 112),Z7279,(R Z484 u26 26)⟩,⟨(R (R Z1416 u20 20) u26 26),Z5607,(R (R Z1416 u20 20) u26 26),(R (R Z1416 u20 20) u26 26)⟩,⟨(R u63 (R u15 Z2421 15) 63),Z6168,(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u127 Z3252 127),(R (R Z6824 u68 68) u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩,⟨⟨Z711,(R Z4863 u36 36),Z7443,Z711⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z5734 u106 106) u112 112),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R (R Z2671 u20 20) u36 36),Z6335,(R (R Z2671 u20 20) u36 36),(R (R Z2671 u20 20) u36 36)⟩,⟨Z3458,Z6911,Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3699,Z7051,(R u1 Z36 1)⟩,⟨Z962,Z5169,(R Z7684 u92 92),Z962⟩,⟨Z2087,(R Z5864 u112 112),Z2087,Z2087⟩,⟨(R Z2989 u26 26),(R Z6622 u101 101),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z300,Z3860,Z7198,Z300⟩,⟨(R Z1257 u26 26),(R Z5405 u86 86),Z7845,(R Z1257 u26 26)⟩,⟨(R (R Z2267 u12 12) u36 36),Z6062,(R (R Z2267 u12 12) u36 36),(R (R Z2267 u12 12) u36 36)⟩,⟨Z3175,(R Z6749 u68 68),Z3175,Z3175⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),(R Z4784 u86 86),(R Z7320 u92 92),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1492,(R Z5647 u112 112),Z1492,Z1492⟩,⟨(R u113 Z2525 113),Z6200,(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3269 63),(R Z6844 u68 68),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩,⟨⟨(R u15 Z729 15),(R Z4888 u106 106),Z7479,(R u15 Z729 15)⟩,⟨Z1785,(R Z5762 u36 36),Z1785,Z1785⟩,⟨Z2753,Z6448,Z2753,Z2753⟩,⟨Z3517,Z6935,Z3517,Z3517⟩⟩⟩,⟨⟨⟨Z88,Z3729,(R Z7107 u92 92),Z88⟩,⟨(R Z1070 u86 86),Z5191,(R Z7708 u101 101),(R Z1070 u86 86)⟩,⟨Z2137,(R Z5962 u68 68),Z2137,Z2137⟩,⟨(R u127 Z3045 127),(R Z6679 u116 116),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u79 Z346 79),Z3883,(R Z7228 u92 92),(R u79 Z346 79)⟩,⟨(R u90 Z1322 90),(R Z5457 u106 106),(R u90 Z1322 90),(R u90 Z1322 90)⟩,⟨Z2318,(R Z6090 u116 116),Z2318,Z2318⟩,⟨Z3211,(R (R Z6771 u68 68) u101 101),Z3211,Z3211⟩⟩,⟨⟨(R u15 Z620 15),Z4805,Z7349,(R u15 Z620 15)⟩,⟨Z1516,(R Z5670 u36 36),Z1516,Z1516⟩,⟨(R u49 Z2542 49),Z6228,(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨Z3320,(R Z6872 u68 68),Z3320,Z3320⟩⟩,⟨⟨(R u79 Z749 79),(R Z5075 u86 86),(R Z7594 u116 116),(R u79 Z749 79)⟩,⟨Z1815,(R Z5780 u36 36),Z1815,Z1815⟩,⟨(R u102 Z2796 102),Z6518,(R u102 Z2796 102),(R u102 Z2796 102)⟩,⟨Z3560,(R Z6973 u92 92),Z3560,Z3560⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3764,Z7127,(R (R Z163 u12 12) u36 36)⟩,⟨(R Z1098 u24 24),(R (R Z5356 u86 86) u106 106),Z7732,(R Z1098 u24 24)⟩,⟨Z2153,(R (R Z5998 u68 68) u101 101),Z2153,Z2153⟩,⟨Z3085,Z6711,Z3085,Z3085⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4574 u36 36) u112 112),Z7247,(R u65 Z437 65)⟩,⟨Z1345,(R Z5495 u112 112),Z1345,Z1345⟩,⟨Z2358,Z6128,Z2358,Z2358⟩,⟨Z3228,(R Z6792 u68 68),Z3228,Z3228⟩⟩,⟨⟨Z682,(R Z4845 u112 112),Z7397,Z682⟩,⟨(R u63 (R u15 Z1573 15) 63),Z5706,(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R Z2593 u116 116),(R Z6284 u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,⟨Z3373,Z6890,Z3373,Z3373⟩⟩,⟨⟨(R u79 Z786 79),Z5115,(R Z7637 u92 92),(R u79 Z786 79)⟩,⟨(R u102 Z1967 102),(R Z5824 u112 112),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨Z2855,Z6551,Z2855,Z2855⟩,⟨Z3614,Z6999,Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R Z7035 u116 116),(R u65 Z20 65)⟩,⟨Z917,Z5147,(R (R Z7663 u92 92) u101 101),Z917⟩,⟨(R Z2028 u104 104),(R (R Z5849 u106 106) u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u113 Z2956 113),Z6594,(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z264,Z3830,Z7172,Z264⟩,⟨(R u88 (R u84 Z1214 84) 88),(R Z5391 u86 86),Z7796,(R u88 (R u84 Z1214 84) 88)⟩,⟨Z2236,Z6032,Z2236,Z2236⟩,⟨(R u63 Z3128 63),(R Z6735 u68 68),(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u90 Z491 90),Z4753,Z7283,(R u90 Z491 90)⟩,⟨Z1452,(R (R Z5613 u36 36) u112 112),Z1452,Z1452⟩,⟨(R u40 Z2465 40),Z6176,(R u40 Z2465 40),(R u40 Z2465 40)⟩,⟨(R u127 Z3256 127),(R (R Z6828 u68 68) u92 92),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨Z715,(R Z4867 u36 36),Z7451,Z715⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5739 u112 112),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u49 Z2705 49),Z6342,(R u49 Z2705 49),(R u49 Z2705 49)⟩,⟨Z3467,Z6915,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3707,Z7058,(R u1 Z40 1)⟩,⟨(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116),(R Z5175 u106 106),Z7691,(R (R (R u84 (R Z1020 u68 68) 84) u92 92) u116 116)⟩,⟨Z2104,(R Z5869 u112 112),Z2104,Z2104⟩,⟨(R u90 Z2995 90),(R Z6628 u101 101),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨(R u15 Z314 15),Z3866,(R Z7215 u92 92),(R u15 Z314 15)⟩,⟨(R u90 Z1264 90),(R Z5409 u86 86),(R Z7850 u116 116),(R u90 Z1264 90)⟩,⟨(R u76 Z2278 76),Z6066,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3194,(R Z6754 u68 68),Z3194,Z3194⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4789 u36 36) u86 86),(R Z7333 u92 92),(R u79 Z555 79)⟩,⟨Z1496,Z5652,Z1496,Z1496⟩,⟨(R u113 Z2529 113),Z6210,(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 Z3273 63),(R (R Z6848 u68 68) u101 101),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩,⟨⟨(R u15 Z734 15),Z4892,Z7485,(R u15 Z734 15)⟩,⟨Z1796,(R Z5766 u36 36),Z1796,Z1796⟩,⟨(R Z2774 u38 38),(R Z6456 u92 92),(R Z2774 u38 38),(R Z2774 u38 38)⟩,⟨Z3528,Z6942,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3735,(R Z7113 u92 92),(R u1 Z100 1)⟩,⟨Z1075,(R (R Z5323 u86 86) u112 112),Z7719,Z1075⟩,⟨Z2141,(R Z5970 u68 68),Z2141,Z2141⟩,⟨(R u127 Z3056 127),(R Z6690 u116 116),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u40 Z371 40),(R Z3987 u86 86),(R Z7234 u92 92),(R u40 Z371 40)⟩,⟨(R u90 Z1332 90),(R (R Z5466 u36 36) u106 106),(R u90 Z1332 90),(R u90 Z1332 90)⟩,⟨Z2340,Z6095,Z2340,Z2340⟩,⟨Z3215,(R Z6777 u68 68),Z3215,Z3215⟩⟩,⟨⟨(R u79 Z645 79),(R Z4809 u112 112),Z7356,(R u79 Z645 79)⟩,⟨Z1530,Z5684,Z1530,Z1530⟩,⟨(R u49 Z2546 49),Z6244,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨Z3325,(R Z6877 u68 68),Z3325,Z3325⟩⟩,⟨⟨(R u79 Z753 79),(R (R Z5081 u86 86) u106 106),Z7604,(R u79 Z753 79)⟩,⟨(R (R Z1866 u68 68) u104 104),(R (R Z5784 u36 36) u112 112),(R (R Z1866 u68 68) u104 104),(R (R Z1866 u68 68) u104 104)⟩,⟨(R u63 Z2815 63),Z6528,(R u63 Z2815 63),(R u63 Z2815 63)⟩,⟨Z3579,(R (R Z6979 u92 92) u116 116),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R (R (R Z167 u12 12) u20 20) u36 36),Z3774,Z7136,(R (R (R Z167 u12 12) u20 20) u36 36)⟩,⟨Z1129,(R Z5362 u86 86),(R Z7756 u116 116),Z1129⟩,⟨Z2160,(R Z6011 u68 68),Z2160,Z2160⟩,⟨Z3091,(R Z6715 u68 68),Z3091,Z3091⟩⟩,⟨⟨(R u65 Z447 65),(R Z4580 u36 36),(R Z7254 u116 116),(R u65 Z447 65)⟩,⟨Z1366,(R Z5505 u112 112),Z1366,Z1366⟩,⟨Z2367,Z6136,Z2367,Z2367⟩,⟨(R u63 Z3234 63),(R (R Z6810 u68 68) u101 101),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩,⟨⟨Z691,(R Z4849 u36 36),(R Z7424 u92 92),Z691⟩,⟨(R u127 (R u79 Z1599 79) 127),(R Z5712 u36 36),(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2598 49),Z6291,(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3395,Z6897,Z3395,Z3395⟩⟩,⟨⟨(R u49 (R u1 Z821 1) 49),Z5124,(R Z7641 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨(R (R u102 (R Z1971 u101 101) 102) u104 104),Z5830,(R (R u102 (R Z1971 u101 101) 102) u104 104),(R (R u102 (R Z1971 u101 101) 102) u104 104)⟩,⟨(R Z2881 u24 24),(R Z6559 u116 116),(R Z2881 u24 24),(R Z2881 u24 24)⟩,⟨Z3618,Z7007,Z3618,Z3618⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3670,(R Z7041 u92 92),(R u65 Z25 65)⟩,⟨(R Z940 u20 20),(R (R Z5153 u36 36) u112 112),(R Z7674 u92 92),(R Z940 u20 20)⟩,⟨(R u40 Z2050 40),(R Z5853 u112 112),(R u40 Z2050 40),(R u40 Z2050 40)⟩,⟨Z2968,(R Z6607 u101 101),Z2968,Z2968⟩⟩,⟨⟨Z275,Z3843,Z7189,Z275⟩,⟨(R u88 (R u84 Z1225 84) 88),(R Z5396 u86 86),(R (R Z7816 u101 101) u116 116),(R u88 (R u84 Z1225 84) 88)⟩,⟨Z2241,Z6039,Z2241,Z2241⟩,⟨(R u127 Z3152 127),(R Z6739 u68 68),(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u90 Z502 90),Z4760,(R Z7287 u116 116),(R u90 Z502 90)⟩,⟨Z1471,Z5627,Z1471,Z1471⟩,⟨(R u49 Z2509 49),Z6190,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3260 127),(R Z6833 u68 68),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩,⟨⟨Z719,(R Z4879 u112 112),Z7459,Z719⟩,⟨(R (R Z1734 u36 36) u38 38),Z5746,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u49 Z2717 49),Z6410,(R u49 Z2717 49),(R u49 Z2717 49)⟩,⟨Z3493,Z6921,Z3493,Z3493⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3716,Z7067,(R u1 Z44 1)⟩,⟨Z1038,Z5180,Z7695,Z1038⟩,⟨Z2121,Z5882,Z2121,Z2121⟩,⟨(R u90 Z3006 90),(R Z6663 u116 116),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R u15 Z320 15),Z3875,(R Z7219 u101 101),(R u15 Z320 15)⟩,⟨Z1273,(R (R Z5413 u86 86) u112 112),Z1273,Z1273⟩,⟨Z2300,(R Z6071 u101 101),Z2300,Z2300⟩,⟨Z3198,(R Z6759 u68 68),Z3198,Z3198⟩⟩,⟨⟨(R u76 Z604 76),(R Z4794 u86 86),(R Z7339 u92 92),(R u76 Z604 76)⟩,⟨Z1502,Z5658,Z1502,Z1502⟩,⟨(R u113 Z2533 113),Z6218,(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3294 127),(R Z6854 u68 68),(R u127 Z3294 127),(R u127 Z3294 127)⟩⟩,⟨⟨(R u15 Z741 15),Z4896,(R Z7574 u92 92),(R u15 Z741 15)⟩,⟨Z1800,(R (R (R Z5770 u36 36) u106 106) u112 112),Z1800,Z1800⟩,⟨(R Z2778 u38 38),(R Z6480 u92 92),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3538,(R Z6959 u92 92),Z3538,Z3538⟩⟩⟩,⟨⟨⟨Z113,Z3747,(R Z7117 u92 92),Z113⟩,⟨Z1084,(R Z5344 u86 86),(R Z7724 u116 116),Z1084⟩,⟨Z2145,(R Z5986 u68 68),Z2145,Z2145⟩,⟨(R u127 Z3063 127),Z6696,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R (R Z401 u68 68) u104 104),Z4045,Z7238,(R (R Z401 u68 68) u104 104)⟩,⟨(R (R u90 Z1336 90) u92 92),(R Z5481 u106 106),(R (R u90 Z1336 90) u92 92),(R (R u90 Z1336 90) u92 92)⟩,⟨(R Z2345 u101 101),Z6102,(R Z2345 u101 101),(R Z2345 u101 101)⟩,⟨Z3220,(R Z6782 u68 68),Z3220,Z3220⟩⟩,⟨⟨(R u79 Z656 79),(R Z4828 u36 36),(R Z7367 u116 116),(R u79 Z656 79)⟩,⟨(R u90 Z1538 90),(R Z5694 u112 112),(R u90 Z1538 90),(R u90 Z1538 90)⟩,⟨(R u49 Z2550 49),Z6252,(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3349,(R (R Z6881 u68 68) u116 116),Z3349,Z3349⟩⟩,⟨⟨Z758,(R Z5085 u86 86),Z7626,Z758⟩,⟨(R (R (R Z1870 u68 68) u104 104) u116 116),(R Z5788 u36 36),(R (R (R Z1870 u68 68) u104 104) u116 116),(R (R (R Z1870 u68 68) u104 104) u116 116)⟩,⟨(R u127 Z2837 127),Z6535,(R u127 Z2837 127),(R u127 Z2837 127)⟩,⟨Z3585,Z6983,Z3585,Z3585⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3797,(R (R Z7149 u101 101) u116 116),(R u1 Z207 1)⟩,⟨(R Z1154 u24 24),(R Z5367 u86 86),Z7762,(R Z1154 u24 24)⟩,⟨Z2203,(R Z6015 u68 68),Z2203,Z2203⟩,⟨Z3100,(R Z6720 u68 68),Z3100,Z3100⟩⟩,⟨⟨Z455,(R Z4636 u112 112),Z7259,Z455⟩,⟨Z1387,Z5587,Z1387,Z1387⟩,⟨(R u102 Z2382 102),Z6152,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨(R u63 Z3239 63),(R (R Z6815 u68 68) u116 116),(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩,⟨⟨Z695,Z4854,(R Z7430 u92 92),Z695⟩,⟨Z1629,(R Z5716 u36 36),Z1629,Z1629⟩,⟨(R u113 Z2634 113),Z6311,(R u113 Z2634 113),(R u113 Z2634 113)⟩,⟨Z3417,Z6901,Z3417,Z3417⟩⟩,⟨⟨(R u113 (R u65 Z847 65) 113),Z5130,(R Z7647 u92 92),(R u113 (R u65 Z847 65) 113)⟩,⟨(R u102 (R Z1975 u101 101) 102),Z5835,(R u102 (R Z1975 u101 101) 102),(R u102 (R Z1975 u101 101) 102)⟩,⟨Z2912,Z6566,Z2912,Z2912⟩,⟨Z3633,Z7023,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3642,(R Z7028 u116 116),(R u1 Z6 1)⟩,⟨(R (R Z885 u20 20) u26 26),Z5137,(R (R Z7652 u92 92) u101 101),(R (R Z885 u20 20) u26 26)⟩,⟨(R u40 Z1981 40),(R Z5840 u106 106),(R u40 Z1981 40),(R u40 Z1981 40)⟩,⟨(R u113 Z2940 113),(R Z6572 u101 101),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3813,Z7161,(R u65 Z232 65)⟩,⟨(R u88 Z1162 88),(R (R Z5374 u36 36) u86 86),(R Z7767 u116 116),(R u88 Z1162 88)⟩,⟨Z2217,(R Z6022 u68 68),Z2217,Z2217⟩,⟨(R (R Z3121 u92 92) u116 116),(R Z6727 u68 68),(R (R Z3121 u92 92) u116 116),(R (R Z3121 u92 92) u116 116)⟩⟩,⟨⟨(R Z481 u12 12),(R Z4680 u112 112),(R (R Z7269 u101 101) u116 116),(R Z481 u12 12)⟩,⟨Z1393,(R Z5598 u36 36),Z1393,Z1393⟩,⟨(R u63 (R u15 Z2411 15) 63),Z6163,(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u127 Z3249 127),(R (R Z6820 u68 68) u92 92),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨Z706,(R Z4860 u36 36),Z7440,Z706⟩,⟨(R u88 Z1652 88),Z5730,(R u88 Z1652 88),(R u88 Z1652 88)⟩,⟨(R Z2668 u36 36),(R Z6320 u101 101),(R Z2668 u36 36),(R Z2668 u36 36)⟩,⟨Z3454,Z6907,Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3694,Z7047,(R u65 Z31 65)⟩,⟨(R u84 Z951 84),Z5166,(R Z7681 u92 92),(R u84 Z951 84)⟩,⟨Z2083,(R Z5859 u112 112),Z2083,Z2083⟩,⟨Z2986,(R (R Z6618 u101 101) u116 116),Z2986,Z2986⟩⟩,⟨⟨(R u102 Z288 102),Z3854,(R Z7194 u101 101),(R u102 Z288 102)⟩,⟨Z1247,(R (R Z5401 u86 86) u106 106),(R Z7841 u116 116),Z1247⟩,⟨Z2254,Z6052,Z2254,Z2254⟩,⟨(R u127 Z3164 127),(R Z6746 u68 68),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u15 Z531 15),Z4765,Z7292,(R u15 Z531 15)⟩,⟨Z1482,(R Z5637 u106 106),Z1482,Z1482⟩,⟨(R u49 Z2517 49),Z6197,(R u49 Z2517 49),(R u49 Z2517 49)⟩,⟨(R u63 Z3266 63),(R Z6838 u68 68),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩,⟨⟨(R u15 Z726 15),(R (R Z4885 u106 106) u112 112),Z7475,(R u15 Z726 15)⟩,⟨(R u102 Z1751 102),Z5751,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u113 Z2739 113),(R Z6440 u116 116),(R u113 Z2739 113),(R u113 Z2739 113)⟩,⟨Z3503,Z6930,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3725,Z7081,(R u65 Z70 65)⟩,⟨Z1064,(R Z5188 u112 112),(R Z7702 u116 116),Z1064⟩,⟨(R Z2133 u106 106),(R Z5956 u68 68),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u63 Z3025 63),Z6672,(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨(R u79 Z341 79),Z3880,Z7225,(R u79 Z341 79)⟩,⟨(R u90 Z1319 90),(R Z5436 u106 106),(R u90 Z1319 90),(R u90 Z1319 90)⟩,⟨Z2312,Z6084,Z2312,Z2312⟩,⟨Z3203,(R Z6766 u68 68),Z3203,Z3203⟩⟩,⟨⟨(R (R u76 (R Z616 u68 68) 76) u92 92),Z4801,Z7344,(R (R u76 (R Z616 u68 68) 76) u92 92)⟩,⟨Z1510,(R Z5664 u36 36),Z1510,Z1510⟩,⟨(R u113 Z2538 113),(R Z6224 u116 116),(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨Z3317,(R (R Z6862 u68 68) u101 101),Z3317,Z3317⟩⟩,⟨⟨(R u79 Z746 79),Z4901,Z7584,(R u79 Z746 79)⟩,⟨Z1812,(R Z5776 u36 36),Z1812,Z1812⟩,⟨Z2790,Z6496,Z2790,Z2790⟩,⟨Z3553,Z6970,Z3553,Z3553⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3761,Z7124,(R u65 Z130 65)⟩,⟨Z1095,(R Z5352 u86 86),Z7729,Z1095⟩,⟨Z2150,(R Z5994 u68 68),Z2150,Z2150⟩,⟨Z3080,(R Z6706 u116 116),Z3080,Z3080⟩⟩,⟨⟨(R u1 Z415 1),(R Z4303 u86 86),Z7244,(R u1 Z415 1)⟩,⟨Z1341,(R Z5491 u106 106),Z1341,Z1341⟩,⟨Z2352,Z6112,Z2352,Z2352⟩,⟨Z3225,(R Z6789 u68 68),Z3225,Z3225⟩⟩,⟨⟨Z669,Z4838,Z7391,Z669⟩,⟨(R u63 (R u15 Z1563 15) 63),(R Z5703 u112 112),(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨(R u113 Z2575 113),Z6276,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3357,Z6886,Z3357,Z3357⟩⟩,⟨⟨(R u15 Z767 15),(R Z5095 u106 106),(R Z7633 u92 92),(R u15 Z767 15)⟩,⟨(R Z1894 u38 38),(R Z5821 u106 106),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2849 127),Z6546,(R u127 Z2849 127),(R u127 Z2849 127)⟩,⟨Z3595,Z6990,Z3595,Z3595⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3649,Z7032,(R u1 Z12 1)⟩,⟨(R Z889 u26 26),(R Z5144 u112 112),(R Z7658 u92 92),(R Z889 u26 26)⟩,⟨(R (R Z2024 u101 101) u104 104),(R Z5846 u106 106),(R (R Z2024 u101 101) u104 104),(R (R Z2024 u101 101) u104 104)⟩,⟨(R u113 Z2952 113),Z6588,(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨Z250,Z3823,Z7169,Z250⟩,⟨Z1171,(R (R Z5380 u36 36) u86 86),Z7792,Z1171⟩,⟨Z2224,(R Z6027 u68 68),Z2224,Z2224⟩,⟨(R u63 Z3125 63),(R Z6731 u68 68),(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R (R Z485 u12 12) u26 26),(R Z4714 u112 112),(R Z7280 u116 116),(R (R Z485 u12 12) u26 26)⟩,⟨(R (R (R Z1418 u12 12) u20 20) u26 26),(R Z5609 u36 36),(R (R (R Z1418 u12 12) u20 20) u26 26),(R (R (R Z1418 u12 12) u20 20) u26 26)⟩,⟨(R u127 (R u79 Z2443 79) 127),Z6172,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u127 Z3253 127),(R (R Z6825 u68 68) u92 92),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩,⟨⟨Z712,(R (R Z4864 u36 36) u112 112),Z7448,Z712⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5735 u106 106),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R (R Z2672 u20 20) u36 36),Z6336,(R (R Z2672 u20 20) u36 36),(R (R Z2672 u20 20) u36 36)⟩,⟨Z3460,Z6912,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3701,Z7052,(R u1 Z37 1)⟩,⟨Z963,Z5170,(R (R Z7685 u92 92) u116 116),Z963⟩,⟨Z2095,(R Z5865 u112 112),Z2095,Z2095⟩,⟨(R Z2990 u26 26),(R Z6623 u101 101),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨(R u15 Z305 15),Z3861,(R Z7199 u116 116),(R u15 Z305 15)⟩,⟨(R Z1259 u26 26),(R Z5406 u86 86),(R Z7846 u116 116),(R Z1259 u26 26)⟩,⟨(R (R Z2268 u12 12) u36 36),Z6063,(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨Z3177,(R Z6751 u68 68),Z3177,Z3177⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),(R Z4786 u86 86),Z7330,(R u79 (R u76 Z545 76) 79)⟩,⟨Z1493,(R Z5648 u112 112),Z1493,Z1493⟩,⟨(R u113 Z2526 113),(R Z6202 u101 101),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 Z3270 63),(R (R Z6845 u68 68) u116 116),(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4889,Z7481,(R u15 Z730 15)⟩,⟨(R Z1786 u36 36),(R Z5763 u36 36),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨Z2766,(R Z6450 u92 92),Z2766,Z2766⟩,⟨Z3521,Z6936,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3730,(R Z7108 u92 92),(R u1 Z90 1)⟩,⟨(R Z1071 u86 86),Z5192,(R (R Z7709 u101 101) u116 116),(R Z1071 u86 86)⟩,⟨Z2138,(R Z5964 u68 68),Z2138,Z2138⟩,⟨(R u127 Z3049 127),(R Z6680 u116 116),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z349,Z3884,(R Z7229 u92 92),Z349⟩,⟨(R u90 Z1323 90),(R Z5460 u112 112),(R u90 Z1323 90),(R u90 Z1323 90)⟩,⟨Z2321,(R Z6091 u116 116),Z2321,Z2321⟩,⟨Z3212,(R Z6773 u68 68),Z3212,Z3212⟩⟩,⟨⟨(R u15 Z621 15),(R Z4806 u106 106),(R Z7350 u116 116),(R u15 Z621 15)⟩,⟨Z1520,(R Z5671 u36 36),Z1520,Z1520⟩,⟨(R u49 Z2543 49),Z6230,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3321,(R Z6873 u68 68),Z3321,Z3321⟩⟩,⟨⟨(R u79 Z750 79),(R Z5077 u86 86),Z7595,(R u79 Z750 79)⟩,⟨Z1817,(R Z5781 u36 36),Z1817,Z1817⟩,⟨(R Z2801 u86 86),Z6520,(R Z2801 u86 86),(R Z2801 u86 86)⟩,⟨Z3561,(R (R Z6974 u92 92) u101 101),Z3561,Z3561⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3765,Z7131,(R (R Z164 u20 20) u36 36)⟩,⟨(R Z1099 u24 24),(R (R Z5359 u86 86) u112 112),Z7737,(R Z1099 u24 24)⟩,⟨Z2154,(R (R Z5999 u68 68) u101 101),Z2154,Z2154⟩,⟨Z3086,Z6712,Z3086,Z3086⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4576 u36 36) u112 112),Z7251,(R u65 Z440 65)⟩,⟨Z1361,Z5496,Z1361,Z1361⟩,⟨Z2360,Z6130,Z2360,Z2360⟩,⟨Z3229,(R (R Z6806 u68 68) u92 92),Z3229,Z3229⟩⟩,⟨⟨Z688,Z4846,(R Z7420 u116 116),Z688⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5707,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨Z2594,Z6287,Z2594,Z2594⟩,⟨Z3375,Z6891,Z3375,Z3375⟩⟩,⟨⟨(R u79 Z787 79),(R Z5117 u36 36),(R Z7638 u92 92),(R u79 Z787 79)⟩,⟨(R u102 Z1968 102),Z5825,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨Z2859,Z6555,Z2859,Z2859⟩,⟨Z3615,Z7000,Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,Z7036,(R u65 Z21 65)⟩,⟨Z934,(R Z5149 u36 36),(R (R (R Z7664 u92 92) u101 101) u116 116),Z934⟩,⟨(R u40 Z2038 40),(R Z5850 u106 106),(R u40 Z2038 40),(R u40 Z2038 40)⟩,⟨(R u113 Z2958 113),Z6595,(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R Z269 u38 38),Z3831,Z7175,(R Z269 u38 38)⟩,⟨(R u88 (R u84 Z1215 84) 88),(R (R Z5393 u86 86) u112 112),(R (R Z7812 u101 101) u116 116),(R u88 (R u84 Z1215 84) 88)⟩,⟨Z2237,Z6034,Z2237,Z2237⟩,⟨(R u63 Z3139 63),(R (R Z6736 u68 68) u92 92),(R u63 Z3139 63),(R u63 Z3139 63)⟩⟩,⟨⟨(R u76 Z496 76),Z4756,(R Z7284 u116 116),(R u76 Z496 76)⟩,⟨Z1465,(R Z5614 u36 36),Z1465,Z1465⟩,⟨(R u40 Z2468 40),Z6182,(R u40 Z2468 40),(R u40 Z2468 40)⟩,⟨(R u127 Z3257 127),(R Z6829 u68 68),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩,⟨⟨Z716,(R Z4876 u106 106),Z7452,Z716⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5743 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2706 49),Z6343,(R u49 Z2706 49),(R u49 Z2706 49)⟩,⟨Z3488,Z6916,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3708,(R Z7060 u101 101),(R u1 Z41 1)⟩,⟨Z1023,(R Z5176 u106 106),Z7692,Z1023⟩,⟨Z2107,(R Z5870 u112 112),Z2107,Z2107⟩,⟨(R u90 Z2998 90),Z6656,(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨(R u15 Z315 15),Z3868,Z7216,(R u15 Z315 15)⟩,⟨(R u90 Z1265 90),(R Z5410 u86 86),Z7851,(R u90 Z1265 90)⟩,⟨(R u76 Z2288 76),Z6067,(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3195,(R Z6755 u68 68),Z3195,Z3195⟩⟩,⟨⟨(R u79 Z556 79),(R Z4791 u86 86),(R Z7334 u92 92),(R u79 Z556 79)⟩,⟨Z1497,(R Z5653 u36 36),Z1497,Z1497⟩,⟨(R u113 Z2530 113),Z6211,(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3274 63),(R Z6850 u68 68),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩,⟨⟨(R u15 Z735 15),Z4893,(R Z7486 u116 116),(R u15 Z735 15)⟩,⟨Z1797,(R Z5767 u36 36),Z1797,Z1797⟩,⟨Z2775,(R Z6460 u92 92),Z2775,Z2775⟩,⟨Z3531,(R Z6943 u116 116),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3739,(R Z7114 u92 92),(R u1 Z101 1)⟩,⟨Z1081,(R Z5324 u86 86),(R Z7720 u116 116),Z1081⟩,⟨Z2142,(R Z5980 u68 68),Z2142,Z2142⟩,⟨(R u127 Z3057 127),(R Z6691 u116 116),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R Z374 u24 24),(R Z4012 u36 36),(R (R Z7235 u92 92) u116 116),(R Z374 u24 24)⟩,⟨(R u90 Z1333 90),(R (R Z5469 u36 36) u112 112),(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨(R Z2342 u101 101),Z6096,(R Z2342 u101 101),(R Z2342 u101 101)⟩,⟨Z3217,(R Z6778 u68 68),Z3217,Z3217⟩⟩,⟨⟨(R u79 Z646 79),Z4810,(R Z7359 u116 116),(R u79 Z646 79)⟩,⟨(R u90 Z1532 90),(R Z5688 u106 106),(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨(R u49 Z2547 49),(R Z6246 u92 92),(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨Z3326,(R (R Z6878 u68 68) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u79 Z754 79),(R Z5082 u86 86),(R (R Z7609 u101 101) u116 116),(R u79 Z754 79)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R Z5785 u36 36) u112 112),(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u63 Z2824 63),Z6530,(R u63 Z2824 63),(R u63 Z2824 63)⟩,⟨Z3581,(R Z6980 u92 92),Z3581,Z3581⟩⟩⟩,⟨⟨⟨Z194,Z3793,(R Z7142 u116 116),Z194⟩,⟨(R Z1150 u24 24),(R (R Z5363 u36 36) u86 86),Z7758,(R Z1150 u24 24)⟩,⟨Z2162,(R Z6012 u68 68),Z2162,Z2162⟩,⟨Z3092,(R Z6716 u68 68),Z3092,Z3092⟩⟩,⟨⟨(R u65 Z449 65),(R Z4633 u112 112),Z7255,(R u65 Z449 65)⟩,⟨Z1367,Z5506,Z1367,Z1367⟩,⟨(R Z2369 u38 38),(R Z6139 u101 101),(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u63 Z3235 63),(R Z6812 u68 68),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩,⟨⟨Z692,Z4851,(R Z7425 u92 92),Z692⟩,⟨Z1606,(R (R Z5713 u36 36) u112 112),Z1606,Z1606⟩,⟨(R u49 Z2610 49),Z6292,(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3397,(R Z6898 u116 116),Z3397,Z3397⟩⟩,⟨⟨(R u49 (R u1 Z827 1) 49),Z5126,(R Z7642 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R (R u102 (R Z1972 u101 101) 102) u104 104),(R Z5832 u112 112),(R (R u102 (R Z1972 u101 101) 102) u104 104),(R (R u102 (R Z1972 u101 101) 102) u104 104)⟩,⟨(R u88 Z2889 88),(R Z6560 u116 116),(R u88 Z2889 88),(R u88 Z2889 88)⟩,⟨Z3619,Z7008,Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3689,Z7042,(R u65 Z26 65)⟩,⟨(R Z941 u20 20),(R Z5154 u36 36),(R Z7677 u92 92),(R Z941 u20 20)⟩,⟨(R u40 (R (R Z2051 u36 36) u38 38) 40),Z5854,(R u40 (R (R Z2051 u36 36) u38 38) 40),(R u40 (R (R Z2051 u36 36) u38 38) 40)⟩,⟨Z2971,(R Z6608 u101 101),Z2971,Z2971⟩⟩,⟨⟨(R u102 Z277 102),Z3845,(R Z7190 u92 92),(R u102 Z277 102)⟩,⟨(R u88 (R u84 Z1226 84) 88),(R (R Z5397 u86 86) u106 106),Z7833,(R u88 (R u84 Z1226 84) 88)⟩,⟨Z2242,Z6040,Z2242,Z2242⟩,⟨(R u127 Z3153 127),(R (R Z6740 u68 68) u101 101),(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨Z512,(R Z4761 u106 106),Z7288,Z512⟩,⟨Z1478,(R Z5628 u112 112),Z1478,Z1478⟩,⟨(R u49 Z2510 49),Z6192,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3261 127),(R Z6834 u68 68),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩,⟨⟨Z720,Z4881,Z7460,Z720⟩,⟨(R (R Z1735 u36 36) u38 38),(R Z5747 u112 112),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨(R u49 Z2719 49),Z6412,(R u49 Z2719 49),(R u49 Z2719 49)⟩,⟨Z3495,Z6923,Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3718,(R Z7070 u92 92),(R u1 Z45 1)⟩,⟨Z1046,(R Z5183 u112 112),Z7696,Z1046⟩,⟨Z2122,(R Z5922 u101 101),Z2122,Z2122⟩,⟨(R u90 Z3009 90),(R Z6664 u116 116),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R u79 Z328 79),Z3876,Z7221,(R u79 Z328 79)⟩,⟨Z1274,(R (R Z5414 u86 86) u112 112),Z1274,Z1274⟩,⟨Z2301,(R Z6072 u101 101),Z2301,Z2301⟩,⟨Z3199,(R Z6760 u68 68),Z3199,Z3199⟩⟩,⟨⟨(R (R u76 (R Z612 u68 68) 76) u92 92),(R (R Z4795 u86 86) u112 112),(R (R Z7340 u92 92) u116 116),(R (R u76 (R Z612 u68 68) 76) u92 92)⟩,⟨Z1503,(R Z5659 u112 112),Z1503,Z1503⟩,⟨(R u113 Z2534 113),Z6219,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3295 127),(R Z6855 u68 68),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩,⟨⟨(R u79 Z742 79),Z4897,(R (R Z7575 u92 92) u116 116),(R u79 Z742 79)⟩,⟨Z1801,(R (R Z5771 u36 36) u106 106),Z1801,Z1801⟩,⟨(R Z2779 u38 38),(R Z6487 u92 92),(R Z2779 u38 38),(R Z2779 u38 38)⟩,⟨Z3539,Z6960,Z3539,Z3539⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3756,Z7118,(R u65 Z126 65)⟩,⟨Z1085,(R (R Z5345 u86 86) u106 106),Z7725,Z1085⟩,⟨Z2146,(R Z5988 u68 68),Z2146,Z2146⟩,⟨Z3068,Z6700,Z3068,Z3068⟩⟩,⟨⟨Z406,Z4047,Z7239,Z406⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z5484 u112 112),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨(R Z2347 u101 101),Z6103,(R Z2347 u101 101),(R Z2347 u101 101)⟩,⟨Z3221,(R Z6783 u68 68),Z3221,Z3221⟩⟩,⟨⟨(R u79 Z657 79),(R Z4831 u106 106),Z7369,(R u79 Z657 79)⟩,⟨(R u90 Z1539 90),Z5695,(R u90 Z1539 90),(R u90 Z1539 90)⟩,⟨(R u49 Z2551 49),Z6256,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3351,(R (R Z6882 u68 68) u116 116),Z3351,Z3351⟩⟩,⟨⟨(R u15 Z760 15),(R Z5086 u86 86),Z7629,(R u15 Z760 15)⟩,⟨Z1885,(R Z5817 u106 106),Z1885,Z1885⟩,⟨(R u127 Z2840 127),Z6536,(R u127 Z2840 127),(R u127 Z2840 127)⟩,⟨Z3586,Z6986,Z3586,Z3586⟩⟩⟩,⟨⟨⟨(R u1 Z213 1),Z3799,(R Z7151 u101 101),(R u1 Z213 1)⟩,⟨(R u88 Z1156 88),(R (R Z5369 u86 86) u112 112),(R Z7763 u116 116),(R u88 Z1156 88)⟩,⟨Z2204,(R Z6016 u68 68),Z2204,Z2204⟩,⟨Z3109,(R Z6721 u68 68),Z3109,Z3109⟩⟩,⟨⟨Z459,Z4637,Z7261,Z459⟩,⟨(R Z1388 u92 92),(R Z5588 u36 36),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨(R u102 Z2383 102),Z6155,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨(R u63 Z3242 63),(R Z6816 u68 68),(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩,⟨⟨Z696,(R Z4855 u112 112),(R (R Z7431 u92 92) u116 116),Z696⟩,⟨(R Z1630 u24 24),(R Z5725 u106 106),(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨(R u113 Z2635 113),Z6312,(R u113 Z2635 113),(R u113 Z2635 113)⟩,⟨Z3418,Z6902,Z3418,Z3418⟩⟩,⟨⟨(R u113 (R u65 Z853 65) 113),(R Z5131 u106 106),(R Z7648 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨(R (R u102 Z1976 102) u104 104),Z5836,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R u49 Z2920 49),Z6567,(R u49 Z2920 49),(R u49 Z2920 49)⟩,⟨Z3635,(R Z7024 u116 116),Z3635,Z3635⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39226 ok39226)
