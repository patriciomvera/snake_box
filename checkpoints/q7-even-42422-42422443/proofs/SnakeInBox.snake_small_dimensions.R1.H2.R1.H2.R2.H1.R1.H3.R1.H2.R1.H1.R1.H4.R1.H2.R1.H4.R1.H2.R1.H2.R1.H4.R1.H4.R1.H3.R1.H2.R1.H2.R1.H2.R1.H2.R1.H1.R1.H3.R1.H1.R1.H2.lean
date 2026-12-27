import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s37867 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 1004417079401119814) (lf 57349)) (node (lf 1237135) (lf 1080971124496269356) (lf 7674728333653995716650) (lf 1237135)) (node (lf 47834057990151) (lf 9297942725255005323292) (lf 47834057990151) (lf 47834057990151)) (node (lf 7852564517) (lf 127556167467103) (lf 7852564517) (lf 7852564517))) (node (node (lf 9740061028098481635332) (lf 3473723) (lf 765686706262343688) (lf 9740061028098481635332)) (node (lf 57727112241161) (lf 131952334995540) (lf 8117477227315245695044) (lf 57727112241161)) (node (lf 1513271053890756686) (lf 9297978760649094119464) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 2072811) (lf 114355585286156) (lf 2072811) (lf 2072811))) (node (node (lf 936836693155233928) (lf 3309923) (lf 936856480001851404) (lf 936836693155233928)) (node (lf 385065) (lf 8855220860888101011472) (lf 385065) (lf 385065)) (node (lf 135804116164807) (lf 9298140892434703007788) (lf 135804116164807) (lf 135804116164807)) (node (lf 139104933028083) (lf 111057050353700) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 119307280507029) (lf 1135014318145765392) (lf 936842186350477348) (lf 119307280507029)) (node (lf 66524279021593) (lf 819738700702728216) (lf 66524279021593) (lf 66524279021593)) (node (lf 14832853149) (lf 9150666026733141884986) (lf 14832853149) (lf 14832853149)) (node (lf 68727329235005) (lf 1004423675128807474) (lf 68727329235005) (lf 68727329235005)))) (node (node (node (lf 1597575) (lf 3195157) (lf 990902975072010314) (lf 1597575)) (node (lf 794657) (lf 12215148598) (lf 9002956961756329164850) (lf 794657)) (node (lf 12175256455500754599946) (lf 123155772080156) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 15638257863) (lf 882810539452432392) (lf 15638257863) (lf 15638257863))) (node (node (lf 1812045835) (lf 3162439) (lf 8560036922513145774088) (lf 1812045835)) (node (lf 127554691580040) (lf 1080987068958376032) (lf 7969939304621831503942) (lf 127554691580040)) (node (lf 47834460741651) (lf 8265105207707556298792) (lf 47834460741651) (lf 47834460741651)) (node (lf 7584210991) (lf 134155384815628) (lf 7584210991) (lf 7584210991))) (node (node (lf 12013756563) (lf 3252619) (lf 1099005860212703244) (lf 12013756563)) (node (lf 1466419) (lf 927820693713305616) (lf 1466419) (lf 1466419)) (node (lf 66526426865689) (lf 131953073193006) (lf 66526426865689) (lf 66526426865689)) (node (lf 16577880279) (lf 127558314950692) (lf 16577880279) (lf 16577880279))) (node (node (lf 10537361547) (lf 1135014318682636312) (lf 972880879511109668) (lf 10537361547)) (node (lf 138001260109995) (lf 136349643374616) (lf 138001260109995) (lf 138001260109995)) (node (lf 1843297) (lf 123159664394326) (lf 1843297) (lf 1843297)) (node (lf 16980549821) (lf 122610042732600) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630683653) (lf 3490079) (lf 1044949475577888848) (lf 4630683653)) (node (lf 88255274378863047984037892) (lf 963877535123947578) (lf 972888576092618808) (lf 88255274378863047984037892)) (node (lf 14832722117) (lf 8855419025868775440412) (lf 14832722117) (lf 14832722117)) (node (lf 13282196226605860028456) (lf 1044940126038065160) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 9887652997285959254020) (lf 3211601) (lf 846758097832804364) (lf 9887652997285959254020)) (node (lf 6862972516324592599178) (lf 8264825971336519286800) (lf 9003056057440805912656) (lf 6862972516324592599178)) (node (lf 8929206034056095482002) (lf 100067101294636) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 13577380161132323209296) (lf 936830092729516052) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10537312403) (lf 3383707) (lf 972858889278521364) (lf 10537312403)) (node (lf 16443138197) (lf 6420169582758764707864) (lf 16443138197) (lf 16443138197)) (node (lf 51133398278219) (lf 9150422830154240180278) (lf 51133398278219) (lf 51133398278219)) (node (lf 136905775554777) (lf 1004418176765280294) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 51131384569877) (lf 1116999920441557020) (lf 1044950569250865188) (lf 51131384569877)) (node (lf 12685107357) (lf 8855419023669752184856) (lf 12685107357) (lf 12685107357)) (node (lf 9445746397716005126304) (lf 1008919572671791182) (lf 9445746397716005126304) (lf 9445746397716005126304)) (node (lf 2056415) (lf 1004421476776607804) (lf 2056415) (lf 2056415)))) (node (node (node (lf 79187223900077411688054791) (lf 3244331) (lf 990910678095855704) (lf 79187223900077411688054791)) (node (lf 127005875364007) (lf 15033983072) (lf 7969876248729490063420) (lf 127005875364007)) (node (lf 114912858300615) (lf 9297933724652820332584) (lf 114912858300615) (lf 114912858300615)) (node (lf 7449960491) (lf 105015306240012) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706439) (lf 3359067) (lf 107756703383564) (lf 13892706439)) (node (lf 12684992683) (lf 8855193839290336739344) (lf 12684992683) (lf 12684992683)) (node (lf 64327403610133) (lf 119858310889516) (lf 64327403610133) (lf 64327403610133)) (node (lf 16443662547) (lf 122606686879780) (lf 16443662547) (lf 16443662547))) (node (node (lf 14429642899) (lf 878304191582781456) (lf 8117504222524730900500) (lf 14429642899)) (node (lf 100617327796375) (lf 9150341748868272947224) (lf 100617327796375) (lf 100617327796375)) (node (lf 53332555817045) (lf 8855401025763917086774) (lf 53332555817045) (lf 53332555817045)) (node (lf 8255266907) (lf 990885382885965866) (lf 8255266907) (lf 8255266907))) (node (node (lf 270351) (lf 783720904101576748) (lf 7969840207837843128358) (lf 270351)) (node (lf 565315) (lf 6420241642551826022428) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 1080987063388209236) (lf 1925351) (lf 1925351)) (node (lf 8657969249) (lf 972885284470063172) (lf 8657969249) (lf 8657969249))))) (node (node (node (node (lf 90119) (lf 3178761) (lf 1004423676470984774) (lf 90119)) (node (lf 1826959) (lf 878304193596047406) (lf 8117504234619358806058) (lf 1826959)) (node (lf 12027736550504384708614) (lf 9297978754052024352796) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15638241477) (lf 860268901815189512) (lf 15638241477) (lf 15638241477))) (node (node (lf 92919001325703) (lf 3375425) (lf 990866690986311688) (lf 92919001325703)) (node (lf 31338833158153) (lf 981902379597906006) (lf 8117504248913009967172) (lf 31338833158153)) (node (lf 15101206735) (lf 9297996775047603634216) (lf 15101206735) (lf 15101206735)) (node (lf 1974501) (lf 122609640030220) (lf 1974501) (lf 1974501))) (node (node (lf 3422724115) (lf 3260777) (lf 1098986069003108364) (lf 3422724115)) (node (lf 7583686673) (lf 819734302656217104) (lf 7583686673) (lf 7583686673)) (node (lf 9076798002144061571222) (lf 9150666019036560490540) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 16980582645) (lf 122609505796132) (lf 16980582645) (lf 16980582645))) (node (node (lf 119307817394313) (lf 878304192119652376) (lf 108856349229092) (lf 119307817394313)) (node (lf 32439015923739) (lf 9297978751853001097240) (lf 32439015923739) (lf 32439015923739)) (node (lf 139103322218653) (lf 119860592590926) (lf 139103322218653) (lf 139103322218653)) (node (lf 14020102025499227422780) (lf 122608163455032) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1335443) (lf 3375385) (lf 1044957722653294666) (lf 1335443)) (node (lf 10805780625) (lf 963877534855512118) (lf 1044938474622779448) (lf 10805780625)) (node (lf 14698537163) (lf 7896134290838605381660) (lf 14698537163) (lf 14698537163)) (node (lf 16577781959) (lf 1004411577682149384) (lf 16577781959) (lf 16577781959))) (node (node (lf 5033517067) (lf 3293511) (lf 972852292208754696) (lf 5033517067)) (node (lf 90068884478223274941366282) (lf 1117024662070427760) (lf 7969930299621600002122) (lf 90068884478223274941366282)) (node (lf 102158438020456222141603906) (lf 9150666016837537234984) (lf 102158438020456222141603906) (lf 102158438020456222141603906)) (node (lf 16175194343) (lf 1004400583371014164) (lf 16175194343) (lf 16175194343))) (node (node (lf 1220629) (lf 3449251) (lf 1098959680723779604) (lf 1220629)) (node (lf 11289920815357025861650) (lf 1008885487811330064) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 12691900407449987498008) (lf 981880382318870574) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 16577650871) (lf 860280998456541222) (lf 16577650871) (lf 16577650871))) (node (node (lf 14698111123) (lf 878297595318222876) (lf 936856480001851428) (lf 14698111123)) (node (lf 9224227824150619963546) (lf 963853888913047576) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 106389051217826615441096736) (lf 123159932829786) (lf 106389051217826615441096736) (lf 106389051217826615441096736)) (node (lf 1056863) (lf 134153237332024) (lf 1056863) (lf 1056863)))) (node (node (node (lf 13221666949) (lf 3227941) (lf 1099000918584492112) (lf 13221666949)) (node (lf 30239724216359) (lf 1080966176089964602) (lf 990906273405468728) (lf 30239724216359)) (node (lf 1712325) (lf 9150666010240467468316) (lf 1712325) (lf 1712325)) (node (lf 136905372803301) (lf 1099000913752653832) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 3154255887) (lf 3195219) (lf 103358119837708) (lf 3154255887)) (node (lf 8633913991695749628042) (lf 6198808649475800924176) (lf 9003002015344788996178) (lf 8633913991695749628042)) (node (lf 48933972369429) (lf 9150404810258172526636) (lf 48933972369429) (lf 48933972369429)) (node (lf 17248952553) (lf 972882532805312532) (lf 17248952553) (lf 17248952553))) (node (node (lf 10537312389) (lf 3539327) (lf 7231970434992514236436) (lf 10537312389)) (node (lf 134153036513428) (lf 702645110390882328) (lf 134153036513428) (lf 134153036513428)) (node (lf 67626072694859) (lf 119858981978166) (lf 67626072694859) (lf 67626072694859)) (node (lf 136905641238745) (lf 860285396771553322) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 103914386186389) (lf 783718705078321192) (lf 1098997064119549988) (lf 103914386186389)) (node (lf 12684992669) (lf 9298167903037351002136) (lf 12684992669) (lf 12684992669)) (node (lf 942181) (lf 8265105228598277226574) (lf 942181) (lf 942181)) (node (lf 2023615) (lf 1044957721713770556) (lf 2023615) (lf 2023615)))) (node (node (node (lf 13355786375) (lf 3162419) (lf 1044953867785855064) (lf 13355786375)) (node (lf 8486322021408760414342) (lf 16912769148) (lf 9002902924058358759484) (lf 8486322021408760414342)) (node (lf 131405532717199) (lf 7600842277067709333544) (lf 131405532717199) (lf 131405532717199)) (node (lf 1958123) (lf 14965735436) (lf 1958123) (lf 1958123))) (node (node (lf 18143082815497) (lf 3178845) (lf 120952453529612) (lf 18143082815497)) (node (lf 11142328842320922066958) (lf 6715389541134645952528) (lf 11142328842320922066958) (lf 11142328842320922066958)) (node (lf 64327135043605) (lf 138550008840236) (lf 64327135043605) (lf 64327135043605)) (node (lf 16846315731) (lf 12818251812) (lf 16846315731) (lf 16846315731))) (node (node (lf 7896026202252887867526) (lf 927848735286345744) (lf 9002956945263654748180) (lf 7896026202252887867526)) (node (lf 1107989974220161174) (lf 94568200896536) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 51133398294557) (lf 9298239977124063477814) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980599003) (lf 1004406082942500914) (lf 16980599003) (lf 16980599003))) (node (node (lf 778267) (lf 878304193461829676) (lf 7969930279830390702118) (lf 778267)) (node (lf 1614019) (lf 7600833263271384809500) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 8265123247394833252438) (lf 1990891) (lf 1990891)) (node (lf 17249050865) (lf 990899676537126980) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1106053) (lf 3293449) (lf 1099000917913403462) (lf 1106053)) (node (lf 2214830097) (lf 107214061338670) (lf 972875381952938034) (lf 2214830097)) (node (lf 1035945575865442498) (lf 8043618171436002656284) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1892455) (lf 122604673597448) (lf 1892455) (lf 1892455))) (node (node (lf 92919001391241) (lf 3522881) (lf 747672307484622856) (lf 92919001391241)) (node (lf 7046897705) (lf 1080981571400237142) (lf 8117513256112264724548) (lf 7046897705)) (node (lf 132505178595473) (lf 123156577386536) (lf 132505178595473) (lf 132505178595473)) (node (lf 1974445) (lf 120959097602060) (lf 1974445) (lf 1974445))) (node (node (lf 5570256915) (lf 3285391) (lf 990906273405468684) (lf 5570256915)) (node (lf 368657) (lf 102264245534736) (lf 368657) (lf 368657)) (node (lf 53332287348821) (lf 100067235512366) (lf 53332287348821) (lf 53332287348821)) (node (lf 2023543) (lf 118760074313764) (lf 2023543) (lf 2023543))) (node (node (lf 972865490711134344) (lf 963859940656201752) (lf 118753161838628) (lf 972865490711134344)) (node (lf 11585104750433446281242) (lf 9150422813661565763608) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 794719) (lf 138552290541646) (lf 794719) (lf 794719)) (node (lf 16980598973) (lf 108864469516344) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 872488965) (lf 3375389) (lf 945870277333106768) (lf 872488965)) (node (lf 319523) (lf 1080971125167358006) (lf 945863679390810168) (lf 319523)) (node (lf 14698504331) (lf 981870486714220572) (lf 14698504331) (lf 14698504331)) (node (lf 1908841) (lf 936853734980976648) (lf 1908841) (lf 1908841))) (node (node (lf 13624369291) (lf 3244363) (lf 7969840191345168711688) (lf 13624369291)) (node (lf 129204361732267) (lf 5756068777307456864272) (lf 9002983996548232970314) (lf 129204361732267)) (node (lf 102158438020456222074355730) (lf 95669054717996) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 16040943791) (lf 882810540257738772) (lf 16040943791) (lf 16040943791))) (node (node (lf 10182728842672787832836) (lf 3219847) (lf 7231925398996240449556) (lf 10182728842672787832836)) (node (lf 12550824083) (lf 8855401004873196158992) (lf 12550824083) (lf 12550824083)) (node (lf 136904298930329) (lf 8265105211006091182126) (lf 136904298930329) (lf 136904298930329)) (node (lf 66528306077785) (lf 882810541465698342) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 1286173) (lf 13087506460) (lf 1044942872669356068) (lf 1286173)) (node (lf 4094124061) (lf 1116976278525345816) (lf 4094124061) (lf 4094124061)) (node (lf 123709890961617) (lf 131956428636256) (lf 123709890961617) (lf 123709890961617)) (node (lf 14093889000144529899614) (lf 1004410481660166204) (lf 14093889000144529899614) (lf 14093889000144529899614)))) (node (node (node (lf 1543577607) (lf 3162407) (lf 990907379560972370) (lf 1543577607)) (node (lf 88859811084653856798556166) (lf 13825761358) (lf 1098993765584617528) (lf 88859811084653856798556166)) (node (lf 1695823) (lf 6862963506918730334248) (lf 1695823) (lf 1695823)) (node (lf 1117024664621465828) (lf 12818087948) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 5301985295) (lf 3359063) (lf 91263223513100) (lf 5301985295)) (node (lf 3020251149) (lf 85771570872336) (lf 3020251149) (lf 3020251149)) (node (lf 64327135158341) (lf 837764094328520748) (lf 64327135158341) (lf 64327135158341)) (node (lf 1153054011731804368) (lf 990873288258060308) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 5838675991) (lf 878287698908119056) (lf 7748515297854340235284) (lf 5838675991)) (node (lf 1499191) (lf 9150287705672744402968) (lf 1499191) (lf 1499191)) (node (lf 121510733439131) (lf 138550679928886) (lf 121510733439131) (lf 121510733439131)) (node (lf 1153058410315284696) (lf 882798991828877354) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121508719730837) (lf 878304193193394216) (lf 7969759143044550311974) (lf 121508719730837)) (node (lf 1564859) (lf 6420223628153316507676) (lf 1564859) (lf 1564859)) (node (lf 942187) (lf 981902372551442516) (lf 942187) (lf 942187)) (node (lf 2105473) (lf 909834889686761540) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355901063) (lf 3309875) (lf 1044956072647655516) (lf 13355901063)) (node (lf 31338833174565) (lf 981897981551394894) (lf 9002956967253887303740) (lf 31338833174565)) (node (lf 8781650092566125297806) (lf 9150368779262130241576) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 16040943819) (lf 122608700391436) (lf 16040943819) (lf 16040943819))) (node (node (lf 5435957261) (lf 3375457) (lf 891816085010481164) (lf 5435957261)) (node (lf 855780147877691534) (lf 774698306382430224) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 103367511432038939215151174) (lf 981879282807242796) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2007157) (lf 122608163455012) (lf 2007157) (lf 2007157))) (node (node (lf 48932092846101) (lf 963877532305375248) (lf 9003001981259928535060) (lf 48932092846101)) (node (lf 3825655833) (lf 9150359763266782461976) (lf 3825655833) (lf 3825655833)) (node (lf 68725987057693) (lf 7896134307331279798330) (lf 68725987057693) (lf 68725987057693)) (node (lf 16846250203) (lf 1004411580500721714) (lf 16846250203) (lf 16846250203))) (node (node (lf 1319063) (lf 107213927120940) (lf 9002983976757023670310) (lf 1319063)) (node (lf 1613893) (lf 8855211860285916020764) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 9150593984532266614870) (lf 1990819) (lf 1990819)) (node (lf 17248952545) (lf 1044957722250641476) (lf 17248952545) (lf 17248952545))))) (node (node (node (node (lf 1597573) (lf 3244301) (lf 1004418179181199434) (lf 1597573)) (node (lf 270361) (lf 1080971124630487086) (lf 7674728338052042227762) (lf 270361)) (node (lf 8486466157489704943750) (lf 113260167282716) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 7047274535) (lf 1004400582565707784) (lf 7047274535) (lf 7047274535))) (node (node (lf 756688309946753158) (lf 3227973) (lf 972852292208590856) (lf 756688309946753158)) (node (lf 11342758024) (lf 1080983768276009050) (lf 9002983993249698086980) (lf 11342758024)) (node (lf 132506252353681) (lf 981877083783987240) (lf 132506252353681) (lf 132506252353681)) (node (lf 2072749) (lf 127550328922124) (lf 2072749) (lf 2072749))) (node (node (lf 12013707411) (lf 3195253) (lf 1098993765584617484) (lf 12013707411)) (node (lf 925737) (lf 123154966773776) (lf 925737) (lf 925737)) (node (lf 53332287348761) (lf 102266258800686) (lf 53332287348761) (lf 53332287348761)) (node (lf 16712130803) (lf 120952655151140) (lf 16712130803) (lf 16712130803))) (node (node (lf 3959660571) (lf 1008913529116033048) (lf 882808885621522468) (lf 3959660571)) (node (lf 138001394393267) (lf 117657945423896) (lf 138001394393267) (lf 138001394393267)) (node (lf 1843423) (lf 16107044948) (lf 1843423) (lf 1843423)) (node (lf 17249050845) (lf 114355585286200) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409392645) (lf 3359007) (lf 1004421478118785104) (lf 1409392645)) (node (lf 1400995) (lf 13087752250) (lf 1098986069003108408) (lf 1400995)) (node (lf 8634058124478159274122) (lf 1134992876326518812) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 108807751488355205487820840) (lf 972852292678778888) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 80999653353768227677749252) (lf 3359055) (lf 9002956938666584981512) (lf 80999653353768227677749252)) (node (lf 102816082649227) (lf 6715299469142098378768) (lf 9002956978249003581520) (lf 102816082649227)) (node (lf 1089990970954113218) (lf 8855220876281263800364) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8855513644349823500462) (lf 1004411578487455764) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 10182981046450943836164) (lf 3441021) (lf 891794094777892884) (lf 10182981046450943836164)) (node (lf 133603213598867) (lf 9150593946049359642640) (lf 133603213598867) (lf 133603213598867)) (node (lf 136354006220952) (lf 102266795671606) (lf 136354006220952) (lf 136354006220952)) (node (lf 113643749955258445950943320) (lf 909832139229970470) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 18143888187405) (lf 963877533110681628) (lf 972891874627551268) (lf 18143888187405)) (node (lf 8389107757) (lf 8855401009271242670104) (lf 8389107757) (lf 8389107757)) (node (lf 141302345441441) (lf 138554572243056) (lf 141302345441441) (lf 141302345441441)) (node (lf 2105567) (lf 936853738470637628) (lf 2105567) (lf 2105567)))) (node (node (node (lf 4764852231) (lf 3309863) (lf 1044950569250971730) (lf 4764852231)) (node (lf 127005338443943) (lf 14362894422) (lf 1098999263142838328) (lf 127005338443943)) (node (lf 61028197556295) (lf 8043555127638289121320) (lf 61028197556295) (lf 61028197556295)) (node (lf 1117024664621465768) (lf 91265840758796) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 13892722831) (lf 3539287) (lf 936842186350477324) (lf 13892722831)) (node (lf 4094009381) (lf 6715371526736136437776) (lf 4094009381) (lf 4094009381)) (node (lf 64327672078421) (lf 9297996777246626889772) (lf 64327672078421) (lf 64327672078421)) (node (lf 8255332403) (lf 1044957719029415956) (lf 8255332403) (lf 8255332403))) (node (node (lf 10268893319) (lf 878297594512916496) (lf 9002902902068126203924) (lf 10268893319)) (node (lf 30239992635415) (lf 6862945483724127797272) (lf 30239992635415) (lf 30239992635415)) (node (lf 9224371956933029675162) (lf 1080963973643927606) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 2056315) (lf 936853737262678058) (lf 2056315) (lf 2056315))) (node (node (lf 990895282853224602) (lf 1080956280485314600) (lf 936839987327336486) (lf 990895282853224602)) (node (lf 466977) (lf 8043537106642709839900) (lf 466977) (lf 466977)) (node (lf 1925349) (lf 1008926169741606996) (lf 1925349) (lf 1925349)) (node (lf 1056893) (lf 936856481008582724) (lf 1056893) (lf 1056893)))) (node (node (node (lf 22541666230281) (lf 3506487) (lf 1099005865245966440) (lf 22541666230281)) (node (lf 2751782921) (lf 1080977173353726030) (lf 8117459212916736180292) (lf 2751782921)) (node (lf 62128917192783) (lf 819747496795750440) (lf 62128917192783) (lf 62128917192783)) (node (lf 15772246187) (lf 111063492804620) (lf 15772246187) (lf 15772246187))) (node (node (lf 87970662170760) (lf 3490145) (lf 972880879511109644) (lf 87970662170760)) (node (lf 8781505959233624260750) (lf 9297933711458680799248) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 135804250415315) (lf 1135001672419541036) (lf 135804250415315) (lf 135804250415315)) (node (lf 13724936103172250681444) (lf 108864469516324) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 84628054252196339615170568) (lf 1008913528579162128) (lf 972868784883023908) (lf 84628054252196339615170568)) (node (lf 66524279136281) (lf 7600842268271616311320) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101305051) (lf 8043744288718243676218) (lf 15101305051) (lf 15101305051)) (node (lf 2072701) (lf 1004417078058942514) (lf 2072701) (lf 2072701))) (node (node (lf 1269911) (lf 1008900885470511148) (lf 990885382684344362) (lf 1269911)) (node (lf 11953940565910645915652) (lf 783712102706954268) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7852597349) (lf 9298167939321234718810) (lf 7852597349) (lf 7852597349)) (node (lf 3219847) (lf 909835989198389318) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3326211) (lf 1004418178912763974) (lf 90117)) (node (lf 1564823) (lf 1135001675037114412) (lf 7969876238833885413418) (lf 1564823)) (node (lf 12027736550504854511682) (lf 7896026204447548293148) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 6778560549) (lf 105012487356424) (lf 6778560549) (lf 6778560549))) (node (node (lf 9740061028098951421956) (lf 3506491) (lf 74770548883464) (lf 9740061028098951421956)) (node (lf 3825541157) (lf 131954482479188) (lf 9002920942854914785348) (lf 3825541157)) (node (lf 1513262256791076880) (lf 102265856147496) (lf 1513262256791076880) (lf 1513262256791076880)) (node (lf 16980467885) (lf 122609505796108) (lf 16980467885) (lf 16980467885))) (node (node (lf 114359947894920) (lf 3342691) (lf 945863679390810124) (lf 114359947894920)) (node (lf 7583686697) (lf 9150368766067990708240) (lf 7583686697) (lf 7583686697)) (node (lf 118211661586583) (lf 8855446056262632734764) (lf 118211661586583) (lf 118211661586583)) (node (lf 16712114419) (lf 122609103093796) (lf 16712114419) (lf 16712114419))) (node (node (lf 119307280507017) (lf 878287699444989976) (lf 972870983906312228) (lf 119307280507017)) (node (lf 11511308765289750265880) (lf 8043600154838469885976) (lf 11511308765289750265880) (lf 11511308765289750265880)) (node (lf 139103053766813) (lf 9298276008120105762874) (lf 139103053766813) (lf 139103053766813)) (node (lf 14020102025499227619420) (lf 1044957721042681906) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1204363) (lf 3277077) (lf 1004423676739420234) (lf 1204363)) (node (lf 10805813401) (lf 13087719478) (lf 882808885621522488) (lf 10805813401)) (node (lf 12175328513094792527882) (lf 131951865233436) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 15638257831) (lf 882780300131205128) (lf 15638257831) (lf 15638257831))) (node (node (lf 2885787659) (lf 3211591) (lf 846751500763332616) (lf 2885787659)) (node (lf 15570641032) (lf 1117015865977405536) (lf 9002956972751445442630) (lf 15570641032)) (node (lf 63228026200147) (lf 8855446054063609479208) (lf 63228026200147) (lf 63228026200147)) (node (lf 7449960527) (lf 105013292859412) (lf 7449960527) (lf 7449960527))) (node (node (lf 14161240211) (lf 3375481) (lf 81367618846740) (lf 14161240211)) (node (lf 11289668611578869858322) (lf 7896134284241535614992) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 66526963769369) (lf 136351119769646) (lf 66526963769369) (lf 66526963769369)) (node (lf 16577880247) (lf 134153237332004) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550643867) (lf 878294296783290396) (lf 990895278289027108) (lf 12550643867)) (node (lf 7010609527555859234970) (lf 138548666662936) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 53332555800657) (lf 131955757547606) (lf 53332555800657) (lf 53332555800657)) (node (lf 139104664395965) (lf 120959097602104) (lf 139104664395965) (lf 139104664395965)))) (node (node (node (lf 4630814725) (lf 3522847) (lf 1044949469739343952) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 981886984287633466) (lf 1098989367538040888) (lf 10773348921001831055364)) (node (lf 1663173) (lf 9298140883638609985564) (lf 1663173) (lf 1663173)) (node (lf 136905372803303) (lf 1044909887320743944) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 9887652997286160605188) (lf 3244369) (lf 1098959680723648524) (lf 9887652997286160605188)) (node (lf 8633913991695816810658) (lf 8855121781696298680336) (lf 8117540285406610391122) (lf 8633913991695816810658)) (node (lf 51133264076883) (lf 819749695819005996) (lf 51133264076883) (lf 51133264076883)) (node (lf 16175194345) (lf 1004417076045676564) (lf 16175194345) (lf 16175194345))) (node (node (lf 86321931657349) (lf 3408255) (lf 990873288056438804) (lf 86321931657349)) (node (lf 16443220117) (lf 6715317487938654404632) (lf 16443220117) (lf 16443220117)) (node (lf 51133398278171) (lf 113261912113206) (lf 51133398278171) (lf 51133398278171)) (node (lf 136905775456473) (lf 1004421475300212774) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 51131384569869) (lf 1134996726765027356) (lf 1098993765584617508) (lf 51131384569869)) (node (lf 16980091067) (lf 9298140881439586730008) (lf 16980091067) (lf 16980091067)) (node (lf 9445746397715736690848) (lf 1080977167783460942) (lf 9445746397715736690848) (lf 9445746397715736690848)) (node (lf 2056383) (lf 990895278490615868) (lf 2056383) (lf 2056383)))) (node (node (node (lf 9597689991) (lf 3309867) (lf 990910671653404760) (lf 9597689991)) (node (lf 6715398561535624495238) (lf 16107462768) (lf 8117450201319434911804) (lf 6715398561535624495238)) (node (lf 131405666967751) (lf 6715398561528040243240) (lf 131405666967751) (lf 131405666967751)) (node (lf 8255266891) (lf 97862910623756) (lf 8255266891) (lf 8255266891))) (node (node (lf 13892968591) (lf 3391835) (lf 108856349229068) (lf 13892968591)) (node (lf 12617883818) (lf 9150341744470226436112) (lf 12617883818) (lf 12617883818)) (node (lf 64327672045637) (lf 123156845821996) (lf 64327672045637) (lf 64327672045637)) (node (lf 16443662515) (lf 122606955348004) (lf 16443662515) (lf 16443662515))) (node (node (lf 12282159239) (lf 10939924496) (lf 9002947938064399990804) (lf 12282159239)) (node (lf 135801968418983) (lf 9297915701458217795608) (lf 135801968418983) (lf 135801968418983)) (node (lf 68725987057755) (lf 9298122883533751631926) (lf 68725987057755) (lf 68725987057755)) (node (lf 8255135803) (lf 1004423674591936554) (lf 8255135803) (lf 8255135803))) (node (node (lf 778273) (lf 878297596391964716) (lf 7674728331454972461094) (lf 778273)) (node (lf 581699) (lf 6715389547731715719196) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 1117015860944044116) (lf 1990887) (lf 1990887)) (node (lf 1056881) (lf 972885278027612228) (lf 1056881) (lf 1056881))))) (node (node (node (node (lf 155655) (lf 3211529) (lf 1044943978019749958) (lf 155655)) (node (lf 8191210140627507527822) (lf 11678277678) (lf 8117540263416377835562) (lf 8191210140627507527822)) (node (lf 98531217821735768159698950) (lf 102265050841116) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 2007269) (lf 666607518017028104) (lf 2007269) (lf 2007269))) (node (node (lf 84122371432581) (lf 3408193) (lf 666607514057605128) (lf 84122371432581)) (node (lf 57728185999397) (lf 1008923975214694486) (lf 8560226106682844512324) (lf 57728185999397)) (node (lf 16174948559) (lf 113260972589096) (lf 16174948559) (lf 16174948559)) (node (lf 16175112365) (lf 118760074313740) (lf 16175112365) (lf 16175112365))) (node (node (lf 5570207763) (lf 3309929) (lf 972886377069330444) (lf 5570207763)) (node (lf 368681) (lf 8855256889685120040976) (lf 368681) (lf 368681)) (node (lf 9076798002144061472918) (lf 9298239971626505338924) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 16712114405) (lf 115461539381284) (lf 16712114405) (lf 16712114405))) (node (node (lf 720660063086346376) (lf 13087473688) (lf 111055640920100) (lf 720660063086346376)) (node (lf 67623924949035) (lf 102264782405656) (lf 67623924949035) (lf 67623924949035)) (node (lf 16980353181) (lf 123159127523406) (lf 16980353181) (lf 16980353181)) (node (lf 14020102025498824769596) (lf 107764957872184) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 1597587) (lf 3408153) (lf 1098989367538212938) (lf 1597587)) (node (lf 15100813465) (lf 981891933365026870) (lf 1098981670956531768) (lf 15100813465)) (node (lf 15772278987) (lf 8043708243428550230044) (lf 15772278987) (lf 15772278987)) (node (lf 16577781927) (lf 909832137216704520) (lf 16577781927) (lf 16577781927))) (node (node (lf 11476787339) (lf 3342663) (lf 990866690986672136) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 1135039058432458864) (lf 9002947967751213940810) (lf 90068884532266470469812234)) (node (lf 102157552558725185994768402) (lf 9298239969427482083368) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 16175194319) (lf 105013293023252) (lf 16175194319) (lf 16175194319))) (node (node (lf 46730922074131) (lf 3506553) (lf 7969741118750436147220) (lf 46730922074131)) (node (lf 12550856883) (lf 1080943082922999824) (lf 12550856883) (lf 12550856883)) (node (lf 136904298930391) (lf 1008901980485746734) (lf 136904298930391) (lf 136904298930391)) (node (lf 2039929) (lf 1004400584578973734) (lf 2039929) (lf 2039929))) (node (node (lf 12550627467) (lf 819744752848519196) (lf 945863679390810148) (lf 12550627467)) (node (lf 9224227823600260169882) (lf 981868287690965016) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 106390194929471084095537184) (lf 131956025983066) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 1007735) (lf 134155384815672) (lf 1007735) (lf 1007735)))) (node (node (node (lf 107762072748165) (lf 3260709) (lf 972892981051457618) (lf 107762072748165)) (node (lf 56628540203047) (lf 1080971125435793466) (lf 1098992666072973368) (lf 56628540203047)) (node (lf 1810641) (lf 9298239962830412316700) (lf 1810641) (lf 1810641)) (node (lf 132506789388457) (lf 105013292728332) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 5301739535) (lf 3227987) (lf 114354578292748) (lf 5301739535)) (node (lf 1417261) (lf 6346382602065745772560) (lf 8560280160873489334360) (lf 1417261)) (node (lf 51132995625029) (lf 9297978762848117375020) (lf 51132995625029) (lf 51132995625029)) (node (lf 16175145169) (lf 972858889748545556) (lf 16175145169) (lf 16175145169))) (node (node (lf 702645114753925252) (lf 1597475) (lf 7748479269057321205780) (lf 702645114753925252)) (node (lf 16376021140) (lf 8043483061248158040088) (lf 16376021140) (lf 16376021140)) (node (lf 104576584825608357357961242) (lf 123157516910646) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 141303956185305) (lf 1004400584847409194) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 121506572230805) (lf 878297596123529256) (lf 1098999263142838308) (lf 121506572230805)) (node (lf 16980091053) (lf 9150666008041444212760) (lf 16980091053) (lf 16980091053)) (node (lf 827459) (lf 9298122896727891165262) (lf 827459) (lf 827459)) (node (lf 1958111) (lf 891820491177246788) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208351879) (lf 3195187) (lf 1044957723592818776) (lf 11208351879)) (node (lf 8486322024707295297670) (lf 16913031292) (lf 7969903270327254335548) (lf 8486322024707295297670)) (node (lf 131405532684431) (lf 783718699776720936) (lf 131405532684431) (lf 131405532684431)) (node (lf 2056427) (lf 103360468844556) (lf 2056427) (lf 2056427))) (node (node (lf 1140957193) (lf 3244381) (lf 127550328602636) (lf 1140957193)) (node (lf 96218744414351) (lf 6862963493724590800912) (lf 96218744414351) (lf 96218744414351)) (node (lf 1761367) (lf 927836086876094508) (lf 1761367) (lf 1761367)) (node (lf 16846315699) (lf 14965735460) (lf 16846315699) (lf 16846315699))) (node (node (lf 1253401) (lf 89619862028304) (lf 8117540251321749930004) (lf 1253401)) (node (lf 1107989974220062870) (lf 774702704428941336) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 68725718605853) (lf 119859250413626) (lf 68725718605853) (lf 68725718605853)) (node (lf 16980598971) (lf 882810542271004722) (lf 16980598971) (lf 16980598971))) (node (node (lf 778263) (lf 11544059948) (lf 8117504232420335550502) (lf 778263)) (node (lf 1630403) (lf 774704903452196892) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9150566962934502342742) (lf 1925315) (lf 1925315)) (node (lf 17249050849) (lf 1004423676336767044) (lf 17249050849) (lf 17249050849))))) (node (node (node (node (lf 1138821) (lf 3326217) (lf 936859785985917002) (lf 1138821)) (node (lf 270365) (lf 963877534318641198) (lf 7231970451485188653106) (lf 270365)) (node (lf 963883583311200390) (lf 8264979100320919928860) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 7449944167) (lf 1004393985495842824) (lf 7449944167) (lf 7449944167))) (node (node (lf 684626317392527492) (lf 3547567) (lf 74770549080072) (lf 684626317392527492)) (node (lf 7046766601) (lf 1117010368419266646) (lf 9002956971651933814852) (lf 7046766601)) (node (lf 16175079633) (lf 131952670539816) (lf 16175079633) (lf 16175079633)) (node (lf 2072805) (lf 120952655151116) (lf 2072805) (lf 2072805))) (node (node (lf 5570453523) (lf 3457393) (lf 1098992666072973324) (lf 5570453523)) (node (lf 925741) (lf 113259361976336) (lf 925741) (lf 925741)) (node (lf 66526426882133) (lf 7600878309163263246382) (lf 66526426882133) (lf 66526426882133)) (node (lf 8121147479) (lf 118753631862820) (lf 8121147479) (lf 8121147479))) (node (node (lf 972865490711117960) (lf 963877532842246168) (lf 120952453529636) (lf 972865490711117960)) (node (lf 11585104750433446215706) (lf 9297996766251510611992) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 778331) (lf 14362001492) (lf 778331) (lf 778331)) (node (lf 139105067049149) (lf 122608834625592) (lf 139105067049149) (lf 139105067049149)))) (node (node (node (lf 1409359877) (lf 3391773) (lf 1004418179583852624) (lf 1409359877)) (node (lf 352291) (lf 1116999922186387510) (lf 972885277557686328) (lf 352291)) (node (lf 15772246155) (lf 1008892084881096732) (lf 15772246155) (lf 15772246155)) (node (lf 66528037642341) (lf 936823495659749384) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 13624500363) (lf 3260747) (lf 7674728314962298044424) (lf 13624500363)) (node (lf 102815948431499) (lf 6198790635077291409424) (lf 9003002010946742485066) (lf 102815948431499)) (node (lf 133605361377491) (lf 7600842279266732589100) (lf 133605361377491) (lf 133605361377491)) (node (lf 16040911055) (lf 882786897200971796) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980732527781374738436) (lf 3375485) (lf 7748434233061047418900) (lf 83418980732527781374738436)) (node (lf 16308986035) (lf 9150548910053085855760) (lf 16308986035) (lf 16308986035)) (node (lf 136354476007638) (lf 9298140893534214635566) (lf 136354476007638) (lf 136354476007638)) (node (lf 66528306077753) (lf 882796792805621798) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 15944730714125) (lf 927848736091652124) (lf 1098986069003108388) (lf 15944730714125)) (node (lf 8389107771) (lf 1134990677303263256) (lf 8389107771) (lf 8389107771)) (node (lf 123709890961569) (lf 136354475212896) (lf 123709890961569) (lf 123709890961569)) (node (lf 2105595) (lf 1004411581171810364) (lf 2105595) (lf 2105595)))) (node (node (node (lf 2617319431) (lf 3211559) (lf 990907373118521426) (lf 2617319431)) (node (lf 88859811120682653817520134) (lf 13826023502) (lf 990910671452045368) (lf 88859811120682653817520134)) (node (lf 44535523139655) (lf 94569274638376) (lf 44535523139655) (lf 44535523139655)) (node (lf 9150666052579048063144) (lf 6375637004) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731956875) (lf 3408215) (lf 846767993437601804) (lf 9731956875)) (node (lf 33538124898341) (lf 702640712344371216) (lf 33538124898341) (lf 33538124898341)) (node (lf 46734814781461) (lf 8043618180232095678508) (lf 46734814781461) (lf 46734814781461)) (node (lf 1990771) (lf 1004423673115541524) (lf 1990771) (lf 1990771))) (node (node (lf 5838659603) (lf 878294295977984016) (lf 7969876226739257507860) (lf 5838659603)) (node (lf 31339772796967) (lf 9297861658262689251352) (lf 31339772796967) (lf 31339772796967)) (node (lf 138003407855819) (lf 7896134305132256542774) (lf 138003407855819) (lf 138003407855819)) (node (lf 1121531563521933528) (lf 1004410480452206634) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 846764701413228692) (lf 11275624488) (lf 8117333095634495160358) (lf 846764701413228692)) (node (lf 1564855) (lf 6715371533333206204444) (lf 1564855) (lf 1564855)) (node (lf 876579) (lf 1008923970718318676) (lf 876579) (lf 876579)) (node (lf 8658067577) (lf 909834883244310596) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13356032135) (lf 3326259) (lf 1044956066809110620) (lf 13356032135)) (node (lf 22542605918217) (lf 1008919577168183374) (lf 8560262131081817030716) (lf 22542605918217)) (node (lf 8781650092566125265038) (lf 9297942731852075089960) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040943787) (lf 108864469516300) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435957257) (lf 3408225) (lf 909830483788398604) (lf 5435957257)) (node (lf 1071961176664260774) (lf 8264916043329066860560) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 103367511432038939215151126) (lf 1008900880974118956) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 68727597867109) (lf 107764957872164) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 48932092846089) (lf 981874338628845584) (lf 9003056024455457079316) (lf 48932092846089)) (node (lf 8120639543) (lf 9297933715856727310360) (lf 8120639543) (lf 8120639543)) (node (lf 68725718556701) (lf 8265069188806141919290) (lf 68725718556701) (lf 68725718556701)) (node (lf 16846250171) (lf 1004413779524010034) (lf 16846250171) (lf 16846250171))) (node (node (lf 1319055) (lf 963864889196724268) (lf 8117369126630537445418) (lf 1319055)) (node (lf 1459221260487139394) (lf 9150359765465805717532) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 1597603) (lf 9298167937122211463254) (lf 1597603) (lf 1597603)) (node (lf 1157563659344281824) (lf 1098986074036666436) (lf 1157563659344281824) (lf 1157563659344281824))))) (node (node (node (node (lf 1138823) (lf 3260685) (lf 972888583004946506) (lf 1138823)) (node (lf 6509830169) (lf 1135014320159031342) (lf 7748515314347014651954) (lf 6509830169)) (node (lf 1663051) (lf 10469670940) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 105012487716872) (lf 6912794663) (lf 6912794663))) (node (node (lf 756688309946753156) (lf 3260741) (lf 1044909887320260616) (lf 756688309946753156)) (node (lf 15570641062) (lf 1080983770423492698) (lf 9003002007648207601732) (lf 15570641062)) (node (lf 1080987069898670224) (lf 1080956277062533160) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 1135039063198040236) (lf 127558314950668) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 14161191059) (lf 3277173) (lf 990910671452045324) (lf 14161191059)) (node (lf 7583637521) (lf 131951059927056) (lf 7583637521) (lf 7583637521)) (node (lf 66526426882073) (lf 9150422825756193669166) (lf 66526426882073) (lf 66526426882073)) (node (lf 16712130791) (lf 122610311200804) (lf 16712130791) (lf 16712130791))) (node (node (lf 6107144219) (lf 1080953530968047640) (lf 891816085010481188) (lf 6107144219)) (node (lf 103916399583387) (lf 119856968712216) (lf 103916399583387) (lf 103916399583387)) (node (lf 1827035) (lf 16643981396) (lf 1827035) (lf 1827035)) (node (lf 17249050813) (lf 115461539381304) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2483134469) (lf 3408159) (lf 990906280049344592) (lf 2483134469)) (node (lf 1466531) (lf 927848738104918074) (lf 936857579513495608) (lf 1466531)) (node (lf 14027415749) (lf 8043744272225569259548) (lf 14027415749) (lf 14027415749)) (node (lf 13282160193960349040680) (lf 1004421473286946824) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887580933094851559428) (lf 3490127) (lf 8560262102494514708488) (lf 9887580933094851559428)) (node (lf 129205167055019) (lf 6862873421732043227152) (lf 8560262142076933308496) (lf 129205167055019)) (node (lf 981902380672499858) (lf 9150368781461153497132) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1974385) (lf 909808494965243924) (lf 1974385) (lf 1974385))) (node (node (lf 10182981046451145187332) (lf 3506557) (lf 909808493555810324) (lf 10182981046451145187332)) (node (lf 8929061901273685835922) (lf 9150666003643397701648) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 1117015867454570648) (lf 7896044233139708969014) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 113643749955258445950812216) (lf 1004413778718703654) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 51129505521677) (lf 981874339434151964) (lf 1044949469739221028) (lf 51129505521677)) (node (lf 8389107741) (lf 9150548914451132366872) (lf 8389107741) (lf 8389107741)) (node (lf 9445746397716005191888) (lf 138555109113976) (lf 9445746397716005191888) (lf 9445746397716005191888)) (node (lf 2105535) (lf 936852082962071612) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617434119) (lf 3326247) (lf 1044957723190165586) (lf 2617434119)) (node (lf 100616656707719) (lf 14631067738) (lf 7305793462074738245692) (lf 100616656707719)) (node (lf 100949364644900102929465358) (lf 8264916056523206393896) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1117024664621449384) (lf 122606686879756) (lf 1117024664621449384) (lf 1117024664621449384))) (node (node (lf 11745222795) (lf 3211609) (lf 972870983906312204) (lf 11745222795)) (node (lf 3020201997) (lf 92368640737296) (lf 3020201997) (lf 3020201997)) (node (lf 51133264076821) (lf 113261241024556) (lf 51133264076821) (lf 51133264076821)) (node (lf 7718199347) (lf 1098983322371915796) (lf 7718199347) (lf 7718199347))) (node (node (lf 12282175639) (lf 819744752043212816) (lf 9002920916466635718676) (lf 12282175639)) (node (lf 65424633258023) (lf 92369177608216) (lf 65424633258023) (lf 65424633258023)) (node (lf 9224371956933029609626) (lf 1116992771199762486) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8389615723) (lf 936842187357421610) (lf 8389615723) (lf 8389615723))) (node (node (lf 990895282651873428) (lf 1080971124227833896) (lf 972868784883171366) (lf 990895282651873428)) (node (lf 1056825) (lf 8264898035527627112476) (lf 1056825) (lf 1056825)) (node (lf 1990885) (lf 1080983764853276756) (lf 1990885) (lf 1990885)) (node (lf 8658034801) (lf 1004417079266902084) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 79790579942186610048679940) (lf 3211577) (lf 1099005867393450088) (lf 79790579942186610048679940)) (node (lf 7046766631) (lf 1135020368882270286) (lf 9002902928456405270596) (lf 7046766631)) (node (lf 53331750412305) (lf 8264961092519480180776) (lf 53331750412305) (lf 53331750412305)) (node (lf 16980517099) (lf 111057050353676) (lf 16980517099) (lf 16980517099))) (node (node (lf 936836693155233928) (lf 3514795) (lf 990895278289027084) (lf 936836693155233928)) (node (lf 3154485289) (lf 6715398548333900709904) (lf 3154485289) (lf 3154485289)) (node (lf 119311441748119) (lf 8265105209906579554348) (lf 119311441748119) (lf 119311441748119)) (node (lf 13724918087124272316500) (lf 108858027065380) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 84628054252200188107210760) (lf 1080953530431176720) (lf 1044926379994693668) (lf 84628054252200188107210760)) (node (lf 3825541145) (lf 9297942723055982067736) (lf 3825541145) (lf 3825541145)) (node (lf 139103322218715) (lf 8265105217603160948794) (lf 139103322218715) (lf 139103322218715)) (node (lf 68727732084829) (lf 1004418177570586674) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 1269903) (lf 1008900880973979692) (lf 1098971775351849002) (lf 1269903)) (node (lf 11953940565910645915652) (lf 8043564128240474112028) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 7047258181) (lf 9298239996915272777818) (lf 7047258181) (lf 7047258181)) (node (lf 3260675) (lf 909835982755938374) (lf 3260675) (lf 3260675)))))) (node (node (node (node (node (lf 155653) (lf 3350935) (lf 1004421477447696454) (lf 155653)) (node (lf 1826967) (lf 1135014320024813612) (lf 7969885246033140170794) (lf 1826967)) (node (lf 12027664488512300269574) (lf 8855256896282189807644) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 1908965) (lf 74773166129160) (lf 1908965) (lf 1908965))) (node (node (lf 84122371432583) (lf 3522875) (lf 846751500762972168) (lf 84122371432583)) (node (lf 2751766537) (lf 136352529055828) (lf 7748569367438147846212) (lf 2751766537)) (node (lf 1513271052884099088) (lf 8264979106917989695528) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 1925293) (lf 115461539381260) (lf 1925293) (lf 1925293))) (node (node (lf 1204243) (lf 3178857) (lf 972885277557686284) (lf 1204243)) (node (lf 385041) (lf 6863008529720864587792) (lf 385041) (lf 385041)) (node (lf 9076798002144061571270) (lf 9150593961442522431532) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16980549875) (lf 114362027737124) (lf 16980549875) (lf 16980549875))) (node (node (lf 88520954912905) (lf 756694357796782104) (lf 103358120001572) (lf 88520954912905)) (node (lf 1531963) (lf 8855256894083166552088) (lf 1531963) (lf 1531963)) (node (lf 16980386013) (lf 13825114190) (lf 16980386013) (lf 16980386013)) (node (lf 14020102025499227619388) (lf 1099000916571226162) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1335435) (lf 3293461) (lf 1044946177043005514) (lf 1335435)) (node (lf 10805813393) (lf 927848737836482614) (lf 972880879511109688) (lf 10805813393)) (node (lf 12175328519691862294538) (lf 136349911810076) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16040911047) (lf 1004410478170505224) (lf 16040911047) (lf 16040911047))) (node (node (lf 5033271307) (lf 3227975) (lf 882780298319167496) (lf 5033271307)) (node (lf 1400875) (lf 1135030262339436640) (lf 9002983994349209714758) (lf 1400875)) (node (lf 50033483997203) (lf 9150593959243499175976) (lf 50033483997203) (lf 50033483997203)) (node (lf 7449731119) (lf 122605478903828) (lf 7449731119) (lf 7449731119))) (node (node (lf 14161436819) (lf 3408249) (lf 972858889278357524) (lf 14161436819)) (node (lf 11289920815357227327522) (lf 8855364976076177129488) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 12691900407449987498068) (lf 138550143057966) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 16577781975) (lf 134148203995172) (lf 16577781975) (lf 16577781975))) (node (node (lf 14698127515) (lf 774708756574732316) (lf 1044938474622779428) (lf 14698127515)) (node (lf 9224227824150620029098) (lf 7896134288639582126104) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 53332555735073) (lf 136353804124246) (lf 53332555735073) (lf 53332555735073)) (node (lf 16980353213) (lf 127556167467064) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 10000343173) (lf 3178789) (lf 1044957723055947856) (lf 10000343173)) (node (lf 10773348923200854310916) (lf 981891933633462330) (lf 945870276460675128) (lf 10773348923200854310916)) (node (lf 1810635) (lf 8855446047466539712540) (lf 1810635) (lf 1810635)) (node (lf 132506789404841) (lf 1044957718224109576) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 1171471) (lf 3293521) (lf 93461307228172) (lf 1171471)) (node (lf 8633859947400709554314) (lf 9150269686876188377104) (lf 8560262143176444936274) (lf 8633859947400709554314)) (node (lf 48933972369477) (lf 8264961094718503436332) (lf 48933972369477) (lf 48933972369477)) (node (lf 16175194321) (lf 945860935041040404) (lf 16175194321) (lf 16175194321))) (node (node (lf 10537345173) (lf 3441023) (lf 1044916484390191124) (lf 10537345173)) (node (lf 12617924756) (lf 6862891440528599253016) (lf 12617924756) (lf 12617924756)) (node (lf 67626206978123) (lf 12214501430) (lf 67626206978123) (lf 67626206978123)) (node (lf 141303956283625) (lf 1004423674323501094) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 85837127663781805736280084) (lf 1135014318951071772) (lf 990910671452045348) (lf 85837127663781805736280084)) (node (lf 103916399599773) (lf 8855446045267516456984) (lf 103916399599773) (lf 103916399599773)) (node (lf 843877) (lf 1117005965339295822) (lf 843877) (lf 843877)) (node (lf 2023663) (lf 1004423675799896124) (lf 2023663) (lf 2023663)))) (node (node (node (lf 10134560903) (lf 3359023) (lf 1004423677678944344) (lf 10134560903)) (node (lf 8486322024707362447522) (lf 16107724912) (lf 9002893916859104002108) (lf 8486322024707362447522)) (node (lf 131405532717255) (lf 6862972514117985091624) (lf 131405532717255) (lf 131405532717255)) (node (lf 7181262891) (lf 12818251788) (lf 7181262891) (lf 7181262891))) (node (node (lf 1187857) (lf 3440987) (lf 114354578456588) (lf 1187857)) (node (lf 1433647) (lf 9297915697060171284496) (lf 1433647) (lf 1433647)) (node (lf 51132995510293) (lf 131952938975276) (lf 51132995510293) (lf 51132995510293)) (node (lf 16577880275) (lf 105015306240036) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429642887) (lf 13087408144) (lf 7969939277134040809492) (lf 14429642887)) (node (lf 855784546461073558) (lf 6420241640352802766872) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 53332555816989) (lf 8855446061760190873654) (lf 53332555816989) (lf 53332555816989)) (node (lf 16980599027) (lf 1044940128319766570) (lf 16980599027) (lf 16980599027))) (node (node (lf 221207) (lf 819749701120606252) (lf 7969876236634862157862) (lf 221207)) (node (lf 614467) (lf 6862963500321660567580) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 1135030259721961556) (lf 1892547) (lf 1892547)) (node (lf 1056865) (lf 1004421477313478724) (lf 1056865) (lf 1056865))))) (node (node (node (node (lf 155659) (lf 3227913) (lf 1044943972181205062) (lf 155659)) (node (lf 1318945) (lf 13087653934) (lf 8560262121186212380714) (lf 1318945)) (node (lf 127008023109831) (lf 7600896313666168111132) (lf 127008023109831) (lf 127008023109831)) (node (lf 1876165) (lf 1004384089891045384) (lf 1876165) (lf 1876165))) (node (node (lf 92918464454789) (lf 3440961) (lf 666607515399782408) (lf 92918464454789)) (node (lf 57727112224777) (lf 1008923977362178134) (lf 9002947964452679057476) (lf 57727112224777)) (node (lf 14027448465) (lf 11274977320) (lf 14027448465) (lf 14027448465)) (node (lf 2072817) (lf 118753631862796) (lf 2072817) (lf 2072817))) (node (node (lf 5570224147) (lf 3342697) (lf 945870276460675084) (lf 5570224147)) (node (lf 3020234769) (lf 9150404794865009737744) (lf 3020234769) (lf 3020234769)) (node (lf 9076798001593970114710) (lf 9298276000423524368428) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980549861) (lf 115455096930340) (lf 16980549861) (lf 16980549861))) (node (node (lf 972865490711134356) (lf 927848735823216664) (lf 114354578456612) (lf 972865490711134356)) (node (lf 11584825526706189451290) (lf 7896044216647034552344) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 1135030266232520860) (lf 131955220676686) (lf 1135030266232520860) (lf 1135030266232520860)) (node (lf 16980599029) (lf 107758515421240) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 7158066364012550996100) (lf 3424537) (lf 1099000918181838922) (lf 7158066364012550996100)) (node (lf 15100813457) (lf 1008913531129298998) (lf 891820483057057848) (lf 15100813457)) (node (lf 13893197963) (lf 8265069172313467502620) (lf 13893197963) (lf 13893197963)) (node (lf 15503777959) (lf 909801897895477256) (lf 15503777959) (lf 15503777959))) (node (node (lf 13624270987) (lf 3162443) (lf 1044909887320424456) (lf 13624270987)) (node (lf 102816082665643) (lf 1135039060579942512) (lf 8117513259410799607882) (lf 102816082665643)) (node (lf 102158438002440724053245970) (lf 6715398563727063498796) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16175194287) (lf 122605479067668) (lf 16175194287) (lf 16175194287))) (node (node (lf 46731190509587) (lf 3539321) (lf 9002758786880050085908) (lf 46731190509587)) (node (lf 12282388627) (lf 1134986279256752144) (lf 12282388627) (lf 12282388627)) (node (lf 123709622509721) (lf 1080959575597416494) (lf 123709622509721) (lf 123709622509721)) (node (lf 66528440393833) (lf 105014500982822) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 14698111115) (lf 837759151358033948) (lf 972885277557686308) (lf 14698111115)) (node (lf 1548349) (lf 1008889885857841176) (lf 1548349) (lf 1548349)) (node (lf 106390194929471084095471648) (lf 136354072559706) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 1007711) (lf 882810542942093372) (lf 1007711) (lf 1007711)))) (node (node (node (lf 1105927) (lf 3309861) (lf 972892974609006674) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 1135009371618508858) (lf 972892974139195448) (lf 88858040197222780681601030)) (node (lf 1810629) (lf 6420241649148895789096) (lf 1810629) (lf 1810629)) (node (lf 136904835899561) (lf 81370235961356) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 5301723147) (lf 3277139) (lf 118753161674764) (lf 5301723147)) (node (lf 3020251173) (lf 6715317483540607893520) (lf 9003002018643323879512) (lf 3020251173)) (node (lf 64327672045651) (lf 102266124582956) (lf 64327672045651) (lf 64327672045651)) (node (lf 17248952529) (lf 1004421474092253204) (lf 17248952529) (lf 17248952529))) (node (node (lf 1237015) (lf 878285499884830736) (lf 7305793440084505690132) (lf 1237015)) (node (lf 134153036513428) (lf 8264843990133075312664) (lf 134153036513428) (lf 134153036513428)) (node (lf 121510733439179) (lf 131953610063926) (lf 121510733439179) (lf 121510733439179)) (node (lf 9445854497302812360920) (lf 105014769418282) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 103914654638229) (lf 819747502097350696) (lf 1099005860212703268) (lf 103914654638229)) (node (lf 16980091037) (lf 9298239960631389061144) (lf 16980091037) (lf 16980091037)) (node (lf 876647) (lf 8265123242996786741326) (lf 876647) (lf 876647)) (node (lf 1958079) (lf 891820484734795844) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355835527) (lf 3227955) (lf 1098997069152944216) (lf 13355835527)) (node (lf 1384489) (lf 113262784577614) (lf 9002920938456868274236) (lf 1384489)) (node (lf 8781650092566125297862) (lf 8264925063722461151272) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1925323) (lf 107764957872140) (lf 1925323) (lf 1925323))) (node (node (lf 44531361882121) (lf 3277149) (lf 134148203675660) (lf 44531361882121)) (node (lf 131403384971431) (lf 94567664025616) (lf 131403384971431) (lf 131403384971431)) (node (lf 48934106587207) (lf 8265069181109560524844) (lf 48934106587207) (lf 48934106587207)) (node (lf 16309182643) (lf 105015977410596) (lf 16309182643) (lf 16309182643))) (node (node (lf 31337759285257) (lf 107212048072720) (lf 8560262109091584475156) (lf 31337759285257)) (node (lf 9076653868811560468630) (lf 8264916047727113371672) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 68725987057749) (lf 123157785346106) (lf 68725987057749) (lf 68725987057749)) (node (lf 16846315739) (lf 1004410480989077554) (lf 16846315739) (lf 16846315739))) (node (node (lf 10551960966120767406094) (lf 13087637548) (lf 7969939287029645459494) (lf 10551960966120767406094)) (node (lf 1663171) (lf 8043555121041219354652) (lf 1663171) (lf 1663171)) (node (lf 1925283) (lf 9298140915524447191126) (lf 1925283) (lf 1925283)) (node (lf 17249018097) (lf 1044942878508122180) (lf 17249018097) (lf 17249018097))))) (node (node (node (node (lf 1204357) (lf 3178765) (lf 936859779543466058) (lf 1204357)) (node (lf 6509830173) (lf 981891932828155950) (lf 7674692309255023198258) (lf 6509830173)) (node (lf 1035941177349128326) (lf 8855274910680699322396) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 7986815079) (lf 860280996443275272) (lf 7986815079) (lf 7986815079))) (node (node (lf 756683911430455428) (lf 3178821) (lf 846751500763168776) (lf 756683911430455428)) (node (lf 57728185999369) (lf 1135024766928781398) (lf 8117540277710028996676) (lf 57728185999369)) (node (lf 15101206673) (lf 136350717116456) (lf 15101206673) (lf 15101206673)) (node (lf 16980418733) (lf 122610311200780) (lf 16980418733) (lf 16980418733))) (node (node (lf 10134659219) (lf 3482023) (lf 972892974139195404) (lf 10134659219)) (node (lf 7583670289) (lf 9664364560) (lf 7583670289) (lf 7583670289)) (node (lf 48934106603545) (lf 819750795330633774) (lf 48934106603545) (lf 48934106603545)) (node (lf 8121147447) (lf 122610042732580) (lf 8121147447) (lf 8121147447))) (node (node (lf 1269787) (lf 981891931351760920) (lf 127550328602660) (lf 1269787)) (node (lf 11585104749883086422042) (lf 113259898847256) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778327) (lf 14630469716) (lf 778327) (lf 778327)) (node (lf 17249050869) (lf 111057050353720) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 2483101701) (lf 3490077) (lf 972891881539829840) (lf 2483101701)) (node (lf 417827) (lf 1135014320695902262) (lf 990899676335603768) (lf 417827)) (node (lf 129207314800843) (lf 1080949679992766492) (lf 129207314800843) (lf 129207314800843)) (node (lf 66528037642281) (lf 1004418174752014344) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 909820593553129611) (lf 3293515) (lf 7969876220142187741192) (lf 909820593553129611)) (node (lf 129205167038635) (lf 6346364587667236257808) (lf 7969939310119389642832) (lf 129205167038635)) (node (lf 120410953375891) (lf 783720898799976492) (lf 120410953375891) (lf 120410953375891)) (node (lf 16040911023) (lf 1004410478975811604) (lf 16040911023) (lf 16040911023))) (node (node (lf 10182981046451145187346) (lf 3391869) (lf 846758097833099284) (lf 10182981046451145187346)) (node (lf 16308920467) (lf 8855419019271705673744) (lf 16308920467) (lf 16308920467)) (node (lf 123159866687640) (lf 8855446057362144362542) (lf 123159866687640) (lf 123159866687640)) (node (lf 66528305946681) (lf 1004410480183771174) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 51129237069845) (lf 89620667334684) (lf 972886377069330468) (lf 51129237069845)) (node (lf 68723570860061) (lf 8043744270026546003992) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345441489) (lf 138553498501216) (lf 141302345441489) (lf 141302345441489)) (node (lf 2105591) (lf 909830485197799484) (lf 2105591) (lf 2105591)))) (node (node (node (lf 4764803079) (lf 3227943) (lf 1004423677276291154) (lf 4764803079)) (node (lf 100617059377319) (lf 1335380) (lf 1044953867785797688) (lf 100617059377319)) (node (lf 61028331806795) (lf 774711500521963560) (lf 61028331806795) (lf 61028331806795)) (node (lf 1080992019110461608) (lf 14965571596) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 9731956871) (lf 3424599) (lf 93462246801420) (lf 9731956871)) (node (lf 24741897609229) (lf 6346436645261274316816) (lf 24741897609229) (lf 24741897609229)) (node (lf 64327135158293) (lf 8264979109117012951084) (lf 64327135158293) (lf 64327135158293)) (node (lf 7852679251) (lf 1044940126843371540) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838921751) (lf 774708755769425936) (lf 8117450179329202356244) (lf 5838921751)) (node (lf 31339772796951) (lf 6346436649659320827928) (lf 31339772796951) (lf 31339772796951)) (node (lf 9224371956933029675210) (lf 8265069186607118663734) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 1153058410315186392) (lf 891817740988891178) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 990879889489084564) (lf 13087604776) (lf 882796790993584166) (lf 990879889489084564)) (node (lf 1564847) (lf 6862945485923151052828) (lf 1564847) (lf 1564847)) (node (lf 106994141370981130044981282) (lf 1080981565829988436) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 8658067569) (lf 1004413780731969604) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 1122313) (lf 3359031) (lf 1044957723861254236) (lf 1122313)) (node (lf 57727112241189) (lf 1008919579315667022) (lf 7674737355146901635140) (lf 57727112241189)) (node (lf 8781650092016033906830) (lf 6863008542915004121128) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16846250187) (lf 108858027065356) (lf 16846250187) (lf 16846250187))) (node (node (lf 114908697059465) (lf 3440993) (lf 936852081955274764) (lf 114908697059465)) (node (lf 1071961176664260750) (lf 8855211853688846254096) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 103367511432038939215052822) (lf 1080958476085788716) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 68727597867093) (lf 107758515421220) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 84628054144109948558278664) (lf 981891930814890000) (lf 91263223513124) (lf 84628054144109948558278664)) (node (lf 31339772715033) (lf 6862972505321892069400) (lf 31339772715033) (lf 31339772715033)) (node (lf 12839492374438441861204) (lf 9298086856935755857978) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 16846119099) (lf 936853737799548978) (lf 16846119099) (lf 16846119099))) (node (node (lf 1564833) (lf 981891932693938220) (lf 882798990016839722) (lf 1564833)) (node (lf 1459212463387459588) (lf 9297933718055750565916) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 8929278100447367282850) (lf 8855446081551400173658) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3162371) (lf 1098986069003329604) (lf 3162371) (lf 3162371))))) (node (node (node (node (lf 1204359) (lf 3293453) (lf 972888576562495562) (lf 1204359)) (node (lf 270353) (lf 837769597188259894) (lf 7969876243231931924530) (lf 270353)) (node (lf 58829979639883) (lf 117658213859356) (lf 58829979639883) (lf 58829979639883)) (node (lf 16040927463) (lf 122604673761288) (lf 16040927463) (lf 16040927463))) (node (node (lf 1138699) (lf 3293509) (lf 747672308692598792) (lf 1138699)) (node (lf 127554691580040) (lf 1135026965952036954) (lf 7969930297422576746566) (lf 127554691580040)) (node (lf 1728595) (lf 1116985074618368040) (lf 1728595) (lf 1728595)) (node (lf 1957999) (lf 134153237331980) (lf 1957999) (lf 1957999))) (node (node (lf 12013723795) (lf 3309941) (lf 1098997064119549964) (lf 12013723795)) (node (lf 925713) (lf 136349106503696) (lf 925713) (lf 925713)) (node (lf 66526963769429) (lf 11677630510) (lf 66526963769429) (lf 66526963769429)) (node (lf 16712130775) (lf 127556167467044) (lf 16712130775) (lf 16712130775))) (node (node (lf 6107389979) (lf 1080971123154092056) (lf 909830483788398628) (lf 6107389979)) (node (lf 138001394393259) (lf 123155503644696) (lf 138001394393259) (lf 138001394393259)) (node (lf 1827031) (lf 16912449620) (lf 1827031) (lf 1827031)) (node (lf 141304224522429) (lf 122609640030264) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630618117) (lf 3440927) (lf 990906273606893648) (lf 4630618117)) (node (lf 10773096719422698307588) (lf 102265520816186) (lf 972886377069330488) (lf 10773096719422698307588)) (node (lf 14832771275) (lf 8265105201110486532124) (lf 14832771275) (lf 14832771275)) (node (lf 13282196222757368004648) (lf 990866691188293640) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 9887652990688889487364) (lf 3539279) (lf 81366276538380) (lf 9887652990688889487364)) (node (lf 129204361715851) (lf 83572547584016) (lf 9002983999846767853648) (lf 129204361715851)) (node (lf 1089988771729391762) (lf 9297942734051098345516) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 7584211049) (lf 1004413777510744084) (lf 7584211049) (lf 7584211049))) (node (node (lf 86321931657363) (lf 3539325) (lf 936830091722686484) (lf 86321931657363)) (node (lf 12685041813) (lf 6198808653873847435288) (lf 12685041813) (lf 12685041813)) (node (lf 136354476007576) (lf 8043618185729653817398) (lf 136354476007576) (lf 136354476007576)) (node (lf 113643749955258445145505848) (lf 936853736994242598) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 33537050976269) (lf 981891931620196380) (lf 972892974139195428) (lf 33537050976269)) (node (lf 68723570745373) (lf 9298122867041077215256) (lf 68723570745373) (lf 68723570745373)) (node (lf 8302034753247350751392) (lf 963883575726997582) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 2056439) (lf 1004418178241675324) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764917767) (lf 3162411) (lf 1098993770618060882) (lf 4764917767)) (node (lf 127005875314855) (lf 14631329882) (lf 7674728343549600366652) (lf 127005875314855)) (node (lf 100949364644900102929432590) (lf 8855211866882985787432) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1925227) (lf 105014769303564) (lf 1925227) (lf 1925227))) (node (node (lf 13892706443) (lf 3227993) (lf 846774590507466764) (lf 13892706443)) (node (lf 4094009357) (lf 7600815242275805528080) (lf 4094009357) (lf 4094009357)) (node (lf 64327403610181) (lf 11543412780) (lf 64327403610181) (lf 64327403610181)) (node (lf 16577896691) (lf 1099000914557960212) (lf 16577896691) (lf 16577896691))) (node (node (lf 14429659287) (lf 878301992559493136) (lf 7748569341049868779540) (lf 14429659287)) (node (lf 11437512781245968695318) (lf 8264898033328603856920) (lf 11437512781245968695318) (lf 11437512781245968695318)) (node (lf 9224371956382669815962) (lf 8043744286519220420662) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8389615707) (lf 1004418177033715754) (lf 8389615707) (lf 8389615707))) (node (node (lf 990895282853224596) (lf 1116999921246863400) (lf 1044926379994841126) (lf 990895282853224596)) (node (lf 1441222253529727008) (lf 8855193845887406506012) (lf 1441222253529727008) (lf 1441222253529727008)) (node (lf 1876163) (lf 1117012562409111636) (lf 1876163) (lf 1876163)) (node (lf 8658034785) (lf 945863680263340100) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 9739988966106397196292) (lf 3359035) (lf 666607512983797768) (lf 9739988966106397196292)) (node (lf 31338833174537) (lf 117660831105108) (lf 7674755369545411149892) (lf 31338833174537)) (node (lf 62127843434513) (lf 8855256902879259574312) (lf 62127843434513) (lf 62127843434513)) (node (lf 1974507) (lf 122609103093772) (lf 1974507) (lf 1974507))) (node (node (lf 114358941237384) (lf 3539297) (lf 1044938474622779404) (lf 114358941237384)) (node (lf 385069) (lf 95667175669776) (lf 385069) (lf 385069)) (node (lf 135804250415303) (lf 9298122878036193493036) (lf 135804250415303) (lf 135804250415303)) (node (lf 13724936101522781798484) (lf 122608834625572) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 84628054252200188107194376) (lf 1080971122617221136) (lf 93462246801444) (lf 84628054252200188107194376)) (node (lf 8120639529) (lf 6863008534118911098904) (lf 8120639529) (lf 8120639529)) (node (lf 123709890977949) (lf 8855419042361449857082) (lf 123709890977949) (lf 123709890977949)) (node (lf 68727732084797) (lf 972882534818578482) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 1564827) (lf 1008913530458210348) (lf 7674692304856976687146) (lf 1564827)) (node (lf 125357547602052) (lf 8855220867485170778140) (lf 125357547602052) (lf 125357547602052)) (node (lf 7047258149) (lf 9298276037806919712880) (lf 7047258149) (lf 7047258149)) (node (lf 3285391) (lf 1004413780866187334) (lf 3285391) (lf 3285391)))))) (node (node (node (node (node (lf 286725) (lf 3457287) (lf 990900776048754758) (lf 286725)) (node (lf 1564815) (lf 878301994572759086) (lf 7969930282029413957674) (lf 1564815)) (node (lf 12027736546106338197510) (lf 9150404801462079504412) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16443580645) (lf 122604673400840) (lf 16443580645) (lf 16443580645))) (node (node (lf 92918464454791) (lf 3350935) (lf 972852292208394248) (lf 92918464454791)) (node (lf 7046766629) (lf 138551552344148) (lf 7969930296323065118788) (lf 7046766629)) (node (lf 12396716473473078771728) (lf 8855274917277769089064) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 16980517093) (lf 115455096930316) (lf 16980517093) (lf 16980517093))) (node (node (lf 1543675923) (lf 3211625) (lf 990899676335603724) (lf 1543675923)) (node (lf 925743) (lf 100065222246416) (lf 925743) (lf 925743)) (node (lf 8191327264458147414166) (lf 9298167914032467279916) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 139104933028069) (lf 114355585286180) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 119307280490633) (lf 878301993096364056) (lf 107756703383588) (lf 119307280490633)) (node (lf 33539064487979) (lf 9150404799263056248856) (lf 33539064487979) (lf 33539064487979)) (node (lf 15101304989) (lf 117661569302606) (lf 15101304989) (lf 15101304989)) (node (lf 114852675792889672658288700) (lf 103360468844600) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1597579) (lf 3326229) (lf 1044946171204460618) (lf 1597579)) (node (lf 15100813469) (lf 107214598209590) (lf 990895278289027128) (lf 15100813469)) (node (lf 99740291233317385788735498) (lf 138548935098396) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040911015) (lf 891817738707189768) (lf 16040911015) (lf 16040911015))) (node (node (lf 2885804043) (lf 3260743) (lf 936823494652919816) (lf 2885804043)) (node (lf 32438747488267) (lf 1135030264486920288) (lf 9003002008747719229510) (lf 32438747488267)) (node (lf 50033618214931) (lf 9298167911833444024360) (lf 50033618214931) (lf 50033618214931)) (node (lf 16175194347) (lf 1004393986301149204) (lf 16175194347) (lf 16175194347))) (node (node (lf 7748434236364146507923) (lf 3424633) (lf 1044916484390027284) (lf 7748434236364146507923)) (node (lf 11289920813158002606098) (lf 963849490866536464) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 103972048137830297584173080) (lf 8855364992568851546158) (lf 103972048137830297584173080) (lf 103972048137830297584173080)) (node (lf 16577781943) (lf 134155384815652) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 878296495806578716) (lf 1098981670956531748) (lf 12550627475)) (node (lf 9224227824150620029082) (lf 8265069170114444247064) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 106390194929471084095537232) (lf 138552827412566) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445872513900345000124) (lf 127558314950712) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 13221568645) (lf 3195173) (lf 1098992666073096272) (lf 13221568645)) (node (lf 1368103) (lf 1008913531397734458) (lf 972891874627551288) (lf 1368103)) (node (lf 14832771269) (lf 9298167905236374257692) (lf 14832771269) (lf 14832771269)) (node (lf 136904835915945) (lf 1098983321566609416) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 1140973575) (lf 3162451) (lf 3758391308) (lf 1140973575)) (node (lf 8633913990596238000266) (lf 9297843639466133225488) (lf 9002984000946279481426) (lf 8633913990596238000266)) (node (lf 64327403610195) (lf 8855256905078282829868) (lf 64327403610195) (lf 64327403610195)) (node (lf 132507192074449) (lf 1004418175557320724) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 10268876933) (lf 3506559) (lf 1098959680723943444) (lf 10268876933)) (node (lf 16376103090) (lf 85772107743256) (lf 16376103090) (lf 16376103090)) (node (lf 51133398212635) (lf 117659958689846) (lf 51133398212635) (lf 51133398212635)) (node (lf 141303956283609) (lf 1099000915765919782) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 85837127663781805736280076) (lf 774711505823563816) (lf 1044953867785797668) (lf 85837127663781805736280076)) (node (lf 139100906021021) (lf 9150593950447406153752) (lf 139100906021021) (lf 139100906021021)) (node (lf 876645) (lf 8043744299713359953998) (lf 876645) (lf 876645)) (node (lf 2023647) (lf 1044940129527726140) (lf 2023647) (lf 2023647)))) (node (node (node (lf 11208302727) (lf 3211569) (lf 1044953873624399960) (lf 11208302727)) (node (lf 8486285992611741450374) (lf 16644595832) (lf 7969885255928744820796) (lf 8486285992611741450374)) (node (lf 113813078204559) (lf 95668786282536) (lf 113813078204559) (lf 113813078204559)) (node (lf 13355992209000575352874) (lf 6375800844) (lf 13355992209000575352874) (lf 13355992209000575352874))) (node (node (lf 9346855575561) (lf 3539291) (lf 118753161838604) (lf 9346855575561)) (node (lf 3154468903) (lf 6420241635954756255760) (lf 3154468903) (lf 3154468903)) (node (lf 64327672045589) (lf 136350985551916) (lf 64327672045589) (lf 64327672045589)) (node (lf 16577880243) (lf 122607492284452) (lf 16577880243) (lf 16577880243))) (node (node (lf 14429905047) (lf 927831143100301328) (lf 8117513229723985657876) (lf 14429905047)) (node (lf 1107989974220161190) (lf 6715389545532692463640) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 68725718605909) (lf 9150666024534118629430) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980599019) (lf 1044957720505810986) (lf 16980599019) (lf 16980599019))) (node (node (lf 221199) (lf 878301994438541356) (lf 7969885243834116915238) (lf 221199)) (node (lf 680003) (lf 94568469331996) (lf 680003) (lf 680003)) (node (lf 1892515) (lf 1135039055815114836) (lf 1892515) (lf 1892515)) (node (lf 17249050873) (lf 990899682979577924) (lf 17249050873) (lf 17249050873))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260681) (lf 1044957722384859206) (lf 77978150488493595035746308)) (node (lf 2214830105) (lf 927848737299611694) (lf 9003001993354556440618) (lf 2214830105)) (node (lf 118211393151111) (lf 837755298235498524) (lf 118211393151111) (lf 118211393151111)) (node (lf 16443547845) (lf 105012487553032) (lf 16443547845) (lf 16443547845))) (node (node (lf 92919001325701) (lf 3506497) (lf 9002677715489687502856) (lf 92919001325701)) (node (lf 3825541129) (lf 1080981569252753494) (lf 7969939303522319876164) (lf 3825541129)) (node (lf 123709085573265) (lf 117659019165736) (lf 123709085573265) (lf 123709085573265)) (node (lf 16980517037) (lf 122610042732556) (lf 16980517037) (lf 16980517037))) (node (node (lf 3422773267) (lf 3506539) (lf 972891874627551244) (lf 3422773267)) (node (lf 7583670313) (lf 9297978747454954586128) (lf 7583670313) (lf 7583670313)) (node (lf 1777753) (lf 6863008546213539004462) (lf 1777753) (lf 1777753)) (node (lf 1135043461982863588) (lf 122609640030244) (lf 1135043461982863588) (lf 1135043461982863588))) (node (node (lf 972861642219094152) (lf 107212584943640) (lf 115454224302116) (lf 972861642219094152)) (node (lf 11585104750433446281258) (lf 8855274908481676066840) (lf 11585104750433446281258) (lf 11585104750433446281258)) (node (lf 1826911) (lf 136353267253326) (lf 1826911) (lf 1826911)) (node (lf 16980599005) (lf 122608700391480) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 1089541) (lf 3490073) (lf 945870283775557712) (lf 1089541)) (node (lf 303139) (lf 1080963977066709046) (lf 936856480001851448) (lf 303139)) (node (lf 15772377291) (lf 9298086840443081441308) (lf 15772377291) (lf 15772377291)) (node (lf 9076870068535266164902) (lf 1004413776705437704) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 11476885643) (lf 3195211) (lf 1098953083654176776) (lf 11476885643)) (node (lf 96218878664843) (lf 1135043458626453624) (lf 9002956974950468698186) (lf 96218878664843)) (node (lf 102158438020455122562727954) (lf 6862972516317008347180) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16040943823) (lf 1004406080929234964) (lf 16040943823) (lf 16040943823))) (node (node (lf 46731190542357) (lf 3187075) (lf 765693304271880212) (lf 46731190542357)) (node (lf 16308953267) (lf 8265105194513416765456) (lf 16308953267) (lf 16308953267)) (node (lf 136903762043033) (lf 1135002771931168814) (lf 136903762043033) (lf 136903762043033)) (node (lf 70926621122665) (lf 122606687027238) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 14698373275) (lf 10940022812) (lf 990899676335603748) (lf 14698373275)) (node (lf 4094124077) (lf 1080947480969510936) (lf 4094124077) (lf 4094124077)) (node (lf 106390194929471083827036192) (lf 138553095848026) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 974943) (lf 882808887433527356) (lf 974943) (lf 974943)))) (node (node (node (lf 1006706695) (lf 3326245) (lf 1004421478253002834) (lf 1006706695)) (node (lf 88859811120685952419553314) (lf 1135014320964337722) (lf 990907372917112888) (lf 88859811120685952419553314)) (node (lf 120960239354052) (lf 6715389554328785485864) (lf 120960239354052) (lf 120960239354052)) (node (lf 136905372803241) (lf 122605478772748) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 5301723143) (lf 3342675) (lf 127550328438796) (lf 5301723143)) (node (lf 4094009387) (lf 6862891436130552741904) (lf 4094009387) (lf 4094009387)) (node (lf 51132995624981) (lf 7600896322462261133356) (lf 51132995624981) (lf 51132995624981)) (node (lf 141303419314385) (lf 990896931314827284) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 3691192343) (lf 734172510832263184) (lf 7674728321559367811092) (lf 3691192343)) (node (lf 16376103060) (lf 8855139800492854706200) (lf 16376103060) (lf 16376103060)) (node (lf 138003542139091) (lf 136351656640566) (lf 138003542139091) (lf 138003542139091)) (node (lf 1153058410315284712) (lf 882810541734133802) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 121506840682645) (lf 878301994170105896) (lf 765703199876530214) (lf 121506840682645)) (node (lf 1135011022429847708) (lf 6346436651858344083484) (lf 1135011022429847708) (lf 1135011022429847708)) (node (lf 942183) (lf 9298167932724164952142) (lf 942183) (lf 942183)) (node (lf 9445859000902036996286) (lf 1004411581708681284) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 11208417415) (lf 3277107) (lf 1099000919121363032) (lf 11208417415)) (node (lf 2751782949) (lf 963883583041880142) (lf 7969930291925018607676) (lf 2751782949)) (node (lf 8191291231262545068174) (lf 8855220874082240544808) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1925291) (lf 107758515421196) (lf 1925291) (lf 1925291))) (node (node (lf 2214731789) (lf 3318163) (lf 882808885621522444) (lf 2214731789)) (node (lf 131403384971407) (lf 7600833256674315042832) (lf 131403384971407) (lf 131403384971407)) (node (lf 47834326425623) (lf 963864884029325356) (lf 47834326425623) (lf 47834326425623)) (node (lf 9224480056519836713138) (lf 103360468844580) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 48929945329673) (lf 963859940119330832) (lf 9002983966861419020308) (lf 48929945329673)) (node (lf 3825655849) (lf 8855211858086892765208) (lf 3825655849) (lf 3825655849)) (node (lf 53332555767837) (lf 131953878499386) (lf 53332555767837) (lf 53332555767837)) (node (lf 16846315707) (lf 891817741525762098) (lf 16846315707) (lf 16846315707))) (node (node (lf 1319067) (lf 94568939421740) (lf 8560262118987189125158) (lf 1319067)) (node (lf 1728707) (lf 8264916049926136627228) (lf 1728707) (lf 1728707)) (node (lf 1990851) (lf 8855446079352376918102) (lf 1990851) (lf 1990851)) (node (lf 17249018081) (lf 1044942872669577284) (lf 17249018081) (lf 17249018081))))) (node (node (node (node (lf 1335429) (lf 3195149) (lf 945866978798223434) (lf 1335429)) (node (lf 2214797329) (lf 1008913530592428078) (lf 7748479285549995622450) (lf 2214797329)) (node (lf 1035945575395639430) (lf 9150422815860589019164) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 7047274567) (lf 860285394489851912) (lf 7047274567) (lf 7047274567))) (node (node (lf 756688309476966532) (lf 3195205) (lf 936823494652755976) (lf 756688309476966532)) (node (lf 128104447402121) (lf 1008926176385433690) (lf 8560262135479863541828) (lf 128104447402121)) (node (lf 16174948497) (lf 138549740404776) (lf 16174948497) (lf 16174948497)) (node (lf 1876141) (lf 127556167467020) (lf 1876141) (lf 1876141))) (node (node (lf 10403094675) (lf 3178869) (lf 990907372917112844) (lf 10403094675)) (node (lf 335889) (lf 119856431841296) (lf 335889) (lf 335889)) (node (lf 66526963769431) (lf 9297978763947629002798) (lf 66526963769431) (lf 66526963769431)) (node (lf 7986667575) (lf 120959097602084) (lf 7986667575) (lf 7986667575))) (node (node (lf 1946378259) (lf 1008895936929988632) (lf 134148203675684) (lf 1946378259)) (node (lf 103916399648939) (lf 10201235480) (lf 103916399648939) (lf 103916399648939)) (node (lf 778319) (lf 15033172052) (lf 778319) (lf 778319)) (node (lf 141304224719069) (lf 122609103093816) (lf 141304224719069) (lf 141304224719069)))) (node (node (node (lf 4630585349) (lf 3522845) (lf 972891875097378896) (lf 4630585349)) (node (lf 1368227) (lf 12483584058) (lf 1044942872669356088) (lf 1368227)) (node (lf 120410416439435) (lf 1116978477548601372) (lf 120410416439435) (lf 120410416439435)) (node (lf 13282196226605860044900) (lf 972882532000006152) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 24740957921293) (lf 3342667) (lf 8117504215927661133832) (lf 24740957921293)) (node (lf 129204227498123) (lf 6420151563962208682000) (lf 8117513262709334491216) (lf 129204227498123)) (node (lf 133605092909203) (lf 8264925065921484406828) (lf 133605092909203) (lf 133605092909203)) (node (lf 16040714415) (lf 891817739512496148) (lf 16040714415) (lf 16040714415))) (node (node (lf 10182981044251920580612) (lf 3416479) (lf 882786895388934164) (lf 10182981044251920580612)) (node (lf 133603213631667) (lf 8855446040869469945872) (lf 133603213631667) (lf 133603213631667)) (node (lf 1117015867454570648) (lf 9298167915131978907694) (lf 1117015867454570648) (lf 1117015867454570648)) (node (lf 66527500640313) (lf 1004411579695415334) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 51129237069837) (lf 107212853379100) (lf 972888576092618788) (lf 51129237069837)) (node (lf 4094009373) (lf 8265105198911463276568) (lf 4094009373) (lf 4094009373)) (node (lf 123709622460577) (lf 136355548954736) (lf 123709622460577) (lf 123709622460577)) (node (lf 2105583) (lf 1004413780195098684) (lf 2105583) (lf 2105583)))) (node (node (node (lf 2617368583) (lf 3260711) (lf 1044950575089516626) (lf 2617368583)) (node (lf 96218610196615) (lf 1597524) (lf 1098997064119550008) (lf 96218610196615)) (node (lf 61028331806791) (lf 7895981175048344272936) (lf 61028331806791) (lf 61028331806791)) (node (lf 1117020816129425576) (lf 105014500835340) (lf 1117020816129425576) (lf 1117020816129425576))) (node (node (lf 11745239183) (lf 3490135) (lf 846770192460890124) (lf 11745239183)) (node (lf 33538124898317) (lf 6420223621556246741008) (lf 33538124898317) (lf 33538124898317)) (node (lf 51133264076869) (lf 8855274919476792344620) (lf 51133264076869) (lf 51133264076869)) (node (lf 7852679219) (lf 1044916484390510612) (lf 7852679219) (lf 7852679219))) (node (node (lf 10268893331) (lf 878296495001272336) (lf 9002893894868871446548) (lf 10268893331)) (node (lf 65424767508531) (lf 6715371531134182948888) (lf 65424767508531) (lf 65424767508531)) (node (lf 8191345281055680184474) (lf 963870381587464246) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 1153058410180968664) (lf 909820589593149482) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 8117414157133615939732) (lf 927848736896958504) (lf 909818389160460326) (lf 8117414157133615939732)) (node (lf 499769) (lf 92369446043676) (lf 499769) (lf 499769)) (node (lf 1892581) (lf 1135024762163740756) (lf 1892581) (lf 1892581)) (node (lf 8658067553) (lf 936856487451033668) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 13745036271623) (lf 3424567) (lf 1099000919389798492) (lf 13745036271623)) (node (lf 3825541159) (lf 1080977171206242382) (lf 7969885260326791331908) (lf 3825541159)) (node (lf 1712209) (lf 100066832859176) (lf 1712209) (lf 1712209)) (node (lf 16846250155) (lf 122608834625548) (lf 16846250155) (lf 16846250155))) (node (node (lf 114909770817673) (lf 3473761) (lf 945859281344233484) (lf 114909770817673)) (node (lf 1071961176664227982) (lf 9150359758868735950864) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 119311441748167) (lf 1116987273641623596) (lf 119311441748167) (lf 119311441748167)) (node (lf 112434676557187077582389332) (lf 122608700391460) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 84628054252200188107210772) (lf 1008895936393117712) (lf 846767993437601828) (lf 84628054252200188107210772)) (node (lf 66524279136297) (lf 95667712540696) (lf 66524279136297) (lf 66524279136297)) (node (lf 12839366271999406669852) (lf 1135009369000935482) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 9298289549712696230074) (lf 936846585403932722) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 1826977) (lf 1008900880973791267) (lf 972870983906426922) (lf 1826977)) (node (lf 1459221259480481796) (lf 95667980976156) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 1876069) (lf 9150593986731289870426) (lf 1876069) (lf 1876069)) (node (lf 3187075) (lf 1099000917779185732) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1335431) (lf 3326221) (lf 1004421477716131914) (lf 1335431)) (node (lf 6509830161) (lf 878304194132918326) (lf 9002893911361545863218) (lf 6509830161)) (node (lf 12175328519692063694914) (lf 119857237147676) (lf 12175328519692063694914) (lf 12175328519692063694914)) (node (lf 16577798375) (lf 846751503112175624) (lf 16577798375) (lf 16577798375))) (node (node (lf 1006739467) (lf 3342661) (lf 7969741112153366380552) (lf 1006739467)) (node (lf 127554691580040) (lf 1080987066810892384) (lf 9002947965552190685254) (lf 127554691580040)) (node (lf 50033618231379) (lf 1134999473396285480) (lf 50033618231379) (lf 50033618231379)) (node (lf 7584211023) (lf 134148203995148) (lf 7584211023) (lf 7584211023))) (node (node (lf 14161207443) (lf 3342709) (lf 1098999263142838284) (lf 14161207443)) (node (lf 11216124825265393434640) (lf 138548129792016) (lf 11216124825265393434640) (lf 11216124825265393434640)) (node (lf 53332287332377) (lf 123156980039726) (lf 53332287332377) (lf 53332287332377)) (node (lf 16712130743) (lf 127550328922148) (lf 16712130743) (lf 16712130743))) (node (node (lf 10537361555) (lf 1116999920173121560) (lf 936852081955274788) (lf 10537361555)) (node (lf 102816351084699) (lf 131951596797976) (lf 102816351084699) (lf 102816351084699)) (node (lf 1827023) (lf 119861129461846) (lf 1827023) (lf 1827023)) (node (lf 16980549853) (lf 118760074313784) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483200005) (lf 3473695) (lf 1004423677142073424) (lf 2483200005)) (node (lf 10773348923201055662114) (lf 107214866645050) (lf 1098987168514752568) (lf 10773348923201055662114)) (node (lf 1712331) (lf 8265123215508996046876) (lf 1712331) (lf 1712331)) (node (lf 13282196226605860044840) (lf 1004423672310235144) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 9887652997286160605194) (lf 3178833) (lf 81367618715660) (lf 9887652997286160605194)) (node (lf 129205167022219) (lf 684626313834856464) (lf 9003002014245277368400) (lf 129205167022219)) (node (lf 1089990970752647314) (lf 6863008545114027376684) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 7584161873) (lf 936853735786283028) (lf 7584161873) (lf 7584161873))) (node (node (lf 10268876947) (lf 3359103) (lf 945837291111645204) (lf 10268876947)) (node (lf 16443220147) (lf 6346382606463792283672) (lf 16443220147) (lf 16443220147)) (node (lf 1794139) (lf 8855274924974350483510) (lf 1794139) (lf 1794139)) (node (lf 136905775554793) (lf 936839988334166054) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 51129237020685) (lf 1008913529384468508) (lf 990907372917112868) (lf 51129237020685)) (node (lf 12685107373) (lf 8265123213309972791320) (lf 12685107373) (lf 12685107373)) (node (lf 9445746397716005191840) (lf 981897974504915022) (lf 9445746397716005191840) (lf 9445746397716005191840)) (node (lf 2056431) (lf 972882535489667132) (lf 2056431) (lf 2056431)))) (node (node (node (lf 4765048839) (lf 3195179) (lf 1099000918718709842) (lf 4765048839)) (node (lf 100617059360903) (lf 15033720928) (lf 7748515319844572790844) (lf 100617059360903)) (node (lf 100949364644899552838074382) (lf 9150359772062875484200) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 7449960523) (lf 93464864047116) (lf 7449960523) (lf 7449960523))) (node (node (lf 11745222791) (lf 3277145) (lf 103358120001548) (lf 11745222791)) (node (lf 33538124849165) (lf 8264898028930557345808) (lf 33538124849165) (lf 33538124849165)) (node (lf 48933972254741) (lf 117659287601196) (lf 48933972254741) (lf 48933972254741)) (node (lf 16846332147) (lf 105014500835364) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282159251) (lf 837759150552727568) (lf 7969930269934786052116) (lf 12282159251)) (node (lf 11437512781245968597014) (lf 8855193843688383250456) (lf 11437512781245968597014) (lf 11437512781245968597014)) (node (lf 1810525) (lf 8265105215404137693238) (lf 1810525) (lf 1810525)) (node (lf 8389615675) (lf 972882534281707562) (lf 8389615675) (lf 8389615675))) (node (node (lf 270359) (lf 1135014319756378152) (lf 7674692302657953431590) (lf 270359)) (node (lf 1597507) (lf 9297915703657241051164) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 1135026961187029076) (lf 1876131) (lf 1876131)) (node (lf 1056889) (lf 1004418178778546244) (lf 1056889) (lf 1056889)))) (node (node (node (lf 9740061023700435124228) (lf 3391803) (lf 74769206706184) (lf 9740061023700435124228)) (node (lf 57728185999399) (lf 123158389325908) (lf 7969903274725300846660) (lf 57728185999399)) (node (lf 62128917192721) (lf 9150404808059149271080) (lf 62128917192721) (lf 62128917192721)) (node (lf 16175161517) (lf 114362027737100) (lf 16175161517) (lf 16175161517))) (node (node (lf 114359947894926) (lf 3162467) (lf 1098981670956531724) (lf 114359947894926)) (node (lf 7583686701) (lf 8264925050528321617936) (lf 7583686701) (lf 7583686701)) (node (lf 119311441649815) (lf 8265123224305089069100) (lf 119311441649815) (lf 119311441649815)) (node (lf 13724936103172250566740) (lf 111063492804644) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 84122774184073) (lf 1134996725959720976) (lf 846770192460890148) (lf 84122774184073)) (node (lf 8120639513) (lf 100065759117336) (lf 8120639513) (lf 8120639513)) (node (lf 16980353243) (lf 9298167921729048674362) (lf 16980353243) (lf 16980353243)) (node (lf 70926889558109) (lf 1004421476105519154) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1826971) (lf 1080958479508570156) (lf 7969840210036866383914) (lf 1826971)) (node (lf 1630279) (lf 9150368772665060474908) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 107764958093380) (lf 7852564549) (lf 7852564549)) (node (lf 3293443) (lf 936857586962661446) (lf 3293443) (lf 3293443)))))))
set_option maxRecDepth 524288 in
private def p37867 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4efa992c59d26494cc61e99330a82f1ab43685415820201ac133541382ee504647a882d925220b217ac26304d2189c17a483b907607b2a07c04107f1503609c9375a6ea0fe246bc8fb11ad21de4948876a81708a408054098346074aa03c6fb07f2501644e891ca807042463f5401904a24729ffc06b27f2099a9fec62b0c461d3a9fdc0730c5a10623b2c23b0ed61d9419d53f981be036c01643f987c20fe29fbc5e50042099a9fac3d30e3e056c1b453f38b221f942d553f18fca147c2b7812f27964d7c9f55165a2ca131c27084dd22a145968b284d509a2454a8b2d16509d24a3a9d0d3a116b60dc463b53a186f64e829f7c7690b061e9a25ec3ef09794fb61ea80d726194fae10983b127d306640e253e789aa4a429f2c1ad01a6082a9f1c7dd0b2a4f7424f88e111c6250449b88f111a64dbc0ef84f2a7c3181432b53df842a23f40e28837912620da9eec19d0ec6127c2a553db8452062a9ecc76b074916be2c885ae87fb011c1fe53d78b3a166429953d58c46195a9e9c5210a3a144c5db516da52e45b427292caa7a31aa435385f4a79f0f4c0ad8364a79b23d4493c929124d4f2e2c882150ade16aa5abc37d06fe0dcc5ab46538c46194a9e4d1572532132494953c7a2e24a6c26992c898ff0f84020813726ea0fe225ec6ed09792d8663f8b60a78b06840e953c39dba417c2698ff6897b049425e50c1a1ee430426990eea7830fb433c85f4a77f17940108268874f0f441d353bd83de07e40c54c7f86f60dc463f4b8783ee08140c54b61970e0dbc5b053bba752088c0fc81d6a5a32eec968849f1be14ee608d84bea76f4eac9d753b5a76a132c26191aca76b46f426b91aaa76716742cc8536a7630cec01682b903560ea29d7c06704d14eb62cd859d09714eae31586270f9d0c9e11a8326a753088c0c553a787de046c25e53a58ed60e9a9a9c7e926a54e8e1f784bca7430dbc5bf481191de20429cfc22903214e760228187012d4e6e1f58621082949ee93d928308a64a329ccc2370c4609929cbc225078e162c9c943a987a20ea29cac3d10ed60ea29c9c1a303b14e4633c80b3058d4e3e11280fe85ef0f5417b538d8bf618f29c5c2f327131ad435885f487eb0f841fa53878a3614646d953858bf60fe2841c0f101e6420a9c1c7bd0f661d529c0c15d0a114dfe1e886df0dc60e929bec23301520aaa44ec8ef11394dee0f781f903214de6085803f09aa4c9c98f8136904b23bc412438187021bea9bbc3e1037e0fec9a89375913e209e4438826a6e717842f18776a5d318b497453718c0a188c9ad536f8a3a16aa9b6c0d701fd4dae3ec83dca6d34d6c3f387ce90d30fac2cf859d0831064e05482a8820724bc43440fd820607cc07e418f831e07c40c95367824a13029b2c03707ee01f49b1c801112d4d8601b83f690cb2504432535f91e620ce49b8832a6bb05740c8409b8a46026a9adc7670eca17d2133c23704cd4ba611b92e888e3167c0718470a6b3035c07e5357911e23e647d88f8a6ab0f443b993538d4e1f3a0eec59b07a21dd43e741db83b607bc0ee535189d2042409c534f8bfa090a9a6c61b00be10229a5d2d9269301fc405c847100324c440547579002181492a47538eae1ed43a95347845e0a341215345852642a29a1c8d1128220a29a0c28d25b14cee3fb8894a66f0a1c16692d8900317dc306923326822274400884d232208bc99d9336a6830f841fb803d21cd4cfe2ee85d708294cf6072809290470a1c8c847fd91361ff44118138a6774644021860d24654ce617391f6a66f0a1c1215335850e4b62999c7fd12361bf2998c72902ce0da2456c8ad125e2252997c0eb2151090601e823305aa180c120532d830a05fc10543fb8bfe010427483faa6571b2436187cea65313540858138a64f180412253258e52059c2845323842a07b42d58839128223c2990c139263f212c98ec91110454c6e0f688e3126e20ea98cc8ad125e205298bc73f0e8a1f3a98ac1510e264c4e0bd873d262320bc47d892aa61f07cc0f882f70f8a0daa986c6ad05ed026e0a7871506be1cf443a89411245026604d80110131170e2cc85c2a6171944982c7430e961f3a003c007000a4c1297fc117022a082a428d2ff10a111c635b8470a6130f5417a53078b3e1adc23a53058dae0c9a42dc59f08e12016402885a915323bc45448a1925e22b23fbc7f711414c0e00380010c320942980c8a125ff24bc482485d925e217297ec8a3115d241e0ae820a919b1ff446647f98ff2241a437c7fd10dd228e3fc88a2a5f722c449088ca90a7214c498886aa5f324c442942f187aa0bc245ac80111694bde429893110bd4bd6497885090db0fa41fe486190da248443052f3844a0752978c16102ca00b2977c16302be00b2976c15902ae00b2975c6050da14ba60398268a5cf166c245842908e14b9643e894112654b8e043808d00592eee28f851d0a222eea855d0e901d642aa970c1f103f2076296fc2370042179413552dd83e607ec0ec52db89c6132c92852d9845e090296bc2370bc60cdc13552d58f761ecc0d183a692fb4b5450c830512f94b56183831d12b14b4e035806f04154b46968851d0a2637a2968cdf70a2237aa85ec4c509ae459a845c3e109be0fd283ed2d120fa00c401a90bca0fb4b44845803b20f94b460198039007e41fa967c22107b9) (ReplayFast.packedGroup 6 0x1f14a6154c584aa0bdca61c20106d5218e4128862a98318b40398416a76f038c9db54bf817a207c44f54bd8c7a52ee3fc8896a973181c4365485844e5212a4fc3d1293d52de0229353005952d69b885aaa96707ec08054b18c52105aa16c769285952be0ad818ca95b06942be81d8a957238c47954a9906a223aa53d45f07f150ce3f5943291a3234447885aea94b067c0d092e28ff721bc3fd439383320e4aa51c19f034200b21c9c3b5072550462d7941102f9528639087cea93f1dbc1d3949d8dce1f3aa4dc63d29331fe44235497911e525647c85aea88f068ca23549380d2024aa48c7f5108a0912a47c211291652361da9376a91715c43eb85aca88f0ab4a2394898f7e0ea2a43c19907271d7c1c954858fe21702a41c66f05855206307886ca1b30b6c86c49078b3a241aa3fc7f126c951f63c4947b9222222aa3cc297031551de0a1813d005951d612a836b04024c3247fc8ff11aa13d29aec52d26b9508e06281e7284551ce0d2942ca8e316bca08817aa8df01d4123829ca8db1fac2c29418a8d70bc417b86b1058d51a603a8100a8cf180ca32c04328c70fcca30c24328bf213c44f545d8402062aa2dc22b0b7d516604680fca8af0f74417817aa8ab4bbc1b554538eea1572345c68b0be94dde3af85710fae4ddaa28c091045203e2a27c15b06d1512e3b7944aa89b0354080544b834e0ce41d5544981ae511e1569308a88b1e24a21c8371279510611680d9020150fe0ad836aa87b019c133543b858a0eaaa1cc0d901fd50de9bb85aca86b188c1335433844e16242e054318b0a17029b2c22726c950be0d2855aa85b10a42ad542b885a02d2a14c42908e1509e0d787750ab5509609781c4a8470e4c1529308a843035c984535fa6be071aa0fc0d7279150769ab85aca837181c32b5405a80a1bfaa0cc22d092a1702a03c833105520be417888ea7ff066c9f2c75d093e152a9f1c57909714f7606b82ad27931ab498453b78d6e4c229d8c623275d4e2e466889aa70b244448153798b564dde3c49371922223ca9b7c01527454d962c385c0a6c3210c478535380c60194105535183da24029a7c5ff280d4cde2b885aaa64f1ab41795323910a23f298ac23b27614c3e2c8932285eb08dc17a52d18e264f8a845d3d325a12d861ea938a96af08dc9db494987c24d924a3c51b2629251611b93fe928745949e449418fba4dba04dc379013524fe2cd93e4926f164c9ee4935806e4e123b3c76726a524c65ab8b60925f08dc9b84929845e4de2490c3e126c1246e0209376832719940c9491583ea4c3a47dc03f264d23be117934e917701049a848938bfa4cda191c235064508f6117823c855708cc15542a984660aa2213c3e5084d16b62c885ac88070f8c201440987c61022129c23104a5093e118824e84a308c4128424d84620932211c3e50845090e1178242847f08bc11f4245845e0912194c23506510c9611a832487ef0f841fb44ad8082422a1f9c3e107e50f9e1f384ac880b0f8c202440787c6101a205c3e3081512a61f384a889630f9c25844ab87ce12aa22dc59708b520e644988389123224c4484885912622120f6c8fb03d920d647d8834910f23ec45d482f91f620ba007c887001d213e443884e903f221c40f4813910e204a439c88710e51ffe47787fe918b23bc462481d91de2072030c91500c1244e48a891291ab24a446a4911926e24d2471c93711c521fe49b887e9087250442148039282200a470c94111c123464a088d09173250445c487d928221f243ac94110e9243e488891a91db244447648df9222237a475c92111d5230e49088c29163248445848199242206246dc93111b5230649888c090f724c443d48679262219a2eac92f0ba91fd649787f4918f24bc46347b192921ec2481c9430f6124064a387b091ff25143d84843927e1ec2333c90f0ccd175647f85d49083240c2ea483f920217520f6c84103d920f641f81ec9073210c0f64807907a07b2401c83903d901864038060801f200c00747ff8ffe003a3fdc7fb001d1fd63fa800e8a97164c2a544f18b2a13c2279c59509e513d62ca84f488bf165c22f445d8b2e1172210c3e5084110961f28424883f0f9420f44af87ce12ba2d5c5910b55169e2c885a68b5316442d450bd89be42f29f9c22127e54f661e893d887fb0fa41fe53af846e4eba9c0c59d27014f0611c93c0a74b0f449d253b987de4ee29bec66526f94d9e376936687f70f841fd533f80d24cfa9a6c3e326994c361ea930ca7f7182443642f387aa0bca17cc3d505f111d62cf8474858308e416042c584720b12161c239058515562cd855488730fb421c446f8b3e11ba236c59f08d911ce2cf847286cf0f4c1b3436b87a60daa1b6c3d306d912e61f784b887570f441d543a587a20e921d1c3d1074509a611b826884cb08dc132426b846e09aa163c239058d13061f784c089770fbc25d4263846e098a20bc3eb082d14362ce850c8a17167428545098b3a14221b2c3d306c90da61e98368867708ec19d42c984720b2220cc3eb083110561f5841488230fac208441387d6104a25fc3ef097d14162ce85048a0f167428345bf8b3216fa973c6ab25cd15762cd855c8ab3166c2ac45578b36155a2adc59b0ab516f62cc85bc8b7716642dd45c18b3217029dfc3eb27f54eb61f793aca72308e49c845f38be6)) (q (ReplayFast.packedGroup 6 0xf549cc829704da3ce477c8e0f1d463c8c01b816d0c0e5804407931d1dca04dc27284df09a63c5c7888f0b0e9256dc37095de9dcb04240858ee52b6e3c2ab10d36307f1587e05180a51e9e57b47e8561d81d63942b0dc03707f24d8c03f561985c6585e33782c8ab83570496c56158d961942b09c2cb059a3b7c7a65611852a00dc44f889710261fe4040837927193ade72595f91ce5020e03f808300aa05b475b4f919f22399402a95fe9dbf0f441e983d505863b7c160560fac1e17f42fd8ef2ac1f3fb43018f1cac1b0c14626560b87a20f4cb04c1190675581e02281870125581698881769ab70dbc6ad56038c161e7c387540389d2500aafdc0432bf6090ab00c0550101554601f816d05125542affc0eb00fd57f637093a69e934b6444982cb2b4e3d22afdc8470ff25652af8d5f1048557e602a95f782da0202afac0a3017957ce79c83d307aa184430b826b00ce389aaf8c84d113a2482af7c89f109e23baaf6c3d107aa57ae33c80b3059157a646b8900abcf00d447755e5a93218eaaf1c6650845578601a80331d455256a4a8878a05f114c81d8541205d3afe81d81bf1d7d577e1a287a30e1d577613585e30675576e2918de89f4b17e47d255d98bfa526c47755b38a3237daad8c2db25b12ce628d8523165d2cce5998ac50a322ce2acec80b25b141e62cb80d103d92ae61b98ab8a0cf0424ace4fa58dae571279ec7cd0f7611dc368820708e63a5c7398e7908a61afc5924f3987a60f54798c62d00e609aa796cf2d1e6241b439990669e631cdc39a90789e5b3e7c7d287311f513ca601f816d2b393b7e2f0801b04d5395e76f95b12bb23cf4ad98f310886395c79c80a51e523cb4426881d2b7703c405e4f2d9cae3cb4794cedf2b760b5479455d9ab66112479855b3ab663b7caebc6030086570aaeac1730101574e05295bcaba3529c12255cf8c2e100aae6c4f72b9701a420b55c98152199421255c7814a0302ae2c73109c21beaae1c2452b832134adfc89d07ed56f6426881d018156cead98edeab770b2cad355b98dc21c3aadbc3d107a656d609286ed067556ce16595a7059a3ca2ad8c03b1cad56be02493fa9e5b3b7c11e82831e5956b611e95ab909202f2430c003000a0aac4308328ab530dc466455a787a20f54a414381859e0e1c66c43778dae04241bb832710e2040c4128917026e0dfc37d437786e60dc4a0043758dae04241ba832710e2040c4128917070204da1bac37506ee500609b94010df5569624b80feab47028c060484990322122ad0c0492901567e0df8138ab3b04dc98f88eeab37185c02a8408ab3300fcacbc137263e090aabfc609040607d4abf55958c2e4e32ac9c1870531564627b93a6ab1f188420b558d8db6044c1f3558b848a562637d9587921e212aac2c04910d9560e30783fcab031b5c37d557f90da55ecabec049031555ee30483fcaaf31b849dc557787a60f54abac06704c554f628d953caae71d7c421557183e607ec0e9556f90ea2222ab6c8910f6155aeab5956d1b1611f458c556d88fe11e4589556b9636363423d8db0aad3010c1f9945f25b155962f184152ac9559e11c823705e5559625b850ca93b1baca4e55638ebe1e22ab0c335024e1b841a554c9805a4fe4a64555f807e08f2aaec7f1045a12642e0555ba6120bdc15882590be95566115815d0b7e1ed42855557845a12643f885c2aaab07e42ae5553844a0762aa8c0811016090aaa7c053006e02049b183f4aa9b06bc3ba8558a9c71f5ca71554b8fde1d42aa4c0d301aa00b2aa3c7ef2a7d55160d0819f2a87022c042802ca8631faca18554183321d7c1c8553f844e16faa9ec1510e2613caa9dc60307f151161da9444aa7354e41498285232954e68568287212554de977802d065a0da2a9ac651054554ce976818aaa6315ac2b48de4aa0736cca818db6aa5f11e4611535f842a066c2b2935f0b55546e1bc951a86bf0de40a7871506bd4e1e5ce93871b41544ea898ba0aa5b17842eb869aaa5754ac680856517e954ae2b1857117d954a69c882390aba02bc0d482c70bd600b2a93c66f058d547ea8f8c8eaa4b0a0c14891c6aa47059c2865471843651c25a9c56316a554863ae9436aa3f145c28c8ba0aa3b1c4c39d551b829e5432091c19f03a5047e091811f041554660238096aa2f07649c981a1058d545628f8d9aaa2714745cb5511a89e056c19e818caa1f004c00d8096aa1b1f7410d852328e1542e0d183c103a554261e881a30415541e2be85c0885f0694217855aaa0b1ecc3b7877325d617d2a81c4791b1d540635b80e308e550ae06e942aa9b30554a6c54ff885a113aa7ec87f111552f6a5e83f6a9f719bc162465b858a02ac07f46598cb2175c32d54f981be097c17b54f780a6094aa6dc6b729b553d6178820106d953ce33b82c6a9e31d743c4488391060712a77c045012553b60af8364a9d70f149c954e58ada086ca7254e982ce142aa73c15d0a15539628f94e38b564dc43c354e184ae51aaa1bc7d7286d537e9fc82f6a9bb0fbc1f68556a9b7038c17b54d98e2e0d72a6bc47127224eda218c431035a156aa69c42929a522f641c88bca9ab06a410554d38f661edc2ad94d183f6216aa67d443038d220e41a8882a88b06643af9445038d53362fd83f6a997510c3c354c9855e4c22a63c1fb0ab5530e12a82f305e2) (q (ReplayFast.packedGroup 6 0x395c79c83d107a60f547b78e271a4e3d5270bc0831cae0f441e983d50bc217a4135801d00ce0cec70b4e1b8b9638242fe823f1c2b211c3fc810e9a4f0b2403380232bb924364868b25909e08fa585ce09050e172a087c6171ec9020e0878e090106395c79c87cd040e1eec0fa83d50892110c23980ff0da22c2c7398e7f1cf23cf435f8453060a349a585c20703ea043c22480ff088611347238f1d0b9638242fe8e571e720f4c1ea92df046e07f459280752aee019c02395f304da09ac96c85e1108a213442388a1103a1fe470a80b5005a2c2c05195f52b4603c47ff90131d7e199408d8425205e108a585c7cd01061eec3688e091eb23d3407886bf161538560878449089a391c78e8e5707a20f5476f82e10592027405e80c101e2386a592c7cd01061eec08784490da2081c0fa80ff0886391c78e85cb1c1217f472b8f3907a20f54592828d01d64b64426881d2bea02f470a809d2c2d386e81d81c31f7138567238f1d0b9638242fe8e571e7239747aa8e151eb2015414680ed2695043e2e58e57021e0b2c76f8e1b05b6172a46cce6d05aa3d3a087cf1d0b9638242fe822f1cae3ce47c88075051a4b64422884d108e1fdc408889d0ff23c2c6ff8fcb1cda38ac1f186172c02587c204807f0c7a085c0a887f501ce043c089883911b254f27c8cf1d0b9638242fe82451e3a172c70485fd109a22741fb8eb1908e1fe4426881d1cae3824af985cb0bfa39b4710961f2aee019c05e80c104da3e2c07280f11fae112c7f381bf1d62581c7f087370c793d9635f863a9e4757bc1fb4f1d9e3a391e72385ca9e3b172c01d8e090bfa3a5c455884f047e0a2c7324e978b9600ec0218e6d1cae38242e580352be600ec0008f390892110c7398e7f1cf2114c2034e4182e204da704ce090b96020c01d8e969c13390472b8e092aee09b404185cb047a3a5c0418f1d1eca028c2e5803b1c82211442688a1103a227405e80c101e24104224843f0896583c7f6902520e20fe4332856908493c767208e5707a60f54704806704d61784041957704da172c1e88edf05c20b247e3809d1d2e00ec11e884d103a02f406080f10386410422590709c83020c72b85cb05960b347914e098106390474b8f1d0b8e382278ec0831d2e3e442e58e41006a3c7432e92fd1eca199481284431fda0914a2f8f0aa5fb3e442e5803507a20f54164809d050a402e0758ff9ab564b627c8c5cb0106395c16582d51e473b7c7b24e098106395c79c900b00aa1714b078449088641048128453014a38242034f1d81063a5c2e58e41006a09140418e571e72402c422884d114222747858fed0892110c820902508a63c5e05284229e17172c01a83f69df30a1496c4eb781d602f22e5c5cb1cae3ce477c80831e3a1f3410387bb03ea394401e8eb71de5380e7018037006239b2701ce21007a380a585c3d30c7e0dcc5854eff9cae3ce47138f5501d657b405e80a51ff13bb630b863a9dcb205445084229c57388402a8fca964b081c3e684731c4e38c471586bf01e2114c59245cb8b96020c72b8f390f9a081c3dd81f51e3a3be47798e511d6f112422184731e0a3bfc2298ea38da203fc35f80f11649382697e84228b970fc40418e5707a60f542e5957700ce09b4135960f1e3a18441fb889f112e209c3fc863b0d7e3c142258f171ca238247518ee509ca567a704cee91e723be4abb826d2b2a1ccc77645cb87e2020c72b8f392c1e3c7477c8e0f00aa0a4cb0e40839cae0f4c1ea93990c460a5c136826b0022013479180831c1e3ba475195e102da0204409889f27f63bcc1fd8f0a81073c8c72b83d307aa188c1358011273209b414b8e090106180c3008e47047a172c75894b91db5391e72b82cb1dbe0b6c70dc2cd1cb9172e72b8f2307a60f549cc80830c02386c30185cb052e3824117862304d60074026826d108a21347238eb71c421fd42218e03014a38aa723c8112bed386e1e983d5273209b414b8e1b2c263e44405955e81070f4c72b83d527320a5c7918e0904da020c1214e09807e57847044083aaa23c8c72b83d307aa188c135801127320a5c426889d01063824723803f07ee52e471055df8dc24e8a75bc1090216577c70b40839cae3c8c42688111f220f4c1ea93992bc209b479c808301d63adab15c10b026d3e461e983d5273257841368f391f21554679183d31cae0f549cc826d2c5657841218f232c56213444e892110220f4c72b83d5273257841368f391f2258c4b158f231cae0f4c1ea862304d60134aa88eb0ac573c8c72b83d307aa188c1358011273209b414b8e09007e090c426889d07f64fec7104f2387a6395c1ea939904da0a5c791962f0c0258c4b198e212c565182b19d62f006a58c479186011cae0f4c1ea862304d601349cc826d04862134408889d00fe24840758e6cac63395c1e983d50c4609ac00893faac5f3c8c72b83d307aa188c135804d00224e6413682972c5e4fec779562f9c1e17fcb15961d87ee227c409961d00fd3c8e1e98e5707aa188c135801127f63c8a7f9c37115d13c8e7918f8b1fe60d0c1eb8fac9e473c8c30183d31cae0f549cc82972c5609b4a30d46107ed58b642782429e473ba4776cf2306860f5c776562b808600dc70756298bd20b22b13c2cb059a3b7c7a756258e921942b11c10b2bbf0f441e995b706761b8c82e4f0b87a6) (ReplayFast.packedGroup 6 0x397672e83fa901b20348358bb18b32167429a480daaa220343e3850f0f721d545d855518a1e1ee43e395510e9a3b645d895a3a04a416aacfc7351f4d4f362238ff0819f033406787f4a117249c39e4bb1a79a16642ce859b0a6e41ac8458bb0aaa341ec9e687b90b321f1c835874d09c22ec65d88517175954bea3d8784969316642cd8b48979316742cd905097870da41b5832f177f09742fa4b4b96962f245df857117852f262b2856b17912d265d58bad0aca2d22a91c74f0a75397672e889ea79b16642ce859b29764f3483a95232a5e37a4aa8902520b61504265902908863fc2aa8ced9170e139c272907b2b063fc2a97c59d20ea15842cd856f187607dc0ff81d5204a050c82d84cb099a3fc4a40907aaa4716642ce859b176a15845db53cda97616642ce844d1fe251fc76c902520b6131483593cd0a6940be2cc859b05be3f243cf902ea79b112ca5d844d1fe251fc76c85990b364f3434694fd828a1632a5dc59d1b25236e46d8896a973125c368547f89d2134c83d880da082416a03ec07d0176206440653fb8b3216746d053cd8b3216746d090450b3a167c9e6859d1b4525260298948a79b11e46c352fda8f61e1a838c067012d41761738250a0af13148128e889213243c48450258b3a166c82b5013a026409474d50418dc24eb2812d0412049415e08d84baa0a30fbc9b35041850e3952817c1d10b1940962fd83f7113e213c1218e549cb739dc9df8e5aa027010c72a4fff80d2104a3c5c7d70f153f9e3f585892a7d3f862b18c309f8f1dd40d783a8923b17fc48b891d0206227400383f89f73124ca3f46d98db21d7c1944f9b846e0a6a7c8c5910ada1bd44a093cd0e753dd61e193a496a754bc60c4b4b96962d4c5a64f6f8fda1d527aad4bb0c752ce63f7941896672ce45994f498bf2571279ec385058d3b6e02f8250907b0b7c76d406180c220f279cc3e700161022791c2872bc93c7616f82449e171cc42924eff837a4ca276fc7690aa93b6e0de932104893b5616285e104cd3b3ea4c92d89d3b029405e4e91834a1572742c53d0e3a14d2739c61700aa101a732c61929ed3986a4387d929fa0f7272ec827026d394629f84b090c31ca4a9145c982260ca44298244864721842e4823f108a2174081832290c30c94430886f109608f2191c3250646174400682aa9c97010ca9d4e09876a1bf268ac3dd10e61cea153c2a71cd92e0630086d704860c9c429c1031089093e5c08845048617242e2832710a6093a5c0d2f502063822118c2311e9d0a9e7288b0b0106080c0fa83d30086180c7308e4b02120a9c72e8e6506a609c4121884525ea040c19385cf0da61b6c1298e85009a017c7398d151d16063426f8171170134561e883d509ee105c9d185e100460b22153c2a71cca020c1e983d506a6345273cc80311110a9e08486030086134c27284df09d23a147488e8b1d3a1b84732808306a609c4121884525ea040c4508327064617442e7824f04a60a9c026805f1ce613dc20984b908a214fc2a684271cf13a5e0898e969d8b180c02182449d7f180c758c0432ba13a5e36d84ae9cff41e44804e578c06010c1fb4873912224b2420c32910e62102707c2791c1d08c61738082814f08c40538057001d38c62ec8e2b8bd21c3a402c805113d382612785cf064d34561738d1496172c2c7284d27a5ea0942585cb0b0c0639b2585ce6d0086382458595b7010638c41388d271daa3b147158edb09a2518a715d5b71d8a020c13880430dc6090c426889d07f2181c26284cb1d9238ac7674d27810638c41388e6d00862c2cadb8243109a22741fd8d2709be134c272905720ba412c82886070dc638aa693c0830086349a723c1052c4538c67368e091c2a3aac02195b71f36134ca314e2b8f3e1d243874e278c0a585270ac26f010538267368043068256dc0418e851d3a39942688d2784e2518a592c7330df52c2e7368043010609d479145cb89a60fe2041c5cb1c1217f45858083006a385459288ef109a22747858e6c964b38542e58083006a01d45858e090bfa395c79c88ef109a204444e8f0b1c5657fa041cb0b164a172c72b83d307aa020c69380431c4e582c2f1826b00ce11247104e278b9600ec01f8e4a9c3702942a084249a4f2c2c59284490b962c2c70488ef109a22746938eb10b9638242fe83f69a4f172c5858e0911de213444e8e570b9638242fe83f72c4d020e58580830b9638242fe8d271c2a3dac1fb889f109e3d2270acb0b08922c92693c0830b9600ec7304b259c8e020c2e58e090bfa395c1e983d51a4e2c947ba823f108a21343fb881d113a3a5c70a8e3100ce09ac2f1960b1c360fdc7eb4e1b889a39fc75f95a29c2b2c942e58e090bfa395c11f88450fee3a5c42387f9109a2274408885d1e723ffc30b8d27045e0154785863b00fe3f5c22183090326404a592c5cb1c1217f470a8e97164a22aa70bc5e304d538567048d271c2e172c2fe8e1525b1385e2e58e090bfa395c11f8845109a211c3fb881d0ff23a5c70b95f31ec9385e72b8f391ce603b4afa4d278b9638242fe8e571e72349c03a803525b2211442688470fee204440e87f91c2e386c77f8e729c37185c02a863b00fe11f42034e178b9600d472b8f391ffe015403f80eb1cfd349e0418e5707a20f4c1ea8e171c4e386c7ba8e311a4e3d62713ce170106)))) (q (q (ReplayFast.packedGroup 6 0x2ccc78d8e9b05b633c274dc2cb1c892cce812905507ca16742cf8f21083a36f23fec59d0b3e186430b84a59e8a4efc80444a38266410474d95a116660f9405287fd20aa3fac2fd803d18623d9c26290651f4e38fc1fb8895113e225c450884f0ff23da421284a3094a17543fa86171d5e40227b4c60b0b9a197478d828d25b218ec16582df0d761a6c3d08fc49ecf04cc74d95a116661ff47f5803d0bf6410482a80a507f222544638f691d2e3d9a7b4cc31208241541f28f2129753d9e1a08f809e43129c3fa8eaf201213b402a90651f4e38fa757c04d0b3a167c2094c31845e3c6a3fecb33014a1ff47b38c310996130c7f28f691f4e3abc71280311e413e9e2cc859d1f07061c29a4f2189963da40528f2101813da616d8ef69e43132c40a881d1142213470d85c71dee56c41458f8e986341047ef8c310bf600f47578f209ecf029482085410ad23f7c61885fb007a3c860608ed9903e227c1fb47fd9666029482087fd0a823f7c2fd803d07f2227c40f8c31018206c40e1856b1f7a1e846f24ddf8cde1a6a618c2db1e1d1ff62cd81f703fe1ff47908c308ffb16642cd8dd9208206c40e18ddf0ae237943d087fd1de12cce820901920463f542fd803d09960fe444a88c71db23a5c5994ed9a046410480c84cb1db23d9a333c45b110e199a7b3c5991b2d3b6681181f703fe158c2b28ed918723c861a181d89db307dc0ff86990f4207647db8f0305be2faa6efc5990b363abc6ec8cf10ae21a646ef4eaf8b32166c2b7857319fe1a646fc4e9ba08207dc0ff859b1da63af40ea8ec70a823abc74d8c309d5f3af476990411d8e15042cc859b03863abc76c8dd90ae21e846ef4ed9a0823b1c74dc4cb09863ad47668e5d8c1e0ff45c38bb09c8b17f401d82449b8b150474b4b3386823dca3fec03b0bfa0b7c1a18fb11f8a3ef47db854107f222544638e9706823da22a5c7fd07e906d66d084791b4504ce0da854b1fe2183c7b3854b1fe206d409995831c8a05b47d3454b9e42180c02181b52082416c2a584cb20ea51fc76c8e9b205e570a36cc05f0c36101a2a5c13302d616642ce85351b26365c28c906a836b06d47f8854b0db22ccc83587c70f721d34ad98dc5088640a26e2c80d201e397483a81330b3a167c223904508a6371428d8dbc9cbb04cc2a0905b204a3b640b88fa6966704cc0b58bb091cb150460f48078b36167c229854118551b66099816b17621b6481481b51fe21ee43e3906b0e9a10ec7228e9b026605ac10485990b3a07dc82280fb01da2cca36cce45026605ac36c880720ea2ec4099906b2b6605bc2a095a2900f06d49e646d99c8a3a6c0da8ff10a9608240fb904501f603b440386d9089a41d236cc55f0a821b6482d48078b362c5a36cd0751d3607dc0ff90251db207540df8ad28a9741ec099816b0b32167436c8ed909c2152a36cd07b026605ac2cc859d204a416c263854b8a6a41aa0dad07b2ba206d40218f20836b41ec099816b036a1cac9d9959f20d506d683d81b50daa4d3a0dac1b520f617fc1fc889b121e2254081889f026616742c7859b20b60fbc9b38f832be6029e36b88270bfe0f8445d81090dfa1bec107819b0db20ca4193856b0a960ed40a788e511ce21dc442883906be029ca4341b5a0f617fc1fc889b121e227c413889502060f84099859d0b36397482d83ef26ce3e0c11a86d72c2641d48128ed91176042437d820f036a0c9c40385710df9201e2cc859d0b1e166c2cf8de91b9a0554a9e80cf11aa201aad9c1330f7216642ce87c70b3641ac3a695db2b6637aaaedc5990b3a166caed5613a0f6226c487889f104e17fcb0987792c2d576e28d95daac2f16742cd83ef26ce3e0c2cc90250b1a3b640d888baac2741ec2ce859b07de4d9c7c186d70df9397683d85ff07f2225446386d5026612a40b587b90f8e39743a793b2abef1cac29d486980d221a2ae8c4e909a2568ead18ed8923712ec9d6881b802a176c436480d8b3a167c7ff41339d36246c8148133101a41d440d8ff12082416c7e4c5410996582a40dc80d20ea182c48d90292082416c40d8f67ab0a3b6240dc1f703fe166c09481bf03aa15042678c30901b3d9c4068ed90f3e00e42cc859b0b1a51fc0d895d1027520363cf880d0b32166ca7e4133a0f6206c83a8133204a416c36a880d0b32166c2268ff1007a17fc26883f91136243c37e877929f93bfe3a793d69cbb16642cd8dd90f721f1c835874d0a2e3772099d07b1db200e472e905b02664c7444d95f68267042cb0980390b32166c0998eff03623f24b0ac7a50b193976b09859d0b3612ec082844d1cb9584e2748f66abef0fec7b3c44d1fe1206e83d891b20520294b0995f72c2a3b640df80c110364c747b35615ac2657dc83d95ff1fe217fc27183f9113e213c1228f20ac2700e401e8ed92bfe3fc2b05c59b1b2957fe3069584abef0b6c7904f67807206fc273813a92373d9c82d891b2be7409476c491b9d3616742cd83ed1ece416c9b38f830b3e19b4221844508723fc483a802312361304370907a9ecf3d9c74d4de58b32166c61c8ddf0aca3792af7cde7060e34baaf0c59b0b3e5776059867908711e8e3d1858c9ecf166c2cf843f0cda110c222904508723fc483a809d016600f42658f6707ea227c40f95bb05aa3c82ae8d31d2b8b226c1fa4e5d9cba3fc2aa8c10b0082) (q (ReplayFast.packedGroup 6 0x53322a2c2d7095f070c060441d913e207c16880f12be9044644f881f2be9033601d81330bfa00342cd859f05b613bc426881d113a19b421f844308720fdc04e95bb1fb5003600680cd0222113401d81330bfa4094277884d113a12bc1fb841d1fbd150e1fc889f109e13be01d85fd05b64cd2253d49b25b104460068111007a13ba20ec44b041207dc7ed80ff0d7e03c42ce859b0839044600680cd0b32166c08882dd1de20744b0a4111801a033422681111dee04cc2fc90251e1e3c0c26880a508960fe42538f0889e3114c36c44af8f721f2c22586d08223003406684f1026613bc2578111205913c616e8f2702a63bc2257c4af09df113477b432582060c92257c0a5026617ec088844b20920fdc253c0f1297d04462fd8ed90221128e2768f9288bf06c43bc858c88b71864029828104a110765958b35093e2cc20f0c5fd268106de2fe92d882a707442cc859b0f4504462cc859b0f3e16340d880c1014a3c0a086c6190c2e039e77093bf1df903360068ebd019a112c76184531d8604cc3e582090f7207dc2cf8ea2819b0034066800d1d7a3ae40528133007a17ec1fb889f103e16642cd810d0b1a06c422580bb01ce3b0a086c5fb007a0fdc44b87f901d2167c2ce93bf1d4e09ec31e872b0f3e3b743988ecd089620349d98ec31c1a05ac076894881cf03b44068e0c819b113475a400d826607dc0ff84a3001a3b4c75e81d5019a039c76e8ed31d6a07dc0ff81d50a1e043476e8ed31d6a138cb05410d81d2138c2fc803d07f2226c48788950fee0f942ce858f0b3615042a28ec707de4d9c75482350dae5604396872f0baa197c20e890111ae043427884f300ba101a086c5990b3a167c6e48565185103a62ce859f0c32185c75393bf1d71039e76e8ed31d6a138c09987b90b321f1c2cd8ecd0e9a1cc4067cddd1bc6159461b40cd80a23b1c2a08449041207dc2cd8ec3019a3ae440680e71c1903362cd859f08a63622028c59d0b36246a027c01510d9003625187fd001a013c0288c31204a1ee43e3859b0e9a0334067854109863772067c59920be13646f185a3089240ca066c59b209e15046d640518ffa128c006804f204a04cc02880cd0e62413c2a0820903ee166c2cf8d89019e40144068e3b089240e4073c0fb01da2c5a067c453089240e2066c5990b3641bc82f85411b5216742cd85171b3d014639593d6809f04cc8168051009e1ccc7cb40518f721f1c3a7404fa05a409480c84cd1b3500363fe84a302661bfc812815307c217ec01e800d009e406481684cb0daa0fe444a80510baa08bc78140518b3a167c30c86171e764efc7fe404f807a04cc2fd83e1204a16742c7859f014a033c82f805109c624d40278895113e225c3fb92f51142204c40f87f9084a108c07485450526033480193bf1e8218640298e6504a2553c31e863b0e2a1a840a7872f0a8d033630b805508b2033420440cf807a132c70d88ad07f101468128f671c6900363fe84a30dfe054c01e81330bf640942e6800d2032417c052865f0cc6138c1fc889b121e014471a902520be174441f4051a04a03ac02840cd8c7a0204396872f2bd254f2028c4e3009e00f42fd83f9113e207c07488970ff2163c05d81b71e1e0a3445a961b0e5a1cbc0289350809f17ec02780e72c360a34787400d8ba21ff425186ff02a600f409985fb0b1e132c1fc8895113e231c40f877b205a246471780cd095e0034005810d0222033c35181e101d206ec073961b051a3c0a0ddc8bd08b503a601e81bb01d202ea0f0c477089d033e2cd859f1b11033601e85fb09960fe444b87f9112a4bd43fb85cd0b3a163c2cf87610a8603347398ffd277e3cec02982811cca0944aa7863d2c3618ec38a86a1029e1cbc07380e926a103363b0803d0bf6132c1fc8895113e174c1f0850f0b1e03349fd84a703c2033c051866683c316742cf84a71ed2003c7fe8053277e3cea066c6a30a861d8401e85fb09960fe444d890f113e207c44a88c70fee17442b186f70e5a1cbc421890111e2221c066845f0b4a13bc79c40cd83c2033447f85ae8b4b221c0f685a508b52466251877b205a1ff437f81530266174448c46678d46113c23b86669e7317442e68f389ed3129c20087f491ff00f42b288fe9ecf061c3dc85990b3a1f1ca914919807a17ec26583f91136243c41f48ff88f602ea45ac5fb051a18f241fc6fb030e1dfe2cc859d2bed1dee25187fd0dfe3f240a9c1331faa3fdc0a987331f1d18562ce859f0c32185c309cf35277e3f3a0a9cff7204a3f7c26686d5026617e4287858f1dee08bc0a985cd0df624643fc82870c79054e26685410daa17e41f28e1b116622d448788cd107e1bdc25484af0c26185430b877b0efe054c47f46ff8ffa128c09987b90f8e1d3437f8fd51fee3f9426c87311ece166c6ee4f678a823abe8128fde8a8f151c2a293508dff1f1c25187b90e9a1ff40998eaf0dfe1ccc3988fa09e4316742cf8f43277e4012757c13320de1f1c3dc874d0dfe1cdc7d54e9b8b3a167c7a393bf20211bfe37f902d20de135c812859b20be15046ee46ff807a17ec2cc859b09c60fe444d890f1bba378c2b186fe8ffb128c3fe803b1e351ff683b87fd026530c63dc87c71dfd1ff63fe95ff1fd52cce306886c8ffb30c481290550daa1ff42fc9023014a0f942cd84d107f2225444f884f0baa) (ReplayFast.packedGroup 6 0x4c84121474d8b32166c0d881bf0b1a3faa397c60f0c621cbcac2865e8e5f04a472e40e78a86039c14582951dee560c70845438c6217ec39785430efe1d341458ef11caa033401c81bd009e042ca06474d8efe1cbc2fd86310e9a03343d18e550ef6010caf8474d8bf6013c020810b07f2227c413884f04861d323d1c63110351dfe2a186310f461ff43bd881b0f461cbc2fd804f0082042c1fc889f104e213c121877e90373e9c32f47fd8bf618c401b87fd019a57c472a47fd806e00342fd804f2c4257e23bdc5fb0c62381c70880cd00721dea3d1c54305161cbc2fd86311caa033401c804f02160fe444f88270eff04e42cc859b03621e8c72a81bf1e351d3672a874d1de1150e2fd86311dd6010c73480cd009e150a3bdc04f28c51d360de81388e5f17ec82086311d12033401c804f07f2227c42786ff89de3c3a095c2870485039e1438eea8183370c6f0847b1655013e0739041018200fc2fe804f09a63e741459460809f039c82080c1007e17f402785990b3a3f7c2648fe51f1e0a2c121812b108e1fe42fe80e90c79039e02781290b3a166c0738ff709aa3f7c1f793670695039e060803f0bfa013c094800d0b3216742cd84e909be4f0c7a3906f07de4d9c25d93ad1f0a041400e85e30da6039c193835104d209b4afd812b8e5614ca073d5bf10e1030602780c11dee13a479340c18182410478740c1809e134c77b404f8c1a0ff4006859d0b360304027812901ce38d426a84c91c92397471d40e7825241f422080e71e1e13542648f271cba3c52073c05507c617f414680e72c022004423934681cf0a342fe822f01d205ac0b7812b0486211442387f50ff218f439593b3203e029474740c181ce03040948e5d0dfe41dc26a90548dff139c267905e81cf16742cd804f809e12ea060c0c12082039c83b84e120c9039e27384db20dd030606084db099e413a060d05509924192006c00d00c316742cf80e6801b00343b087b90f8e18c42fe828d0e9a1ff40308e9b01821bfc397874f05461ccc64e40c18daa00d406084d50486565c425816b02de243c790877f0df5018631880010e9a1ff4094877b00c2134c7908e5d0c251dee0068761051a0304794872e8e9b1d348208e9a8e9b16742cd83ef26ce1d343bd883f09d212ec9d6881b0c2520fe0068761051a579c425890f1f4a3c8401a86d70bfa16642ce86fb20ce1cac0b5853a8ef718c441f46138b3a167c30946ff8c62197c81287fd0dfe3a6c2638c311e411bfe31880008183042c08480c10ffa1bb43a645cba63e22d2030c4e10992235a006c80d1dfa17f403090010c62112c224843f0dfe40247e7800d007213bc27294a680c3203477e880d00c23ecc35f80e90bfa0a1c16c95e5047d018640680611dfa03a431883430cbe06e601f8900818316742cd8105021613043fe406180c2179474d81b9101a03020dcc59d0b361b5436b87fd26ce1d32060c631110e3bf474d85f9025200fc39787330516090c1a5884b1792243c06087fc80c321a477e8631110e21a4030874d0e5e0a2c2fe8bc90ffa00fc121884d113a06e42e58fce837301843a68bc90ffa1cbc01f828b0bfa090c4268825018e3c84318877a818f042c2648e408183135437d406190d23cdc03380750f960824102858f0f8e08d4190872f06d209a4135826d1dfa4c242fe95e11ffa0f9448c8e9b1236042401f8243108a2134081881d20821ff436d832706520d5437f82db014a1fd406080bd033206e406380608bab040c11a85d50652197479e491b8c62221a48cc6310de20d2c0948886920317f414385d32932090a47fd30904d51d362ce859f0e99235e74d90410ff922f6ac38242916b00fc09b40e98c2e186431880e9110f033437f483fa04a197a3a6cf71277e3caa074c20503ee03a4094818d0c2e1864790872f02e21f1c31887b90eaa1cdc5d040e98b321674074874d02522e1c29a47fd8b3a167c7a093bf20051d363fe874d0c620d0432f47fd8c6230c230ac5990b3a04a45c3853a81d303a45d8410d8516090a074c74d1792185c40690031f4e03a430a810d02161714318816b026e4c7444d87fd0ef71ee43e395831dfd185630b861909a6135430a95831d351d363a680e90ef6043601f810c8ef71d343bd8bb08ffb0fe430a477b81d208143e383690c2e186430887b90c6205ac5c3880d1e6e3dc49d7826d021a419c9eb874f2082560c80184d30c291d3610287c706d2186430b872f0b8a1844318810d05162ec40b581870ec200d4121884d10221d3479b8081009a0a8c13447618b3a167c71493bf1c251d362ce859f08211cbe2ce859f1f264efc797472d851a579a37fc59d0b3e396a37bd2f51011151e13a828d1c2504362ce859f0219000606680011ca9107606685471d29000637b841d0cce197c30581332b0a17f481286151fbe3cd47c783411eda1b6c0898353064e21ac43792f91096094c0008242883b197c81280cd1d12167c2ce93bf0dee197c066859903ee07fc2cd85471cee39c474a8443083a39f41a184530a8207646e68dbf0ade201a37bc667026617f436cc04328c1199e14381328cc7019ca8c465f819a393a2e9c5fd050e3d922d2cec720a23aa22a3d013089a39c220ed0131ce2112474140cd801a578406684430a8e10747714547807a3bda20ec43f1e12110c0998ef7083a))) (q (ReplayFast.packedGroup 6 0x574276dc61b1db55746a568ce4ab87084c1dd936aab7f4d9c6724c5daa9e504462e55bb845a125407f54cf80762124afa40bf807602fc424c84925b1077e0cd94cf29e105f6a368d0a82f305f40ef817883cb07940e2538789d23afa31dc63b270e317418b8af4ab67105406f82f0a08b5504039904490b30c4c6db42518c36017c42c8250ab630e5c1e753ffa6da4ffaad1cd4d06e22e7aacfc1a725c5565e1cb834aab0f1f7ca2b550586265412ac0c06f04d142b6ac090ad04f64272ac0c29304f2477263ecb5f06e231f2848c28f04ee42429ffd3ff01fd515e10c9456aadf0c4ca895569808e024aa74c0650a1918eea74830b0c7555661899558aacb12546d8554faa9e0bfc1878c66aab70c4ca9e555985fa3482aa7c30b05fa31baaa0c07304cd426e848827b213554f61858c92aa63426413c917890a336dc2918db08c770c5456d445b8c32116c428863aa92f1f7c10c9496aa470f74439873c9ac305440a78d60aa431c546ee546183f65184178551580e213fc20b551386222c6aa83cf2f2a25541618882fd160153a6188830b15c11bde01986f69bc7202403f48ef91de378a9bbc57126ee16aaa72c715029e4d42a6ad1c704f645e2a64c06700ca0db297bd2f704a152ee11093faa95b0c74576516b802645aaa55c52d29cd529e9d98091060e2d92a4dc37f19cd525e1af956f07b9522e18e8b6901222bb2a43c37f19ed51fe183837119760954664547386e62d9aa31d3c301222dc2454c7f70811216642c88a9269951861cd80af28d5511e1cd82c6a81f0864a075439a82616baa16c31d1569504618383191899503e29193faa81b080407c53ff81b21ae29abd3f326ae3a6a9fdc7e5292e3a6a9e9c30719614f3602a9362a7870c7457b53618ec64d829d9c307063a2b9a42ac255287d206640c8854a1171c5439e40c38e2a422a05fc0c3000602fa9b1c03726c54eb6034939aa70f0c7418c8ad4a6cf0c64629536380fe4d8c490535d81ae40a29a3c1a3074d4d0606b82f091ef23dc48986c0a66b0c1465c5321a34e1ccc8c252d185da1ae2967c0d7044a04028b5c01b012541f60f781fb01f11bde029845b0dee01fa83dc22503a541d635f8ce4a0d701a420a50678c3218ec482890b25ea227498183f6a0b71b5c0848328a08b1adc58b4f559eaa0fda817c463162d201640283f6a053089407c50139a160ecc66b45c98db61722807d56729913ff69c4955a9fe3086ca084fc98f7e5412592c5f9164916a62b085a88a8b028c2a24fb7807a0fda41ec03b107937763e98ddc9f67158ca904fa58c0655a27c8c5fb2bf53da63eb94e49ecf125ca1c4f3d8a2e4b425abd57716ad2cd630e8b349237085448d48d1a7a62342095c51702553cee01f82429e7317eca074f37807a0fe279ac5652a613cbe29195149e530f14a234f218ad24ffa4a0c5911281026e3ee809a83c300d40f04e6585023992784c52d2ab13bfe1da95409de3089ca83442f8b0210ba771c22729593b6610a948a9d6315fca164ea984564d72751c58128e5064e119819291f708bc47d4e9b8fca4b3a443c489110d3a0e0f781fb01fd39ce17e8301138d39762fd89209cb7180c2728eb09c8354e41418291213538be2ff83f8821b17ec021810c9c531ca4a744e1b8c3a187c3e74e13845e381e3fa8df1908a08f26eec51d1f21370e38a835c9b7f06942ac4c37844e16f25e3c76d178d30c60388412983b07e40f881d4978f069425985810ab12eee00e81612ac92cd633486050be92cc62c084be962f189420a499380da082a4c8cabd0a3e2c524a4cdb51b3a147c5d1493f8b3e03641054935843205da48dc5650b5524664c889930be92406109821d04322ac2477c72b270d23962c885951be1235e28f856f22d523465dd8bc7177614546f848b58d5e17d2443c579085221a6a6985c103de07cc2ad883f8f7e216a40dc6e30e1d201e114893f2a86166ca6a47fd845a126407f47a38992138426f8ff720823f7a2d4c511126e52ac2d4477f842a071237fc6d7064d04ae3ee821b11a254f2073c00d03ee07fc31880e70256410437f8e8f209e0334094844d03aa18c40669065037e166c3bf843b11ca407a3bfd039100e110c80f46ff8256410437f877f089a41523bfc12b0c1e5614318800d09da167432f804f1b251bfe006812b0c621bfc26184ed0abe16642ce81f703fe1e8c60e81d5025203343bf8dd30a82168c73e843b1d051e8e27685990b3a166c6cf85651b411bfe82086311d12033437f81711f391bfe31890411d12033402781bf007204ec98e884b0dfd1dfe2ce859b09da130c6e8412b8c6204ac000454389da5632095c5430bf6013c02083f9113e213c095877f17921e8c0858f0f11de0a2c7ce47a3809e17ec63f477f8256150c02785fb18fe04143bf810b02123dea3bfc59d0b361b84260474d80ce024a095c543009e039c2fd804107f2227c427874d02563c523a6c04f0b321674397cd930a32365a0b7c17102de38722a1c54301ce16742cd874d1fbe1b842608ef7020a013c2fe803f0e5e3f940b88f8e8e9b150c00680e71fca13b402794ba8e5f0a1cacb454381ce3f9400686310cbe40947ef84ed1fca1ee42ce87c70c621d547c787371b49039e31880010e5e150c77b85fd20823f7c073804f021600fc738883d1f621e843a6877b807e) (q (ReplayFast.packedGroup 6 0x214434e93350d5632cc065847b15ce23c445c845d0692422c1828250869304ac4f0837f0f8a5adc09589e12cc6086c9e993350d5632cc23d8ae711ea21dc29187dd10a21efc18294bb13c650bc65e83ad27a25a4c1978705029a0d24094943893c3599455a425184362b9c47a85230fba278c4f08cad27a258e49998250ada30c145f056978d4e1efc1d383a904760ccc162802727a1510e2b99442ad1f0cac1b45617ad1e2dc4b0b8d04ad1f5a3cb4b8cf2ad9b33d4b668cc6ad9f332c67c96cd829e4f2ab65c5eb0d715b260fc83aaad8f0894b62c0d92d87123407f56c184363772b5fccc51986591c66556bd8cd21a6a7b4c75f1ed15aee0d183c12d730cac1d356b7846e08ec1b341e583ca05dab5ad5730ebe0ed44998786ad671654790875d2d63238c48148838ae63bfc1da819911055abe447883527d55ab630e8650a7a704ac9e956ab860e2f82b54c307196922d635988b4ad4f0ccc1d356a597e20eec68556a38fa61bd439d412b82561ab467256a18b0e5062b4fc7cd0f964bfc0a554ada28e44f48a184e3089244da27ac25509ea0d9a095c12b2c9e52b2b2bcce716d252ae2908cdc9d5352ac8358ea8aa3b068c7ba5333924e4ccc378951caa730954a9c412b8256338aa9cc32f06cd04ae09594ad01ae54e4a288b68a8271edc3e29412825704ac28f8cdcac9b14242828165082904ae0958851295a5934b2b569d86e23302b2bd50d0d621ad43db869d0f8a27b42fa87030e9e592e31895e6ab530fbc1f58504825704ac3f095390d5a1ad44288cc12c96194467396572c71422e1bf95a88def1bdc845412b84361f84a9c826d0d621ad435b88510d3a1f1412a89ed13d6336ca4d964b063a339ca0785f515ce1b4c47a89272bee04ac66f44f5865e0cac9c4802728d504ae09584f4ad3708ec1f786ed0be95a66671847919b55a5eb47961716d55a564fc89fd0be927be4f789f10be95a4e1978368a9b315e42e054138e061d3a999c71702aa1efc3e288d510ee53623bec337074d13d657388f5124e23c429185910e2613d4a8e873d1086203c2fc877d26654f2e28f821b025e504c9e555398d5a56fa411c82324a904ae28f81510256547426a9438aa1b08e411b9340a9ab54e4a6a44f584362b9c47a88d5105a148c389815109ea54340bb8401006601fab48d2f10a1554e61439538a9b313cca6c849d06421bbab47c5210a3a2db2a9cc26f23dd3906720828f2a715a3617e9684acfb0bf4b3e568995ee0c1465d5663acc62bca658d68919615a2e0d281d4ad130c1457656878afe156ab42c31115f9590e28596430a095a0e05582c4ad035a0417e830b18e55a0665e830118c159fe2ae81f90a19510e3c381c5a8860712b3ec30b18d559ee1dc94baacf30bf41858c6cacef1d7c1c7567587720dfc9b5540f86fe503a638c30b05fa31c2b39c30b05fa319ab38c301196d4286143826f214159be1dd8beeacdb314cb35c30119615056a1e9414acd30a4c13c828522f5591e10d8ddd0dea1eac7b4542f86fe503c1d683b3077632bc5f081a3074e0c8419596471959160e2c1942e99670c146595667860a32f2b32c30516c9598e1828cb6acc3581439d565f872e0b0ab06c7152ae52146344885095cf148c3ee85ae95ab583456a830b06022b9a56ad60d15aa0bf456b560d862e0c44b06565d86564cc2b2dc16706d952d68b9828722511e2ea5a878aacb3055427946f78dee50e2b2bd46f2a35448616d9120a7bf4f7c2d6565586760d2ab29d653218e0b3486a565385b60b448be53678fae15b42d5485190a24d9caad8ce4aa7b15e42dd4851aa7a4d9cb2988512ade02445cf485190a2181430595138f8a1edc3a74851aca60c4417e93672a263484428964f1635544eb2993672a26595406b95bb2cad359e1bf83711acd595e9b396571b6e0dfc3ab565782d614f2b2ad65305fa4d9c6905653a6ce33929a1d34302f54fee2b883bb26ad4d9e18993fb26cd594623c95e78436586a9fdd3fb2bcd3c262bc8f08a7f74fec2ec85d729161ae4b27c0d72b75590e0b084bea91708b406c848f01fd4fee18993faa8c7095414d53fba95a181430587b70f8a1d3ca9e860501225934b2194630d26112c67187e300ea522c67385231fe2503c9fd8129075a076c5f3564d99c6592e23c93d30d6e336ab21c60b0c0a1edc3e2874f2c8559260a79470ac87590c6735463a8c60a6ab21d53d2c861a4c67193fb8426522c674852329360eec9fd5643a7a6035c9c78be6aa7b590cb1f953d2c863392b23c14f1b8559162ad855503524e8ab21d63f2ab64d9aa0ec7e5283a3a6ab20c7dd2c7158fe30282a2905f20bc49a563d8e2613d2b1dc8891d3558e610d9494ac6f15ec2ad549586be148ca4a5505aa0a4ecc99a8af4a8233174aa79411060232e2b1ad5592c674f4c672563196ca0c1c5b7562f86262e7aa30d4610415589e02183f8ac470dc46a65621a5fe05a2b0ec39f0415586e3f088f70b5d585e28f852319ed58564178178a94f0484105547f8e2a053c9895463a8fe529ca31825528e554ce2ef85dd2a65584e1838cb6a8ff0dfca3f560b8c36102aafdc1af034e12faafcc03503c201549a4531182f64c4439d55f782ce0daaaf9c52b0ea957c602182429a4f349c42255e9803a024aaf3d56f295957961768298ab83010cae055d1aade) (ReplayFast.packedGroup 6 0x23c044819f034200b411d834483cb04ac0f284f51a530bf45bb4cfd83de52ca677c32b1eea33ae0fc8368997f3cbc6d94bf98046052a57ac2251d0607520f2c12b05fa079247ec379197d07960f284f515ea3482445c07501f9079634684f51a46079467584f50256222caae8fb90abe15e46008bf917f61f4c10c83b92cea1bd43ae92fc911713d447e888b1a4923f627a8d1e911713d4095837f0772591c68e41e599d613d409588fd19de5574aab850f0abe15e44458d2f1a661f7c1bf81e49117083c3e983bd124634a4b3a888b122253c2677cd371a56248e1bf892291fb13d4692812b041e1f7429185710b5623f4448967499d713d46754197832e20a2676d2e52ac533ae09582fd2d0a04aa48dc59126c2246a66cc56503364c3a668c3ef2a9a2a72663c67305852bd635d84f515cf556409541e5876e04bc2b481e489eb13d4b278ae689eb2bd427a86ad1b611cf6b02873c997f1f4c1078521025e1bd41254cb58eba4e1227ac4f50d5a2bd45cf46f788f22e5227ac6ad09ea2bd46db44f582562b9c57a8cbf196a09b427a86f70d5a0dfca8685230d6e3534532814f01fa01d4ac383b9076e36e41a48b528def1ab417280e51a9a0de437b4cbf86fe32d4136847715ea2b9c07286ad05ca13d437bc6f71a9913d665a885109ea2b9a65ac6ad17d7556c0954af5862604aa27ad50d01ae1f1427a4ae78d5a55bc0954acb8be217bc19a833329c200b237bc21b15ce23d449385230fba053ca4a86f72a3528161e08a0286930f341a44a0386664d1a500c7050ddd27ee11c8237047653d20bec51f16d104ae428817d13c227ec09549fd80ea05d24fdc64f0d521a9ca0989f693f314c4aab49f793da27ac2fa42518c3a19520bec17d13c204ac12889ef8d86024415149e7803e10524f1c4930b8504ae095966c93c34f4c67249a5827e062a495c237053121de25986ee90e70a1484f417d82fa2da2420c21307764dac43996a282fb05f467341978336200a0bec19702fa3ee49e9812b0f6e4cd4b508af4905f178c2f486b884a304ac658417d84a2065c346817c83cb083c0f283dc8cb70c144f1445d83e21702128c37f0f7e2144095819702fa1a9c355869d0f8a0944b688be117d2269c4d28bf517d62b2c3ef821901a2165c9e88521045a555c24c865b13ce2f8c0a7871510825a8a128c7bf10a204ac0cb817d0d4e1aa4355820f08ba21dc11694ab2aba12642af865b04a20eb41e7892b19f2332c3ef83dd025e20ba495c20f125604bc65a8ceb13de330c9b580d10b2e0ccc0a7888f075606540f6492b841e1eac661936b105f053c417445d8d521a9c0cb812b10a21f14495822d29565574aab84990abe196c22e89e113cf5a4c49ac1670a71117635486a70f8a117409789ef07765a4c0a6820128d2561a22ec20f0d521a9c3df87c50f5627bc22e9693065e5b2222ec45d19a25abc9b5492b825621de43b89e5124714843d548419256248c0f688752ae606546e18be506420eaa128c6a90d561a9c128812f13de33e41dd884113cd094635486a704a227846658841029e336449a940727d5094610786ab04a221043d5845d13cf083c65a8ceb198633449b580d10b2e053c0cc8e7893cb32d41828af090ef599c57c48418d4e1efc1998cc682fb4f4c095933517e20dfc67a8af50a4205f43d5c12f04320eec2b9936b03cb2234447882d106a07923adcb170a19094635486a713de1bd435486a713c227943e9824b829e1c54b30419796d2339c9e9819704961a34681424b84a2065c125868d079a4f4c09589ff140250441a4c58b2aa606840cf92e320f9092e0cb824b21161a343ee93d32d9a2fc2125c68d06fe1f143ee93d317e233d49f893cb19ae0534b474197a7a604ac428869d0f8a0d2468189f913fa341c35587df06fe08649e88ced0b2e065c3d58cd507660f7444495730e2a1c4c6628cfb02ce5a4a0cbc5970da608641bf87df1a0e32dc4fb89fb0d3a2fbc1dd83dd111a223c4448877124e21944f38cc5029e1c54a4b8dc320f255cc421824b032e1d6c42086f32c2e1cea4f3c0d10f7e1a743e2832f2d260d9c0a681f9048e41e41748199054a0eac66a416386d20d9c0b18266870307c45014349a7a604ac428869d140a0d2484583810f5633a410d89e708ba377438a83b3197d279e3ee85912d7e591c38a8cd12ae658ea3d5c1a307825a5a1c0c5230fba086c4f393331bba1c549fd8be286930dfc09593d3140a1a9c3df90132d760b0c354852310a21a741a487ab13c20cbc998853723ee0e0490847ab8fba086c3d5845d876633421a4c5230fba1644a17832f266214dc8fb921108ba336467e8e9b07160d2222ec7dd0b22591c668845d19dd404e1bf93d3140a148c10d825102562144a1c83ad2026598c5fa8cd927e233e2b31c7dd26661eae37a856d1bba25043d5963991e655b64888782a8731aa435385230f7e1f14a17832f2d264cc40fc81f10a6e48941e783ab0cb611dca5d542f93de591c4f05333a7f62faa809c6a70f7e0cac663d697074a32ce0d582c4940b148c10d87bf1a1633d41bf93fb2c8e37745f890130e2a5aec6634101840204024f3d6cf17e927964f389e527a1280e10080fe93c3280c50285f49173125c07e425184a22bb222ec75f1d360d26389956c84a304acb4489e12cc6086c56a826d27a6))))) (q (q (q (ReplayFast.packedGroup 6 0x42c2698c7eacd30d3c66a8346a14313449a7509bacd2428484d55ad8c4e099aa67c037269d52b6a5684e909a64942a56d23909aa48c26edc2731bb5526e36a86fca8e722b4211546b9b32361423c8d96a87334a45b44c6798ce0bf46294ca38c3a31b630286549433328c1838c6c9397272c18c83011431272e4ed8307139550be2898da0a693319c1838c92a2cf14f4299815d0a19427e6d085151739422e64a8c910a462d6a74dcc95191a14746484ddb80a635f26e1c2ed1b8535f601a93490485359602084e9269d335e37696ba982b028c16a95ac9817180c9914bc59b6e0dcc6a64b5196a20edc1d88ccc96a32f9c1d78c0a9687422ca398b7095cf0f0c1d4424b86f2092a4cbc99716a12b2e08f84ba9403335c5f883af1829265e1bf8b42922750bca1c8d9b0a2a36923bfc2210432265a1a4d49b16d107963df87b70d322b9c06b96e1089651443bf8349004e079438496d90f4e0a5c1e1946a871b53d44894349adc22b9c3bf80f7011a021c06b9451089611dca8686930d321a34a3687b70f7e1f149c495390e0a1e9c1a483ad07862b2cb6c8751052e143c9a0946b054a3a6c011816909f65a7c5008321071a04aa419d16709a245521c6cb4d062620cc3f294bb0b5e2784a6788f103320e32565cae70d32035ca2881e48eff2b9c06b96e128a210fc224844b08ee543434986990d1a51b43db86690f7e40a483e93bb01f20834b6f909f0e121e9c1e1877f004e0b1ca61812b2ca60c4c518837113391dfe3db909f0f8a1d4428787bf0ab619a43bf95e50169278669f8371171d20ce6f08d65178a311409794ac8eff1f145e183ad058e51ac12b8acb009604a44f0965306260f6ca678d650b5e23cc419877f1bb635f49f88bc08eff066c2b2877eadc32b9c06b86990d1a1efc3db80fd011a0244b708297213e1c24b728027005651ac9cb83c32dc61e9ab72c68d2dc2427c38480fd15ce0a5c9a086990122023404380d72a1a1a4c1a483811d062b2c01180b32dc655ec22756e38f4a052c1a756e181fa0244b6fc6992dbd2b2e3df87c5271200b456586ef02365582b6fd6d903c9541e2fe932294031efc3e28a0095cf1a3434c8ae6997f541c65f8b9cadbb142c46854f586fe53d269ec19b033234f26a1cd4d08f2350ab6dc21902e935966b283711789335608c814a91af04bc46b4c1399aa304c1d78beeadb31edc3e296d78e121d3ab6ac42908dd335e1db83b119ad533e5a78371180933561db83b119a94f66a8d86eea74b49548fb90e7246646442fd932297875adc5e14bbfad6e059cafb9693177d4c8e16a94ce99674f6465993a49aff30842918b46969b088410c82131699301e60383b30776304a603cd7f0762311a0e2c75f033207143c44b51980e0dc45a84d419db24c8c1c94b9197220dc46a049139226267ab2ad655069d2bf64f7869115f95b4e04782a2ada342bc07590ecad9f07e410080b525d95b3637a851d0ada538ab3ad0e501d6429aa59c23905c5094e02f8252a84b15cca1253378fa6148c99b4ced99da0e4aa37c71506f252cc318814f06f2561ca379496959f0ecc1dd8ace95fb59d457e52bba57a1ccc95d56cb877e0ea2b64c14b06895b1611085ae85d30a9417456bf8d2a17d2b5dc125097d4ea60a293a8acab0efcb2a56af87925a5e0a2834ead231efc3e283bf19d70cac67583a6ad1f0eecb05c71506e652ca586c6032b812b1602f960a95732b141bf8ab8958b2b141b88b0cacff07bc2e052fd860a283257ed2fd15f92cde361909e95ff2bfc18e967e95ff2bfc59b568595fa59d618e9674acff0c1469a4afd96360c1c57e559dab3a020257fc30715fd32fe0b59507197e14846cb409b8d7e026ab3ac3051a4159b61c0836caccf0f241715665879205040e956638f7e1f14b3f4b4386e62d0ab06c37316f953d61b98986a5fb4bf434889ee92270dc451946f78dee2e72440c91311014bf697e8087213e27bc14d8d370cd258347cd87c52cc607c407b969329e9598e33496c52c1953d6a7a86971169567e0d5959eac8f1f8c1ee563b8a7a1d5ab06c7cb0d725816313829aaa471f7c1ee54f587d653d26bac3b11ae9546e08d814aa5fb03f4362866925f934ae1838d2a9ccb4bd473254f587da404ca70c0d908dd52ce3ef9522a957084c5a0549580aa4d2e01a934aa8d30dcc5c25461806a4d2411e51e780aa014c8f354398a42146c6c9542f972e2e642898ba0a81b15942b78d94a80f08b42e153d38c0e5ab29e5c62508214eee0f8940ca0f3175c83c4d11860e34429c2c30716ed4bf624692fc9a370c1c68d5361973a0dfc6d9534782a2053c6a348efab525a42080c1f102012346468950711dd4bf635c87cb25f93cbe7978db0a66b308c5fbc30717ed34766cc83071a394cce1d382c8a5fb189c14e52e59a460c1c6db509f8c0a5ab23e5c7cd0f7e1f2c3db8e1b2d5a41e62ec86b8871b21f41c650138bca5b2a69bc7cd0f7e1f2c3db8d369e5f0c1c68f4e9b8f9a1f2c17682ef28c139e603684149b8719cc16249ef93de370c5f54ddd81ae50426e1c9ef1b850bee17d8d1e9b871ab4b39812a9a5f02bc10549ef93de04ac697956e9a6f4eac1354d338ade4d5a4d2d2ed134a00b2697c85113de079404896ad054527be09589ef0d5a5a324f7c9ef03c913d6b068888833f088c0a293bb03ae) (ReplayFast.packedGroup 6 0x3f4c789c5970b26164435f8481117e2314450890b083e17342e945f78bb63fa477a84e71d6656447e686170bed38062ed95911f9a185c77a85f7ab9e1fdc48285d2815b0c6c0568e010bee165c2c897871e2540362c985951b3d3c4e72b83f309c63c62786c5930b2a13dc77d84291b3d3bee2cb85951b0d3806056831b0bb617dc700900d007a390cbc983f7112a1fdc45095cf11f63c3477d8f011e26153427b84b8a01b38047294f1f914a1fdc45888950842000c1fb4e438b2a164426e873107e6236c2924e01815a1afcba948fb8b2e164cbc140ad863602b430285f71c8623ec83984e301e65e3a47dc5f7006e5e4c82c85db11f64ee476b84e9016123ee2cb85930a9a409c4908895114210840528e98815b02b418d40b18b263652056cf1f2b825d4c3028f1f1cae22543fb889f109e165c2ca88fb1dae02b40268069080a4032056c5f700865e4c82c811b008a380472b889b11da225445085df0bba165c2c9858f0b225e540169073013a108481380b1015a138c2bb932d0362546a47dc31511f55e562ef85dd0bb6165c2c9804502364ee4016854d013a1084813579389a25e4a78fc6051e3d5e4e1fc938b2f23164c2ca86d509515e3e2cb8591090622641f9578d914a230cbc5c0f30905573e2cb85952b9d5e261fb9787912e5e1646097809e770a2c79d5783814a1082bbfc1bf0aed12ae2c98595021612aa18dc31b20565dfc45f85970b22120c0788e9eaf031afc240577f8b2e164c4508421014a3a7abbec11b00595dee2c885971b155de63f885ba890f03c4243577780aa101218dc31b08863fd2ae0c5970b22395c44c848286373c9430185970b22395cba988971182120c18a831b2b815d4e2cb85912ea55dd636d8326aee7132c75f539f810a4e7abb8c03100fd5846051932305ce171c15454f78c32014c44a961125ea53da192c52f18dd0c8e1388353047a0c8c42285d106495076110941caedf1c0438388b4aedb0f4c38f87ce8d1719fc345576b8d5a5c12bb2c0732ec95da632486430be95d9e38e874ea5a74b4c13557658c5a1052bb1c7250a155d861ce94f2aebf1ab49869755aeaa0bcabaec5e10bb2195aac5c6012b155d6e00d80db04d24c32bacc6e90dca1f3ababc7210f9e1ba428651ab899a46aa8dfc4d1237d5d5606d82c6aea7395c44c84809cf34e6c3108e7900e64c32ba8c62304d122664618898ae9f124c368574d8dbe1b743e7574b8eba159c3c15749828205249fc4fa19be60ecc6bd4f9f9f423e7c10557478c0a1942b5fc71b0e3217d2341c6832d7d5d16926925709a248caba1c71f10a95cf63f886d0ac7b054428d963c886f10dc23a57398a0601c420b4c6f8e3a142a570d73318de0c14570572f844e161c0a281d51f725cc4b9781db183a0f34b9c95bb27525cf4047863aae8319b421c573dae565cf431d573f9c361942b9ec0892946179c2ef86511f355cee3118298ae73089c2c381fb2e6f05140ea57359666113ab99c31d060e2b5a9e5d4c105ee1adc9e557318fde14c42df41a1828604f41ea93f904160684a3b4ca9aace00b49fc806705ed2b8e571831d19514776137828323b90be611b82f8ae5f0f240a281da85ff27b417f8a0ca63f4c7c098572d8bde17c4ab0802c9c57182c715869aae5717ac2ee869aae531b8425c57278532188c32857258bc61942578caf1063a0c4467a4d0996760c446844af196560c4c57849e78bce279a4f5c9eb13da00b2b91c5e31cf15c8658a831d1b315c7e1a286e306755c7620b806d10b55c6e0348094ae3307cc0fd907b2cca0524aa457178cd61a6ab8ac6450c964d6a073c0e702655c4e11585312e231fbc2e157058c9e381e3f686d08277180c269810b2b3104d607582db2dbe01ea002c13b000a04d264cc6210ca92f76117827300a6381a5e8cbd1060e2f725eac3b317a918961f5862497b32f6464f8563193134d617695ac97b315bc5ec4a199a6a2862b65cdb50776308279ec5611e795a4e15996caa5a319cc9684ae78ed62b9ab1bc7692c6d280e3b78a02abef1c8cb4955398e4654e25ddc721177528163b78a048b071da42c155418e5257daa74c62d2a8110be3b8842e9c2700fc70941bb8b2e06eaa17c06929d13696b82942f1b6614446d250458c4e4112b87c3450f420d2ab86c6c3194536ae6d88dab0aca308a312c6250be95c2e11685c0a3df09dc14891ee822300f408883f6ae13005400e809683cb1a340f2570780d2025aa17d7050a3a50bab82cd971b36145c6c9570395222a6c24f8a82ae03005c00f8096adff11e453156fd80d22c5ab7dcca51942146c5ae520baa0e482ab7cc61d0d715bde4a1916509be13148b456f5a4e6478413a91a0a6934e442274d21a6920c641808d20ab5b019cad656f38aea5bc647588988db3180c36c56cb83565b2aa02c5ff008213a4a024d2d86020c646964c7986e631e2b77c0d701f15bb63138264a68b4d1492a4d3586020c6469a56eb992a0dfc5ad41e58d32079247bc7e111ee16b2968c62725a15a66b4c8ce4add3317c1b98c4eadcf2d541bf8c5eadcb4eec9cf56e388961e9a5f5c7090a791bde37b8b9e83cb07945f555e38152578a5f2c38717c9517ea2f8ec497b315845ec5405a80a0fdab70c4e31d7d31ae635830719355b7e405823cadb317fc8e656bba26e451c268913ead3f)) (q (ReplayFast.packedGroup 6 0xc6c3df8f1308da18844538dd2907f07e4100883f0ab9367e43484fd08ee2c8c6cf87c50f7e1194aaa85089b3f11dc4348d9f0402354a6cfc47709fa2c8c43485090f7a119c6a9c42910b5119e0fd84670ab92c8e283850504021f142394afda8fa0f7245fd4a907b921a646484fd0636164c23b88bf0b761fbc43448bf917e232427e85930b2a367c552c71d2a9522fe46485850636164c45f48698fd622fa27ec8690b26164427e8da8914f416426884d516451cf6236846f0f8a080428644fd9aa621a439e80ad0b2a164427e8afd07de3c7c8038df3154a229a803cd530e7a11dc803857f1de1401e4348afd0b2a164427b8da09e3f16542c8847710b611b40fd84f71d6237ca57ecd530e7a21a427e84771c8616442bf8db4910711dc72185950b2215fc6f944fd90d216542c88da10e7a510423b80ad10d2354c2c88f1f07d613f452f900689fb11dc39e8d5328823c7c27e83eb17f20c6c57e86f510d202b40f185910f7e3a4452f8db3184235b445a852f0dde2e74190812f1105510623b80ad0e7a21a46a9859107de4c4c27b84b308da297c45a53138b2a16446d04ef188da11bc3df94c69c8715542ab87bf29a13726310850c9aa7165c2c888691b152fe60d79452974b15fc2aa4afd90d2230e2c88d96914f12cc45a48698e7a165c2ca88a715fa230c43488871b79230e23b88c30b2e16544438dca90d321a43f7847715fa3bc4b8988a70e7a143c2cb859517f207bc0f881f30b66156c2ab87bd0f7e12f442d8369174a30a46a983710f552fe657e886908ee1fbca6c4afd914e4032461c7eb262521a6453831b10d215e42c985951bd616146e886f51bd921a6453900d0e7a11dc4348efb114f0c6c29588c308ee02b4001873d114e2bf46e48bf92882165c721544190b611b40f9840d0b821fc43284dc988ee0c6c05680030e7a14ac46188a70b26372257ec477063602b4001873d0a56230c453859315fa2fe46e4c579117d2bf6b56861d0d5a2bf432b48a78b1e1614a188bf903e63724a2088a710b551062cb933d8b263622989c57b2cfe58da803c46d10b613dc20681fb1e261572721ce431b1d3c7eb31846c9e271db43b885f49187000c287852d0a56366c2cb84771b0a2e5c1bf88c300ea03cca208b149e1b1804266878129351cf62ca85970e7a10a46c3873d0852165c7868f130a56363a789c5970b221cf42148d8a9e1b1cf42148445000602b418d85971e1a2fe46c24f0d8e7a10a4bbd873d0852165c6c284770b1e02b43958dc90636165c721c6f51b213726a1887eb0ed207d4346973e8e7b143c2c9900d1b92232429680b1173611dc001831b0b2622fc6d6943306fe307c09787af03c607ac3d4873c9c7303642394dc9a01a164c2c8852b1b512fe683984e309ce2c8e7f795851dad23262c985911b51230e3d781e303d61ea498948bf9b2a36bc37a8dac914f1aacb56466581b24e3a294c0170052052a243c01317f1120e30f87210be901b62cb85931e3d000e464806d09060c6c00184870635120e7378fd311f6229c45b406d8a52232418d85f90b2e164403684832f0e0fca241c31b119214a403685970b2a39bc3328fcd0906388c46188bf118e5e447ee84f7016210a46de448389063f74bc888cf114f213c2fbc4ef1de9120e2c9859509ee3ffc2148dd080db11142fb8fe9099a3f742738eb3023639bc2cb85950b2211dc0788483117e1fdcae78fcd09ee564425d85e3085257345918dc9045a03ec03684188bef17e42cb859109c613a47498ed1007a0fdc44a88970fee2304ae78f130906401c0c3804500d24cf2294c8c9063614a422285f7114e3f8c705c4e320c5229e2fc8e4309b23fa2294c5f90b2e16542c88e0b0e62390c7378fd311f622cc45788df1146230445385292b9e230c24184e102d63f3471180e51d660114a4945f791920c6c2fc85f71fc63a34078978e9c173f8c7468899203923260568f0d089a110c4648e8d203a23ec45788c111860ff471c48c9815a0c6c4648e0b117e2284bc088fb1d26139cacd5781a042139cac28eba9c1702b446483fd06363c4c273959b1186382aacdd5851c993c4e74988c31c792326056831b07fa3c4cbc888c911962304458959b118623ec716559b8b2e1644bc58e049e270ff42cb85950b22566c7438e051e2639d4bc695ceab370ff42ca978111f6405c71688c3117e1fdcacd8f131ff55e061fe88b3115e23b446088c31c7a0ff42c985910aee06fc705d5851c15230e2cb859111855d4e0df88b32b8323b42bb4f1389ee364a786c44d088602b418d85970b2217dc26c8e93204223ec45788c1090603b41fe8e3c8bef0c6c2cb85910bee229a785c66d0be9230e0768482800717e42cb85912f12165c2c9859100061084bc288ae913300f447d88ad07ed121e2fc8e7b007a121c44c83f68ccb573c45288c3090f165c2c886bf090d109e2cb8593015219942134e018d7618e246ec01d0295229e2ca85911e1512a62c985910b02161c6d440ad8c1a12a405688a7088a3f4a453cef50c0a3c4c7f744a9815a12a43028fee895302b418d8fe90b2e16542c884a91fc61cc426c85250bef2374461978089533fa42cb85930b2a16442fb8fdd0daa13342549785119117de7f485f72b82229cae78f0d1f99229e73785930b22229c4768577037e380475955c19dea) (q (ReplayFast.packedGroup 6 0x15ec2dd4503835a367a27fc12f0a425982235d6f10aed119e78984fd0ab502c6bbd80ad88ee02b43b884ff08d61edc3d980030b22534c2148ea30f2e11b442d84670a0607ec0f98d971b6a164427f80ad18421ecc00186f10f5a07a40f187a9016204a41a0834328860e9c60340b18b2213fc0588c21031a2e7427f80030de21eb40f481e30f521644b658f0a90831fb43f4870e8ee313fc98940b189fe11ac05880ad0f6e1ecc00184770e8e534c214879708da216c233870f03e6037427b95910bae14dc9d195cd002a54ca27fc88708d7164c2c88da90006182c05687eb08d61cac058870f000511ae23588c8896308b42de446b815a1fbc2c98dac816302b42c984b109fe1fbc6d684ff0ee2000c37880ad0dc612c43f787eb0a1e11ac296859301624cc439dc37f06e62e0a058c0ad09fe1fac00187710962143c05887f10b2636bc3d787a90de21cec496889103c6548c1d6859310820ee41d988a714064dfc6208bed055a0c1c5fd48a78b2635aa235c7b50f5e164c0f187a90b2a37b46f588a71a2a16542c988e508d51dc62588771201923961b9944f1ab9229e2c98595075a0eec1d98c3b25aa35e241fc78728f6548a3b8c0ad09fe1fac3f784b100061b843da84770a124c949c081f10b7a157c00186f10f5e1eb42c987a91b2a36b46d78d4917360de4290873b2ada249227fc8c90963000c37080ad0f6e1ecc23b842908cf11b4233885a815b12c405688c2886b3c4c2fa84350ab512c60568593110e3652235c5930b2a0dfc5da41a986e62102056c1a908d61cac056800308ee1dc425884fe8e7311a4319c6df0dc236fa27fc5950b22164c6f484291c861b84387860f089d12c605685950b221dc46f985931bd211ac39580030de21ebc3d681e30f52157cb0187830da61b7c37089391266249c43e84ff187a10a4226855d17f207ec6bd92e7076a51140e28eff1bde12c426f84d30e72405c319889889ff1b7c2c985910b2a13fa3b8c5930b2216540568de9000611dc2bf85930b2216546f48769085259143708e428ecf1dd41d3446b83521654056859108d630f447280030e1237cc1dd80ad035223942c8859508d630f400187091be615cc546870315161c2c45a85931bd21bc43d681e903c61ea423b8787127620d421481c710b603640788b2e88d706a42c880ad0b2a11ac5db8477028a1d9c1e483c119f6535c17e8d308ecf088c2c985910b2a37a40d2858103ad13fe7518de888d702b40d488e5000616542c884ff187a2a2c54685931bd21bc43d6858f03d2078c3d4870b0e121c0c6f988b508d61d9c0ee8d7b0f0a24cc49e887d11220e449b5832106f60dc46508d5f2eda0d9c12e8f128ecf1ef4751446b8b2a16446f98a8b151a164c6f483ad1f420ee423544ff8b2a16445458a8d0b2637a437887ad03d2078c3d4870b0e121c0c6f988b51e160eb41da83bd1af611ae67d8fc7056a5afc0ee41a9910e06a2232c6212b9506a680680ad8b2611dc05681f30352119446485c30a5636b2232c1a90b2616446d480ad03e611dc2e1850f0a5a1cac3b381a9835202b40fd8eb1040e163c001974d08ca11a6305870e88cb06a423b842908da10341f580ad110e081c2c780032e9a164438e87cf0ee2182c52f85f4835302b410080030b221f1435986af08d6142c28683ef0dc206a42958a5f107d06a63e280ad040211ac28680030dc211dc23496031de102b645384771aa602b4453900720d2103c27f84f7000611dc6b686ab0a7a1efc232855d035206b40f78e430d6e0fac2c8857f20b200b40a3818b2a862bfa6b6c8a70f7e02b4803906909ee11945fc84771c863a442bf85910f52078c0f487ad00061bc42978db5173a308478f8d6ca0d311dcb6a50598bbe17c4387504d994a2d7463d83792621401e44388a69e1715cc7854f1f8ae60ed4785d4cb2849229e0568593119214ac4538dac9647183c43680170be9229e295852d0a1e1d9e2c98b9b06fe164c6d680030de21ebc0f181eb0f5211dc3b348698d661034239483f8e1617d23b3d661025e4d9460f44b18b2616547e98fdd1cde044c25892fb11f502b600185930b2211dc05687670f8a20fc370850903e2170c6d4483f8f8a56a4001883f0c1622d23b3c0ad08ee1d9c42d483f8b26296a3b3c477119211142dd44fd87da182c78540ad88ee02b46a9431bae9a1b8436e82030a1102b627e800308ee0c6c37087c52b521abc35980ad0be913f6305800286371f14591850908ca20fa056c591110e297a001c47709fa21a43b3953d10d21d9c2bc800308ee13f44348767200e1ecc18d85970b7a07bc2ad88a71b09000e23b84fd10d21d9c82687b5200e000c056831b0b2e21b42bc8011009216f40f8850b27363c7c6c2504d8b2e16546c390078ece221c4344f1fa0d2138476b4d9f835200b2453c8a709ba13642638fe90a9a3f72453cfe309a2138c826854d20c5220e3f387508ecf165c2c88d8b10d213f4056831b0b1e164423b888307de4c4c2598a5f1b2e22d44538501081a3c4c2fa843508e2216c68f820701b21f3c58c8767061236c23b3c58f0b221d9c3f68db50dea36ca453c8b508da11cc21a82012ec617d2441c869085216542c88d9f10d213f418d84771106229c2ae81fb10b61f143db8dd30dea1d4447248a788ee21a42ca85911b3e2a2c5468003015a) (ReplayFast.packedGroup 6 0x180c1e883d51f7e3a2c16f8545048a213440e82ab1ebe19bc164809d017a03c4225903485570b7c1228845020621740518387055617249be85d12096406c19486e10a9a041425f432386463e7a2a2d0611e2231a402186030f8607f416f82452ee6396c426904b1d922074abc85450ab657b47af4c699e2220f47458347107a3df483680430c06020c101820703ea07f402d8f5f05aa091442281031f3e0d4c13886ff00162cba585c4e31e6d20f6adb904b18d241b426883f1161620f419e8fbf19730b7c75f483dab6e412c634906d0daa13441f88b0b0086180c101820703ea07f4764810b107a3efc02d8f5f1f3e0b54494837f2b1531a6adb904b07e22c2c30186f106823b2472384d3067e20f47df4c638442538a626c59d294131062f185db0cad30ee06b8c37844a56925fdd49d06752f2e06b87fc976f0efc1714bb58daa042ca004b9b8c023c725cac297166e0bda5c1cd6717952d96022977c9607383c0414afb95f6139c26d91c895f7472c27091c495df1c8c197836c95af1dbcb534ac1adda4e6436842c1858202ac6974ab78a9e12e2545d4ad2d75280e66b8860925b0f24aa9492582265dd246cc6470c9a17d2449d6210415220eba0844e90ff179c2ef865090f3335cabc834690bf17ecb6c483b898a137488c47ffa466493426991408ccf4a1c95e84d125691986492927689eb499c937845324d511862f085d90ca10be611c82f88837193c7b7441787a6057ca53824f8e3e0da2118c32d06c906eea5181d280af015c1eb8f8a8327093c422800b25ea0932077c3ad054a0b8a02bc0831f5a016c7a7823100ae3884029827901de0b2c7368e0311ca3bca077cfad00b63d3c07782cd1de503be1ea8fad00b608c404180571c4209e462680b9848e0a6202bcfad00b608c47a7808307a60f5402b80b91de609bc1668c4d195a3e2c1b9837119762d943278091276632e205cc05b04623d3c04182cb1cda3bcc20b803b04de3f440c9885d1be1015e02b8083048e0a6a02bce6d01063fb413d8fad00b608c47a780571fa20b440c9885f10ba4be44228ef32606224a02dc2e12b4d015eb0f80831fda09ec30c8dff07a2081c0fa83d307aa106caf68f4f04620b446268c6518c63bccb07803b11262394422884d108e017c02d805710ba20743fc8fcb0552198407780e501fe02e423b8461042606640dd8c6881df2b8456b97330d1e03bc31c8c7306e61f7c27a9522882f57b477988d90076587c041866700be3f2c20b8f8a8ccf3d3c041823104de234a20bd5ed0462020c1e883d30f920f549d6862100d2118420b8fd70cce39b40788afb06a60dcc1b88f6b16062adcada852f2701199e9d6820703ea199c23080fe8ccf081c9d687cd091a216a2c7c7492835129610c821d158110ee3848882880303c458942338466028c3fa41b383663c6a1afc59d0b3e1dc20d9ce95087638fc0d98feb094a2a2c75f41b38b3e10ec71f8a8b0366199c9d6900908860d7c74a9023041207dc23b845301e203fc2cc859f2ad61a4457741b3972a3fac0d98443204506ce21d8e3f172a3fac0d986012b0641da0d9ce95014a10ec71f8b951fd6203480483e300762a2c11792d9109a100449687ff00be163cac181b320ed163e027957b0265100676995af01990d7e224903e8367280c545803b25b2212c487884d104a2114463885d014a0f8c11785990b1e167c49687ff107a566409c86fd2b16017c02e80591f8a083c0d98803107607b4478887f10f24cdc1af8b811f023bfc5e4937d20aa3d8c1f38397080235ca252c5990f8e167c25290772082415426984c5019a41949d68b238e92459a252c4e909a23b4c812905488773a5401d8a8b045e16742cd84a5164641dc3008b83204657847b180a3050a4b64422884d113a10ec7f583e107f21fd426881050976415221dd5e11ec610ec99180ed207d2486a5f892097072c8c83b86011d2a0a14052803b1516402a591ce9500762a2c117828501d62c8c80483e32bf204cc3038b83204602945ca8feb017a129440a87f5125a56147694b9595162c325c1d5e11ec64c8c30184431fd52c8e14284a500762a2c2ce859f277e3d1459190232bc23d8c597c2e711c92c8e1428a8b16462c347f54b23814a0f942cf859d277e3d141f580eb050a129401d8a8b045e410482a80bd102a21743fa9611125a044c7b180cd1f0219bc31086e3164512962ce859f00a601542524affa8e6395a545c2db1d2922f630088bd293524b608581091259280e36b86d5125b3e045e490548f171f5c3c54925a54a134495048e58146234e46985c70b8a238e97b82a891a74b6445388450b9a217415448a79a4e4b623d7d4e901c65d923cbc571042a538a39cc567126d16ee38e850489ff238c4694197832e05da0f5d3d10da102b61a1818c8007165c00180ad267902c6b8c938e800702c42dd87970a5611dc2bc800303d650cc39c41eb816216ec3cb852d015a165c27f87af03d630623d7c0ad0b2e361227fc0ad0b2e2e520f5c0b10b761e5c2958003015a1bc43d7859703c607ac3d484ff1b1d1e5e0568efa8ee3188420844ff86fe13fa2ddc0ad0b2e164c6c48477016202b42cb87710f2e229c11588e50b761fbc6c28d911b1e248c5ca48e58af202c2453c477016215e42de479788ee02b42cb80b1183215f461b47718fd6)))) (q (q (ReplayFast.packedGroup 6 0xc64595478b863235b4a6092e902ce0bec28481eb2eca4edc31687af046e0f54406806907d61e2c11582290c76513c158969b10d22bbc571851d1b612bbe385875290d354943ab478b841602bc5b2818c8983469413d917683d707ac2608b0103d61a4456a4665810609dc1378ee8898307ac56a81eb0d222b82248cefb0da10f161e2940887ff074c0d1961883d707ac3488d2083d70ffc3c5950f29f653a46558c711e3e27bc0f585a100d2025c02380452e025c2478583eb01b22f742488f670cda0e0436882250fd213043328aef1cd9199649896531de513063f485a12116175c2f188690a764b9c22284c110822f64764916525990ffe3c5950f29f653a46558f1f03d601a404b80471e163ffc2d0908b01ca5504498853d27490bee31487292b9507ae034878b2e023c2c65594e907d60ffc3328c5d082a175c2f182fb03d631c217dc2fb19c53176a4596792ce119961ff866529163a42332c3ff1d221e2c03484150bc6175cb808f0b07d607ac62e43ff80d21e2c04b80452e023c2c65594e900ea0ffc1f58f1f0cca3ffc20a85d70bc655046508d2103d712643f881ea994324c46528b5d211631ec3ef82190e2a053c796904c8ccb522c50c8ca516ba422c248837f043219943478caf17b6329c65083bb2b0e55040a78c7a9e5b515c37883ad069d3c7e78594e91ad93c7619596189e3711e46454f11a50e4af4274915e9e1b08542b293de8f173c2c3c58d211d46319e24c973c8f171e2c6908f0b1d4652e24f3c3b32ac51e2e3c58cab0fe653a434c8c708f1708a43c58f6713cd1e2ea748cab1e161fa43da808b045201a41f586cd01fe0e0406c80d32a923ffc20a8bbb0bae178463386912d023c349c0939d1ada1c3c1fe8e911d922a2c2b683d70f153c3625a84390b1a5cd2633c2290d9a03fc1f5808b2a923a0cb328c6718bf0c2cb35478b9ada06347488ec90a1e08843c586f518bd3c2e6558efb8c424f82779c9312cd62f3a655ccab1a413b4e314871d2b9532ae24b8caa9d9359f462a4cab901a01a41f58cab273a34843f68ea30da21d2431093ad2b9603645ee852f0cda5c04bb480ff03ea52741a54cab9a420fac3f68ea30da218849d695cb01b22f743368cab1d6308a407f4ea38d565bf2655c7ed2e020e0407f97691b1e07d43748c4c93b308b4b8849c993b20c1c4e44c7398e60c1c6554e8b8cd219ac3e74c719d16504262fcc7118bd2b269fd8ac89d2b04840164e91acf2316a745c63b13de31a26bcc6ad1af139b634485f495670c645594e5b8d2e1a142fa4e478b1a220a5dbc2ad176d390e9c485f50cde4c2271fc3c903b52d7e1b0961c95872b0c5af4afba2da0a1c57d912498c319a43379420979f2d5462d8bcf18be318429193fa95870c5c5614ab395660c745af416182c2363a684c7c50f6e1d52383c7010e0e17d259dc22d01fd2b8e5718319062e2cea64dcd0906264f0a595cb2b062e326a71bd51f2df5388691884c72471383e41d911509a2447220cc6290e3a1062701c5d3293213ba1b6c71f06d9363e38e85089adb35b41488d8e9adb380c6b6917a9c0709dc6c74dff8fda07aa6fbc2f7261a2144b5e4d538cde354a6f8c2e129f52c0618c8301062e2c026f7c22b0b8537b602083f69bd74ce48ed4d9f8bf6419a698c3eb046e18b469892e89b1f35b48ba827b232935e63f486d09adb0a1c8ee4d6ba32a1cc48cb4d5fa39246841a191249abb1ed43e286d09aa7549c16180ab05ed34c6afb85f49a5f1b6472b830f28bd349e14194669a2b0a0c36c485d807a028c05e8815103e217444f82a919f7171c1fb4caf8a3605449a1963c98d3035c17b4bdd81b21aac248885a965f057438e852f0a1122f6bb7870726d120f60ad9580800b4dd4002407998a62bb403c8b688ef71ca4b2d45c982e658022a6c05304fa57522a2c6492d7d11ce2f185db0ca10e1e134939900d64c22191c04500ce0a5c9d8809727ea195a169c25505ed0aae38f943e83bf15ac0ef41398d56103c23940078106080c10381f503fa001c7be95b720960aac83083231f7e04e476483411e223e7c83682711e1a180448f884f05a608fa09ccf11000e3df4adb904b0556418426783231f7e070408580830406081c0fa81fd007e04e498e884b1f3e09c4aaf82d385960b4a191c1fd000e3df4adb87c30556156483081f50f7616fc82580830406081c3e4833f067a3c448368ec91f3e1d44300803f099a042c13888bd2b321dec2b5857106fe37da003c0071e210aae155844d00ad001e2e481f5000e3efc2a68f5f070e151416580830406081c0fe83228a9b15342e4c03b1d1515361ea83d12bd6406c2a282cb000e3efc155805701063a2c137823d109a2074257844d20c112be05284ae8a8b15140038fbf05a6020c1e883d5070e0b9c65742d385a61516ad38f5e800f3c4404181f503fa080c10385451f3e09c41a9834320da18041558057107a08fc2a6884502063a2c00386ff0016172241ec05b059a3d7a2a6c7c90f761d441e98cc9168655fc79645458556015c2a283e50a9915167458f1100b63d7c16a80a30556015c7648109007e020c5ee8e37008e15122e4c2cb0106016c5978f5e8a9b110c80d454586420aac02b948106950aae1f88c69055615141a182a68a8b3c44155805b1ebe0b54aeb42ab98d23c4441e8f7d0086) (q (ReplayFast.packedGroup 6 0xfac1f792a1237a4b140218297048647b4422835325ea094a086c6d707d20fac1f787f504da0434950928f1f2246f23fac6f1064218c43a98347075a1b5c1f489dd051647bc8d68f8b0be62c941a8891c821b0fac13687f509a2242459291b5123e213c08647f5847e0fa43fa91ac92131344aca89091649408e43592f904a50dde01c83769f170fbc8de84d309a2357a67dc32323c9318e117803b014a5242472c7d719b1205697e8964847f295c11f83ef102a0fa49da844b238908feaeb823e902b08fcaeb83eb236a0fb48db91b908a608fc47280e5219a00f405280bd102a207c450889f19f6108a472c3eb236a0fb48db91b908a63e2c47289690d220fac8da83ed236e46e4229831d14f123967858fcb12f908fe0158021004e00644f583e9235a08fc472828313a923961f49232847f0fa491983e9235a09b41f783e9251e0fb493f869114ca239494b85fd0d7e08fc9438845109a112c450881d220a4a5401d84af0a824984ae482e12405239613683e907d649dc250829707ae4794930805f05c24414901830709eb00ec47244a189420fa48d6923307ae498427a87f585b6441227ac7f504da0fa425090b5006a08f4422810307d649dc02a83ef251e13d409a910489eb05b41b89153124a0cf490e44a18fea09b425084f5161a46841eb919089eb0fac1f6831106260bf44b28a65141a2f7424b80d714a613d461b83b7136112862508f810fea09b41f590230c062c346318311210e4f348855023a132411481191c492af40fc4b2494b86222592250c4a113620e143fa826d004e17ac4a5855f12ae29748228b0d18c60b2c16682c721b541161f683ef236e15048de494b894226c43fa826d1296471488d8c6385b62c324a5c3ad07d20fbc0e8858b0b0e295c5358a6122ca1d7c63144a1870a06c425090990fea09b458682cb209912860d883850fea09b44a583df07d60fb41f7903f12ca41341659045161a4eec8db91bd236a141c052805509422962826c02b0042009c00c89eb079e0c4c825c68d14c941161658b0d219940fe188831d206b27b4439c69114c91fd64ea8873062e0c6418593f712ca29944f6941f01ae4f748148a3913620ec417091a1050a42c2250c03d017a205440f87f5113e12841fa502387d646d41f691b7089646e4866845301da406e52994e112c9106e38f841aa01b1fbca2d4873aa6209bc439500b8c064b62804c7bd0f661d42129c61b04a5401e8b784d3258d3fb651a886115293fae5d2802707d2162c4414fd78a1e5bda7e8c48b1f970fac1f68ec89f4305747d04fc5891a53827bec48f29c13dae7b58f7d13893efe0f294489f5b0fac1f785910b2a165c53a898d14de14b47b14fa187d60fbc29685069f1700ac0108027003227aa4cac99517f226227c0c3ed07de28e45fc8a5c955328b44308a8c95432a8455187e115512a863ed87dd1541085e10b94e49efb2a9c2b28a9c9eeb523476c4f6b9ed615ac2b88a969ed726fc2b189bc9ec705742834f5f8e3a56a27a7c32b068d3d162be89569e5b08acb984f1f876a558a5d2c3ed07de1da45d24f0b8d6e0fac1f680e308e93bee1f583ed0d5611d2779d2c3252a13449664ec98d5611b24abc1a529b9196e32d895705fa256232dc3110cb53a8e19d83469d233dd43b583410f4d2a1629185191d222a1438e8a7c9d2b0fac1f7814f02a22f3a748c50f0a3256a453e4e6d81c64c1a657c223028a075a5e7ca2710c229f242fd6e7179d1e2e97494da85f7565c1a741eb85f607ac3c58caf10be4fb46f3cc531a630c4456d4bd991e221f4b3b485f8f1607ac9748caf2eca2f64245965d29ad0cde18b8aec85f70bec310862d1ad90bee65781eb20d64edca6d92e905f62f64071878b1d46559c42f866f058e0fac99883371cd932be348878a9957088cb454ca587665b32650cb3103a92f66a6094db1ffd217e03483eb0026543c42f971a8f171e2c58bc60519311e2e0f5878b0132035c9e580690f5e4ba40b39765276e025c022965d162e1234a6b478b83d601a41f5878b29b6038c9db8237298218b4974883d05f6217c04a80450c762c5e1588d3105c2182c1a7478b83d61e2c03497650f5e035c57dcc93063a2b6a42fc3d50452022c48380af1d2a513a3d7d4db162e0bda3c5cd6d2eca1e2c04c90450f5e22f418c83eb03d635b411b87af0c5a5304974816705f6217c2848bd92eca1e2c04c80692916025c023804515f607ac6b692e905f6217c1f582370f5e18b4a6081670a122f643a94afb997e2bec6cc4c5d8f321e3c3e748bd891a22f25ecc6e11769217e18c885e976b182c7214aef891a5d92571c3b519d922f6222885a90bf35b43d797650f160264b6183eb101a07ac6b687af2eca18b482292e905f653040b3878b013201a404b8045008e13dc571872b0a1e522c01793b7046e0f5407b822510b619e445e885f0e1634c242fcaef05220a0c8d8885f224e47348e084e906f62ed2577ca8b15de378245ec7e7117a5d9a5afcb5f049d2cae195824e95df2a2c6f393fb18692b8e6b697650f160264a45853c8f1707ac6b69765276e5304974816705f61ebc11b83d5101a0fac3c58189289e082c09080af2a8621a618c831716351e2e6b694c125d2059c17d81eb2eca4edc82287af101a0fac284878b07aa08a4045820b023e02bc654478b8f16) (ReplayFast.packedGroup 6 0xc4c34c89f48187030c53046bd893e5962061caa114ce084418e8965120a246c34f8a6d1e7a1584388837327e623d435e80c29237246c52b49cf8e261c545e7491b95420c744b2891b08f21d8c2c98a6704220fac1f78f3d0ac2169c47888430e2a288c4308a58923724143b1859314ce08445368f3d0ac21c4438a8843123623c44d985a708ee3faa1efc3eb07de1c4c38a83de9383441c88b84d1223d26e622983e907d64564268914c936f3e840a5499f89a2444a4ccc1e518d10e361f583ed0719265604984a08c730fac1f787130c710d761f683ef108655cc3ae835c931f0efc195834493070bf4506495381224f6a48fc37d27f524761f583ef0e261c5455449198b2a164c5444917891211ba484c49511cd24161f583ed1f89239e1f483ed089d214e1bf95c28fff0fb41f789948feb0ed49f4471187d60fbc512886114dd1b6e1f583ef02a2053c7f646398e2a3fb22eac3eb07de281c4308a128a0f1a9473f43df9512218451542118a1e18e42ea82110ffe084428786390baa3d7c1ef42118a1e0fac1f786390a0e07c410895a90f6a16fc2ea8f5f13322a8c29086da8c731fd428782110e2218e48068a608c7318e452c47f58fea2962388c2110a1e17bc2ee85eb0bca214c3888919151a239caa38a930a4229f2473c711137217ac2f285dd0bde2464108802b07d200641f78a7d029604bc85e915509864542429c85314b121ee1f583ed08ee11e4a708a5290eb1f943ec8aa68c7318e4533486b9c421374262925090a714644c543df8a3e0f7a3ffca85131d0e3606c847484230844530838d0feb144452b451387d60fb423b847908fe406a1aeca9717f2291a108c38d0e220d7419085950b0a161c2bc8a6b14ae26c452e8f210a26066c4738a6727ea5c4c5118495091205544b28a530422032c41c47119316145452b438d94b20e3452b46db950a29fa2f9c0cb12d90f7e28e899e871b143c7af838d0a42299a1c6c50f0baa262a1aec35d14b20e341ef87f50ffe1c4436d85f314ad1ffe3ff85110b1626da3ffc58b137d1b6e36d87ff14fe14644c747ff8a2214544cc4711954e144454346db82d60ecc1dc86db0a221c444db46db8bde17742f585e5137e291cb4a82230db51c4611187108feb161c4d84711931e0ee41d989f1147e1b6e0a283c48c73144c52b438d86ba0f7c31c838d14fa1c442f9c3e907de17cc36d925f24264524263834124c91c461dd858515290e3631c838d07761614535438d87be0e3452b86db87de1b6a31cc35d07be0fbc52c8639071a295c36dc5f3098a137490b914b068249c231cc63907760edc543869913e118e62f785dd0bd6179428883bb076e2a9c34c96948be70fa41f784c909be497a1c6c3e907d60fbc92f84ed24b50d7628783eb07de2184ad485071ebe1754388814d071a18e41ae887511121b6c3fa89c12b8617cc55747f58a1e3d7c2ea899f0fea161c55147f58a3e2a1236dc50f0baa1b6c291851d131d1b6e36d850f0baa26642908a7e8db717cc36d850f0baa1fd42c389828feb148452b46db8a1e0fbc7af85d50bde00ac2ee83e9003206c4387814b1fae295a31cc50f07d60fbc2ea8f5f10c2261c5198521144d17ce28785d51ebe295c2f9899f0a3a16144cc45f38a1e3d7c290851f0b0a2a8a2eac3eb07de3d8a1efca5707de0f7c26284df0baa0d0c19f91328bab0f7c26e84c507d20fbc7eb833d24410f7e1f483ef07be3f5c19e83e907de486c263921e87bf0fa41f78343067e44c4264921a87070b3416d90da832707fc3e7410d83260432191ce0f2209043608683e907de4644919924d24ae010c36d90a0832704340c9832306864892191d19105b208fa0c9c10d07de46441f492330ffe064ca334253850609dc8bc410d821a064e185823e8277180caf8410d821a094c190823f0942008400c831305fa064c09d838306460a5c484438384a6043411f82fd032604ec250802100320fac1f791bd236a249443587f910f656541c191c702d60a5c04b419387d60fbc0c991bd0fea46d20c9c6030086064caf8413b87de45e48f68603124a214caf8410d847e00842f2835106a604ec1888313021a254c4ed826927d904ee11f82cb004e17ac96f82c522f20b348e8410d86a6094c086823f09420fbc1b8831307ae0f7c14b91f122f247b48f0813b068644aa1efc3ef064646f48e38f8b022617ec63f8d5e864708fc16580270bd60fbc30182cd2be2211442381030ff20f7c962920d02261b6c19143df847e0b2c01385eb07d60fbcaca8639254248142e7811306470b1c1c2832884a708fc16584a1004e0f7c1f483eb07de49dc94791ad02261b6c191825306a20d4c8f285f3052e4a5c16683130c2e17f490186390baa2412129c3e9064646b41f7928f07d649dc190823f0942249443592f90ff2094c8f28917052e4a5c30b85fd062618e248bc4a100420064484c9dd139e4fd404b432387d20a0c8d6410d847e0c2c08686d70de20c841f789dd0ea60d2c48489170bfe0c8c8bc91ed2be21344ac44323894217742f28322922f12842ee83e90bca33ea484c321048e0d4c4e786fb8e3e0d9a086c10d09420fa41f583ef04da1bec93b928f252e0a5c8f283530feb408c49246fb84da043436b84a10bfe1fd426886fb122e247c081884f124a0d4caf89179052e471a3fac26d0942))) (q (ReplayFast.packedGroup 6 0x2fe454b85672e96115c499835d08b2169c22592aa8a0f0fb41f7897517f22582279c21107d20fac1f78661254e16c494f424b94ae299c37a83eb07de218427985070b62092a283ca570bde177438780c307de1a8c96444f387d60fbc430853288af4a9c225929e861329ac184875d08ab030c7c0430994ce0844535807d14ae15b428387dd2c72299c39c8a5682ef295c533873902ee298452b807d0186299c10887dd14d615b428388f312225d2c7c0417793e2295c53383eb07da0fbc125873d0f0e3ee4113858702ed092e52b807d0bde177438780c314ce0fbc53586a30dea4ae203eca5708ee17bc2ee870f0186299c22b85f300fa1d8c125830908aa114c3ed445589a6030c015801907d61bcc8ac43098fea01f4061853f0b19092e3b187f500fa115c23b85ef0bba1c3c06183eb07da0fbc9518453049616345fc8a4714763f2ca7087fe8497299c53587d307d61d8c2f785dd0e1e0fbc951845708a601f423b80c307da1e1c7c08a531362296423687130d3a5aca0bbc0c3147653acb95407d8fea17cc0618a670abe161c03e86f509a213a45278aa703460f040bb89a1044605140e941778c7208441f583ef04361b6c4a088f5105a23540bb84f306f23fb203ec5870be6115c23b85ef0bba1c3c533821107d60fb41f78455258e4a8c229807d049614dc275873d0e2229ec53a83091319092e1f583ef254606c40b59119014a470c02084531cae2bfc44a889f0b9a1fdc4138407001604c203ec5f307d617bc2ee870f07de11549518211258e06c42c085870abe115c8b49119014a00f4125816b030e42e4076805500f911562c085870be6115c2f785dd0e1e299c2698455106e127c41a44558b0e157c1f5845322b207449348455153a2a5c23c8a9b0d220ee44fa445588aa1524535800304221f4cba5893b126623e442193f3123917ce2f987f50b02299c39c85ef0bba1c3c1f483ef252617cc3fa83ed08ee0fac93d8837093e161c41ac8351fa2294a41aca5308ee0fac1f683ef120a1cf44b88835151920de23b83eb07da0fbc5388587120a3f4439e8a9712ea20d623f97028feb11dc47345f388ae11dc2f785dd0e1e299c1f483eb07da0fbc2f987f5106a20dc37a89c519a215a49489279093e114c54a873d14f520de1f483ef25364a4c2a089bd0ae6334241ac5ef0bba1c3c0618a6707d2293c52286f50ace4a6a3fac5ef0bba1c3c0618a6707d20fac1f683ef17f23bc45278a3b0dea49ea2f9c5ef0bba1c3c53383e907de17cc39c92928be711dc2f785dd0e1e030c1f483eb07da0fbc2f9927b0fea16345fc8a3b148e24147e887ff92c211fc52547f587d217bc2ee870f0be60fb423b83eb24f6030c53387db8d461e1e1f583ed07de13ac39e8fa10e2229ec4d988fd131917ce22b84770bde177438780c314ce00ac00c83eb07da0fbc37a84d5149e2fe454e858d093e2a5439e8fa114f6052c4dc44578bde17743878a6707d20fb422b87392505115e2f785dd0e1e0fb43b185f307de4abc26585a709a6456c0e8926d07ae490a125c00308ee299c1f583ed07de14dc430873d04961f4c3c3891d152e115c53a478794ce1f4c3c389871456086cba5937112811e1e53387d30006030c38a8309131a1ffc22bc457196a5d2a184c7150611092e1088aa7134228d43ee821b04951d8e39c8a668be7299c2f987398dea29aa2f9c5f30bde177438780c3005600641f683ef255e132c26985a722b61634379c14b1f421a8e52c849f1f0117ce061853f8a7e3e022d3c3e907da0fbc94092ad09a24aca283c7dd0b4d0f7e10883ed25564acc2d892b087bb068c1e38cae86ef0fa41f7899e85530fac1f78a4110c2287a09bc7bd0f4d041e4f3937127e5030e52b82a9020e161c48483eb07de04dc430972f1e8a299c061875f076653d41bb821d043225321bbc6f50fa608441ee883f111a159c49383df2d45041e08389b086130de4b6042a994ae299c0618a610ebe088465242178d7a13fc39c41c7854a530a09bd72f0b0e242451940c3818629aa083c0c314d6041c2b98a56820f084c28383091f5a085c53689cf076a299c3e9875f033217cc50883770d3a1a8c09b8885020e508c41c413794ce1f4c49e8f1e820f0ed40cc8837110a071c3fa8393014600e408382d10552218c09b4377876a1f4c3af81990f625ad441b8891110a1bcc0e387f52b860ddc77f45f38ebe1a9448189111e3d0c2610b8f0b120a3f44508896d06122a0a283c217139e0ed453387d30ebe06641078e950be628442838a6d0ec62414064896c8ec708441f583ed07de4c3c53f8489110e1cf423689190d3a4d42283c5970a0d17ce74a820f14ce08447858a6d06fe4d5c429859714fe223c0f6964f0be5085e2f785dd01861c3c5338217076a1bd43e9875f0f0e24cc43e8eff06420d2a10bc75f14ce1f4c1da86f50f0e24ec41a812927d5030e5d28a570186276c52e89dd14ce1d8ca368a13092606742b482170ec6164c5328a590fb61a7c38996b1126d284e0618a1314665cbc4d84a338422008400c85391329284e4ed80c314ba1d8c4ee8493033a085e2c98a6707d60fbc4308fa1131629944b28a230fb61a7c065821693e3122452949dd94a6276c24480c293b7246c06149cf94ce0fac1f789ce933f44044cf910c92370fa41f68585089d030e3468a650186) (q (ReplayFast.packedGroup 6 0x75a1e3c07d27ea1c7c065834100fa5d0c0ad895310290e3614b865486ef03241088d32849711d424d40c992ae03244c5824b06ee29941838a0d01ae51421bbc95700fa03244c5824b0122193c151424b84960bfe4b282a9862e2752125c24b13aa0dbc511424b819201f42ee85e50e3e092c3f7898b13f214c432a8754849701f4064898b13aa29849fa82ab06424fdc1958a5703ae0c6453241d79472084401385eb283e0a9416381d70d1e29aa0ebc22126ce0ecc5ec40c987ba0f1c15480c903ae092c53242e9892a03f2125c49901f9075e1b880c91446092c0eb42a986ee032410884a102d60fac1f788610a69032e3f6864f0e9d03261e38371019205ac10885ef0056008400c809705fe0b2c11f80cb05360e34174845528c60cec51882a9283e0b841a3445580fa00842f2826b0e3e0aa43a787ed14c90ba61c680cb02d600640108097078e0dc41749463179628c2174c07d078e0ba411687ef0b32032c0b580190042025c064829b048e020c2f785eb0bca09ac38f83df08b2404c24a84550f9d116634882fe88ab53643bb438d81960dc41c642a982d60fac1f786f117d614d42758861055228b451a8a2707663da21c6c16b0032008404b8a2328c6075a065c21105fe0b2c11f816b0032008404b83c700fa0dc403a80c90c9e0a5c3a48a65071a1f8c10882cb047e08640b5807d07d60fbc51c8a2314c221ec43086fb032e16bc0658321029a23d4478882d10fa5b6c094834f075a0f2c1c8875f14d50e361e3807d06e205ac00c8021012e0a5c511838d032d0bfe0b583710192115400c8021012e299401385eb058e288ca6182fe88ab0f1c24b807d02d6006401080970c9e0f1c22a97050f8a34241f583ef0702115e286853488ab05ac00c8021012e0f1c03e80c90056009c3f784551796193c24c955d2e0a157c3e2874f0f3e5a840a589eb079e0bf450883e907de0f5c1ed82fd2182282450d89a905a233b222ad46d2e550f7e3f396d6878f0f1c1eec37b13a90f1e010801902d6024c40a83711446092e12a8298833b1efc3d340cb833a066452e89b11e8a14d2064c3711446032c03e871f01920dec10c837107de0fb45fc83eb16560cac677814d03f2080437d89d504aa092c1ef8875078e11d44b483dd08a90f1e03e8b2b03f20cac01385eb078d11561088a7114ea33644d943df88aa0ba41ef8a6c88ab01f4595820107d60fb448b896887bf01f438f87ef1656053467783ef07da2fe41f5886112320ba4538871114f65a844d98f2103364c6a174c3eb07da3df2125c0cb00fa1c7c6778b2b06f603244ea824b07d60fbc43082e912ca01f43f796a113610ba60a683ef07da2fe448c821905d2066c401883114d60eec1c6942512d90e3610095ba85d30e147c0424b870a3e0403e832b0df609541238b2b03f2053438f8cef070a08441c6898112b225e42b186a504964fcc4a888f10782219417483a2871b01f438f8cef10ea0cac37d8255165608040fc814d07de0fb45fc83eb10c2246410c838d154e1d741ee89bf1ed6066c1dd880312661e221eec0270bd60f041d182c5125a112c9c7438d80fa1c7c67788751656053410c821119b20e34b6285ab0abe1fd21c6c07d06561bec12a8b2b03f2053410c821111ea20b41c682cb077e08fc4c783470e9204a44fe82a2871b009c2f582c507460f044d482fd134d032e03e837b01964bf2064c0c906ef0dc4511435d855a0b8a184c22526d903461e08225272503260b5837106f6034406441e7892e0402068c07d01970cac37d825513a9032603e83090e3e032467780d08193031403e80270bd60fac1f680c90196283c595832b07b9034603e830907d60fbc43081e7018a0fb45fc835d06ee3bec1c683df0b42115406889d70a6a106a22ac211142a17542b193f311e223849f28a1087bf03141ef95bb142d0f7e0628efb01a2294a1c6c95901a225a21bbc309018a01f401385eb07d60fb41c6895916560cac1bb83dd83f211d41e3c7bf2d2250ea1c6c905141a0dde068830714f10d7603e8027143626040688b2b065629ec0fc86fb071a1efcb488dc307550c2650380c901a225744828a24849708444c088e50a0d065e38f836a8187164c0cb407d818601f41ae904b00fa0c4c4f68fbf03af0c1c50640c38496075c4a5807d0186162c34c83dd13d1075e4d881d7061214cc108894b047d0c260eb83c70612126c785897c86130f1c18481d70bde0fac1f683ef0e7a55ac1ef960300560084013801914ae25944f580b706ed0f7e34c807c878f1a3403e430980fa239c34683eb07de092c0ae850d0f8a075c1f6849b08ea07ec184835d818628e2184c1d709363c2c03e80270bd62b9c34c82c48497075c1088021003214f44ca41d783ae51b403e4197825e065a0ebc07d00560084013801912ca246c249869914ca0c544f541778ed61fac1e385892a3a089c0d187a70682075a03eca6b08aa299c0bb85970fa61d7410885ef0bba1c3c03e8a570dea0c242b3974b126613cc1ef845910861c541ae92cd0496288a1aeca6702ee165c3e9875d042217bc2ee870f00fa295c37a83090ace5d2c49984f307be116442187150e2600ac1f4801907de112c2c3928d25724af4269824b22c626dc514430994ae299c37a87d3061205dc2cb807d0bde177438780c307d60fb41f78a47123a) (ReplayFast.packedGroup 6 0x64971402d803200b22fac0190be91d8e3b182cd21b11d8e8c082d121951d6e52896ff14bd1d0643888c509091cf62ac888289ff1efc368419383fa064a083c7d9020d0db611d823706d9085610a84fe81971364065473981b222f2389c03d07e91c4613e94f68637167418d46f58086402a374c6e9156d1bce70a8b028273038409c42d38d5a0b4a36dc7692d0d1af601d8b9a8d4b17fc58546a38bfa3cea252c159273d08c611084a482bf057c118468f80063b02330c0031fb1196e0018e328c73000c82145f3800640f22f7c0031e7d17ae0018f768bcf000c7cc45e580063d6a2eec0031e0d17560018e808b57000c80a45a7800640c22a4c003208d14fe00190368a270064172801f27f1029e2c980a6838b0ed40e24507842a4f7a27fc7d726ed13ce01d8c1489871a7cb2844a186e2525a1adc35b0d1a52cc1c489ff09270c1c00f4459803e09b4739445781b2216a1c8c2371ad90e2e11585c087130bf400f435b8712115c1ad438994d20ee41add4b308b10d660018fba86ab06942c09552864b0c94180801e864b007c17289c8862b08ec11b86fa85f3177c2f38654803f282c11b82392682007a14ec985279e273210bc15d0649007e5058217003e0a7417c849a853b282c1ac83152a1a0a741ad847b05f225ea18ac35914160e2411d823704725434ab3932705e21f1434e87bf12f603140fd89fb07561f8418a831312a90c56110895f12b616441c58315079625fc1aa83c9129d0d563af82210b22066476c857111e2507443e880306aa0e4218ac23b046e08e490a91fd062a477a1c5c3ad29650e26505831d05f2298a1adc217046e08e49938a7686b3007c50582f9153e543418e8976862b0e241c5835906b64d4217cc23704724c9a14ec01f1416085c17c829d12ed0be600f8a0b042e11fc23e8a72853b11e44b3421781c61adc17c401f941608dc11c950d264e085c00f8237002e5cbc049829d0bbe08dc2f382990ca9085e5059567047208dc17881f30f6e536c01285ed042e10e42bc843f0b81085e505950d12c6282cab387b7047208dc17881f3042e1efc0fd85bf0a1e156c3e289fb04760eac18a89af14421c5c52d8a55146e1af42b484ff126d11662f885df0bda179c4fb43159416559c11b94db04724c9c17881f30f8a27ec3db82170f7e07ec00f82010b7e17c4014855b097e124c287823b07561a7454784a10d320c544f9421794165434ab3823729b608e499382f103e61f144fd823b03f61efc1d582010f6e1a742f88029003e116428785b1286215e425f8493094225fc4ad895f12e625ac10b896e8943128426189ab135a26ec4da82171385130e2618a43143a28f45248a4d0e2e1f54b5944c3863a28bc54c8aab1502085e38b821689430c7454744938f8a1d6a22cc44b0b850a7684d829d13a5115e11c841b87da0fbe86482d122fd0fb616682db21ad0fae11d834a87d30f241a740b1803202c21eec623052e4eba1e3c4f729810dd602085ff06e90dde3a087470f9d0bfe36286cd2e990aa66da8c210ad636a211fc6190bfa09d431e42118e3618ba0f3d16512863f5c80341d7808e0252086c0190ede1dccbb440cb89ba131c94840c989b2135c261929280fb15a42b9856f1bf100ae5808ae0804f14f4714402195662b0a00cc9570042298400c83072c9e2832010c02713da255c00c83190b420084064821129760eb4065810d1e1600ac4eb809100fa2632086c019060e241450740cb842200642d08021019252ec1d686bb0d3e032c03e802b1396592c151407d82d6168401080190fc20844013823f019201f41f583ef00ea51c47f8814d02520d3c3a084568057035c06482110b420084a5d83ad205200ac4d193fb0762277c7df89d080570844013823f00fa17bc01582a305322edc3a482551d45032e00c8307141a035c065945113a9032e1d682e3055a1a644c483b31341009e1898018804300642898a60803321cc086807d03ce299406587c50032259424b97048033009c015802100320c444f5410d80fa04340158021004e00643a382a913d6075c532941713050aa6013802b004200644f58a6508ee0aa406482112cf60f72154d04b14d5075e03e83c703cd04360f381d7019201f410885ef00560fb41f78f5f021a0cec5fc82a9249a193cb81410d80fa1cac108810d01924842154c21104da032403e872b07d20fac8c89233247a3e4492a41e78552075c4ea8a6512ca00842f2826927da0c0450641d794ca106c17f841b06ee075c1f5807d07de21840f3819727ee2f2c29a41e78032008404b81e688ab1b54850441b86ee075c1f583ef10c240d453284550a6a126420d898a88ab01f438f94750596196a20dca570192084448d8fb914d61eac4d843dd892629821e3c64f14c90dde0eb8377133a0fac1f788611522054410884a100ea032403e823f0e3e08640bd882d078e223452583af08764dac55643c78422032403e872b021a0cac90843778422128403e80210032106c04b41d780fa03241088021004e17ac00c93f50556056c53281d7094208fc20d809505964fdc114941f01ae0b1c1cf8f9e83af01f42988a6114ae075c03e815b16564ea451c89b107620dda0ebc07d14ae14c453083ef05560f1c9fb93f502b6091c19083d3019200841f480190312061c04a8a8b283e035c3a480e716be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1ee42cc859d0f8e25d2019ce11006614dc78a816f02e608140fb81910b3a115478784c9018e2084400854d00c22ea229bc20503ee14dc094818b176114de29b872b1c223a944d189a902661d24ad78f271dee04ec26894ce8a6f16643e3853702660d7c30a8ea5204a459a29bc2050b3216740fb89a9031614da4d4c6310252033472a49a7913e213c16d8ec4934b34bc1868484931f010c4c7419b83363c322d2c59d0b3616924d1cf0f204a3a924c3c7a3130e3fdc76e84c5204a417a4c3c7a309ba131c7578eb48e5b427c251c5110a3e2e62146c519172d05be0fb8205051a04a40c58e1d1dd608242ce81ff17623e7c4c3816f208202045cc8f9d06be128a22ac7b90b3216743e3904112e90a367758e1d041208142cc859d03ee07fc75689a31f3e0a3429940818266039c040872c851b3ab48128f9d006a1cac14687492b5e3eac22a8f8e851b00d409980e9051a57624d1c001036640947ce8eeb040a1ee42cc859d03ee1f1c287819111a21d440a98f89133a3e3c2628cb91cd1261e10482050f7216642ce81f703fe1f1c3a8898693433b0c82490332aa23f6a4cfce491c6a1344712499d800211340d949958bfe500a4c9cacf163d263e712934f1c9126365e48f4a9017000422581b28103202c040498b8c1625ea040c03500a609cc040498980460b1a030cf0f09da0182067c5fd019d261e4688f9e930b3c3cb158ea493070d4c4924981a0a2400a4bfc6230ca901466da80511745152e020854a92fb13b49a6497b8cde1e84170869a92ef00ecac5497381da24824b6c0eb26c504ee36a86d702763c3a2a3c59d0b363dcc828901882772f2477340cf84ea519203ec84f0275014628c8da680030144000807d0b3216743848532815b3f9478a8973161900060fb8209040a07fc4bb800112de3e7c1eb8fc08003014410482050b3216740fb81ff000202b42a388d106fe3e7a000c00112da16642cd80ce92f30df46ad497780a21c2403e428182660a040734547800225b45a4447d88fa3702140c2470a8e0a047084711ab06183c10285990b3a07dc436957d0a6915867b98f7908a63dc22a0c13301ce1c4472e42d7819a3a22000c051208201f4104859903ee167c305868d00020b5c7ef844920660ff407d956a85af01f402887a1208200047de869912da157c3dc81ff09ca3b1c74885990b36304c2b0856f17da0ebc6084001899e132c16b896d12f601442a08449000203341af95af1d863af42298eb88003393cad780008a83133c26582d700fa1a6402887a112da166c7d88fd50a823bdc73882df03862fb216bc07d0d3201443d0896d0f8207fcaf0844307523d4c7d88eb51ce20d0416b81c317ca3db203ec96d00fa25e46f2407d8b32166c03e89770ac2159c62349778b36166403e8c430ada30fa028c96d0b32166c4bb805112fa25fc03e856f0d1a37d24bfc59b183d25f62b085670ad2311c3468c4492f725ec2b485990b36167c615856f1b9901464bb85990b3601442b4856f1b5101464bb805112da16644bd8479184125ee2cc859b0b3e30b42b08c2a80a325fc4bd902512fa139c028497d9dba4124272897c92ff1334265904912fb11247fb497ba0be40cc27184491fbd25de4b689791bca1a3434c859912ee33cc1898de092f325b42cc859b12f23f8461949798b32166c2b8856b1bb125de2cd940d12da306a028cedd099a138c76380511d6925be2cc859d1b4925b62af81ff03ee07544b7896d0f7216642ce87c7028a0d0c5d8875111a225ca4bac75111a125ce74782db1e2925c63a493d692df25b42cc896f12e225cc2b383c9079a341a4b9c97112da16642cd83c919fd25c64b7896d0b360f241e6896a92df25b42cd896f079233c24b7c96d12de25c41e48cf892e30f344b6496f92da16642b183c919e525b62af81f703fe07624b5c56d0ac234024b4c01b01291ace10c946e8d5f1f143db86b30d5e259e4b087508e2f1c5cb2c49658cfa1a242fa49638d021a4c48e447d88f611f46f049618e161c0c2fa495fae0a193ca09883881630f2405847df84321f7ca3f43e78216134c1f3495d803e0c144b1495b8e3a1d4214ec23b046e0a724acc581034a4bca3bac6050d3501c60388992835f06bc3ba954d097a0e9a4abc84303a9255605986790589254e11193bd03a52546384853881c30384016494face60c4406b8ada8c83188c11b86070e8a4c5cba686770be90e36311838c8c7f19042e2863e803300646ff494d8032390a4a5c01917691c1e00c8706928b006472d49438032537a2a2c0190a89250600c8b6491b3006446c44678032119a341c0190d0510d600c84349277006478944838032120a281c0190a0506ee00c81ba926f0064654492f8032528a496c0192e31249e00c9714923b0064b5f491b80325d220d0c0190341246600c9454922f0064bb4468b80321a2a484c0192d9d241600c8bc2920700645df48f98032567a473c0192949238600c89a4833f00640cf48b5803222d2403c019100d231600c8b34917b0064aa148858032551243dc019201d21d600c954890e700647fe4871803254da432c01928ed218e00c938890a700647e44843803252da41fc019128920e600c93d0906f006498a483580322d82418c019125d205600c93688fff00649ad47f580324bba3eec01925d91f6e00c92f08f0f) (ReplayFast.packedGroup 6 0x3c9a030c109000a00342cf803300164eb480884530fee040c45084f1009e3d1c030832680bb167c019800b275a0014820900308a6029c44a87f71142013c02e80811ef5013e2e885cf009d029e82082811cae3c3a040c1090b3e00cc00593ad200600143fb810309e20c9c7a0806186a20f7202cc0ad20824062006c00d050217fc02084e907f2226c487889f104e0202006c2810bfe010427483f9112e230444f884f112a22843fb859f0066002c9d6806104da001423b8001036601740538f71088a18142a380590ac213c40068f2b047219bc31185f50da6359439586530d763b9c242830d1d89029e14085ff008213a41fc889b121e227c41388950206002c3188061006601d42cc859d0b361b5c4ca810906ea22ec1948d650dfa382410787d3014e251caed82151bd1017645087f70b3e00cc00593ad000a00040d9859d0b3608ec190905120061114302854700b213c40068f410cde0f74311832f0be9016600284770b3a166c2a395e30ac2114c4c0404f88460024203400d931a3d72005c001036611140a980cf0266018413d80050502010409994cd112e230444d890f112a22843fb85fb01d2018400680e7009e114c793840702760024005805d00b23d246b286fd0842152c31a88e50901054e78180cf826600141408041299a225c3fc80e90ba502b600081b3088a40b2030c2810082018405694cd026502b603080ad050201041fa84ad07f6134c06789711e4d033e8379041209d018603080cf0e56054c44b87f9000a0a0409980e90bf63d92067c8970ff20a04067813301d24e32067c061019e054e44f8827112a1fdc0568281008204a479390411e1e134c4c2816b02a625c478a41538b3e00cc9d68efd0b32167471b897d052e3b82067c061113e209c056828100823c9c82087491e1e3c540638eea80c3033c0a98061112a02b43fb8005006600040d9859f088a3c0c22984f11dc20a5c64540cf912e1fe40a98061050217fc002810f026501860568efc800b01842cc859d000a202c2999038815b1b641404081850213a40208001036616642cd932908be526a002c0ad02d61cac14083f1006600040d987b90f8e05bc3a88187000a127404084d308962682040c2811dba13440674005806602b43e387b902de1d440c3874f02d61cac2cf859d1ffe0a041f082050b3600145e484bb09720da408280230da617a41ee843903ee3b747568eb90b4a3a9c75e823506a6017c72786ff007a02020fbc59f0b3a00cc7ff828107c201046b290111f563e147a3902d046a0d4c02f8ea1064e020605287fa800b0a0400081b30b32166c82f8ec70bfe501402084e90ef20204002416f815a05ac395828100661ee43e3904102de04cc3aa80e701d217ec0c3865f00825a7c7ce827f297905be3a48454815b018414083f1176205bc13680ac82df05bc82080611762413c140828d09a62ec41408209040a07dc0ff8f9f1a4e3c52146cbb10f721f1c3aa816f00c200cc104820503ee07fc3e387491f3e3b34022907106d64e820b7c7b90b3216743e385350ea1033e36a8e4f007a4d3a030c7b90f8e143c067806109da05bc8208751204a143c10285990b3a07dc28f416f85020fc42cc859d0a6e3b1c14689870a2214546d2816f173914de14083f10f460a3228fc18d11a10a3628785990b3a36946cb84550519054e4068032819f147c019880d026600340a98efd019e0a0228fc033000206cc2cf93ad08964002030c06112dd1326033829728690b5e1dd941c82a70a041f88987098a1e8c82082d680c3143c22a859d1b260a041f880010366261c26287a320823b1c0a98fbd00c23e7222ac001036608142cc81f70f8e166c21d858d028a0632140c0010366113414044019f4e00ca140c80b05010d7ead58e4485030a047ea8fdb1ce200cc4068fcf08a608240fb859f01fe1002140c001088a06ca138c5e30bb619520b7c001036616642cd870929f9018600081b302a61f042ce81ff00c205bc1a08709074e2ef41d98b8c82df16642ce851f1b410186102859d0f8e2ea41a0837106d2355a019c06100662674712403380c20a0471d820503ee06443dc85990b3a1f1c4ba8033008601840b7835f04e21d841408e3b208238d4262953b112a227c46388270a86031c70c83411c190d7e0308033133a1b647124281a7ae16642ce85350e5601840198b87204a38d414087492b5e3924712899f0daa263a140c72b00c200cc3dc87c702661d3c14080e90e2257640218e2480c305bc01982890db200040d9899d00c2112c7ed408183621632030c03302de0a2436c899d00c23fdc300808101da39c2040cd7d1bb60154309406182de00cc1448061010256841af86d91fc90d7e0b780812b4204a482085990f8e0d7c2a080cd1ce10d7e1af8b22810300040d9844d02de00cc14486d900c200cc0b78fe51d6a25c40b6808080c30184019816f000206cc8208289006a1b642268fdf08aa3ad4407931d018d0186019816f02e602043038289006a00040d981530db2018473884551f620b7cb6f44558a9a17243094061840a07dc2878191000206cc2cd85990f8e1674468843b0b1a0524436403382de00040d982050b3216740fb87c70b36384429b81911e2a05cc0198ea513460184468843b0e1616340a48b97098a21b477b40618a6e3c5410281f70322)) (q (ReplayFast.packedGroup 6 0xbaca0b8d7901fe1f443d987ed044a08a444e82d321be3a0c87a8d1521de113422190fb0ab6168c39d82a8913b0b6416d90fd0bfa43d4143877d01fa07ac878810f121622741f6841b05d603fc1148e5720e2011c877477d85b20b6c87e8287132a0b6416d90fd050e153c35d877d05460b6416d854f21be1a241fe8d1521dd1df687a877d00ce07ac04a81d721e200bc4be90ee8e031c0434d499f862636622a7c41b2ade035c1f6866f06b60b2c2a78605133b1a6c38081e505ed1c061ea82ed0c4626322a7c41b2ade035c16d82d905ca0d6c16590fd050e153c6fb82f721a61edc3df885113de218c38087a70896113487a90ef0d7e367a2a7c2d905b643f4143841b2ade035c1f6866f0a9e095412c899528a243f41ad90f501fe03f435f8225011a437c3e089612cd1153e16d82d92ade106c06b828707da0bb42a7899588921b64877454f81ca2cec87a80fd03d6153a4c7c3390be926363288985923a04ca4c0c79504fd25f630b83ee92eb4674229919a87df17ec7aa42cf87de0b3c16e90c491ff469416e90ce8917122c208477da10a03cc56d441b8efa5a3420d82cb01fa25d44c2877d8596106cb4694fb0cde004c00d80ab015e0b0c4c0877c912720bc462477dad1a59cc048829b11fe0b2c20d866f058653ec057801b112655643be897c930f11248cc497592ea1b2c14c954e930b0a8cb3949819302556436189249303553c04b86cb1d6125f6b82897185fa25c24bac62306b653ec3378605003602bc16185f525ae1dbc1d34973830606240404957a1e643c422990f48837255c20d497196ee0dfc69143ed92ae0fb24b7c9612a25255e1eb8892928f3dbc3a9860b12391df61ad87bf10a220e43be8d36924b0d6c32286050d9206cc2fa48ff892e5562449c89305b20b7486348e5925e020245fc119005922ee1c0836a9127461416d90de8c8324ec320473b8e764d7c4cb473b8e7636b2429cb0706e62c722e5c5cb2abd2126574837315ed210e1a795b1069520ce3ed850c9063140c2ac4517a9ce145a410c1fd040e569c05a481583ca04ca407c1f5040e03fa406c0b50059202e322896488f711ec5764801927615523fdc0650702024a3e9c2832abd1f3e08e81688f731ee4032815b01251f1eade823c8f83359ca348b828f73065c1b5861f0ca111ee23d8cda8f471f0c2ad4797859653ecb29447b88f6338a3b0c44322751c4622192408daf0b6c36b46fd85b61bf236bc6fd0b8e1b5a37ec0f10076212436746d781e2029477286cf80763a72366c8df0a491b1e3e487bb0ea11aae38e964c84a7094c32fd19104de476a329cc8f192214645ad46418cea10e231bc2ab0cae187ca1f46359276156a30ad30d15a904361e8810d014d184e0df92488b47168c154451799ce337c28b8ce28ba30f8c02f8c628b9f15c42b18c1e8b9306ac2d2c1a70059167e0188eb68b3b088c04288850102034c43281d48b3707cca2e459987a6056c040457b81ba034c24d41a187aa057411181a1120e062c047892e8ac304fc0a385128aa308a406b80808a9f324c56d8c911c723c6a2a6c2b90356522498445018fd615ec2df40018a02153c2a880a7000240ba2a5c6cd0701151e037806b01010f9e36a83e68a8700dc4b9430f8bf6185caca830f0c6d15062a0854322d2138c8a84543899613348ab4541906645c229bd3311e61147e355848b10b611c4b4145158c460f7436488530bea1c8c0534511815e0202278c75f076a1e5a276c60510625c5a24ec70f00e21b7436f86c70d9e029a038d7250e1d0006000807089030004320445f8002255a17fc00105fd0dde000837688ab0004745441d8002317220bc00111251056000930485830004160440180022fea1fac001082d0dd60008aca86530004bab428d80025cfa0d0c00103410a06000975884ff0004ba6427b80024b4a11ac0012ed9082e000932c8413000470d4205800252720ffc0012a11047e000811e83ef000442141b38002527a0b7c00126a5054e00093aa827700045ab413380022052074c001262d039e000932a819f00049aa40cd80024c2a056c00125fd029e00087ce81030004105405d84260ec445f93ea80b324743a8404f800201c420a4033800208dc3c687950d024eac2fa400d807600e4891400b872e0cac47f40058cde0b841618955284d000602c840100ba167c019800b001a03349d68281000a00f400081b3088a013c77e8f1513463c0c1fa84ed014a114c44a87f71142100c030c5cd0845016602c805d801a0a0401e8603134e0fda006c00b050200cc2cc859d001a393c82b8f831d1d01660058ea4809f002c14089a3098a3c52006ce55001600141408033000206cc2cf8603088a107473e93ad1cee519475f962708a6225c46089a4801700040d9844500b20a04269800d0b3e00cc00593ad000a013c816901108a63612027c05d05020164269804107ea227c413804f203e031c7cb404f8502010402c84d307ea227c413859f0066002c9d68061018e3e4c140805909a601041fa8895118e22843fb800509da114c02783e680c30a0402c84d300820fd444a81030fee017400586070b3e00cc9d68005041240142788f43046e0f7431184c906a224947bf86e3129901764b8800a80b3003400081b300ba111402c405d801a0a0402e905f17923e1403088951cae) (q (ReplayFast.packedGroup 6 0x23f43f680a70536251c38d82572c0e0aea47ec07f05960a8c4cf916b2a4e0f04a3188fc933f0b2c03f810f133e0a8a4d1c53d2ece14d24cfc0d727da0964046808701220b9400f8c370d120f3c44e894d072e0ae435684970da21ecc3da80d7186e267c1c0972c9343464436c9232933f0d0c9ec499d95a62ca49fd8b2c861b079c18649958ada50da4c3c7f12e9d23f61888abd15a22c7458a8b0711fa2c7a4bed44b07561dcc2fa4975964211e45944877927621da4abc11f27451e763ce80a6929f0a040934925975e0dc46ac48ff91fe1394273923891ff48d4274925891eb138c8a148f38896075242cd14324b2135492746db8e4e1c8c2fa439b85ca007c1ea82b907361f74040455b9276140c2ad46758cea029a15dc2e5003e0e5c15d867992c20d2a1c1c67927222584acb42dba1ca0b6c8c643138696002c19d80232a4d05d66a982f2829b19bc2fa410f859657441c1829b04b20b2c172801f021e518c15183d518c2258420487530bb61a4c048962f0a1e01fc1ea825904ae035ca1082cb113a01d4add83130fca086c36d847701ee16bc04088f5029a20b40ba81290696002c08e833a8db70244b1780d72b760c4c10d87e50db6143c046825704b201d403f83ad05960e0418483cf00160d2c4cf85351d0a546c094856d26ce143447a88f32eca20b4488942902ea53c40a78d4886270c4c6d846db862636e21c1c2cb2ba20b2c15189ef05360964a3182e5003e035c630809107da1b6c47f88590706242e8c882db21cd23fe06b80912b7614f2467c02302d1230601e86bf12f90e0e46087370e6a44848e642d1870643341689182918335ac16d90eb0e6243b244ec39b015e549a44bc39b010121462ed8ddf089e0f0c9c8409b81365902409c7910f36029a3e0c3d50fba15423d7c1f3040215840c5477d83ca5af23a0c4550d360794204473b8f0e21d405a47018446074a37fc331024d1b6e18987c08c330c4455c45a38fda25842a7c91d0e9d13060a08874884741f483d410f8d6a043a20dc35b03f607cc48d81d28813261434d43f7848e020c102836307df11542fa43b9848e020c04087f504f50c3e1858d3085bb09a449787f501010b4e00e8936859f0ee41db8c26821f1f143db885113de19a4b5e87070e9d010602083ee80ff01fc087849705a60b3c20490c8859f0b2c16982cf0cde043c1ad841b00fe035c18781af05ba23fa187c35b1bee0bdc3db87bf13de1ad438396e285bb0b4c16e841b059e01fc0878aef23360bb42249199007a17ec06b866f05960fdc44b87f9061e556c1ad825907da4c82087c07f05a60b3c20d83d506b60b2c07e810f08461ab42d193ec88470b4c087860500fe106c06b82cf0cde0d6c165899c821f01fc20d80d701fe089474180fd05a60d6c16588ff021e432486586bf16a213042a686ad1af21b443d983a706621e1c21144c1876e308a087c10f083601fc9f682d305ba467c47f80fd01ca13048cc84ed8c1a0ff2260c6bf0bf61bfa087c2d311fe0b748cf86bf00fe106c06b80ff044a3a0c07e8b3b01ca0b3c33782cb021e4664306869b0886113436d8dab2345121603497650f5d043e35f82dd05a617ec01e8fb72ab6225c13687f911820fbc08784850c22466c228906a8847108c1db83b917bd108e1698291218d0d3613f820506990fb61ea83ec80ff0b4c03f82dd08130f5c86343ed8c16252c4c0869a80ff102420d807f05a60b3c33782cb2ba21ab498683ed2ebd1026169807f22ee469430c84c121920b2c204854f130d102686484c1233e03c414d8ada835f1814337870080ff0b4c167841b05da19bc1ea835b0596108c30286230bea01fc36584ed0d3603344c289812342469c8c28735193501fe169873b212a0b3c33784230c0a0d6c31185f508360f54165807f2eca5304a6b84830ede039cae8407f85a6467c864803101d60b3c20d82cb2336540402a874100fe202440987f71142227c0d785cd0b8a3edc8cc8443233a25d478b41afa336102420384eb035e25d23a0c2d3051e461239dc42305a60b3c1ad841b05da0f5416585a32ba106be0599741272211140d7442385a6432420d8423233211248cf80f1088611c4589976512e9108e16991a521920b2c39d919f0616108c8cd86170a9f00f42a74423807a17ec21f9765233a114405283f7112a228421185cd0a9d1cee2fd86bf01e21bfe7db88970ff2230424284510dfe3bb4bb2919a8dff0a448c2454f87de1aecae8445b82d202021f6c1fb124a0c2c4a7430d86222c5216cc223120d0b4e20d854f0d5a0fb433782db05b20d6c16582d327da5d7c98694db21a60ae40fd826f061a181436486cb124a06cc2fa861f0c420774ba0895706222b72186c2d905b643f42fe82d905b60b4c869826f0836153c35d82e50d12367c87790d30d760b9422d83fd21090b4e20d854f07da0c3416945a38d92181433786230bea081436583dd052e145432b82c727ea543a186c2d905b61b2435683d50c0a19bc1ad86230bea09fc87f8601050243dc10290dd061a1b64877844d088643ec87984cd2af6371484288cf006a58b2186c2db05b21b24302866f06b6188c2fa828121ee081486e811304fe43fc36590f50d760b2c136830d050a42141ee851503d60d449c889570e821bfa169c54f0efa125c2a7841b0efa2f2c16c82db07da) (ReplayFast.packedGroup 6 0xc36796844b2e250106020897085b7081448b42cdac9a080442d410f8db60da203fc6db289d0106087830f061a0e2402086cb021e193c03f93c9264e1d8c14b82552ca60b342b08ab880ff0b6c02083890c9e0c3403f8561172901fe16d83890532095c165807f061a0e24087895d028a04fc0a3802d0572272216dc041021e1b0c1c4830d05b60b4ca7742db80820e243278299048e095403f80410d96043c1d683110c320b6c8418b1d09422c1a186c38900821b0c3648605021e257403f82cb061a0e749e493270402037c31193d52ea20fdc127430d861a0e2402083ed27924c9c0f9820128f10c36087830f0712043c020830d2af61b2c32783ed264e09543b19653059a2ae21f6c041021e25741c486450c0a19bc2fa86c907aa1b0c4db430d821e0c34187439d87aa1b0c36486050cde0fb41ce817512f6188c9ea848107ee0d2a1f6c3d50d9218141f6820927c10c361c480410d96043c327830d264e1d8c14b8255059a214cb29430d80821914327838907aa1b0c36486cb0c0a043c4ae807f059619bc2fa8793061a145429e85390b8207c4194430d8082043c4ae83890c8a181433785f50d920f54361828104fe0c323c9c3d50d861b2436586051cf2038ca6b87932795272e4aa844e93931a341e745158c9e1b0c36489c90b0e145462685389393193c29e49c58a7611741b249b7840a26da4a7c205129d26de13f834a9367066428349af815e511a4bdc2c72ebe188cbad4971821e55ba493c34b00160f3a188c10f06222af23cbc7f10456278a28ac64b0c8a1ef449380cf079d0e26b46810f808201fc1658389021e1814aa783d518c21a6c3cd879104121952087c389008201fc165879707aa035ca8693ed0d5a18143658c6101fa03fc28a810f044a0f3a3fec0af058d1e5eb39838987121ff43cb945092bf0a64470c62304f51ff61c4809111711cce0a388e08713010416587330c0a0e2414b87fd0efa31a2485c66f1bbe25ec48e879b0ea10e2602086050e660e2403f82cb13621ff4630869b0f361e44104890b0519256630297472a5a1e6c3c8828c921724743a048d786560f3a44bc7c50f6e1d423fec7332ab11e5e06b95588ee71dbc3b988d886271884bb140cf87a2029c06783128f27267c626473391720b2c020864f13de0a5c63487330ffa034c4b887968e670104365880f0596193c4f7829718d2192c3998389008201fc16589b70cde039c241897111a214ec485473392e2594a2a5cb5b19222f5c46b8c8c8583225c16040418082256217ed22f0e664a32020c04113650b4622a896080831e4c4e5955712be26bc04882fd139627243da87930596152c4e7850b00820b444aa8bdd0a475d9414d42fd8082271417e8d1f0a46348a4e7c9c90f260b2c03f87b50a961f444e5955712be26bc048804111a20b44337965f06d226bc4688075008201fc1d689c512e24d1ca2b49cd8f92080cb6e80069397257c4d780910f2627243f8853c93931e4c165895f13de52e21f3d13d248a492c91783fb27160f9a4afc7931f3601044d780870fda0a6c4df870b092e257a4e2c0411a51270e22a869a937f4ff43a7871f04d526de33b89b6937b11543bb49bb8d261a0436d45ed8bda177c34d48cf8036233a4dcd331298126de1ce82c2936b10b442d49b380825a324d8c1f5040e03e24d7c2a312b30104b3944ff8f6613fa3cec9590eed1e4e020955883531c540d441a18f261e72087c7e9135e1e4409d404183420104a0f810f061d26be35682e5003e0f5433d87e90d0e1e444d2c6db014d23ce4b0874e80d701ac13442d380360b4a1f6c6ad05ca007c1ea87ed123a029a185c37119010106337810f05ca007c1ea807f059601041e1879b0d1a1e4434995270c761df400d8d53014e054c36d826880830b2c0208df7021e26ba020c10f00822694187404185d6043c0208eb1061d010608788f301320fb417688f300ce0bac08782cb00fe30dc1e783972a320e0436887ed0f6a1aec0879071008a0da449893af0c220c2c02043ed91e6019c17682eb021e19bc172801f00fe0b2ca96863b07da03fc11283cf072e0d2c0228096935f035c18748f391e6043c187810f134b125caad48f3821e03f418741b9a31a4624229918a8083010436c9237226e06e49174041a32a461c02091228343556c087c2a3021e1ab40d093c901b623cc0478937264e096410081fb05ca007c2b0956112c923ce087868d021e06849938255059626949e481f303f6507c172801f00fe0f3c48d89af11e65daa4d7c6192ca526b627285409357150427493c693532aec1b88b04859b03c4079907f059a42024d2c10f03424c9c12c93c901b61ab4172801f0546269404789a8934b269415149a9926e512c4b249a5821e06849938259283e4f2403581fb05ca007c0498045134a0ccc4b249a7957e0dc458449a587560d2c305899f8cd60c4e3b785f48343043c34681a085a7004416942bb989a1c942fa41a1859601fc44e866f28c60a8c08786ad05ca007c1ea82bb01120a6c12c82eb04160c4c2d181a08627176c305831283430f54165807f113a0aec151829b05d6082c12c808f1666267c0449463021e1ab413682e5003e261c4b288fd05720f3c0d085331b4a2684188885291fb1f74b9642bb8cde267c151810f0d5a0b9400f83d500fe0b2c8b595272ec2)))) (q (q (ReplayFast.packedGroup 6 0x26ac9f38540892f178c25f40278d22009a1d5c7d72c7216b2080cce706e63302013c4970202009c048892b04520db6a0580d301aa1ccc2cd40278d1a009c020849917964fb461d836d0756095442f43ab808212645e5836d18762d0c1d5436d892e12649f686ad0fda5dac368836d12f5126602086a909fe28447dc862f2aae14e424b822d1ece1a9c24c8b43141e18c43b1877b11161f7a3bdcccb17c6248c661476396e62d9c59f81a916d51aa627f8041069213fc3178a11092e009c02080fd2af614f4325d233161a464224cc3d30fe208b424c95410e524cc443082370c46505466b86ed0c9624ec41c80a68d4f4e6c9d6944c8c5f125c35382370c5e040412e8965070257da317c0fd0d4e040427f80871a6e319c31746a7892e357445d84ff143a1fc4317c041168618bc10c804119d2339c6608ce32a423372317c04116d1186619788388a2f03dc07a808089ff145c0138041092e13fa28bc64f020113fe3f686d10d4e3e6c4e342bb8576029a10ac3b504290eae5088be719d24fec671426f96d23304b248ce282030104629802784da009c080826f13e2188c41e83aa88b320f411485470aa2099a13cc249212609e48ba43ab892e091c041822919fa273a137c1011c81098e35696ec849309bc142828321390406013808b010a08a413689f102020924264975d2ea2507c06b87630b31092613689f12aee08dc013808b010a09240ad82630756507c06b8551015e025ca9343ab892e09244f88027010a022c758826d287a1c9c11b80d310e1098e013824902b609b44f89577046e022c042822904c6507c06b8551062302bc3ee426384da27c40138229011609240ad818d046e50f42eb85e100fe046443a8599092e3a0a124c26d13e2276c6338027045202141318101008209a41be82490c56060c28b8618820309b44f889db2aee009c04580850fda040432184c92ea220f4a0f8551046a19dc3b142639ece5d92124c26d2aee009c045808504d2098c2f0941f0ec61542080c7ed2971009e3468041025622e401382490c4609b408093e08493125c0138605049209b4b8081012eba1b6c45d4027892e03f424b826d0492040463384ff1aba1b4402089fd08b20c44013950f01ca3a0c1d5907104c20114a7d907b075214f41368b5114110eae1368d5d062207ac3174027ae12543c2f185d7075a25c4023804507023a0c1b582610c5a53ec1d58e831422010411292f31942157c013884103ce4d5c679431184da13fc63382492a1e0c44354943d283e31841638e832d711aa60808a1108b20924a6a853b0ef60cbc4b2431184da543c22c8d5d04920e041b5943d283e3184163839706210406136824902020db636580fd0fda1c7c1e984550d861b2c32186492a1e5c0448b89d7040a549ca64941f04ce59b2080c4970201068e0d281a28203247c3f686d10d52092438f83d308aa04041b688f2923f1fb436886a904921c7c1e9845504da5c0447944a1aa1e04ec3b5952684931a3424b826d143e128402082492aae2f2c3f8850f158235b431883012d0232ec5f08cad04265a3a124ca1f0942010450d82491442247c9f6853d0c31289631193e0923f0c04136891e944742a41429190923f5a0465d891f17c1288650f8a158082585a124ca1f0942010450a8248943f125c136897b13e34fb462f497b8fda08dc560941f0d5a3184a0b92eb13ae25ea250cfb9092e128230cc26d0eae4f5441144a1894228440208a1b0a7a09b432f8619187655d49a244a19f72125c3f684a1075a08940208a1b04da05f450e86190cbe30dc0fd80d513e203f2260c35b09820d3a30cc3dd0c312876020812b0da1128602084a114370dec1b78b6689433ee450d424980822db46828cc50942091c12493ed196d286e50b804119c601049ab8ce90ada337250bc04102fb33740be8ce28a3b3374671851d19cd283e5078cf6942b59bc68349bd8282052401641a383fa064c0d189bc942733a41dd8be69423010428795572c2d283e5b88bf30f563432506c147027e00b2505c11f097d2826b0b950f24e65bd487c91a11c8a019c01d884d1daa2074afa91fe940f069c45e45178a1e145a1bec37d06de332204bc3d1012d0d7e8c8925521ce00ec1af49fd86fa0dec5b8496f96aa0dc462746a78d4e1aa44b741538106054a2e7d4bb19c5159e2b38cfe8acb0dec1be8ba08983052426042a98552173c61385651b5d27ce033943d2aea41c42f181530b3227cc281802d034e1dda4fdcc97192215c45eb4097812e17244b949f986b607640ed8045125d1e8e0fe87a28feb07e405a87f493ef24bc20b49f5897a079a4f9c1ad03561dda4f8d39d03a527be38f845511e527b63eb937893d72eac5d68563176500663f68d5d0032182c3a749e996ba0dc463d49e7815a052a22dc16f08b51e763ce83ce93c709fc38749df86525d8c2fa49dd808e5c1a4edc6ad2b59275e48e810c87570f3c19583aa804f009c29d4971a0e225c24eac5d70bc61c3a4e8c4dd28cd273e2a8941492e3543c48c4937a736004443647dd8fba00b4056818c852b471c14a90988f2708a439993da8ec702bc16382c5034e1ab449b461999fa091c0418225259e23821cec39d17420dcc5bf45158dd60d1a1f6c3310f0d0e761b8837f1a9d0e26bb1826a86230da408787b50f8a4baa187c3c32a4d) (q (ReplayFast.packedGroup 6 0x8043fa4a73a90e2daa538d2350db2464a435c86b2e89273e18985f50906273a537c281097129b635689dc94d70d1cb04834e94d30a0c147909694b3429407590e08e5f1ab44a14637a7aa18da396c72d0e5d1dc6b8e87708fc3488c58691848de728f4013895d14d22964534802712ba1bccb8686cb2e2207cc3f0930915a929a63798a690256261a534c6f30fe2009c30286cb27aa170c0f98540947b0104adf437d86fa5ba2185ca3d061502de56d80b717ad299e33b87768a4332345ad8521192918a6bb2862894b319f44a340fb889603ea529c23914b11bce37989678082314a379c6f31c811f8633789668de7285c02082490c464dec3798459066d066e3f0819a94475d441244a17942e010462982799446294c1478a22849309e4124909094cb420cb3a4a61841217d252ac6db06d518a6aa08411186218a41b54295a68a0a541458a54870f188c1c343678db60d9a52cca5912c129760b1939894b7358c60181c51a752966339867701d1242e11c890a94af047419d46cd91361cc43664a55851242ea529c283213128262468e388b4b182464c43a781ae5a0a1d2c3a5074e0ae42d249eb93d614645044a358bd228d2399c3bb0e6527be4f783bb076235da514c3bb1ae9131e263910283a7068c0e94a099bae158c6e849ff83f228a2090c041024125f601394110c2b04ac63441a7834e25f2181c3d3023a53b2090c01f138e0c0c4ff411d823a04822a0c6150c75126624c854109ce28223a7c7c90f761d3a528c2610421129e2fe84a6949f0bd49a04a47948e46e2526c7e70e9d19d62bc8b388ce319c433a472f8e5e2e5a525c12b284250421e2c2250789287e50f886094931a64095841c847f08fc2fe8ece89eb0b9c27a4a47961a4a1a522c3d30e3e115228dccdf16d2146c6734a43860e3192520c7e70a9d28fe3f387a6934b0f4c4d2480d925e203251ec37b06de2e223c5c78b2a010c06180831917a128e60f2841c873f0e7cb14833a9437535cbb248718e3e21c24b7ca1b12dd13c664b8c83192213c45eb4a2d8bc2176432a48d7869e235c1a547639a5a31aa377cd99063232322a5c31919c912c63df86ef1169128626592c6809f1284027854b2e020b8c33784b101321d8c5168d208ec731a4b8695130d6a2582258d7092a1e02648388045068a0d3c38184b08a97128404c8a2d05c2152c30282510ec5152e25082e1013228b42a584a105c2013cb808099145a0bd451e87031472251251eca2d009e128404c82e12a261d8ea108d2087471d8cafd83a289630b8c69a84b12aea512419d44b185c60cac258961894772d4c6104a3784720494ada82b3005927be60783b3187112860278a2d02560264b80941118d250840d784a104c227ba250d3af2a5a1f9c25049efaa1e5c0404c957700ce41c49d7826713de011463083610cf127be03393af04ce27bc59587b72a4e508251ac5db0d3528c698095949047549441149df90c60bda4a5c05f114d013e04c804f145a252a2b2c5652dd52776a7c887a809f14f4027494bac9e3482180cbd106022ff2107c20f025e198e2b981c4896309844a5404f945a196404c804f089228c4498844d096227743318d6d2116277a518c04f089202641c095f7145a198c1b2836b04761c9c4a28c7093bf495491e861713bd152e9a08d2085eb55dc033957501ae0bd224bd5f71289013e04c854b126228c451a8d6d2e12422c116948b2b761254258940703f6080410385790f6a244c2858509092e013a51ad57501ae56ec65f454b813228b451a8d6d18e21a5c34297012a1e246436d804506d608041c095bb089638fc2a54a35946a28c404c8a2d008254944fe90710d2e1a140228a37089638fc24a854a947309846904a37846e0e04afb8d2104c217d251aca352a82244a51ac099197e522cbb28e29122528ce24684569463464491988230db1246636d891892970bac4a549bb937628be0f28812945b009c04c4a2b8082575a514c1f103a504363f6810c80671a4c019494d924225324a5c921129513d616a84f483770d6c0dd4135850a04d23bec0270ef9202e514880a91271b0c4494943aace250a496c3c91259240e394890290e724844394835924220d218fc041063d1d8e3b787628a9b036c2a6455187aa15424b2ca2912c92276170889c9453009c4ae4921aa1a2572343c6870cf6009c4ae85f482a7091c0a940c3841e030a01bc037124104d601a8134944f009c9ff4871ad6e21c2095c041025528861978344943f4cc4130969a943b206cb94812686730ce41d349fd93fa5b9a1d4c1a70751284688380f12511197e32f864a941f1fc46f74969802625a2087c10f046e0d92504c4cf135a4a4a4f8d0a7050a463216dc7ed04761b0c16d49dfa48e49548738e032321276e01d8ff892335adc48c49cf850214224c7c50f2db925ee6a58371173925c663c8c9c8c5f1c1c3a843a986b618bc1d44121824202024b3c6430fda15144b348b985c622e4b0c491f86b621d245dcbd70776325a45cc3a10689222e9ab94bb0abe11dc57a485f879224b48144801827e06323efc15d29ce1f244ef477b8fbe1dea185c30b16c51f7e1dd83b119111dee5ea8bde8ec70ccc1d2473384261f6457e46a991f212fa353c7d92a5e4daa317c2b5131e0e9a2d6c281100113fe3ed8508897f02bc1644499a78e) (ReplayFast.packedGroup 6 0x112c2878c8d09321bc4590c69909e1290e3c98027064a15ba09dca43190d047e1b68793091a125429982f502ba08a41ea96ef01ae2484403848512be293c15788bd023e14343da87bd0f8a04ec6344a4b8f260bd20cdcd971b32306c0cd8d94941752ec6cb4793a8a20354069820101221e4a1b6c02706da024451e4a038452201c5054967804e292a2d4cc5518b6315c6288c59044216a24afca0326611d064af82a286db009c51e892b06da0a8c14c87430e96191c326824701061d021b6c36d004e1964720896686db08a4495836d05460a643118e2696135aac5f841a9808206a23c9c92b0f2515be11480f901aa034c9dd87928adb2c242b7856d17e92c2eb548cf486e735141b98d9a835333746608ce717ce06a46744073846e01cc0164b099a0e15cc5f74251a0f20942582cf352a5633fa581cbe90762333a3ffc35b0ffe28fa181ca7d0a190a76045808507a608a43ee823701220d44114816b060635b414e88bc95ff0acc19d44fd89fa242257ec02728210bd60138d20835706ac17a4a078c024d2a1cfc081023a0e7a17ac97d012255d49d782f50aa217843fe41ab8356281a38bcb850e2e2ee257cc7d70b5d2bae020968887e717ec1f94ae58d020aea569c20d03aa2d32083caf915e6041c57549e5808227921dec3bd13d92b3e30589e287370e6c5464a69a48e439c8c89241159e495a2cdd0e7232247dc07884f280ff01fc2cd49f194d227c2551ca8918dd298e0a9826a8753008c1d482c894a3385c53549f395ca2a8a03fc3f700fd18f62fe890d0c79277e3fa8196901b076c96e8141101923ce18a88f292eb2b4c95d41cf846e073a1cfc0af073d1ad635a8a508ce724844ef447d88fa25d20d3c029034d11f62af847c88331fbc20c42ef8ce60bba45fc23b117d053611c814c93372574013899a935b25740138a62935708dc4f94741804e1d02428c2e110a123f62f888fc870708e41c142dd846e0b7239dc08d0e7523ce38f88f2877308dc1dc43f784760fda24ec6070939119e305846692eb0fc44d5447d87e226b21d2c33307490306060847d12e92bee3fa8a54951307e41008a8895ef0674b5e4af595ce070c0e090be88fb11fc23e47c780761f1a577c92f03b12ba6336877495cf44d491381bf21bd2b9607980f121112b8696d923895bf4634aeb922e95bb19bc659948285df0bbcb4141638bc61c8c0b143ffa78a0ffa53ec7b514f92b4e39a873725810bf617e928a95531b6c48247cd855e2aa23d1cbcd07762d3a103c2070f9a216a2d6c5e30f4616b2564cac909ce13348ae41d780ce075a567c6010df92b2e07584f289ab2b2495b84d522c12b268b192b9099e4afa561c25710f52b061c889d2839b112c4fc41c9839a07240b74abf802a57a255dcb7b060e2f3255bd26328ce468a4a5c03b1295229e02f88a6956b0efc3bb44ff890e546c27f49b5805a03844da4a6f8f6a29bca584ab3803e0c1c53148a98fd65c2a453c2e7114d01ee01a807a906b3cc4404d3b71011104e9e580df01c6104a404c8352eca175cad945c580aa4d2cbb885c511522022557c28516192ab63c6879505192aae28982f09553095c0164aa7906a53a24fbc14913ed2a8e88880eb216d2a7e1138a9e954307fc1644a9f8b0e2a760ec9393097d2a6e11696ee90d321a457d4a998d7e2c6a54bcaef18dd2a5611c825905da2612549c1cb11b9073e3c687950e0a073a02ec7e300b920d69db9765106a5c8c1784a91848e020a547c44b01f92a36289930888f336e46da84791b212a2e56d8c9308fe3242070c0dd01c106763db819c8d07047420041378f6a04da0e7c1530d05072e0e781cb01012a2605a87da8d2b0d6c34a87ff0f4d29e661a831d15a520be69283071b7115ae53c882f1511032e6ce8c1b0ad63652064c0c901952a268d591b294f3472c8df91ae8943468caeb92628193032425084e314f1128606484a1253113163da8a6e87473f1c66b83a281973bcc065929b098a4b22543c1a50aad092e21f824a91bb004446e4a6f8f7a1f1415d482f89c6132c8e144b9897220bc5374a85807a432a53ec7bd0f8a1f2415d4a79899a4a3a150c6910541262633b83a1131210024bccc911906325c6a08bd68abb24ec2ae497192f225c253bc01b2a4d02de05b8c52885f10bc5e385f49427428c07590de93af0574194496f808232c2397c3731959166e36d943e8a83325463b8c9717ae06a464642a185320a840138541027e051c3978ad48a830a6415080270b361502288c0ab0a21117613f82fa85835a0c16044198e3a57ca1b5c413083257ca195d32f21cd0a86348832b05410b3e1678a1286570a64195436799822d44b058ce6865725bc4eb8a7712de181436186cb12620f4c3f8802712ba1a3433e8367134a1b6c102832b0eee0dac2bc845c93af181436187f1004e2574348867d13ae29f250bc041168525be3488a1705430a840208a79004e1504100819712de42b46294a839fe62ad2540cba306e235421b7c37b06de2df2533c3a114cd29feb4e8b68942f1a4453c86c30c9e009c4ae8a170e86043453ec17515a9145628a8a6a94f329e414c856494f701041a44a7994ee0a8485680410d22314a53bc6910d96299453ac02700822bb247fcadf15922b9247ac8ff226e23d48a345cf8082173a1b3c02712ba24c433e83668feb))) (q (ReplayFast.packedGroup 6 0x132659d80d3010a013c0468087004e21fc0168297098e522c23093ad2af60e04741822d04da250408c836509920b8cba3861f0a1a13c427ec4450b821ecc39e44f19676034c04283430a720e7426a44c9804e51b43ba40718c0e01c2263c085009e08e4263808d101e08b49b6948b004608e430294fb1be219bc449961909fa187c2648a9f09e113f633780231be253ec11c899f075113c6042864713aa59a226ac8ef122629a2264c41d1151131e04688751675129692992570f02489224ec0990de50256027808501291266302898c88ff01143a644598c9e3694489850f0f2d0c6e36186c9101609fc04182470dba1b84371864f0d96009c14c8345008a0f0c0c38007063637bc6d243c3812650bc4898539000d0ebe01d92d8873300d4ace439185c20e441cc82e100b60e4411c821110260ebc337823929f65a0c00d8a6f08e90ebe2098e6c87331adc1e18cc6872319bc28f8dde871b1d2424e43758b16076a192cce515da11fc67141a183422da217cc015003a025217ac40d0a150aae611831d15a10a7641d8499221108a66bf8c24836b06d46c3419b844a07640a081490335085e02096131a0506860d08ce684231e6c3c88ae483bf2b2426a41cb93fe07fa04dc041013506ae65e83071a15026e04280271982339c6718b69013633920d0c6b31981063658183b7075e30320c1c1df19c105fe0208b0882ab13ec4ab413d840a299c0534121808202140139630815f0b9c02f88e2812f4d1c5cc815516fd02466958de0811701045854085812e051404281fd012e41ec5218091010a020c1238097079225f2042c0af0452009c3c9812105f204f4042808b01fe025c114820101a621940c6408b812e009c3c980af05f204f4442808b0cb228b413882290306061c4b9852f0e8616742a8893f2ae221d4128841503421ba4093839907921e72090c793015e025c01382f9027a03d4442820b12e61c040908210827b009c057879305f215ba057ca430122022c04b80af02fe04f40cd8ac10b3902be11480af004e290c0488085012e022c0dd83c91bba03fa057c097028a290c07a808b010a025c1148027037606aca8583c9079a17b44428973120e02bc0e595df1486024407a8229120e25cc23b808b010a009c020897d12ce116431589d50eaa4e0c3f795290b5201042a541cb8452025c042808b03760f2419241ab812e0ff422385df183a16720cdc1d1123e072a090c3c9012d02be0ab8800812f02bc114809726d902be1c8809105e9025e0578091012e009c1ea8d20815f26c404bc0970452009c25283910116024407a81210cb209c417c87dd035611940cd80ae8423024411484a50116009c17c87dd015f25f44b38623015e11620d5c15d1406363a0cdc3910122009c090819b0c0e06aa0cdc3910122009c0908659042e03d41148097094a022c17c87dd004609c4abd8477112e402443d84c905565954b49812902fe29ac40383ad06ea12540cd41ab84e203d41c686731a4104861c8809103d60e4407a8091012e08a4108812102ba241c71481aa82431124108839101ea024404b822902420a742cc80af12cd04861c880f5098e082c10880910116025c2528229004e04843ee80af149e2bf2263c097072202441088229031a055c19281f901162bf426389210f821534b8f44c7812e0e440488211064a009c57e898b149d0c961a589f50623010466e4211872203d40488097004e08440ae94e71ec61c841928a0284230e4407a808b012e1294114821102fe082c0568311067a13c4aff84c689e302440458229053a54441b280af0f8a1c9c546943c898f08a404b84a50722022c07a821104160c441a184f1098d0c461ad831105c513c6048808b094a08a449086b0898f0e44108817f0122009caba87631ada274c1bac39101ea025c114880706ea1992108c3910116025c114818d295e055c108886d0bb6183cb2a4211812e08a40c68157295e0e4407a80910116129426384f11a1221ecaba8d6d0422274c38187dd12c20adc27e44f1812e0e4426384f1068a182c34c881a89e3025c1c884c7045252bc0c68091077e0f2c4ea95811ada12541c880910de23a6c27844c7845206340ab81f9295e024404584a5004e59541a588fd13ea131c3b146b1898e1f72332c44b0191131e1578a4e8933383c26343f5923a552a1c8c0972dc906ae01381210355025e04b822926da292a1b6ceab1dd24e1c7d4411f8e4a251204bca43030e047c29884770f260db42878027012e0f541e8844900ae0e443a483f501060f5413b87631d5613a47d443f58d3232343bd84f114320c0409d84e309d21f944d9439187a2143c3a786f10cca2c8204bca43023e03d40c1808b010a1e4c1b680270722248404b880707ea09c424c43f58452047c2978a4301ea0db41c8808b0f2612347ff81870e8e0fd435a89dd0f6e1ac44794747924203d41148a4f055e22f408e82e106890e463c9802707220be408f83910f26009c1388a43030603d4045808506da025c40384998d325c344a2937308290e463a38391148603d40c381830116047c298852f0f2608a4013880706ea126452187930e8e55d46b647478f26274c114811f0a5e290c07a8183100e0dd404580850f26025c0c3853116460db224cc2ab0e3e50f42eb85e107fa0f7c4d5858d0e8e12643b14b238892) (q (ReplayFast.packedGroup 6 0x21402781250c9a191c01386eb2d360cbc06685bb08b500a60128041089600a402b8ee91f525b847d14029810a013c09286470c9a0094013844b0cde08e407b8087011a00a41708aef2cd100a60958408804b021402781250c9a191c061829704da009c01293ad101e03640b0817f03861bdc01482cb2ca61df46ef82390cde2612014c085009e09b41838029013f438458690c6805300a401e803b230d00a6136802922ea465c8c491871db617fc40240298432179c136802701ca13cc11e8845109a4bd440e86cf017a002404e80a1013e00a41d69647111e07b40a7824d23ae473c9e0844510a1070e925923b23b24634872860100820c1c30d894a82ff0214013817f173e1f940b08075010a013c14b80c3024a00949d680d90702065c4078e830c9a191c01381c3038a09bc0ee82d1075a0edcb528a0106b600a40f28985057e4e52168c7e528ae053c6a6426f901e3a0c013822501fe034c26083ad2976222c3ad814103ed07160138085009e049401293ad070205840e187e500ea0a5c06180d9032e203c74181c503ba0fa41e4819a83bb28ecb248c04838b009c0928025275a0e040b081c327f61a646dc41c38a1e14646378da282ff030c0138db082c302140278297024a0e040cb8161268205fa0d3c4c30d42344a0bfc085004e568c6888371270905e604280270dee0dc46a18085004e1bdc1b88d4a82c30214027812501b2203c3268647011a009c11c814d0e32205451a80b105c259a206cc80f0c8e1cfc3a2812d05a1024638e883280530d6c1a7834702321e1a012c085009e049432680c3101e00940bc8091112e00a445a87c5010a14d425b833509610246042804f024a203c06c80ff044a00940bc802900460414106829729b6193432380c304da38e42328ed3026605fc2f484b702c2143c3a58415040a1d643b6876f0b1a0b241a383ad0552009c0728091138215ac01d84f323f2474c8f9920f06a62e02048d5ef13da02420bfc457085623620bcc0290e921cfc3a2817908ae09fc33888d882f300a43574025810a013c0468087004a00b4096c4931359009606c80ff044a3a0c042804f024a1934043808d004a10b4a1589b50d5e1d2404283912cd10496042804f010e0234013847310fe04940bc8023025a23144da412d82f2034c09280ff044a0214027808d00460274abd80c3052e09b407293ad197e14f40a5817f0596071494391b9221e47a494e915f07c2180c7d280bf00be04b4709417f8082021429e8cbf01fe08941368027038a18548af808b024204bc0bf4179804e21fc0618085009e02340bc81c30a7505e60ee81a7010a013c0468125052e3a0c003802710fe118404286052e8e2cdc4ac87751232187c6348041083a2d0caa9817883bb009c43f8085009e023406188d103871f6c0e141a7810a013c046812501861fec0d381c311a1069e0d3802710fe0214027808d010e00b409287fb0596041423080c3052e09b4ba38b370d32070c30f86211c7214ecabd87f303ba10e40e292872372443c8f4929d2552180c2e841c5810a009c37b950306fe192a0d3c125101e009c06181a72e8e2cdc34c93730c3e1fcc05341c3804e5d1c042853d0625069e042804f011a04943fd802710fe021c01681a7096a21fc23086052e8e120c6e441a7824a009c23080c3010a013c13680e50a7611940d382c9166e38e4abd81c3250e46e48878c0b240d070e0139503010a009c37b837f0b35069e092802708e60214027829701ae19cc9b68757122a0e72093c3490ead049607a8477004e11840618085009e0a5c03a86052e8e2e54225861f024e1dd409282c32b4e4e5c3b58959051a1f440d381c3142a05e20e1cceb0739069e042850f0a7655041ce8041010a09ba092c085009e009c2308127087e112c07a8b950c0a12349d680f710fe030c14b8087011a2bec092804112b2585c5a18aef0a7a05e6929922521ce070c0bf4127804e10fc2258085009e03d45ca8605091a4eb407b887f08e61184061808d0d3214f423489cd02f2049c171802708e611843f98ab50519049e042812682f303dc07a8085009e021c04685030aae145c4ab8a89024f0b8454e9668824b021429e89cc818b138c7d240c3892a030a057c61b015d030e042804f052e023403a84c7024a009c3f7880f13b214aca4593411676191c32687430cea12e49b2946d2e16157c3a4850f0702065c0628e83045a021422a8775144e0b8c20a83ad0eb2049c0948cd50296069c06181790fc64e141b8821914b608642ca81512db620a44158803122234f41f58c0882f3009c1ed83d902f20dc469f8c05038a35a20bcc085004e2e3c5e681c5169d030e9a08085004e0dcc0618939127a20b446a889102f2132438b8bb9093e2f02264d647060e52aa061c085004e030c416817907d62aea061c085111a030cb23830707d608645bd40c3810a009c1f58bcd189637ec6b080c286e7021401395ef06e624e41f5c7d90f110dce4168179172d049e09383eb10e9049e0148127040a2362092cb3b01a6522c9d6957b010a013c14b8087011a09b4013887f005a1324013887f08e611841c0946d0c0a5d1c30f83730a1a0494038834a86e72cec0698919291651b41c08e83045a021427884fd089e15e450e853903ce0dcc26a44f189e24f8c22744f1845a021422285390b79) (ReplayFast.packedGroup 6 0x3428b8a9103b90c460c380452b0659a217cc96b0ace341a177c60b02c22ab20cdc42320fa4eec0cd42df88265402166c46d05de11ba14fc29f0de5094e16f95d6843f00ec16a95f4834717249ca413d8f9e0d2a099c6772a2a04cc49d813d021d024e34881a30126193c13683b70d961b24361821f2ef2283c2e181f104a61114405827f0652116450b8a6884a7087c36586c90b8607c4bbc80930c8a0edc3618605004e257433e8445139e1dc210fc21f01260edc36586c90d861814013895d101619f41408253098a0b3428242538d861b241db8093101609fc140821f0c8a1b2c3b88ec904a611340138459008211ec3338cdc84a7087c36580930d861b241db880b04fe081422795ff0695087e3028093076e1b0c364802712ba191433685f5050209fc22183908347024c36180270d22202c39194c512dd02de262850481271a4401383b70cfa039c36486c312ba024c48b827f2011024e36580270de6026450782f9076e19f4073868d07321b24361860512ba4f54620849113c61f7c9d183d912d2026417c875912ba068c10f809304a602da10fccdd162a36746cb8c1b043e15c41de41a38f7a068c11181f703ce0c421eccda5141e244a073c6c90c0a009c4ae80e70412151432b43b9aea229dc1c34399aaf60e621dbc3d5004e0e96348896e859b18843b882cd139d0e6634886f287231114064831086e7143c32983130ea90d4e126862304910d263039624866319649ea82a08487180401a828904850c8e02281872a350b460338094857f1cbc575429d81d62b6a139c04120e909be1ad885e80a7014c1398398847b32fcb1d4177879a05dc2c481da82ef50cc21f817683bb0a6c02741778d3205da0c2c03b2ba60eba0bbd4331fce16dc2c4817703fa09ba0bbd433092a2574b9785831fce1fac2c481772af21e84340869325c207743e281850a1a25420bbc58902ee0f340ce4177a86612547dc81771fce16dc2c48681047a09be1e681d8849b09b40278e40847b07ec3fe820ba61254120eec78d05760ddc29c41858e0a1892049c29d0645001e2258605034e077414d80670416182c06886890c1a176c2eb8007008a024c0c2813f0b7e1ed42448ea9024e2bc2003c6930c161834344800701a20d3c1a583cf087e509c66b80c915e1082e0ee800701a21a2430586050bb6175c24d86930536082ca3195048417091c04181a700ce09ac07193b71086011404981ed113a082a0f6ca6b068e0cc41d0883683bb0344344863a81a3181406881a6824f4e8c06440d181a2112c050826d01ea03dc003860d0c1618142ef85d70ea60a6c349843f092a049ca3183cf011a021447c83b9090e235a093c085079e0e74a1382a914e10346050808d010a001c3059668800f049c22586050c1610fc3a98495044a02142ef85d901a232fc0038757034e03d40e2804f010202341ce946305861fd20e2c08511ce013a093c605034e1a24225863b0082182c30287530c1a177c2ed8127044e54fc3da87bb09125cbc99f8abf22d6117c0fc850b0a364e8c3ab80c914e5049e2ef81270446023c044892f2e6d049e020860b0c0a1d4cb0b81268387052402541a785461bca0bfc79f159d05863f486070f1a19ec361898114c104b612b8259074a17d2045c027011604bc0904125852e536a061c08f0a2502f602786f2815f013c07e40a1810a013a012d2352bae464a006d57b004a03dc042804f024a19340618087001a1dfc5a688e7089610fc56989f911ce009c1e6814101b21cea006c02508ee021402781250c9a191c14b8631015e003405080bd2c3623dc096855f0a1e03dc042804f024a193432380c3010e0234013848d087e4eb42ad80bf169627e406c8aa3094627aa06cc2e11bbd02fe3f389630d0218ba050c085009e021c04680271336112c21f855b1782028434c804116dd028607b8477010a009c5e68fb3075a27e43d1400d817e00340139623015e009423b8085009e0a5c318848d275a03644908c6926821a74af3850f014103660128631001a02bc05f848d08ee124c1b880d9034e586a06cc025091a4eb421f80bf015e02140278125011a143c28c8d4701422a8a05fc025010a013c092864d0c8e0a5c04686fb062a10fc4ef832f029902f6042869d0d421a7c634848d16f102be042804f024a0a5c05783150df602f43a58a45065e236205ec085009e0a5caa08465024a0c54012808d087e02844ef40af801a0214061897a8143021402781250c9a191c14b8027029a19bc38c87030876225c36390090eea31a417086a9075202841a3402986b6267c28a400d804a1234042804f052e0494323804104da03949d6800d005202bc7748a52815f191c1368b0d00ae294a014c029015e2c348fa40af82c2171c30190e123aa48b405180ae8053431c8ba918722fa0b9c42e400d804a4eb4042804f052e010413680e50052003404e80bd218e45d48c4918722fa00f406c40bd829e05844ed90d4801b0394042804f04da003407b80f5017a053c0b08f4d21aa02b405f8787036214a20b0d32321c2434487180430c36229a05ec0f701ea02140278ee922ea45f405682e7003e1e1a006c0bd218e45d48c4917d001a0366afa861b00be206482e40bd81b2053c99180bc829f1804301923881b347ec897938723e902f687090ed270e42fa050c0f701ea))))) (q (q (q (ReplayFast.packedGroup 6 0x5446ef870928da02143be87950f1a569c305866f0472260415d80330a760a7a0a8c699010a0934151898b01fa41f4165844908960ba4aa989fb1176128208fc6690d7102c60d480b1010a013c0468b3281630214027800d1f360214027800d0162054423b8381023e148c286411f8e42047a058c1b5010a013c046808704da11dc1c08151001a07d40bc81b303ae009c042847709ee51ac05886f71476546c0979137217e44e44609144836706d40428179004e11dc1c081510dee01d406b8309090a28ec637946b0a1e06cc097961483eb11dc042804f036a021c1c08151001a07d406b848503fa142cbb186e5128907f6042853c83eb11dc1c080850a7a075e1c4829a836b18a423b838102a21ca4042804f06d208ec43086ed128a0974aa04151804e021437b847702a205e41bf9503036a0e040cb41b5804e06a40a88179010a1bdc1bf9503062a11dc027838104ba125a0d4c027035105ee136804e82a3009c0a88a3b004e06a4013875b08ee02c20a8c085004e1bdc10c81b502a201d4020969903662234416872d02f506ce01395c30d3211e20d4c0412d3106865f3856d19f215c467940af810a02ba0bac175237617ec8d441758bfa180c945413f941a53ba083d4db0c5a540205cc34b05f656d2030c0b9225201040ba84490886458c030915a80f3578c98c821e80c3041c304806122b224dc2289147027e44a436b90c280c3451c09f810700f2423c02a8060827f041c03c908f0c1204fc136827d0341018622190c300c2456a0d0c97f2259041e86181a1211e44a4023917303520214083826d04ea41c489641078892041a0d4c44922c6110c8ad9173225217f437e81a1211e44a48b9826d04ea075c8964061814a00c407680611bc50686861917301d6112403a813f22c605fe07e8a98817302e4847828f228d04fe09f90c282eb2c348ab413f8d2202e484780eb14e9033e0138aec817302e406790c322ae112403c8107a2e644a42fe91630dfa110c8ad40cf81721b6489440b980f252d203fc4150de501e6894957b228e34548ab405780f2024c327802700ae01fc04182472b26033c05c8082819f14f43e48045157e052c1e181d10afa21e203fc6c30d920df4405807f0d861b24327807902fe0d1a03fc02712ba024c36486c30c8a193c03c80570bd205fc30281d10f4a033c299807f0b19033e34880790f4a015c04981d10c9e1b0c36486450c0a009c4ae85b3079e267c15d8539027e051c4b78561073501fe390887680af01e4049844d0c9e1814365802712ba1114348867d101601fc008804b052e023c29c9541019e080c02b820700824e6c5a183030dc20db203fc80b00f2111436186cb0d92009c4ae807f10b6081c0fd8201129e038203fc68d0d22024c287864f00fe3ee406783d3035101fe405869100f2024c226864f0d861b2c364826d004e01fc02680cf0106569c153804108f63c1427a8f58819f1b2436189b7101501fe4ae807f005a2eec299407fa736111429e85331042275a03cc0cf00262ccc013895d01261b24361864f00fe033c00d801300461b2c4da880b04da01e4140939b020d04e6aee844e820f041c3de9166820f09b403f80cf00f219f432786050d861b24049802712ba0aec2994079804e257436580230036004c36189b50d1a1a443e180570862010401386cb08f601e478282f928cd033e067807f0c9e191430286c30d961b24049802712ba19f4346880b0a66120c0838011027221b42278e470c8205d20c9c75d0ac627b2067c67d0d2201fc32786450c0a1b2c049802712ba14cc21780cf002204e44368882820f1a44067c0cf004e257432286050bea01fc32786c30d92024c29e822310ca07540fe89b6819f041c013895d0c8a181403f864f0d861b2404985330906033c4e44107804e257432286050bea01fc32786c30d92024c083893b0a66120c0bac4b303261562083c02712ba191430285f500fe024c32786c30d9214cc24180cf058e1a3403f864f012614f4299850f0c0a1b2c013895d00822f9c5828079020e11ec4f993b7011e061c1fe802d0636284425b847d13c901fe32786cb0d9217040ba81a1012607bc10694850d8618c4348880b0e4606cc03f41a18d220eb40ba8605004e257433e86db0d961b241c580930a1e193c02081a082eb1814013895d0c8a1b2436585c103ea11542fa85e90c0a1b2c36485c103e2009c4ae8aa901261b0c32280cf041a521432786310d2201fe287804106cd01e634880410c0a1b0c364802712ba05d415f83050c86291403f8078860b0afc0ba92490082181431b89fc857f05d481d86c30d92024c0139705057e0c141bec20510150c16aa093cf13890afe12a896e82eb492402086c306fa5c145a1837d0c8a1b0cb829249008240ec30286c90126009c4248175057e0ee4179959308ba053215fc04110920c1415f4175804e01043619705109205d4a4182bf24120b9c1dc91ea82eb1b0c0ba83b987ba27ca1bed24900821b0c049802712ba0df456a8743021a0ee203cc04f00f242da1dcc3b902e9018645087f700aa114c030840680d708041b4806a87c31f6c18143899e620e221ecc3d915c249621ecc3d9249e134491a43d9a5b6133491843bd93de25c450543b7801a0a62038c74900e10e6691b922921d6094c8ca43918bfa010448685d28653) (ReplayFast.packedGroup 6 0x112caa980ad14aa2aa47a7897f035102b6170805b01fa112c83e9553089211dc9dd8699000a00cc0428239069e0d1c08c80ad018a0ab4199894506a631cc06487530626049c64640c99262422c25240c5868e29acada82710dce14240648753049a38dc1de40ad80b603f41708033068e112c83e9553087e112434b8699000a19bc11c826d05460a6431189450c6a5a6c56b80c913de032c55b405b8d2e1a64170800500660214006804f011a02b424681dd0ea64b443f9805b05c20214027825d07ee0d1a056c085009e1a5c337823907022aa4042800d05c200cc0ee8085009e516402dc06704720d3c1a3815502321f345284005800a593c0624005800a1a6400280c501ae021409582f70d26041c51e400580b603149ac866f00b60014014c775054628f2002c477018a00140198085054a0b84156802902ca29ac2f180ac82cb00a402d80c52dde0ab423b8005010a0a9448a8261015b31b40d4405b82ca0314042804f001a016c06b866f015a518c07b8087011a0f540028033047228d40f689af0a2e0f3c15c82fb0fb6105a056c085001a031405682ed03b902b6042804f010e023406280d700660bdc12a80ad05c221ec0f68335068d02b606280d705ee016c00280331bbe28d43068179015a54020bcc085009e0954043808d02f211140f683cf05720bec1918bf91c8d05e604282392692113c15c97410f0e553425a8534815b016c6ef860d146a0314042804f01ae0bdc12a8259010e023402080050a1e00cc24295cd0e72068405681ed075a29fc9ab409baec20d1a02dc0c5010a00cc337823900b6021402780d70d3204ac17b8255048e0034526809a80b71a4c02d4165810a00a4027410787aa19bc54a853c819b1dac1ea86b7020e204c19c894c8053031415782e107aa00cc11c834f068e04643c382a305325794302825904aa00a406640c5ac6a03140b2800d151d0596019800505c203140b2808505460234b344165889602ba062c2e1006602140b2804f136205e4062865918da1d2c10483a1068d03160bc8165010a013c9dd81b3165600cc002813905c205940578449018a02149d040c5810a093416580c518e60eec18041b3810a013c17481fc818b489c911922b018a46120bcc0850272059433782c9009e4eec4d88511045a0a94019800505c202bc23b8179035309344bc41798c0a19644bf8271032e29aa0b2c16505c200cc3378239068e05e419981550546181446c812282f30b843378239059212fc00d817927760a8c14c8605155229420bcc347010a00340ee832906c229420b2c2e1000a00cc07e8347069e055418895eb089d055611c82b307d904e634c963482475c9c15140fb95ea2b9c87481bd2285016e53e891d0a750016002805b079a001434c82250cde545a02dc58b000b00cc337800500b60b8406c89af0eea28d430680fb08960c2207dc0d72052035c1ea92f3044a0204042816f273a4db4add847707aa0eb4287815528c601040568a7f297502b66798cc516da0dc41ec405b800a0894337805b146a54b4a8b805b01ae089404282390b0e03ec2258445036a11c4a8797090a7a14d483595271662024402281ca80b7035c1ea8225010a08e481482af009e1e1c0568122800b0894337800503522a3c54e400582f219bc599805b153e00146f884950b0e53fc09c40058afa0014771405b844a0214337853502ca016c0d980d303720b0c1708354837302cc1e882b303fe2fe451a8154836708e40bc892f012a08943378df10f0e0b240dd81190ecd05e63378013008a53ec1e282c882cb089400d80d502ca2a8202dc0850a6a0894019817909f6335c1a3866f05c2016c160417982f206a617083c1290505e604285351d0a08943378a9d0896003404296c70702143404bd76503b900ce042866f0472182c4c58033001a013c04681a91bbe05e412381b301061ef43d987bf0dbe053431681cd012e5a841aa822503a61ddcabc853505660f8204bc03313160034042804f011a06a43058ddf02f206cc12380830dbe053412e8259039a18b43d98097283214d430586df04721c3c0eb84870646024204bc03313160034042804f011a06a43058ddf02f206cc12380830dbe053412e823904b20734ac1850f0f7e18b450486110eb20b2c13680750de2157c22584450e1e075c0948487064602440dc80971502568c3ea8783127220b4b6d938483732b7c1cc83910d7e06e46c641d791720d140118afe839b1efc3d99383159d06ce01995830c1619bc0d481b3029a189c3168a09010a00cc027823904b21aa4315825d02a6262c12380831bbe0b2c043808d04da11a41bb87ef0162075c0e6872d03ea0d143e78517148d07d61a084872665075e0428355044a24b41ff964313ed073611c85bb09fe28dc1a241b3848e020c0d481b32c9e0bb413f87030fe506d60438309044a07320d9c6dd0dc6178c4c58033010a013c30581a90cde377c043808d04720ea4354826b06d21fec22595532d9106a6305866f047206a438285f483531e543c6815302f300cc042800d03b900ce0bc87950f1a00cc33782390d32569c104870705dd05e64c580330c1619bc11c82e901fa4eec83e89b108ee112caa9815114a61d143a4891d010a2d3437882090c8e188c1a9875906e6295464889fb24a60eac18541518cb25cecba340338c16)) (q (ReplayFast.packedGroup 6 0x37546de831d091e2c9a02fc6050596165c2ca86590ca209b430886231cb2017c20588ab0733213c37a8e5287230b2c0018e6f1cce3a64148838d9f4a394a173c239046e007c72f82e71cb1074651895ce80070dac001866108960dac0018e6f1fd2136427384cd1fc63acc0e88fdc8717213c77a836d8c020a0c1d741d18cc20b2c21f8fd3014a23ec45b881f0b3e388c1918187009e06c413687c71de9000e16584dd09c61344001836d20c617cc7499053007a10fc81081d111f63d8445b82e1109e3c6435e8fc283a3165c05195e3116e207cae3859f03620c8c71e4003800603be22585d48007000c077838b0896177435e8845114223ec22285aa81df0b8422585e48007134427484dd000603bc1c5844b0bba1a3c29f85a703a20c8c4f88acb0cb50e2e225835887134cecae743818d9a38ba1bec52b15490dde2c9859102ee160c6ec43738b2616442ba436d89c613a4768436b9e4a15242248ff5087e3a7c815860311310da62cb85952eed0d9e0208ef886bf0b9402d435583b64b849dc8302800314b49c094e704561fbc79680012e250d4e33b827e869b258c1ef43398b02257c29a426f879209ba19bd0a5161a424a122c03f263e091210fc08512ba023c044821e865304741a5431b81ae0954a318c6905e20034af242ef8f420d6c177420b8256082a11dc259047506ce1098be6805306cc014431583660fba189c1b314ad04ce0d98132862306cc4f342ef83660bba0cdc1b3033507260d981c8861f06cc288416183660582073c1b301cd02de0d980b6861306cc24c430583660e3217fc1b30e810be60d98ace85eb06cc1cf42ed83662a4a16ec1b30d0503260d980c885b706cc1a642d98366294a08ec1b302390b5e0d98a48859b06cc51c42c583660b6a15dc1b305750b0e0d987dc858306cc47042bf83660b62000c1b300010ad60d98984856706cc20442ad83660b72153c1b309010a7e0d982fe851b06cc1bb42818366115213fc1b3082909f60d9840084f706cc1464275836609fa130c1b304f5091e0d98906841306cc1044205836608120fbc1b303ed05be0d9816e81d306cc07440a78366029a040c1b3010108f60d982ed090108eebaa867280ff06cc03f422d84b20a6a10fc1b304462392108c3cb0e120d3a0afcac31285030e42a82550f8a0a6417b815f018508362b882d6840f4dc43c2420389ba137c03041ff836618143a2873f0c8e115438389c283fb54044aa82cc83eb003407e417f88ee05fa0f7c4510dad075e09595d12842016a03cc45300f1074e044818a839b2314a8941cb84ae2aaa0dec2ad056a5be20dcc0272d3106d6044808f005906ce1ea805a835f2afc0a541a98c4629720b1c23710721ab40b18262834717fc01b4077904e207c098800f00ee02ea0d0cc2f076630320bcc0270d222bb20b2c041066e314a0aac093128d04e61ad81a281931ecc064412d8e4a0bd206ec0dd086d049e0068098800b009c0024107801a1ee207fc3d5152903469cd836a819b0b8448540cb847206ba064c7bf131102b650f954080b702b401380412c6602fc02d40c5804e031205fc0270792031202dc0ad004e02fc41780850192016c972933512463472062c00505c502fe05680270271016e0568027017e016ca368f2e80b7168405f80ad004e0104b1983cb00b502fe0568027010a03240209633018a3cbc065933500b634741df93f1017e35ba065c0ad004e0104b1983c900b7009c02d82e2818b02b4062800d05d1020e123808304f6151c43840c996ee0c1c5cf40c588321fbc056802715660104b198d210546021c046829b137e1c0c3f78085004e0014add8685128a19d424a87fb03f621d40a982e32e521ddc1a186fe817f0c1c68c40ad874a5a12019c0570da100a6349828d041202fa002c02905d20012014c0850052013c046800505c200cc337964f153e59a2014c0050cde0e9cadd40058052016c0568ddf018a0014019800d0ea6569c042866f047203244688a7d145d0326187800d0ea60794059879b0f2219bc4d795a7010a08e410889a51466233c0588517142e491a062c029010a013c064805b015a377c0028033005200343a98085018a1e3c3cc8cbf0196079439c40cb801a1d4c042866f047202c4923877d134a0e72062c0290066016c0568ddf019202340438af7026e032c058866f074e4e3c002800d0ea602141c080c505862d44242898f24dd031605680c9070208e43378033000a016c014800d1bbe021c57b8aa90ea6021407280cd058a027414d80410712146c06240cd8ed602343378239025a31a2065c66f074e08e451989b51d0625540669390819300a4050808d0896016c019866f01ee545c0429668815b00a4042804f000a00cc014869300b6034433780ad074e032404280ff044a0f3c24382fa819300343a9808529f6518c1ce823c815b016c00280d10cde0e9c9c78029006602141a78347008a3352014c029015903165a1835e815b016cb1a82390cde016c00286f3074e03e40f88aa9044a07bc0568ddf0efa569c019808513322a5412c814d15ae4e4407e8a3308965d945a88137131e0e7491240ad8cde016cad3808504720eb40148ddf0efa204c4dd8211123a03f423b88d1073a173a014c05b0cde1a4c014405b8066021433782a504720b8434c869700b603f483e93bb08ee) (q (ReplayFast.packedGroup 6 0xa5c0934007801e165c2ca8591000e36842448d86800f001c02f8eb300da01dc04a80391fd102ee2bc8d88812b112c00740778952000c2cb85930b2201dc04a8da91b16297c31981a5081a119a04ac00f000e025203bc00f000e165c2c980bb044e07540d280768177001c60e80030b2e164c2c88da91b16297c31981a5195607540f9860b016f10d445a85e1025a11d4181853d0aa60a3204ac22703aa06942cb859300ef12246c4405f8892003a026c0b70b7638c2007c00700da1984347800f089a17cc01cc1bf0b2e164c2c88c191842221c60f400f895206c4036868f0072000c0ed833f0bba17ac117810900be110c45b85ab104e207c1f280a50262003c05d807702d6013407295690cb5001e00180072b421982003c44b00da000cad08ef5012a000c30595a10076001c35d86cb053e19fc4d68fef0bea17f43088f2309dd001e04a8003000e56847f481530596000c47d88b7103e12bc7d7898b1012016a04ac5970b220104671848919b5001e00180072b423f32003c0070cc2039c31c80952b9d039eabd865b06d2025645288b100bd001e07781d1000e165c2ca80e706d210147998e23009a0a5c022809483a303bc7f780072b9d054e21f8fd281df5684001406d80060a44726806d2b4239ba036c24100da135c0778e9280db3a341488e4d0baa000c305827703a21e7c3c687a10f2a3a4c1ad84cb1d0e57f4370959109f239d418a820902a63a6472c85fb01ce01b421f8e7a83a309dc001860b052239342ea83051d32112c74984cb1d0e1b84adc95910e5639d47298e670516074213bc0030c160ad413b82911c9a000cafe85d50b220c14adc84191b2d09de15a836d0522393400195fd09ee39d42c985910ef21e7c1bb8e93064615d4702827711d10db621f85d4856b000c1488e4d0b263a1c1c68895118e3a5c1a08e628523175400182b505223a641b5c3050e920bba148c0ef1d260dac73a836d1cde1394148436d889217521b5c2b501de3a4c0018241099e13947438e6f0dc213dc9b79480856b3a340778e9309b6090612085d485230e2479c40e98cd603a213bc7f706d109062cb85911b2e12246c241c18b2616542c88df30afe37a2073c5970b2a2b1202fc44311f616aa003c8a5116210fc47d8fd2800709dc120866106d6000c073805f000e39bc0e08eb308963fa447d88b7116622bc42788cd11460a447ee84cd2f210a4615a866105223f342cb85952b9e1014201934d1fde01543088f330d96195414b8e22856b18142fb8fee8523046cac884f70522178c2f485db0be2104425d84630b5a0ad42da85328483017c1b585ff1132001c02f81c100060dac2ea8e4d0482138c2258e92848317542c882411d2616c40208cf2848317542cb85930b2a16441c6889511361fdc45088c711da108420f97910aea00242e68e870ef2102c1488e74800f017c13b800306d60904003836d070217fc1c282e71d1a3a4c1c58e990d960dcc1c6ce4b1ca50e2e2ca85910e62149446d83f2870b137470543818482001c2c985911cde3f8c7f484d911f622dc459884f11da15d43bc8ef50c020e042778fee87031b2c6ef869b1ea228b416a826d075d0db61b5827700be112c120c5d50cc214fc2ff84dd05cd017e0e0827701ce000c1b58e7b0b563f4c75d805f0896408202fc5930b221a94271889511361fdc46388ed2f2215dc80b81b100be3fec1b48e2d06460db202fc05f1e02138c3528895118e5e4480b889f109e1de401e85ab0522001c80e8381204e1b2c31086551bbe09b41208f568523564427b85e3091628d20e0c27701ce000c1b585930b220e2c0e082911fa613a41c643818b2a16441c0429186d6000c073827703820e642fc838b05220e6c1cc85f903820a441c8838a858f164c2c8977e83830e2c2cb85930b2239bc73d84e908960fec74988951136040c45088ed084e108420f85771cbe027432e81c1058e39ac1c2839720b6398a1ccc38b073e0e647378e7b1d32181436583a482e305c446f8526874b112c1fd8e9306e7225444d88a111da109c1b98e5f0ef2377a1ccc39f0b2616441cc8fd3071b112c1fd9021071a226a1cfc4e90737139c2258fe887330e442ff82e68723164c2c8844b11f65d4c7f4438d837e57021c5c5d50b5619842ff829189d20b9a13bc0e706d6112430685d50b5609dc22685f284ef164c2c888fb116623b4ac2868f09ce5dfa073c00306d610fc2ea80e708861982073c0e70c7209dc352889f109e13bc2ee40e78cda164c1488775088a015c2f980e700821a942718895118e5e442d3855319e10a463bc805f04ef11142f9405f8b26164435284e32de5000e00184490596175422185ab09da196c05288fb2632167a001c00300be19842f382910c7218141c5869104da09dc4bf85ee8523017c00186610bce0a441c5c2cb1f4a1772173c8fb115a3cda02fc05f06d60b9c7c682cb087e3f4c47d838b116d0b9e02f800305960b9c1b5436d8b2a16442ff803d07f2225444d88a111be23ec7ca901d0e6a1492173c5ff007a10fc1fc8895114223ec7ca803d0bfe10fc1fc8895113e228442788fb06da3c0202fc2cb1cde0e44365805f0cda19bc5168e7b1cbe09b42138399116d017e00183910d9639bc165805f162e09b41c6405f80060e44365860505ce39bc73a88c300be0fd42cb85950a56) (ReplayFast.packedGroup 6 0x26e02b804f0542026c51240ad808227f204dc057009e0a8431187ed0282052441f80ad04ca098c1c3975b05b2026c79483c904fa0d1a04dc07f0192026a056c14900ae013c150862302821fb4324802712ba1c7c0a9849d02c21ab409f8a8d014e0af409980ad0295058602b8027009e0a8438f8ad502a705240a0862300ae29b41e482670352006c78e414b9f7214d203bc6092b0a052c3f680768297015c49880930c12015c9ea95410a7102ee002942080cb061c031806505d901de04980770e860d2c14082c4812f0d4c46c4083810a123404b4001891a00940068027053209449ae80bb001a4eec0128027053219640cb825101ae0bc4152849503ca11dc09581bd018a0eb40428b4d05321edc34e87c504921d4428780830fca16bc478887d29760c2c08f8d41000259dc1ab8bd2823f2d641b88c7481072d345ed89e9194e398464240258256003411b811f0296125483e82550f6e02140418b4d0176009c0f2844908ee187434e87c50c620b2c3028b37089610fc3a886350552143c01295a32c3625ea08fc48d004e187408f4083801a009c22484950c3a08949ae848d20521f2c0fd857b0386020a0a5c027194502ee334800d004e1efc3db80bb27a624ac30e896082873074a8a85870671045e4488116827f097c438413786be0c7a098c2dd069504b612a805a80671fc4019412784ae016a05dc6070412195205bc3630535025604a80b7079a02ea087c10b048902de02780b70d3205dc5f586f2812b02dc3d0879f25ba049c09687c5261202544ae80b70f3e1e8430581db25c24b7409383410d320524098810f06ca19b412d880c82631e343ca895d02620584105413185360a8c0338a62825b02dc38280b70f1a1e5405382810c1602544ae85f5118a5812093c0b70f421e7c0ed8341016e182c3d0878d0f2a1a6404a895d2a3a2b7409380a70e0a218a093c66f0c161f1436e823b029900060009572822f00043d840b78d32025405b868d2a0903be11181d5183a07ec10f93bc816f02dc2c583cd033a04dca62819f012a25741a78347123605040a4876505ee4c2451f87a704b2095c0f687e9137a176c8b5953481d30724a7740e780ca53ba070c6810d1a188418440dd85d60ab205bc699079a5a5c02786f3016e02544ae8177069a14f205bc3cd2d2e013c05b87e9079a0d1c15086230d86081434340b7879a02dc05dc14506e902de302809512ba013c3798271145a2c5c2c583cd02ee0cc429a87e727de0d5204ac3cd044a0d6c2c592dd03b20714814407d837211ea03bc749012501b6020859e80bf181c13a85f4807b181c31087490ca200e602b858e800f26e441a4003918a181cba380e90be9000602f8001000e0254001803909be135c768403980da00e447d88a1112a1c4c00340398006143c04a8001000e01b42c9859120423aec01e81bf0aee23b444d84ac80070254000803900da001c00185930b2201dc8108ebb203a06fc272857711da226c79c836b204d01de04a803900da000c47d88b311da01dc03e836b000e01b417385fb000241cc1638ed680fb01b447d88a1112a0004003807d016e3b5c2fd8898816f00e41b5800280fb025401c80070006139403e836b20e501f600385fb1bd901de000800700da418c76584e5058d00f600080071d76137c80e40018006017c0008077007a1b849d380ef007212344ae80b701ce1644305844b068622d4a1380bb03f606b423a840f180e250403e40bb800600f4073807700be00e4225942701de12344ae86e10c1622d41a18001274e02dc08d859108ce103423a80dd03e607dc05d40b782361b842c081a501c2182c1a1846725c24b7420680b681df039c001803d0dc24e9c03b800100be04a437887ad0b2e078c2c88dc11b9e0254a1383411ae64cc46aa80ef185a05145d3837107661a9a077c1e30f52198a073c003007a1b849d380770002165c2c887690c160d0c3ca868106b60aec45a8d8a81c30afc0a180e0807b04a402f800100ee00f45fc80030b22025476f85550aae2a1c3d987bf022e0be459783430296011405dcc0700f902562258038807b2fe400186f10f5a07a40f187a90b2a16446e98d7b012a07042c0803c812b2fe42c885951af6000c37887ad03d2078c3d48edf150e37cc01ec03d187901de46480018006165c2c98595012a08ac05d80012af2371c296815d1ec64e04392906b032100060018095017608ac03b86e1274e14b40ae80010a0227540c8906b1e1101de02f8095017604a42bc8bf92e5e3b7c2aa80770f7a14b49c040bb891200e2000c71d0001025601c85970b26122405d8003068600e424485970b26362402f8039092a25742448597284e3b8c24388dd027e01f40c680950d32068203ec00700da3ed47c38eef1c3e23ec144807d116d02560c68699145101de00186f10f5a165c0f481e30f5216546de8c291b9600f46b8405f887e00e201ec3b5288500e6036800300721a3c1a18359000e094c2ee4039800600e42d386e1000e01b42ca859100be18e401e84452c0616ac395874911f614fc2f388b309be05c201ec06d000e00f42c985910be613940df857711da571202fc00700da164c2c885fb00be17cc27281bf08d63cda02fc0070bf601b422288990b5500e6036800709a612ac46588b111d6164c2c888fb0b561114bbf85f2801f)))) (q (q (ReplayFast.packedGroup 6 0xe442c8559055100e6030809f0ab200e4154803f2325027e2c6855d085210f4220956b07cd00e62ac82a92326562c92c400f80b6188c0078607007202760498654801f002c303820110e617a4311823712c20432005c00f0c4601bc005805704d20d84004809c801f024c005c009018201bc007800b013e04f2005c0bd0016003c06480090402225c0fc81f102ce0b04984895b0fce01bc311834f0172249c1c18c1d0d56111c23840bd817a07c4064800b001e225c14b8009040207e404f82c126124eec05c81e715e1032600580c10c4619443ab80412cad02f600580c10179003e060800f03e2032410080f902850326303802f8c460432005c07f0c4600e4004809f0c4600bc064847300720024037820103e20d2c1a7811d067603bc012800a8193188c01c8009040207c411b874b025602b404f8130805f188ca8a802f03fa4b440658009040207c41a582fb06c20474064833b04fe11ca065c6230071027e1b0834a805f188c00481f103f200bc1308361013b00e41a5402f84020362004c009005e00de348807e805f00243118c6c8013010414b826d2b5e0cdc14b802f04da188c01c95152b5e0274004918900aa461c2ff896d218d002614b802f04da188c01c95152b5e02740208601013e281c004805521c600dc916409fab5e03ac51590e0813b01048cb90af247e053cb689494805f00bcad78297022a0304037820103e207e4311809d025a0bfc0b484eb0082015c136963f2e8e16ec4a686e1232e42bcb6890ed0b8a48fa04ec26d0c4604fcb9c9197247221aca33402f825a01bc08a80c102d207e40f8829705fe56bc11b809d005a032c136809f005e1bc402080570c460334b9c886b02a61b540a3872b2e8d054e8c794672461051e4bb934f230d033614b820100ae188cb1f9747129a03342dd86ed068d032e378829700ae08040f881f90c4604b417f9747112e4c2204ed5af052e09b4060809c813f431c87089d121cd0276020809f013a010406587c70362121a065c0412126461c07581a281830304311883d03f207c414b815b05fe015c100812b01964c22077c34b08e60c4c17d820a81b304ac98440c18c4620f40fc81f1052e056c17f8057040208dc060860710e617a44b086508183054c311883d03f207c414b815b05fe055c0608181112e051c0af40c182ba188c41e8153046e07e40f8829702b60bfc326805702ae02140c7850f0a621d2c06084490886113434c82df14ca03bc31a956b133a12ec0ef40c183f207c40ad82ff031e14c4030820110e617a4042867904225abc1a7969b040a036402594ad0d6e24240608a790936111430990e482a7188c41e814b80ae5d1a0a4c4732ca9050e09582a7041504fe303805700de188c328958f2e724c9409f4141897a5504ada413f9e6208f441a4137937a0752099c3010a0e2862086c65700ae194207dc06b172102b63b9827e813709b403f4099a9820a6203bc04106490186030913d0892026404d908c80c342fc03080992119018689180ad228a01d403b9137050a03ec3008061088644ec36b845108a644e4310976500720a6404985a481f70a1403b91370dfa1d82056c077015a44da06ec1f515d901de0208099211a01dc07d40a78146180c16a85428137026c891409981320104086807e814b1e54053409981ba00341658691021a5c3404c8b170cb20c340528b0102665404071824a8267126cab5913c814b0034165810d01321a4432c830d014a2a2c89e40a58892029206ed145026e03740999136826f0a1c8914133808203ea086c26d01ba44dc07dcb0d22450296225843f2276448c02090bf014a450c89b86030dea3e940c28845108e135c26588f501f615a445087f9228244fc30587a12b92109418295b9225e17348a2872b05c238046ef40dd889255ec06e908d008e043413682d11ad904360869145227a1afc02090bf01e205e458d410da28a039400290bf225e541c89140dda28a44f4056c0f305261afc0208443217e44ec052859f102e219c09b409b80822abc89b403980720d2203fc165004e28f203bc285051e448a00cc691003101ae1bf960c803329ec035802712ba00642f185e90bb6168a00cc965004e2574035801900fe01dc2258c1d013609740cb409b80fe009c4ae806b00321b1404a87ed12ca1c6c22581db075a3ee411885e1014e1d642eb854f0de205542878477150225ec57c87d7040d01fe0358077004e0a6c23f82a280ef1a440358027049a379a035c05700d601dc1e489310136013c1508623004e2574510868a80ef01ac02b80ac80d7015c02782a10c46009c4ae806b093a1d0c03f864900ae013c150802712ba01dc41c832f02c501de02b804f0542188c32487ed07ee015c013806b093a026c02782a10c46050c127406b821a026c02b804f00ee0a8431181330d8604fc12f806b055e012c06e406b8fda1c7c324862300ae4c241fb806a827f1c7c02b813f035104363248057009e0a84013895d03e20434099824f0c3204fe32487ed0c460fda099c6490fda026c02b804f0542188c013895d04ca098c1c382b107920b6c2fa410d80ae013c1508623004e257424e8743026601fe1328263070e5d6c03f810d29e504ce02b8027093a089c0f8804f0542093c29a832f0c921fb43118057004e257441c8917046a24ec33b8aa712bd) (q (ReplayFast.packedGroup 6 0x176015809e809f05640e940118022072a024c0410fa500e601a83668057024c090401b8126022a009c187002603a401c40138036004c095802a8027061cb03806703ba004c022c74900ea0bbc4ea4013808a581c0338025030e077402b8605020e18c4032806922d6039c00d866f054a257427683470642013c3a588d90c8e012437586ed06661a5434e83030592536c46e80b90a6a220c113847702de065402e80132b4501761ec972080272a0400987d50ebe1b044408394809f1814012805700c619bc0c38b9505920bd41d0827b0b7214f2024c0ad0a2a09fa00dc01b007301140c381ae8037061ca778095030e0094033801b03ba015c038401b80ce01a400d895d008a061c01c853d0a6a02441d18141068d00e603196671f72082a015c1872c0e45ac16994fa804b01fc0278691010a21a2010c7030e1621ca00bcc4906fe2d3a009cb8b06e234e2005c011002e004c4de8a0d01820114094800b004e03149dd833d068600841368e41019a093c32c4021818a0f2c1df83ad01fa11dc9dd802700420094180813b03320ba44fd8a190fca04ca012c2990546188c135824f2e8d008606283cb077e03f49dd8a9b004200ac14c82a3004a02ea015c0d701fa00acba8800105ed00ae07e847701b2544ca1082a512f10086127933106361594053400b808a033c0058869025a0a62005c0c100220114067802b176e008401c8a650016112c855400b809201140608011019e03740158bb7004200e452c80cd002e004c4de972109c6135cb68800b0e120d0c3a48a1305461dea01cc0c10022011406780dd005603b40668bb70042005c00989bd141a012402e803901a203cc02080ef021903460088017002626f402080490e120d0c4c987e08073157c15884130e3a034401c850f01f21c243a482a311fd00e601c843b132230844a48573165103e6158850f09ee0f6407c405d8182004402280cf00562edc0108017002626f4094805c81a3005c00887ef01a20df4206896080bb2c44568805d163503e6377899d05320a8c32680fe81db004402280cd0182033c0158bb70042005c00989bd141a010402482e310120d0c1e580ed01e603e4086d187245a42940a7949481f35c8455e8ad1163e13743d540cd84da0332079c041232e42bc91f814f050a5252077c4e3162903b653296d1089642ac52c84e32e4100860088045019e030406e8017002626f45068901025203b41ed8021062e0c7463e89250546191c32680ef01e60dc460286631ad103ce5a78663179900861ed8901134e03cc0108ab10546191c32680ef0cc62b1a079c90106e20dec56c8acd0546191c32680ef0cc62c3a077c3cb0e12003c3ff40ed93c20c744d440e186de047a06ec0cf008a21a40a882a281b314842a040cf8d220302066ca231c8100ae01582a30532188c13540cb808206aa060c0c10193024c02d40c180fe011415180572ba102f614c82a30c46052a021c057006d00ee05e80430076440205eca85235102e66df88dd106102c605d826a814f234429d800a814b009c0498216814733a41068ce2813f0104a168b6e812704ac05d4079816255aa03bc617094d01d6303810c80df1884a8a40618f1a029202cc371160d00a6302810c801f1e9434686810d320d6c3cc878f001e08240958308801f1a643d2835b0f321a04349878f001e16143cf8a410a6604ac15d400f8f4a112c2c2868d0d261a0434c8061001e0d6c3cc878f0f3e00a402c807712ea326a030c7990f3e02140308585089607d44d140618f4a009c1ad87990f1e1e7c03080290ea5018634086930d32003c3d2835b059a1b6c0428a16801f1a640074047963a0c746db400f8f3e1e6402386810f4a0d6c349854f0b0a0184042800e80c31a34ae8400f8a7a32fc00740478f321e3c1048605021a1e941ad896305ad003e00784490073002c03f826d1341003e007924701e2439a007c00f24aa491c01c800b808e002c9194047801e208c8c882cb1619002e00590a9008e1d5c436400f801642a4007957b246500c6b89956a801f002c8548757001e0a5c049897e801f01041f8865e801746448738075065609e400791f70016491c2248c0b2465002e03a800b24aa00c40498c6d0532003c8fb82792322439c053923300c248f4221976503de4902030c00f23ee464487380a7246601d419580790e2100c6873800f23ee028c03a827900824644018800b24aa188431191e723b637ac469400f80164954049807502a2001400592550126003c3238868801f19bc11c9191001e18044b09256801f01d40059255001e0b8419580412322439c0188367109a212c40e890f0eae0534369872b244a464416c92570df21e043679253088a4902007c0750656002c92a8041001e112406e400f8016495403a86f300ae04ac495832b04da01048c890e70eae48cc3019495264648f40708ddf23ed002e007800b248e03cc01cc041019e09ca007d0e70016491c07680750d2205fa005c4490c6201d40d3863100ea0a54165864a801307c4007800904020ca403780c1001600e4030800f00120522037c361001e00241a5406180de188c02b8269126a024a01cc00b0d221cac007800b05960024060806f040207c40fc8623046e0d2c1a78361023a1f3c1e483bf07965d441ee82c12caa5bbc27595b50c9a1b4c375837d013e) (ReplayFast.packedGroup 6 0x1c14c81270003032400d80070546000414c86470161006e0038299054619342248495004e1c7c12d93bb049e241483e801b056e10cc0124029804e5592010c00720520354069907d044a00a40178085012a010401981370abe066c1e083ad092a16040be802b092a11dc05280210436064ca1b875f19a500ce49589c6805f026c014c00704dd00962bd80b4803721c4019804a80330dc468b40138c1200ba001c0030036009431080130c0a0272009c05b0026006c40482af0826000c012803d09ee4a1400c878b081e0d448d4928d0036000c0f590b3008200d4142860125b221140818029245e00cc8a7808b125100ce00588be80534a3436a921902260c9a00cc01b00b6000c0128e79162d000e917801b004a01a402d8013007e4edc15782b108e21adc00d8025006642cc01d91a9000600e442288c70c4200644ae84eb00524a340218073008a046408d9219250a563426684452511011601d805b002600fc9db82af0036010c0398105004a46a4310801912ba1adc1588029251a00cc1368041229e022c49485cb250a0f1c03a40438036009402d80330016012a01fc01b2eca00ee00d802500b60a64019c1252759009600d8013004a48bc40482e107ae4972012c01b004a0a6c79880132982059c12e801912ba125a012d28b003601040f594e92166478c91791a902ea014a00dc05b003646a4917828322020064012829d21650096012801b803646a491782830076440493a8019008200cc945817528c606dc42387f91dda0c74429403385060b9400c804100064b64422884d25ea204476d91e3052e0954859805501d601ec0b58ab8803746a49178283007649d4020872b003646a4917803b22020064019804310d100ce14182e50082000c96c884525ea3b6c8f18297006642ca001c601000500ce141804100aa03aca30401ba4ea01dc945401981fa003405791a904da4a2c00980c52202039417095072401004e019804d0066006c00c804500fe0a8c917928b00264a1c39b8c9a8067006c00c804500fe0a8c0958041004e00cc009806080370064022807f05460124136804100361cac8d4928b24ea185c31e401b8016019c11b812b0c5a530483589b5023604645978537012653ba00cc04100322f9c02280490256453c01f804f1c0e0174097801b15e1013e020914f245e01fc5a18255287204bc539403f807e0214ae8403f808a01fc945922f2352453c35188470ff20064136812b00821aec01986d12e0a1fa401f804f05fa18fa030c51d250d013e3058840807f05ac945922f2352453c351884d104a2114463803f0da6013c942810b018e172c943856d0a664a242758e510b19013e37086ed06950066022922f008206c4030801902d605148a791a902ea013c0878245250a04243769218809f01fc022922f00c200640a28223009e453c0b5812b2e0a009c04a81b1009208dc02082a3235205d4047810f048a24bc9428105036a11a49d182fd048e036c5754061aba2013600281d6808b01fc024862300ae08dc022804d15d2113a026c07f00ae04ac3408308808b0114900807f009246a4917829721660184426881d088a49f488080a900d90116022807f00ae18146ef800f1395011603f8049235248bc14b90b300c2188c02b82370256010412a804d008a181433782b316850186121800380064a32022c12b24020134024807f052e42cc022927500aa0f8c8d48035245e015c422805d0116002c546810504664402026c16b009201fc14b90b3008a49d402a91a9026a4402022c04900fe095c14b8237025601340f9930900c2286c15c8a0d05f601140c74061809201fc12a8093052e42cc9178041220203ac541404d809201fc12b8297216648bc02b8237009a01c4037928702e60184095930908e202cc02e82c30016063a038c04d009201fc12b8297245e015c11b808100c2535c2e4800b0116062c02e4061aeca0122026c04900fe095c071939a809301fc095804d00c20bcc17b81f30402037c05594db05ca0edc4ae91a923c609b49178299275a49d476d885725ea21bc4228049229e002c04c89412432260c942406180fe01341db807f00ae5412026c29b00fd008601380930195001e04280f5001a0284003800500420324046850f1f361d4cadd843f0d0a1a5c4688a7d1512020c4c74021800a001c07a800d0042544c984805a8043032424a8005014211dc0428699017e03141df83ad0d2e1a140108b9d168e2e8c10a8b8a80430084a5d839d2986016a010cdb326c21acc05389031a95001e0508087011a03d407b800d000a001c0f287a10f2a04e40308021016e0b72010c0f7000e0254050808d01ea0214188970e800f001401080a1001a3e6c14d809f017e031419f8007000a182c0508087011a09b4006808501ca11a44ea844b2b721b7424a843f0ab6459c02688d1055201c204fc0271c55008605080f500b600840494099823222fc1878aaa80eb3c4403a928d09c2453a048c21d04422bca045d0b302da453a032c7090e1a01940e781dd024501d61018f1080e34b2c8e2920b2235017e0a28223009e254c04781ba8053017c3a280748007019402b80710006191c4ea400380521c0c001407192ba0034495406988ca0262032c05705de1a643d0835b03fd014e145803503c2014c11f884506f23992031c37f1b6d))) (q (ReplayFast.packedGroup 5 0x44155800500120ac4005808f2da6012caf28299031e188c009874b012e081433c40118792017a004c05b10d257440088699163e25745db8b11000a0abc50680090059001602d88692ba22edc5888699163e0ecc3af80c3160e2c6c3f1801b276e2c4c34f8005008e214c38a81172a450016002830d1eea2c62004c0c312ba0a94158839310fa2224ae188530012007414d825905d619e44b0811d03121d4a00ec64711b20cd433c4009854619340044011803a02240af95e50021006e110821904262c64006972f15a100662b99720802f57441df805b06ba574200ac31d1add001e346805b0d5a015c4c3804100b6015ca3180150d2233a43ec8be7059e06cc576895d0d1219f400b85e30b46001c23b807d01e250a40c14015802a016c502801780ae08b44b24015808200543488ce319d23334048875f0766265466e401580b6010423b869129ae01f2003c101000d00365cf831d1579002601180150f5e4ef40ab972d10e5001623b80308007000407e8001000a13b40014005801202140bd80090596003400083f102ea039458690cb022200148c04009800203f2003c0a317cd000600386990001001e012807e800300e41d68021010a12540648009005211dc00b8033077e000400380191eea0c1c11494bb132e0c6c5ff940f168100660428477192a503c7ba8b3c801300041d68033005211dc042801900122d8a00cc0010055001e0428019000e360ca078b9280332d64004d40f1929001e0428007182e083407d831b1a35001e042940f168a0834035831b060e2dd2000c08501920efc00b8029000e11dc0048019041a0c1c7ba801f00360a640008b7506e2343a00fc477019200a40048019010a3dd400b8307003e08341df80330892001c63280e12776093cafb832d067e00ba00cc02100662f5c00b8021000e0a640008bf68013005c0198021000e00245ef829900020c1c6004009875a005c0648007010a002401a801b05320c1c000801916f5000612b8000806b03241df8029006602145b18c8927e2327a017c33d009607344ee4009806600a4010849508ee52eca0e89fb0a1e1254003808505460a640288009152d005e01980290192008423b8027192600e41d683bf002e006c01a802f1b7100d60138c22805f0214013820d1eea278200bc08508ee009c0178017006a3dd40428027171e503c6c04035810a009c5e6940f1bf900be23b802f2976503c01a4039818a0322019c319004200cc0144035892a11dc0428229041a36ea019c477010a009c6dc8c23173e0dec106402f810a009c5a7820d179900a6012849519220c640144025804a00ae00380bc804b) (q (ReplayFast.packedGroup 3 0x518ca9c88d88027010450984ed0fc1003e00280f1002e005418e80091b725744434805b291e36c400c875f0fb2003c17087332986568c1868bc4801f0b8c1528ae280170ecc1d88db9012a308a002d5d100b600145db8b1080131a64ae84005800a5744434805b00122c7c1e5800f00ca0d1c1a7819d0232002c0af400980120aac58d87e3000a003410797208013001400695d110d209b402d8041012a0f2458f8bb716220ecc34b841b001221ccac2953900b21f82004c095163e0ecc3af95d1079200140068b1b0fc6006c434805b07d20d1437883210f0a1a9c499837110fa2c1c0e3838e800b21a4ae8805b12ba) (ReplayFast.packedGroup 2 0x50072001402d809305c2001402d809301ae4edcadd80030002009c03c80fc800b00140038036800b002c155800f000a0c740048db9002e00543ec821d00325112005c005002e005418e800b2ba221a4136805b12ba0f240089667001a0ac400995a300c6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37867 : (runProg 6 (evenMask 217) (s37867,get4 s37867 0) p37867).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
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
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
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
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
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
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z763 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z766 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z767 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z786 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z789 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z793 := (m.upC 15 1 [14, 7, 47] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z939 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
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
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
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
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1321 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1324 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1333 := (m.upC 25 1 [29, 9, 57] (by decide))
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
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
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
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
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
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1964 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1983 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2040 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2060 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2066 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2090 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2096 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2104 := (m.lowC 40 0 [41, 42, 44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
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
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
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
  have Z2369 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2476 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2520 := (m.upC 48 0 [52, 16] (by decide))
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
  have Z2543 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2549 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2550 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2569 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2572 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2575 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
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
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2669 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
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
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2717 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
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
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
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
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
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
  have Z2976 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2987 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 0 [57, 63, 51] (by decide))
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
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3189 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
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
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3934 := (m.poolC true [35] [16, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 44] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4297 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4684 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [44, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4700 := (m.poolC true [44, 55] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 44, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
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
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [22, 26, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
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
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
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
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5915 := (m.poolC false [33] [30, 46] 1 0 (by decide))
  have Z5943 := (m.poolC false [51] [30, 46] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [30] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [46] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [30] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 9] [46] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 17] [30] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 20] [30] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 24] [30] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 27] [30] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5987 := (m.poolC false [3, 29] [46] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [30] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [46] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [30] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 36] [46] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 39] [30] 1 0 (by decide))
  have Z6003 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 40] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 43] [30] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 43] [46] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 43] [46] 0 1 (by decide))
  have Z6015 := (m.poolC false [3, 45] [46] 0 0 (by decide))
  have Z6016 := (m.poolC false [3, 45] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 51] [30] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 51] [46] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 57] [30] 1 0 (by decide))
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
  have Z6051 := (m.poolC false [5, 24] [46] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 27] [30] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 27] [46] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6059 := (m.poolC false [5, 29] [46] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [30] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [46] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [30] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [46] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [30] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [46] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 39] [30] 1 0 (by decide))
  have Z6075 := (m.poolC false [5, 39] [46] 0 0 (by decide))
  have Z6076 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 40] [30] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 40] [46] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 43] [30] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 43] [46] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 45] [30] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 45] [46] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 45] [46] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 51] [30] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 51] [46] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 57] [30] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 57] [46] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6131 := (m.poolC false [9, 33] [46] 0 0 (by decide))
  have Z6132 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 34] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6139 := (m.poolC false [9, 36] [46] 0 0 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 39] [30] 1 0 (by decide))
  have Z6143 := (m.poolC false [9, 39] [46] 0 0 (by decide))
  have Z6144 := (m.poolC false [9, 39] [46] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 40] [30] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6151 := (m.poolC false [9, 43] [46] 0 0 (by decide))
  have Z6152 := (m.poolC false [9, 43] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6155 := (m.poolC false [9, 45] [46] 0 0 (by decide))
  have Z6156 := (m.poolC false [9, 45] [46] 0 1 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6159 := (m.poolC false [9, 51] [46] 0 0 (by decide))
  have Z6160 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [17, 18] [30] 1 0 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [17, 24] [30] 1 0 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [17, 27] [30] 1 0 (by decide))
  have Z6188 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6191 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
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
  have Z6207 := (m.poolC false [17, 39] [46] 0 0 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6210 := (m.poolC false [17, 40] [30] 1 0 (by decide))
  have Z6211 := (m.poolC false [17, 40] [46] 0 0 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6214 := (m.poolC false [17, 43] [30] 1 0 (by decide))
  have Z6215 := (m.poolC false [17, 43] [46] 0 0 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6219 := (m.poolC false [17, 45] [46] 0 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6222 := (m.poolC false [17, 51] [30] 1 0 (by decide))
  have Z6223 := (m.poolC false [17, 51] [46] 0 0 (by decide))
  have Z6224 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6231 := (m.poolC false [17, 57] [46] 0 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [18, 20] [30] 1 0 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [18, 27] [30] 1 0 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [18, 33] [30] 1 0 (by decide))
  have Z6255 := (m.poolC false [18, 33] [46] 0 0 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [18, 36] [30] 1 0 (by decide))
  have Z6264 := (m.poolC false [18, 36] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [18, 39] [30] 1 0 (by decide))
  have Z6267 := (m.poolC false [18, 39] [46] 0 0 (by decide))
  have Z6272 := (m.poolC false [18, 40] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [18, 45] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [20, 27] [30] 1 0 (by decide))
  have Z6310 := (m.poolC false [20, 33] [30] 1 0 (by decide))
  have Z6311 := (m.poolC false [20, 33] [46] 0 0 (by decide))
  have Z6312 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [20, 34] [30] 1 0 (by decide))
  have Z6319 := (m.poolC false [20, 36] [46] 0 0 (by decide))
  have Z6322 := (m.poolC false [20, 39] [30] 1 0 (by decide))
  have Z6323 := (m.poolC false [20, 39] [46] 0 0 (by decide))
  have Z6328 := (m.poolC false [20, 40] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [20, 43] [30] 1 0 (by decide))
  have Z6335 := (m.poolC false [20, 45] [46] 0 0 (by decide))
  have Z6336 := (m.poolC false [20, 45] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [20, 51] [30] 1 0 (by decide))
  have Z6340 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6408 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [24, 34] [30] 1 0 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [24, 39] [30] 1 0 (by decide))
  have Z6423 := (m.poolC false [24, 39] [46] 0 0 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [24, 43] [30] 1 0 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6451 := (m.poolC false [27, 29] [46] 0 0 (by decide))
  have Z6452 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [27, 33] [30] 1 0 (by decide))
  have Z6455 := (m.poolC false [27, 33] [46] 0 0 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [27, 34] [30] 1 0 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6463 := (m.poolC false [27, 36] [46] 0 0 (by decide))
  have Z6464 := (m.poolC false [27, 36] [46] 0 1 (by decide))
  have Z6467 := (m.poolC false [27, 39] [46] 0 0 (by decide))
  have Z6470 := (m.poolC false [27, 40] [30] 1 0 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [27, 43] [30] 1 0 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [27, 45] [30] 1 0 (by decide))
  have Z6482 := (m.poolC false [27, 51] [30] 1 0 (by decide))
  have Z6484 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [30] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [46] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [29, 34] [46] 0 1 (by decide))
  have Z6503 := (m.poolC false [29, 36] [46] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 36] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [29, 39] [30] 1 0 (by decide))
  have Z6507 := (m.poolC false [29, 39] [46] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 40] [46] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 43] [30] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6519 := (m.poolC false [29, 45] [46] 0 0 (by decide))
  have Z6520 := (m.poolC false [29, 45] [46] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 51] [30] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [30] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [46] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [30] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [46] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [33, 39] [30] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 39] [46] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6547 := (m.poolC false [33, 40] [46] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 43] [30] 1 0 (by decide))
  have Z6551 := (m.poolC false [33, 43] [46] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [33, 45] [30] 1 0 (by decide))
  have Z6555 := (m.poolC false [33, 45] [46] 0 0 (by decide))
  have Z6556 := (m.poolC false [33, 45] [46] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 51] [30] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 51] [46] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 57] [30] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 57] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 36] [30] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 39] [30] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 39] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 40] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 43] [46] 0 1 (by decide))
  have Z6587 := (m.poolC false [34, 45] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 45] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 51] [30] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 51] [46] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 51] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 39] [30] 1 0 (by decide))
  have Z6603 := (m.poolC false [36, 39] [46] 0 0 (by decide))
  have Z6607 := (m.poolC false [36, 40] [46] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 43] [30] 1 0 (by decide))
  have Z6611 := (m.poolC false [36, 43] [46] 0 0 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6615 := (m.poolC false [36, 45] [46] 0 0 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 51] [30] 1 0 (by decide))
  have Z6619 := (m.poolC false [36, 51] [46] 0 0 (by decide))
  have Z6620 := (m.poolC false [36, 51] [46] 0 1 (by decide))
  have Z6627 := (m.poolC false [36, 57] [46] 0 0 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [39, 40] [30] 1 0 (by decide))
  have Z6631 := (m.poolC false [39, 40] [46] 0 0 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6634 := (m.poolC false [39, 43] [30] 1 0 (by decide))
  have Z6635 := (m.poolC false [39, 43] [46] 0 0 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [39, 45] [30] 1 0 (by decide))
  have Z6639 := (m.poolC false [39, 45] [46] 0 0 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6642 := (m.poolC false [39, 51] [30] 1 0 (by decide))
  have Z6643 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6644 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6651 := (m.poolC false [39, 57] [46] 0 0 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [40, 43] [30] 1 0 (by decide))
  have Z6655 := (m.poolC false [40, 43] [46] 0 0 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6658 := (m.poolC false [40, 45] [30] 1 0 (by decide))
  have Z6659 := (m.poolC false [40, 45] [46] 0 0 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6662 := (m.poolC false [40, 51] [30] 1 0 (by decide))
  have Z6663 := (m.poolC false [40, 51] [46] 0 0 (by decide))
  have Z6664 := (m.poolC false [40, 51] [46] 0 1 (by decide))
  have Z6670 := (m.poolC false [40, 57] [30] 1 0 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [43, 45] [30] 1 0 (by decide))
  have Z6675 := (m.poolC false [43, 45] [46] 0 0 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [43, 51] [30] 1 0 (by decide))
  have Z6679 := (m.poolC false [43, 51] [46] 0 0 (by decide))
  have Z6680 := (m.poolC false [43, 51] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [43, 57] [30] 1 0 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [45, 51] [30] 1 0 (by decide))
  have Z6691 := (m.poolC false [45, 51] [46] 0 0 (by decide))
  have Z6692 := (m.poolC false [45, 51] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [51, 57] [30] 1 0 (by decide))
  have Z6708 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 27, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 27, 45] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 39, 40] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 40, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 40, 45] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 27, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 27, 45] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 39, 40] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [17, 27, 40] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [17, 27, 45] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [17, 29, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [18, 20, 45] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [18, 29, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [18, 39, 45] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [18, 40, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [18, 43, 57] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [20, 24, 45] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [20, 27, 45] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [20, 29, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [20, 43, 45] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [24, 29, 40] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [27, 29, 43] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [27, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [27, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [27, 33, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [27, 39, 40] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [27, 39, 45] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [27, 40, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [27, 40, 45] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [27, 43, 45] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 36, 57] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 39, 43] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 39, 40] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 40, 45] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 45, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [39, 40, 43] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [39, 40, 45] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [39, 40, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [40, 43, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  intro h24 h32 h36 h70 h82 h88 h90 h92 h96 h100 h102 h106 h118
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u15 := Z724
  have u79 := Z725
  have u26 := (R u90 Z1288 90)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u54 := (R u118 Z2753 118)
  have u63 := Z3230
  have u127 := Z3231
  have u31 := (R u63 (R u32 (R u15 Z1563 15) 32) 63)
  have good : Claims4 f s37867 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3326,Z6576,(R u1 Z3 1)⟩,⟨(R u79 Z751 79),Z4304,Z7446,(R u79 Z751 79)⟩,⟨Z1783,Z5101,Z1783,Z1783⟩,⟨(R u49 Z2550 49),Z5943,(R u49 Z2550 49),(R u49 Z2550 49)⟩⟩,⟨⟨(R Z165 u36 36),Z3594,(R Z6716 u70 70),(R Z165 u36 36)⟩,⟨Z980,(R Z4662 u106 106),Z7744,Z980⟩,⟨(R (R Z2051 u36 36) u38 38),Z5246,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u118 (R u102 Z2787 102) 118),(R Z6075 u70 70),(R u118 (R u102 Z2787 102) 118),(R u118 (R u102 Z2787 102) 118)⟩⟩,⟨⟨(R Z404 u88 88),Z3773,(R Z6994 u70 70),(R Z404 u88 88)⟩,⟨(R u32 (R u24 Z1187 24) 32),Z4810,(R u32 (R u24 Z1187 24) 32),(R u32 (R u24 Z1187 24) 32)⟩,⟨Z2229,Z5411,Z2229,Z2229⟩,⟨Z2992,(R Z6203 u82 82),Z2992,Z2992⟩⟩,⟨⟨Z595,Z4048,(R Z7195 u82 82),Z595⟩,⟨Z1414,(R Z4984 u106 106),Z1414,Z1414⟩,⟨(R u102 Z2383 102),Z5705,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3196,Z6436,Z3196,Z3196⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3413,Z6615,(R u65 Z27 65)⟩,⟨(R u32 (R u15 Z768 15) 32),(R (R Z4430 u36 36) u100 100),Z7622,(R u32 (R u15 Z768 15) 32)⟩,⟨(R Z1893 u38 38),(R (R Z5153 u36 36) u100 100),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R u113 Z2623 113),Z5990,(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3642,Z6776,(R u1 Z199 1)⟩,⟨(R (R Z1021 u88 88) u92 92),Z4712,Z7782,(R (R Z1021 u88 88) u92 92)⟩,⟨Z2087,Z5299,Z2087,Z2087⟩,⟨(R u63 Z2815 63),(R Z6100 u70 70),(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R u65 Z449 65),Z3854,(R Z7035 u70 70),(R u65 Z449 65)⟩,⟨Z1235,(R Z4876 u106 106),Z1235,Z1235⟩,⟨Z2258,(R (R Z5470 u36 36) u100 100),Z2258,Z2258⟩,⟨(R u127 Z3056 127),(R Z6224 u82 82),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨(R u79 Z646 79),Z4120,(R Z7243 u82 82),(R u79 Z646 79)⟩,⟨Z1491,(R (R Z5019 u36 36) u100 100),Z1491,Z1491⟩,⟨Z2454,(R (R Z5775 u36 36) u100 100),Z2454,Z2454⟩,⟨(R u118 Z3221 118),(R Z6476 u92 92),(R u118 Z3221 118),(R u118 Z3221 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3465,Z6642,(R u1 Z44 1)⟩,⟨Z887,Z4492,(R Z7662 u92 92),Z887⟩,⟨(R u102 Z1955 102),Z5184,(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R Z2673 u36 36),Z6018,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R Z272 u38 38),Z3690,(R Z6890 u70 70),(R Z272 u38 38)⟩,⟨Z1070,Z4747,Z7831,Z1070⟩,⟨Z2135,(R (R Z5342 u36 36) u100 100),Z2135,Z2135⟩,⟨(R Z2880 u54 54),Z6143,(R Z2880 u54 54),(R Z2880 u54 54)⟩⟩,⟨⟨(R u90 Z491 90),Z3881,(R Z7113 u92 92),(R u90 Z491 90)⟩,⟨(R u90 Z1324 90),Z4906,(R u90 Z1324 90),(R u90 Z1324 90)⟩,⟨Z2300,Z5596,Z2300,Z2300⟩,⟨Z3100,Z6272,Z3100,Z3100⟩⟩,⟨⟨Z690,Z4184,(R Z7280 u82 82),Z690⟩,⟨(R u90 Z1532 90),Z5048,(R u90 Z1532 90),(R u90 Z1532 90)⟩,⟨Z2504,(R Z5819 u106 106),Z2504,Z2504⟩,⟨(R u127 Z3255 127),Z6516,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨Z113,Z3521,Z6674,Z113⟩,⟨Z961,(R (R Z4576 u36 36) u100 100),Z7692,Z961⟩,⟨Z2004,Z5207,Z2004,Z2004⟩,⟨(R u49 Z2713 49),(R Z6050 u70 70),(R u49 Z2713 49),(R u49 Z2713 49)⟩⟩,⟨⟨(R u79 Z344 79),Z3733,(R (R Z6972 u70 70) u92 92),(R u79 Z344 79)⟩,⟨(R u118 Z1111 118),Z4781,(R u118 Z1111 118),(R u118 Z1111 118)⟩,⟨Z2152,(R (R Z5377 u36 36) u100 100),Z2152,Z2152⟩,⟨(R u113 Z2946 113),(R Z6172 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z551 79),Z4004,Z7154,(R u79 Z551 79)⟩,⟨Z1381,Z4935,Z1381,Z1381⟩,⟨Z2349,Z5640,Z2349,Z2349⟩,⟨(R u63 Z3138 63),Z6335,(R u63 Z3138 63),(R u63 Z3138 63)⟩⟩,⟨⟨(R u15 Z728 15),Z4254,Z7348,(R u15 Z728 15)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5073,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u113 Z2530 113),(R Z5847 u106 106),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u63 Z3272 63),Z6550,(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3351,Z6588,(R u1 Z8 1)⟩,⟨(R u79 Z755 79),Z4324,Z7470,(R u79 Z755 79)⟩,⟨(R Z1789 u36 36),Z5126,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2570 113),Z5958,(R u113 Z2570 113),(R u113 Z2570 113)⟩⟩,⟨⟨Z175,Z3614,(R Z6727 u70 70),Z175⟩,⟨Z984,Z4676,Z7750,Z984⟩,⟨(R u102 Z2058 102),Z5257,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u118 (R u102 Z2791 102) 118),(R Z6080 u70 70),(R u118 (R u102 Z2791 102) 118),(R u118 (R u102 Z2791 102) 118)⟩⟩,⟨⟨(R u1 Z414 1),Z3797,(R Z7000 u70 70),(R u1 Z414 1)⟩,⟨(R u24 Z1192 24),(R Z4831 u106 106),(R u24 Z1192 24),(R u24 Z1192 24)⟩,⟨Z2238,Z5415,Z2238,Z2238⟩,⟨(R u90 Z3004 90),(R Z6208 u82 82),(R u90 Z3004 90),(R u90 Z3004 90)⟩⟩,⟨⟨Z609,Z4076,(R (R Z7229 u82 82) u92 92),Z609⟩,⟨Z1464,Z4990,Z1464,Z1464⟩,⟨Z2390,(R (R Z5763 u36 36) u100 100),Z2390,Z2390⟩,⟨(R Z3201 u54 54),(R Z6452 u92 92),(R Z3201 u54 54),(R Z3201 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3432,Z6620,(R u65 Z31 65)⟩,⟨(R u79 Z789 79),Z4448,(R Z7640 u92 92),(R u79 Z789 79)⟩,⟨(R u102 Z1899 102),Z5166,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u113 Z2634 113),Z5996,(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3649,(R Z6824 u92 92),(R u1 Z213 1)⟩,⟨Z1046,Z4724,Z7798,Z1046⟩,⟨Z2104,Z5310,Z2104,Z2104⟩,⟨(R u127 Z2837 127),Z6120,(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨Z459,Z3861,(R Z7052 u82 82),Z459⟩,⟨(R Z1260 u26 26),(R Z4885 u106 106),(R Z1260 u26 26),(R Z1260 u26 26)⟩,⟨(R Z2267 u36 36),(R Z5489 u106 106),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u127 Z3063 127),Z6234,(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨(R u79 Z657 79),Z4132,(R Z7250 u82 82),(R u79 Z657 79)⟩,⟨Z1497,(R Z5036 u106 106),Z1497,Z1497⟩,⟨Z2476,(R (R Z5779 u36 36) u100 100),Z2476,Z2476⟩,⟨(R u63 Z3235 63),(R Z6490 u92 92),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3491,Z6652,(R u65 Z70 65)⟩,⟨Z922,Z4502,(R Z7669 u92 92),Z922⟩,⟨(R u118 (R u102 Z1962 102) 118),Z5190,(R u118 (R u102 Z1962 102) 118),(R u118 (R u102 Z1962 102) 118)⟩,⟨Z2684,Z6028,Z2684,Z2684⟩⟩,⟨⟨(R u15 Z308 15),Z3699,(R (R Z6906 u70 70) u82 82),(R u15 Z308 15)⟩,⟨Z1075,Z4751,Z7839,Z1075⟩,⟨Z2140,Z5350,Z2140,Z2140⟩,⟨(R u118 Z2896 118),Z6150,(R u118 Z2896 118),(R u118 Z2896 118)⟩⟩,⟨⟨(R u90 Z502 90),Z3886,Z7118,(R u90 Z502 90)⟩,⟨(R (R u90 Z1337 90) u92 92),(R Z4914 u106 106),(R (R u90 Z1337 90) u92 92),(R (R u90 Z1337 90) u92 92)⟩,⟨Z2312,(R (R Z5612 u36 36) u100 100),Z2312,Z2312⟩,⟨Z3111,Z6298,Z3111,Z3111⟩⟩,⟨⟨Z703,Z4194,(R Z7286 u82 82),Z703⟩,⟨(R u90 Z1543 90),Z5053,(R u90 Z1543 90),(R u90 Z1543 90)⟩,⟨(R u49 Z2511 49),Z5824,(R u49 Z2511 49),(R u49 Z2511 49)⟩,⟨(R u127 Z3259 127),Z6524,(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3553,Z6679,(R u65 Z118 65)⟩,⟨Z967,(R (R Z4586 u36 36) u100 100),Z7704,Z967⟩,⟨Z2019,Z5214,Z2019,Z2019⟩,⟨(R u118 (R u113 Z2727 113) 118),(R (R Z6056 u70 70) u92 92),(R u118 (R u113 Z2727 113) 118),(R u118 (R u113 Z2727 113) 118)⟩⟩,⟨⟨Z364,Z3742,(R (R Z6978 u70 70) u92 92),Z364⟩,⟨(R Z1155 u31 31),Z4786,(R Z1155 u31 31),(R Z1155 u31 31)⟩,⟨Z2156,(R (R Z5381 u36 36) u100 100),Z2156,Z2156⟩,⟨(R u113 Z2955 113),(R (R Z6186 u82 82) u92 92),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨Z562,Z4020,Z7162,Z562⟩,⟨(R Z1390 u92 92),(R (R Z4942 u36 36) u100 100),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2355,Z5651,Z2355,Z2355⟩,⟨(R u127 Z3153 127),Z6408,(R u127 Z3153 127),(R u127 Z3153 127)⟩⟩,⟨⟨(R u15 Z734 15),Z4268,Z7378,(R u15 Z734 15)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5080,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2534 113),Z5853,(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u127 Z3292 127),Z6555,(R u127 Z3292 127),(R u127 Z3292 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3357,Z6600,(R u65 Z19 65)⟩,⟨(R u15 Z760 15),(R Z4344 u106 106),(R Z7573 u92 92),(R u15 Z760 15)⟩,⟨(R Z1812 u100 100),Z5133,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨Z2594,(R Z5964 u82 82),Z2594,Z2594⟩⟩,⟨⟨Z184,Z3619,(R Z6748 u82 82),Z184⟩,⟨(R u24 Z988 24),Z4684,Z7755,(R u24 Z988 24)⟩,⟨Z2066,(R (R Z5273 u36 36) u100 100),Z2066,Z2066⟩,⟨(R u118 (R u102 Z2795 102) 118),(R Z6086 u70 70),(R u118 (R u102 Z2795 102) 118),(R u118 (R u102 Z2795 102) 118)⟩⟩,⟨⟨(R u1 Z424 1),Z3823,(R Z7018 u70 70),(R u1 Z424 1)⟩,⟨(R u32 (R u24 Z1196 24) 32),(R (R Z4839 u36 36) u100 100),(R u32 (R u24 Z1196 24) 32),(R u32 (R u24 Z1196 24) 32)⟩,⟨Z2243,(R (R Z5433 u36 36) u100 100),Z2243,Z2243⟩,⟨Z3018,(R Z6214 u82 82),Z3018,Z3018⟩⟩,⟨⟨(R Z616 u92 92),Z4098,(R (R Z7233 u82 82) u92 92),(R Z616 u92 92)⟩,⟨(R Z1470 u31 31),Z5000,(R Z1470 u31 31),(R Z1470 u31 31)⟩,⟨(R u63 (R u15 Z2411 15) 63),(R (R Z5767 u36 36) u100 100),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u118 Z3212 118),(R Z6458 u92 92),(R u118 Z3212 118),(R u118 Z3212 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3451,Z6631,(R u1 Z36 1)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4460,(R Z7646 u92 92),(R u49 (R u1 Z827 1) 49)⟩,⟨(R u102 Z1906 102),(R Z5173 u106 106),(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨Z2647,Z6002,Z2647,Z2647⟩⟩,⟨⟨(R u65 Z238 65),Z3665,Z6834,(R u65 Z238 65)⟩,⟨Z1053,Z4733,Z7811,Z1053⟩,⟨Z2109,(R (R Z5317 u36 36) u100 100),Z2109,Z2109⟩,⟨(R u127 Z2847 127),Z6130,(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z480 u26 26),Z3868,Z7097,(R Z480 u26 26)⟩,⟨(R u90 Z1267 90),Z4891,(R u90 Z1267 90),(R u90 Z1267 90)⟩,⟨Z2287,Z5495,Z2287,Z2287⟩,⟨Z3085,Z6254,Z3085,Z3085⟩⟩,⟨⟨Z671,(R (R Z4152 u36 36) u100 100),(R Z7254 u82 82),Z671⟩,⟨(R u32 Z1503 32),(R Z5040 u106 106),(R u32 Z1503 32),(R u32 Z1503 32)⟩,⟨Z2491,(R (R Z5783 u36 36) u100 100),Z2491,Z2491⟩,⟨(R u63 (R Z3247 u31 31) 63),Z6496,(R u63 (R Z3247 u31 31) 63),(R u63 (R Z3247 u31 31) 63)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3498,Z6658,(R u1 Z90 1)⟩,⟨Z940,(R (R Z4558 u36 36) u100 100),(R Z7677 u92 92),Z940⟩,⟨Z1977,Z5196,Z1977,Z1977⟩,⟨(R Z2694 u100 100),(R (R Z6034 u70 70) u82 82),(R Z2694 u100 100),(R Z2694 u100 100)⟩⟩,⟨⟨(R u15 Z320 15),Z3716,(R (R Z6920 u70 70) u92 92),(R u15 Z320 15)⟩,⟨(R u24 Z1079 24),(R (R Z4758 u36 36) u100 100),(R u24 Z1079 24),(R u24 Z1079 24)⟩,⟨Z2144,(R Z5356 u106 106),Z2144,Z2144⟩,⟨(R Z2910 u88 88),Z6155,(R Z2910 u88 88),(R Z2910 u88 88)⟩⟩,⟨⟨(R u15 Z519 15),Z3980,Z7131,(R u15 Z519 15)⟩,⟨Z1341,Z4919,Z1341,Z1341⟩,⟨Z2328,(R (R Z5616 u36 36) u100 100),Z2328,Z2328⟩,⟨(R Z3120 u92 92),Z6311,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z716,Z4208,Z7302,Z716⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5058,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u49 Z2518 49),(R Z5838 u106 106),(R u49 Z2518 49),(R u49 Z2518 49)⟩,⟨Z3264,Z6538,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3560,Z6690,(R u65 Z129 65)⟩,⟨Z972,Z4632,Z7722,Z972⟩,⟨Z2027,Z5220,Z2027,Z2027⟩,⟨(R u113 Z2738 113),(R Z6064 u70 70),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u24 Z369 24),Z3758,(R Z6983 u70 70),(R u24 Z369 24)⟩,⟨(R Z1176 u88 88),(R Z4792 u106 106),(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2210,(R Z5398 u106 106),Z2210,Z2210⟩,⟨Z2965,(R Z6192 u82 82),Z2965,Z2965⟩⟩,⟨⟨Z581,Z4028,Z7169,Z581⟩,⟨(R u32 Z1400 32),Z4950,(R u32 Z1400 32),(R u32 Z1400 32)⟩,⟨Z2364,Z5681,Z2364,Z2364⟩,⟨(R u127 Z3164 127),Z6416,(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z743 79),(R Z4288 u106 106),Z7391,(R u79 Z743 79)⟩,⟨Z1712,Z5085,Z1712,Z1712⟩,⟨(R u113 Z2538 113),Z5858,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u127 Z3298 127),Z6560,(R u127 Z3298 127),(R u127 Z3298 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3375,Z6608,(R u65 Z23 65)⟩,⟨(R u32 (R u15 Z764 15) 32),Z4360,Z7590,(R u32 (R u15 Z764 15) 32)⟩,⟨Z1817,(R (R Z5149 u36 36) u100 100),Z1817,Z1817⟩,⟨(R u49 Z2598 49),Z5980,(R u49 Z2598 49),(R u49 Z2598 49)⟩⟩,⟨⟨(R Z192 u100 100),Z3635,(R Z6759 u82 82),(R Z192 u100 100)⟩,⟨(R (R (R Z1017 u82 82) u88 88) u92 92),Z4698,Z7762,(R (R (R Z1017 u82 82) u88 88) u92 92)⟩,⟨Z2076,(R Z5293 u106 106),Z2076,Z2076⟩,⟨(R u118 (R u102 Z2799 102) 118),(R Z6091 u70 70),(R u118 (R u102 Z2799 102) 118),(R u118 (R u102 Z2799 102) 118)⟩⟩,⟨⟨(R u65 Z440 65),Z3843,(R Z7026 u70 70),(R u65 Z440 65)⟩,⟨(R u32 (R u24 Z1200 24) 32),(R (R Z4864 u36 36) u100 100),(R u32 (R u24 Z1200 24) 32),(R u32 (R u24 Z1200 24) 32)⟩,⟨Z2249,(R (R Z5444 u36 36) u100 100),Z2249,Z2249⟩,⟨(R u127 Z3045 127),(R Z6219 u82 82),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨(R u15 Z621 15),Z4108,(R Z7238 u82 82),(R u15 Z621 15)⟩,⟨Z1480,(R (R Z5015 u36 36) u100 100),Z1480,Z1480⟩,⟨(R u127 (R u79 Z2437 79) 127),(R (R (R Z5771 u36 36) u100 100) u106 106),(R u127 (R u79 Z2437 79) 127),(R u127 (R u79 Z2437 79) 127)⟩,⟨(R u118 Z3217 118),(R Z6467 u92 92),(R u118 Z3217 118),(R u118 Z3217 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3460,Z6636,(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z856 65) 113),(R (R Z4476 u36 36) u100 100),(R Z7651 u92 92),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1923,(R Z5177 u106 106),Z1923,Z1923⟩,⟨Z2669,Z6011,Z2669,Z2669⟩⟩,⟨⟨Z268,Z3680,Z6873,Z268⟩,⟨Z1063,Z4738,Z7822,Z1063⟩,⟨(R Z2130 u106 106),Z5324,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨Z2855,Z6136,Z2855,Z2855⟩⟩,⟨⟨(R Z484 u26 26),Z3876,(R Z7109 u92 92),(R Z484 u26 26)⟩,⟨Z1280,Z4899,Z1280,Z1280⟩,⟨(R (R Z2292 u100 100) u106 106),(R (R Z5588 u36 36) u100 100),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,⟨Z3092,Z6262,Z3092,Z3092⟩⟩,⟨⟨Z682,Z4168,(R Z7273 u82 82),Z682⟩,⟨(R u32 Z1515 32),Z5044,(R u32 Z1515 32),(R u32 Z1515 32)⟩,⟨Z2499,(R (R Z5787 u36 36) u100 100),Z2499,Z2499⟩,⟨(R u127 Z3251 127),Z6506,(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3505,Z6663,(R u1 Z101 1)⟩,⟨Z950,(R (R Z4568 u36 36) u100 100),(R Z7684 u92 92),Z950⟩,⟨Z1989,Z5203,Z1989,Z1989⟩,⟨(R Z2698 u100 100),(R Z6039 u70 70),(R Z2698 u100 100),(R Z2698 u100 100)⟩⟩,⟨⟨(R u79 Z335 79),Z3724,(R Z6939 u70 70),(R u79 Z335 79)⟩,⟨(R u24 Z1087 24),Z4771,(R u24 Z1087 24),(R u24 Z1087 24)⟩,⟨Z2148,Z5362,Z2148,Z2148⟩,⟨(R u49 Z2930 49),Z6160,(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 Z543 79),Z3992,Z7144,(R u79 Z543 79)⟩,⟨Z1355,Z4925,Z1355,Z1355⟩,⟨Z2344,(R Z5635 u106 106),Z2344,Z2344⟩,⟨Z3124,Z6322,Z3124,Z3124⟩⟩,⟨⟨(R Z721 u70 70),Z4242,(R Z7336 u92 92),(R Z721 u70 70)⟩,⟨(R u32 (R u24 Z1623 24) 32),Z5068,(R u32 (R u24 Z1623 24) 32),(R u32 (R u24 Z1623 24) 32)⟩,⟨(R u113 Z2526 113),(R Z5843 u106 106),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u63 (R u32 Z3268 32) 63),Z6543,(R u63 (R u32 Z3268 32) 63),(R u63 (R u32 Z3268 32) 63)⟩⟩⟩,⟨⟨⟨Z158,Z3578,Z6706,Z158⟩,⟨(R u24 Z976 24),Z4640,Z7737,(R u24 Z976 24)⟩,⟨Z2038,(R Z5240 u106 106),Z2038,Z2038⟩,⟨(R u113 Z2745 113),(R Z6070 u70 70),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨(R (R Z400 u70 70) u88 88),Z3762,(R Z6987 u70 70),(R (R Z400 u70 70) u88 88)⟩,⟨Z1181,Z4798,Z1181,Z1181⟩,⟨Z2218,(R Z5402 u106 106),Z2218,Z2218⟩,⟨(R Z2987 u26 26),(R Z6198 u82 82),(R Z2987 u26 26),(R Z2987 u26 26)⟩⟩,⟨⟨Z589,Z4036,(R Z7183 u82 82),Z589⟩,⟨Z1404,Z4958,Z1404,Z1404⟩,⟨(R u102 Z2376 102),Z5693,(R u102 Z2376 102),(R u102 Z2376 102)⟩,⟨Z3177,Z6424,Z3177,Z3177⟩⟩,⟨⟨(R u79 Z747 79),Z4298,(R Z7430 u92 92),(R u79 Z747 79)⟩,⟨(R Z1736 u36 36),(R Z5095 u106 106),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u49 Z2543 49),Z5865,(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨Z3320,Z6570,Z3320,Z3320⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3327,Z6580,(R u1 Z4 1)⟩,⟨(R u79 Z752 79),Z4310,Z7448,(R u79 Z752 79)⟩,⟨(R Z1786 u36 36),Z5121,(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u49 Z2551 49),(R Z5954 u70 70),(R u49 Z2551 49),(R u49 Z2551 49)⟩⟩,⟨⟨(R Z167 u36 36),Z3595,(R (R Z6719 u70 70) u92 92),(R Z167 u36 36)⟩,⟨(R u24 Z981 24),(R Z4664 u106 106),Z7747,(R u24 Z981 24)⟩,⟨(R (R Z2052 u36 36) u38 38),(R (R Z5248 u36 36) u100 100),(R (R Z2052 u36 36) u38 38),(R (R Z2052 u36 36) u38 38)⟩,⟨(R u118 Z2788 118),(R Z6076 u70 70),(R u118 Z2788 118),(R u118 Z2788 118)⟩⟩,⟨⟨(R (R Z405 u70 70) u88 88),Z3774,(R Z6995 u70 70),(R (R Z405 u70 70) u88 88)⟩,⟨(R u24 Z1189 24),Z4811,(R u24 Z1189 24),(R u24 Z1189 24)⟩,⟨Z2230,Z5412,Z2230,Z2230⟩,⟨(R u90 Z2995 90),(R Z6204 u82 82),(R u90 Z2995 90),(R u90 Z2995 90)⟩⟩,⟨⟨Z600,Z4052,(R Z7197 u82 82),Z600⟩,⟨(R Z1418 u26 26),Z4986,(R Z1418 u26 26),(R Z1418 u26 26)⟩,⟨Z2384,Z5707,Z2384,Z2384⟩,⟨(R Z3198 u54 54),Z6440,(R Z3198 u54 54),(R Z3198 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3417,Z6616,(R u65 Z28 65)⟩,⟨(R u79 Z785 79),(R (R Z4432 u36 36) u100 100),(R Z7633 u92 92),(R u79 Z785 79)⟩,⟨(R Z1894 u38 38),(R (R Z5154 u36 36) u100 100),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u113 Z2624 113),Z5991,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3644,(R Z6818 u92 92),(R u1 Z200 1)⟩,⟨(R (R (R Z1022 u82 82) u88 88) u92 92),Z4716,Z7786,(R (R (R Z1022 u82 82) u88 88) u92 92)⟩,⟨Z2089,Z5307,Z2089,Z2089⟩,⟨(R u63 Z2820 63),(R Z6102 u82 82),(R u63 Z2820 63),(R u63 Z2820 63)⟩⟩,⟨⟨(R u65 Z450 65),Z3858,(R (R Z7041 u82 82) u92 92),(R u65 Z450 65)⟩,⟨(R Z1256 u26 26),Z4877,(R Z1256 u26 26),(R Z1256 u26 26)⟩,⟨Z2261,(R (R Z5471 u36 36) u100 100),Z2261,Z2261⟩,⟨(R u127 Z3057 127),(R Z6230 u82 82),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨(R u79 Z647 79),Z4124,(R Z7244 u82 82),(R u79 Z647 79)⟩,⟨Z1494,(R (R Z5020 u36 36) u100 100),Z1494,Z1494⟩,⟨Z2465,(R (R Z5776 u36 36) u100 100),Z2465,Z2465⟩,⟨Z3222,(R Z6478 u92 92),Z3222,Z3222⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3467,Z6643,(R u1 Z45 1)⟩,⟨(R Z888 u26 26),Z4494,(R Z7666 u92 92),(R Z888 u26 26)⟩,⟨(R u118 (R u102 Z1956 102) 118),Z5186,(R u118 (R u102 Z1956 102) 118),(R u118 (R u102 Z1956 102) 118)⟩,⟨Z2678,Z6019,Z2678,Z2678⟩⟩,⟨⟨(R Z273 u38 38),Z3691,(R Z6900 u70 70),(R Z273 u38 38)⟩,⟨Z1071,Z4748,Z7833,Z1071⟩,⟨Z2137,(R Z5345 u106 106),Z2137,Z2137⟩,⟨(R u118 Z2886 118),Z6144,(R u118 Z2886 118),(R u118 Z2886 118)⟩⟩,⟨⟨Z496,Z3882,(R Z7114 u92 92),Z496⟩,⟨(R u90 Z1333 90),Z4908,(R u90 Z1333 90),(R u90 Z1333 90)⟩,⟨Z2302,(R (R Z5609 u36 36) u100 100),Z2302,Z2302⟩,⟨Z3105,Z6276,Z3105,Z3105⟩⟩,⟨⟨Z691,Z4186,(R Z7282 u82 82),Z691⟩,⟨(R u90 Z1533 90),Z5050,(R u90 Z1533 90),(R u90 Z1533 90)⟩,⟨Z2505,(R Z5820 u106 106),Z2505,Z2505⟩,⟨(R u127 Z3256 127),Z6519,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3524,Z6675,(R u65 Z115 65)⟩,⟨Z964,(R (R Z4578 u36 36) u100 100),Z7693,Z964⟩,⟨Z2009,Z5209,Z2009,Z2009⟩,⟨(R u49 Z2717 49),(R Z6051 u70 70),(R u49 Z2717 49),(R u49 Z2717 49)⟩⟩,⟨⟨(R u79 Z346 79),Z3735,(R (R Z6973 u70 70) u92 92),(R u79 Z346 79)⟩,⟨(R (R (R Z1123 u70 70) u82 82) u88 88),Z4782,(R (R (R Z1123 u70 70) u82 82) u88 88),(R (R (R Z1123 u70 70) u82 82) u88 88)⟩,⟨Z2153,(R (R Z5378 u36 36) u100 100),Z2153,Z2153⟩,⟨(R u113 Z2947 113),(R Z6176 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z555 79),(R (R Z4010 u36 36) u100 100),Z7157,(R u79 Z555 79)⟩,⟨Z1382,Z4936,Z1382,Z1382⟩,⟨Z2351,Z5642,Z2351,Z2351⟩,⟨(R u63 Z3140 63),Z6336,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u15 Z730 15),Z4256,Z7355,(R u15 Z730 15)⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5075,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u113 Z2531 113),(R Z5848 u106 106),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u63 (R u32 Z3273 32) 63),Z6551,(R u63 (R u32 Z3273 32) 63),(R u63 (R u32 Z3273 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3352,Z6590,(R u1 Z9 1)⟩,⟨(R u79 Z757 79),(R (R Z4330 u36 36) u100 100),Z7479,(R u79 Z757 79)⟩,⟨Z1791,(R (R Z5128 u36 36) u100 100),Z1791,Z1791⟩,⟨(R u118 (R u113 Z2572 113) 118),Z5959,(R u118 (R u113 Z2572 113) 118),(R u118 (R u113 Z2572 113) 118)⟩⟩,⟨⟨Z178,Z3615,(R Z6731 u82 82),Z178⟩,⟨Z985,Z4678,Z7751,Z985⟩,⟨(R u102 Z2059 102),(R (R Z5269 u36 36) u100 100),(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u118 Z2792 118),(R Z6082 u70 70),(R u118 Z2792 118),(R u118 Z2792 118)⟩⟩,⟨⟨(R u1 Z415 1),Z3799,(R Z7004 u70 70),(R u1 Z415 1)⟩,⟨(R u32 (R u24 Z1193 24) 32),Z4835,(R u32 (R u24 Z1193 24) 32),(R u32 (R u24 Z1193 24) 32)⟩,⟨Z2240,Z5416,Z2240,Z2240⟩,⟨(R u90 Z3006 90),(R Z6210 u82 82),(R u90 Z3006 90),(R u90 Z3006 90)⟩⟩,⟨⟨(R Z612 u92 92),(R (R Z4084 u36 36) u100 100),(R (R Z7230 u82 82) u92 92),(R Z612 u92 92)⟩,⟨Z1465,(R (R Z4992 u36 36) u100 100),Z1465,Z1465⟩,⟨(R u102 Z2394 102),(R (R Z5764 u36 36) u100 100),(R u102 Z2394 102),(R u102 Z2394 102)⟩,⟨(R Z3203 u54 54),(R Z6454 u92 92),(R Z3203 u54 54),(R Z3203 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3433,Z6627,(R u65 Z32 65)⟩,⟨(R u79 Z791 79),Z4452,(R Z7642 u92 92),(R u79 Z791 79)⟩,⟨(R u102 Z1900 102),Z5167,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u113 Z2635 113),Z5998,(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3651,(R Z6825 u92 92),(R u65 Z232 65)⟩,⟨Z1048,Z4726,Z7802,Z1048⟩,⟨Z2105,Z5311,Z2105,Z2105⟩,⟨(R u127 Z2840 127),(R Z6122 u92 92),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨Z463,Z3863,Z7063,Z463⟩,⟨(R u90 Z1262 90),(R Z4886 u106 106),(R u90 Z1262 90),(R u90 Z1262 90)⟩,⟨Z2274,(R Z5490 u106 106),Z2274,Z2274⟩,⟨Z3071,Z6244,Z3071,Z3071⟩⟩,⟨⟨(R u79 Z658 79),Z4138,(R Z7251 u82 82),(R u79 Z658 79)⟩,⟨Z1499,(R Z5037 u106 106),Z1499,Z1499⟩,⟨Z2477,(R (R Z5780 u36 36) u100 100),Z2477,Z2477⟩,⟨(R u63 Z3237 63),(R Z6492 u92 92),(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R (R Z87 u70 70) u82 82),Z3493,Z6654,(R (R Z87 u70 70) u82 82)⟩,⟨Z935,Z4504,(R Z7672 u92 92),Z935⟩,⟨(R u118 (R u102 Z1964 102) 118),Z5191,(R u118 (R u102 Z1964 102) 118),(R u118 (R u102 Z1964 102) 118)⟩,⟨Z2686,(R Z6030 u70 70),Z2686,Z2686⟩⟩,⟨⟨(R u15 Z309 15),Z3701,(R (R Z6910 u70 70) u82 82),(R u15 Z309 15)⟩,⟨Z1076,Z4752,Z7843,Z1076⟩,⟨Z2141,Z5351,Z2141,Z2141⟩,⟨(R u118 Z2897 118),Z6151,(R u118 Z2897 118),(R u118 Z2897 118)⟩⟩,⟨⟨(R Z507 u106 106),(R (R Z3934 u36 36) u100 100),Z7122,(R Z507 u106 106)⟩,⟨(R (R u90 (R Z1338 u82 82) 90) u92 92),Z4916,(R (R u90 (R Z1338 u82 82) 90) u92 92),(R (R u90 (R Z1338 u82 82) 90) u92 92)⟩,⟨Z2318,(R (R Z5613 u36 36) u100 100),Z2318,Z2318⟩,⟨Z3114,Z6300,Z3114,Z3114⟩⟩,⟨⟨Z704,Z4196,(R Z7289 u82 82),Z704⟩,⟨(R u90 Z1544 90),Z5054,(R u90 Z1544 90),(R u90 Z1544 90)⟩,⟨(R u49 Z2512 49),Z5827,(R u49 Z2512 49),(R u49 Z2512 49)⟩,⟨(R u127 Z3260 127),Z6534,(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3555,Z6680,(R u65 Z126 65)⟩,⟨Z969,(R (R Z4588 u36 36) u100 100),Z7707,Z969⟩,⟨Z2022,(R Z5215 u106 106),Z2022,Z2022⟩,⟨(R u118 (R u113 Z2731 113) 118),(R Z6059 u70 70),(R u118 (R u113 Z2731 113) 118),(R u118 (R u113 Z2731 113) 118)⟩⟩,⟨⟨(R u24 Z365 24),Z3745,(R (R Z6979 u70 70) u92 92),(R u24 Z365 24)⟩,⟨Z1167,Z4787,Z1167,Z1167⟩,⟨Z2189,(R Z5390 u106 106),Z2189,Z2189⟩,⟨(R u113 Z2956 113),(R (R Z6188 u82 82) u92 92),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨Z565,(R Z4022 u106 106),Z7163,Z565⟩,⟨(R Z1392 u92 92),(R Z4945 u106 106),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2358,(R (R Z5667 u36 36) u100 100),Z2358,Z2358⟩,⟨(R u127 Z3154 127),Z6410,(R u127 Z3154 127),(R u127 Z3154 127)⟩⟩,⟨⟨(R u15 Z737 15),(R (R Z4274 u36 36) u100 100),Z7379,(R u15 Z737 15)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5081 u106 106),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u113 Z2535 113),Z5855,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u127 Z3293 127),Z6556,(R u127 Z3293 127),(R u127 Z3293 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3359,Z6602,(R u65 Z20 65)⟩,⟨(R u32 (R u15 Z761 15) 32),Z4348,Z7578,(R u32 (R u15 Z761 15) 32)⟩,⟨(R Z1813 u100 100),Z5134,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u49 Z2595 49),Z5968,(R u49 Z2595 49),(R u49 Z2595 49)⟩⟩,⟨⟨(R Z189 u100 100),Z3620,(R (R Z6752 u82 82) u92 92),(R Z189 u100 100)⟩,⟨(R u24 Z989 24),Z4688,Z7758,(R u24 Z989 24)⟩,⟨(R u102 Z2070 102),(R (R Z5274 u36 36) u100 100),(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u118 (R u102 Z2796 102) 118),(R Z6087 u70 70),(R u118 (R u102 Z2796 102) 118),(R u118 (R u102 Z2796 102) 118)⟩⟩,⟨⟨(R u1 Z426 1),Z3829,(R Z7021 u70 70),(R u1 Z426 1)⟩,⟨(R u32 (R u24 Z1197 24) 32),(R (R Z4860 u36 36) u100 100),(R u32 (R u24 Z1197 24) 32),(R u32 (R u24 Z1197 24) 32)⟩,⟨Z2245,Z5435,Z2245,Z2245⟩,⟨(R u63 Z3024 63),(R Z6215 u82 82),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R Z617 u92 92),Z4100,(R (R Z7234 u82 82) u92 92),(R Z617 u92 92)⟩,⟨(R Z1471 u31 31),Z5001,(R Z1471 u31 31),(R Z1471 u31 31)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R (R (R Z5768 u36 36) u100 100) u106 106),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨Z3213,(R Z6460 u92 92),Z3213,Z3213⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3452,Z6632,(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z830 1) 49),Z4464,(R Z7647 u92 92),(R u49 (R u1 Z830 1) 49)⟩,⟨(R u102 Z1907 102),(R Z5174 u106 106),(R u102 Z1907 102),(R u102 Z1907 102)⟩,⟨Z2658,Z6003,Z2658,Z2658⟩⟩,⟨⟨(R u65 Z239 65),Z3666,Z6841,(R u65 Z239 65)⟩,⟨Z1057,Z4734,Z7814,Z1057⟩,⟨Z2121,Z5319,Z2121,Z2121⟩,⟨(R u127 Z2849 127),Z6131,(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨Z481,Z3873,Z7101,Z481⟩,⟨(R u90 Z1268 90),Z4892,(R u90 Z1268 90),(R u90 Z1268 90)⟩,⟨(R (R Z2289 u100 100) u106 106),Z5502,(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,⟨Z3086,Z6255,Z3086,Z3086⟩⟩,⟨⟨Z676,Z4160,(R Z7256 u82 82),Z676⟩,⟨(R u32 Z1504 32),(R Z5041 u106 106),(R u32 Z1504 32),(R u32 Z1504 32)⟩,⟨Z2493,(R (R Z5784 u36 36) u100 100),Z2493,Z2493⟩,⟨(R u127 Z3248 127),Z6500,(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3500,Z6659,(R u1 Z91 1)⟩,⟨Z941,(R (R Z4560 u36 36) u100 100),(R Z7678 u92 92),Z941⟩,⟨Z1978,(R (R Z5198 u36 36) u100 100),Z1978,Z1978⟩,⟨Z2695,(R (R Z6035 u70 70) u82 82),Z2695,Z2695⟩⟩,⟨⟨(R u79 Z328 79),Z3718,(R Z6921 u70 70),(R u79 Z328 79)⟩,⟨Z1081,(R Z4761 u106 106),Z1081,Z1081⟩,⟨Z2145,Z5358,Z2145,Z2145⟩,⟨Z2912,Z6156,Z2912,Z2912⟩⟩,⟨⟨(R u15 Z525 15),Z3984,Z7132,(R u15 Z525 15)⟩,⟨Z1343,Z4920,Z1343,Z1343⟩,⟨Z2338,Z5626,Z2338,Z2338⟩,⟨(R Z3121 u92 92),Z6312,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨(R Z718 u70 70),(R (R Z4214 u36 36) u100 100),Z7303,(R Z718 u70 70)⟩,⟨(R u127 (R u79 Z1598 79) 127),Z5060,(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u49 Z2520 49),(R Z5839 u106 106),(R u49 Z2520 49),(R u49 Z2520 49)⟩,⟨(R u63 Z3265 63),Z6539,(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3561,Z6691,(R u65 Z130 65)⟩,⟨Z973,Z4634,Z7724,Z973⟩,⟨Z2028,Z5221,Z2028,Z2028⟩,⟨(R u113 Z2739 113),(R Z6066 u70 70),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u24 Z372 24),Z3759,(R Z6984 u70 70),(R u24 Z372 24)⟩,⟨(R Z1177 u88 88),Z4795,(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2212,(R Z5399 u106 106),Z2212,Z2212⟩,⟨Z2976,(R Z6194 u82 82),Z2976,Z2976⟩⟩,⟨⟨Z585,Z4030,Z7171,Z585⟩,⟨(R u32 Z1401 32),Z4951,(R u32 Z1401 32),(R u32 Z1401 32)⟩,⟨Z2367,Z5683,Z2367,Z2367⟩,⟨(R u127 Z3165 127),Z6420,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨(R u79 Z744 79),Z4290,Z7419,(R u79 Z744 79)⟩,⟨(R (R Z1733 u36 36) u38 38),Z5086,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u113 Z2539 113),Z5859,(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R Z3316 u96 96),Z6566,(R Z3316 u96 96),(R Z3316 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3376,Z6610,(R u65 Z24 65)⟩,⟨(R u15 Z765 15),Z4368,Z7591,(R u15 Z765 15)⟩,⟨Z1871,(R (R (R Z5150 u36 36) u100 100) u106 106),Z1871,Z1871⟩,⟨(R u49 Z2610 49),(R Z5982 u92 92),(R u49 Z2610 49),(R u49 Z2610 49)⟩⟩,⟨⟨(R Z193 u100 100),Z3637,(R Z6761 u82 82),(R Z193 u100 100)⟩,⟨(R (R (R Z1018 u82 82) u88 88) u92 92),Z4700,Z7765,(R (R (R Z1018 u82 82) u88 88) u92 92)⟩,⟨(R Z2081 u100 100),(R Z5295 u106 106),(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u118 Z2801 118),(R Z6092 u70 70),(R u118 Z2801 118),(R u118 Z2801 118)⟩⟩,⟨⟨(R u65 Z441 65),Z3847,(R Z7027 u70 70),(R u65 Z441 65)⟩,⟨(R u24 Z1201 24),(R (R Z4865 u36 36) u100 100),(R u24 Z1201 24),(R u24 Z1201 24)⟩,⟨Z2252,Z5452,Z2252,Z2252⟩,⟨(R u127 Z3049 127),(R Z6220 u82 82),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨(R u15 Z622 15),Z4110,(R Z7239 u82 82),(R u15 Z622 15)⟩,⟨Z1481,(R (R Z5016 u36 36) u100 100),Z1481,Z1481⟩,⟨(R u127 (R u79 Z2443 79) 127),(R (R (R Z5772 u36 36) u100 100) u106 106),(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u118 Z3218 118),(R Z6470 u92 92),(R u118 Z3218 118),(R u118 Z3218 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3462,Z6638,(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4484,(R Z7653 u92 92),(R u113 (R u65 Z857 65) 113)⟩,⟨(R u102 Z1951 102),Z5178,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R Z2670 u36 36),Z6012,(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R Z269 u38 38),Z3686,Z6875,(R Z269 u38 38)⟩,⟨Z1064,Z4739,Z7824,Z1064⟩,⟨(R Z2131 u106 106),Z5325,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2859,Z6139,Z2859,Z2859⟩⟩,⟨⟨(R Z485 u26 26),Z3878,(R Z7110 u92 92),(R Z485 u26 26)⟩,⟨Z1287,Z4901,Z1287,Z1287⟩,⟨(R Z2293 u100 100),Z5592,(R Z2293 u100 100),(R Z2293 u100 100)⟩,⟨Z3094,Z6264,Z3094,Z3094⟩⟩,⟨⟨Z686,Z4170,(R Z7275 u82 82),Z686⟩,⟨(R u32 Z1516 32),Z5045,(R u32 Z1516 32),(R u32 Z1516 32)⟩,⟨Z2501,(R (R Z5788 u36 36) u100 100),Z2501,Z2501⟩,⟨(R u127 Z3252 127),Z6507,(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3506,Z6664,(R u1 Z102 1)⟩,⟨Z951,(R (R Z4570 u36 36) u100 100),Z7688,Z951⟩,⟨Z2001,Z5204,Z2001,Z2001⟩,⟨(R Z2699 u100 100),(R Z6040 u70 70),(R Z2699 u100 100),(R Z2699 u100 100)⟩⟩,⟨⟨(R u79 Z340 79),Z3726,(R Z6941 u70 70),(R u79 Z340 79)⟩,⟨(R u24 Z1088 24),(R (R Z4774 u36 36) u100 100),(R u24 Z1088 24),(R u24 Z1088 24)⟩,⟨Z2149,(R (R Z5374 u36 36) u100 100),Z2149,Z2149⟩,⟨(R u49 Z2932 49),Z6166,(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 Z544 79),Z3998,Z7151,(R u79 Z544 79)⟩,⟨Z1356,(R (R Z4927 u36 36) u100 100),Z1356,Z1356⟩,⟨Z2345,(R Z5636 u106 106),Z2345,Z2345⟩,⟨(R u63 Z3126 63),Z6323,(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R Z722 u70 70),Z4244,(R Z7338 u92 92),(R Z722 u70 70)⟩,⟨(R u32 (R u24 Z1624 24) 32),Z5069,(R u32 (R u24 Z1624 24) 32),(R u32 (R u24 Z1624 24) 32)⟩,⟨(R u113 Z2527 113),(R Z5844 u106 106),(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u63 Z3269 63),Z6544,(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨Z162,Z3582,Z6708,Z162⟩,⟨(R u24 Z977 24),Z4648,Z7740,(R u24 Z977 24)⟩,⟨Z2039,Z5243,Z2039,Z2039⟩,⟨(R u118 Z2781 118),(R Z6071 u70 70),(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R Z401 u70 70),Z3763,(R Z6988 u70 70),(R Z401 u70 70)⟩,⟨(R u24 Z1183 24),Z4800,(R u24 Z1183 24),(R u24 Z1183 24)⟩,⟨Z2219,Z5404,Z2219,Z2219⟩,⟨(R Z2989 u26 26),(R Z6199 u82 82),(R Z2989 u26 26),(R Z2989 u26 26)⟩⟩,⟨⟨Z590,Z4038,(R Z7185 u82 82),Z590⟩,⟨(R u32 Z1411 32),Z4965,(R u32 Z1411 32),(R u32 Z1411 32)⟩,⟨Z2377,Z5694,Z2377,Z2377⟩,⟨Z3183,Z6428,Z3183,Z3183⟩⟩,⟨⟨(R u79 Z748 79),Z4299,(R Z7433 u92 92),(R u79 Z748 79)⟩,⟨(R Z1737 u38 38),Z5097,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2544 49),Z5867,(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨Z3323,Z6571,Z3323,Z3323⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3328,Z6584,(R u1 Z5 1)⟩,⟨(R u79 Z753 79),Z4312,Z7456,(R u79 Z753 79)⟩,⟨(R Z1787 u36 36),Z5124,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u118 (R u113 Z2568 113) 118),(R Z5955 u70 70),(R u118 (R u113 Z2568 113) 118),(R u118 (R u113 Z2568 113) 118)⟩⟩,⟨⟨Z172,Z3596,(R Z6720 u70 70),Z172⟩,⟨(R u24 Z982 24),(R Z4668 u106 106),Z7748,(R u24 Z982 24)⟩,⟨(R (R Z2053 u36 36) u38 38),Z5254,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u118 (R u102 Z2789 102) 118),(R Z6078 u70 70),(R u118 (R u102 Z2789 102) 118),(R u118 (R u102 Z2789 102) 118)⟩⟩,⟨⟨Z406,Z3793,(R Z6996 u70 70),Z406⟩,⟨(R u32 (R u24 Z1190 24) 32),Z4826,(R u32 (R u24 Z1190 24) 32),(R u32 (R u24 Z1190 24) 32)⟩,⟨Z2236,Z5413,Z2236,Z2236⟩,⟨(R u90 Z2998 90),(R Z6206 u82 82),(R u90 Z2998 90),(R u90 Z2998 90)⟩⟩,⟨⟨Z602,Z4054,(R (R Z7227 u82 82) u92 92),Z602⟩,⟨Z1447,Z4988,Z1447,Z1447⟩,⟨(R u102 Z2388 102),(R (R (R Z5761 u36 36) u100 100) u106 106),(R u102 Z2388 102),(R u102 Z2388 102)⟩,⟨(R Z3199 u54 54),Z6448,(R Z3199 u54 54),(R Z3199 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3418,Z6618,(R u65 Z29 65)⟩,⟨(R u79 Z786 79),Z4440,(R Z7638 u92 92),(R u79 Z786 79)⟩,⟨(R Z1896 u38 38),(R (R Z5155 u36 36) u100 100),(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u113 Z2632 113),Z5992,(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u1 Z201 1),Z3645,(R Z6819 u92 92),(R u1 Z201 1)⟩,⟨Z1023,Z4718,Z7790,Z1023⟩,⟨Z2090,Z5308,Z2090,Z2090⟩,⟨(R u63 Z2826 63),(R Z6104 u82 82),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R u65 Z452 65),Z3859,(R Z7048 u82 82),(R u65 Z452 65)⟩,⟨(R Z1257 u26 26),Z4880,(R Z1257 u26 26),(R Z1257 u26 26)⟩,⟨(R Z2263 u36 36),(R (R Z5472 u36 36) u100 100),(R Z2263 u36 36),(R Z2263 u36 36)⟩,⟨(R u127 Z3061 127),(R Z6231 u82 82),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨(R u79 Z648 79),Z4126,(R Z7245 u82 82),(R u79 Z648 79)⟩,⟨Z1495,Z5030,Z1495,Z1495⟩,⟨Z2469,(R (R Z5777 u36 36) u100 100),Z2469,Z2469⟩,⟨(R u118 Z3223 118),(R Z6482 u92 92),(R u118 Z3223 118),(R u118 Z3223 118)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3488,Z6644,(R u65 Z63 65)⟩,⟨(R Z889 u26 26),Z4496,(R Z7667 u92 92),(R Z889 u26 26)⟩,⟨(R u118 (R u102 Z1958 102) 118),Z5187,(R u118 (R u102 Z1958 102) 118),(R u118 (R u102 Z1958 102) 118)⟩,⟨Z2680,Z6020,Z2680,Z2680⟩⟩,⟨⟨Z300,Z3694,(R (R Z6902 u70 70) u82 82),Z300⟩,⟨Z1072,Z4749,Z7834,Z1072⟩,⟨Z2138,Z5348,Z2138,Z2138⟩,⟨(R u118 Z2888 118),Z6146,(R u118 Z2888 118),(R u118 Z2888 118)⟩⟩,⟨⟨(R u90 Z497 90),Z3883,(R Z7115 u92 92),(R u90 Z497 90)⟩,⟨(R (R u90 (R Z1335 u82 82) 90) u92 92),Z4909,(R (R u90 (R Z1335 u82 82) 90) u92 92),(R (R u90 (R Z1335 u82 82) 90) u92 92)⟩,⟨Z2303,(R (R (R Z5610 u36 36) u100 100) u106 106),Z2303,Z2303⟩,⟨Z3108,Z6280,Z3108,Z3108⟩⟩,⟨⟨Z694,Z4188,(R Z7283 u82 82),Z694⟩,⟨Z1534,Z5051,Z1534,Z1534⟩,⟨(R u49 Z2509 49),(R Z5821 u106 106),(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3257 127),Z6520,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3536,Z6676,(R u65 Z116 65)⟩,⟨Z965,(R (R Z4580 u36 36) u100 100),Z7696,Z965⟩,⟨Z2015,Z5210,Z2015,Z2015⟩,⟨(R u49 Z2719 49),(R (R Z6054 u70 70) u92 92),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨Z353,Z3737,(R (R Z6975 u70 70) u92 92),Z353⟩,⟨Z1129,Z4783,Z1129,Z1129⟩,⟨Z2154,(R (R Z5379 u36 36) u100 100),Z2154,Z2154⟩,⟨(R u113 Z2952 113),(R Z6182 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z556 79),(R (R Z4012 u36 36) u100 100),Z7158,(R u79 Z556 79)⟩,⟨(R Z1388 u92 92),Z4937,(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2352,Z5647,Z2352,Z2352⟩,⟨(R u127 Z3151 127),Z6338,(R u127 Z3151 127),(R u127 Z3151 127)⟩⟩,⟨⟨(R u15 Z731 15),Z4262,Z7357,(R u15 Z731 15)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5076,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u113 Z2532 113),(R Z5849 u106 106),(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u63 (R u32 Z3274 32) 63),Z6552,(R u63 (R u32 Z3274 32) 63),(R u63 (R u32 Z3274 32) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3353,Z6591,(R u1 Z12 1)⟩,⟨Z758,(R (R Z4332 u36 36) u100 100),Z7480,Z758⟩,⟨Z1808,Z5130,Z1808,Z1808⟩,⟨(R u118 (R u113 Z2573 113) 118),Z5960,(R u118 (R u113 Z2573 113) 118),(R u118 (R u113 Z2573 113) 118)⟩⟩,⟨⟨Z179,Z3616,(R Z6736 u92 92),Z179⟩,⟨Z986,Z4680,Z7753,Z986⟩,⟨(R u102 Z2060 102),(R (R (R Z5270 u36 36) u100 100) u106 106),(R u102 Z2060 102),(R u102 Z2060 102)⟩,⟨(R u118 (R u102 Z2793 102) 118),(R Z6083 u70 70),(R u118 (R u102 Z2793 102) 118),(R u118 (R u102 Z2793 102) 118)⟩⟩,⟨⟨(R u1 Z421 1),Z3800,(R Z7016 u70 70),(R u1 Z421 1)⟩,⟨(R u24 Z1194 24),Z4836,(R u24 Z1194 24),(R u24 Z1194 24)⟩,⟨Z2241,Z5417,Z2241,Z2241⟩,⟨(R u90 Z3009 90),(R Z6211 u82 82),(R u90 Z3009 90),(R u90 Z3009 90)⟩⟩,⟨⟨(R Z614 u92 92),Z4092,(R (R Z7231 u82 82) u92 92),(R Z614 u92 92)⟩,⟨(R Z1468 u31 31),Z4996,(R Z1468 u31 31),(R Z1468 u31 31)⟩,⟨(R Z2397 u106 106),(R (R Z5765 u36 36) u100 100),(R Z2397 u106 106),(R Z2397 u106 106)⟩,⟨(R u118 Z3208 118),(R Z6455 u92 92),(R u118 Z3208 118),(R u118 Z3208 118)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3434,Z6628,(R u65 Z34 65)⟩,⟨(R u79 Z793 79),Z4456,(R Z7643 u92 92),(R u79 Z793 79)⟩,⟨(R u102 Z1901 102),Z5168,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨(R u113 Z2636 113),Z5999,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3661,(R Z6826 u92 92),(R u65 Z233 65)⟩,⟨Z1051,Z4728,Z7804,Z1051⟩,⟨Z2107,Z5314,Z2107,Z2107⟩,⟨(R u127 Z2841 127),(R Z6124 u92 92),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z466,Z3864,Z7067,Z466⟩,⟨(R u90 Z1264 90),(R Z4888 u106 106),(R u90 Z1264 90),(R u90 Z1264 90)⟩,⟨Z2275,(R Z5491 u106 106),Z2275,Z2275⟩,⟨Z3073,(R Z6246 u92 92),Z3073,Z3073⟩⟩,⟨⟨(R u79 Z659 79),Z4142,(R Z7252 u82 82),(R u79 Z659 79)⟩,⟨Z1500,(R Z5038 u106 106),Z1500,Z1500⟩,⟨Z2478,(R (R Z5781 u36 36) u100 100),Z2478,Z2478⟩,⟨(R u63 Z3239 63),Z6494,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨Z88,Z3495,Z6655,Z88⟩,⟨Z938,Z4510,(R Z7673 u92 92),Z938⟩,⟨(R u118 (R u102 Z1967 102) 118),Z5193,(R u118 (R u102 Z1967 102) 118),(R u118 (R u102 Z1967 102) 118)⟩,⟨Z2688,(R Z6031 u70 70),Z2688,Z2688⟩⟩,⟨⟨(R u15 Z315 15),Z3703,(R (R Z6912 u70 70) u82 82),(R u15 Z315 15)⟩,⟨(R u24 Z1077 24),Z4755,Z7845,(R u24 Z1077 24)⟩,⟨Z2142,(R (R Z5353 u36 36) u100 100),Z2142,Z2142⟩,⟨(R u118 Z2899 118),Z6152,(R u118 Z2899 118),(R u118 Z2899 118)⟩⟩,⟨⟨Z512,Z3976,Z7128,Z512⟩,⟨(R u90 (R Z1339 u82 82) 90),Z4917,(R u90 (R Z1339 u82 82) 90),(R u90 (R Z1339 u82 82) 90)⟩,⟨Z2326,(R (R Z5614 u36 36) u100 100),Z2326,Z2326⟩,⟨Z3118,(R Z6302 u92 92),Z3118,Z3118⟩⟩,⟨⟨Z709,Z4202,(R Z7291 u82 82),Z709⟩,⟨(R u90 Z1545 90),Z5055,(R u90 Z1545 90),(R u90 Z1545 90)⟩,⟨(R u49 Z2514 49),Z5828,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3261 127),Z6535,(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3557,Z6686,(R u65 Z127 65)⟩,⟨Z970,(R Z4624 u106 106),Z7711,Z970⟩,⟨Z2024,Z5218,Z2024,Z2024⟩,⟨(R u118 (R u113 Z2732 113) 118),(R Z6062 u70 70),(R u118 (R u113 Z2732 113) 118),(R u118 (R u113 Z2732 113) 118)⟩⟩,⟨⟨Z366,Z3746,(R (R Z6981 u70 70) u92 92),Z366⟩,⟨Z1168,(R (R Z4789 u36 36) u100 100),Z1168,Z1168⟩,⟨Z2191,Z5393,Z2191,Z2191⟩,⟨(R u113 Z2958 113),(R Z6190 u82 82),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨Z579,(R Z4024 u106 106),Z7164,Z579⟩,⟨Z1393,Z4948,Z1393,Z1393⟩,⟨Z2360,(R (R Z5668 u36 36) u100 100),Z2360,Z2360⟩,⟨(R u127 Z3162 127),Z6412,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R (R u15 Z741 15) u31 31),(R (R Z4276 u36 36) u100 100),Z7383,(R (R u15 Z741 15) u31 31)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5083,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u113 Z2536 113),Z5856,(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u127 Z3295 127),Z6558,(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3372,Z6603,(R u65 Z21 65)⟩,⟨(R u15 Z762 15),Z4352,Z7581,(R u15 Z762 15)⟩,⟨(R Z1814 u100 100),Z5135,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u49 Z2596 49),Z5970,(R u49 Z2596 49),(R u49 Z2596 49)⟩⟩,⟨⟨(R Z190 u100 100),Z3632,(R Z6753 u82 82),(R Z190 u100 100)⟩,⟨Z990,Z4692,Z7759,Z990⟩,⟨(R u102 Z2071 102),(R (R Z5275 u36 36) u100 100),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u118 Z2797 118),(R Z6088 u70 70),(R u118 Z2797 118),(R u118 Z2797 118)⟩⟩,⟨⟨(R u65 Z434 65),Z3830,(R Z7022 u70 70),(R u65 Z434 65)⟩,⟨(R u24 Z1198 24),(R (R (R Z4861 u36 36) u100 100) u106 106),(R u24 Z1198 24),(R u24 Z1198 24)⟩,⟨Z2246,(R Z5436 u106 106),Z2246,Z2246⟩,⟨(R u63 Z3025 63),(R Z6216 u82 82),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z618,Z4104,(R (R Z7235 u82 82) u92 92),Z618⟩,⟨(R Z1473 u31 31),(R (R Z5013 u36 36) u100 100),(R Z1473 u31 31),(R Z1473 u31 31)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R (R (R Z5769 u36 36) u100 100) u106 106),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u118 Z3214 118),(R Z6463 u92 92),(R u118 Z3214 118),(R u118 Z3214 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3456,Z6634,(R u1 Z38 1)⟩,⟨(R u49 (R u1 Z831 1) 49),Z4468,(R Z7648 u92 92),(R u49 (R u1 Z831 1) 49)⟩,⟨Z1911,(R Z5175 u106 106),Z1911,Z1911⟩,⟨Z2665,Z6008,Z2665,Z2665⟩⟩,⟨⟨(R Z244 u70 70),Z3668,Z6843,(R Z244 u70 70)⟩,⟨Z1058,Z4735,Z7818,Z1058⟩,⟨Z2122,(R Z5320 u106 106),Z2122,Z2122⟩,⟨(R u127 Z2850 127),Z6132,(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R Z482 u26 26),Z3874,(R Z7107 u92 92),(R Z482 u26 26)⟩,⟨(R u90 Z1271 90),Z4895,(R u90 Z1271 90),(R u90 Z1271 90)⟩,⟨(R (R Z2290 u100 100) u106 106),Z5503,(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,⟨Z3087,Z6256,Z3087,Z3087⟩⟩,⟨⟨Z678,(R Z4162 u106 106),(R Z7260 u82 82),Z678⟩,⟨Z1510,Z5042,Z1510,Z1510⟩,⟨Z2497,(R (R Z5785 u36 36) u100 100),Z2497,Z2497⟩,⟨(R u127 Z3249 127),Z6503,(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3501,Z6660,(R u1 Z92 1)⟩,⟨Z948,(R (R (R Z4562 u36 36) u100 100) u106 106),(R Z7679 u92 92),Z948⟩,⟨Z1980,(R Z5201 u106 106),Z1980,Z1980⟩,⟨(R Z2696 u100 100),(R (R Z6036 u70 70) u82 82),(R Z2696 u100 100),(R Z2696 u100 100)⟩⟩,⟨⟨(R u79 Z331 79),Z3719,(R (R Z6934 u70 70) u92 92),(R u79 Z331 79)⟩,⟨Z1082,Z4768,Z1082,Z1082⟩,⟨Z2146,Z5359,Z2146,Z2146⟩,⟨(R u49 Z2920 49),Z6158,(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3986,Z7133,(R u15 Z531 15)⟩,⟨Z1344,Z4921,Z1344,Z1344⟩,⟨Z2342,Z5628,Z2342,Z2342⟩,⟨(R Z3122 u92 92),Z6314,(R Z3122 u92 92),(R Z3122 u92 92)⟩⟩,⟨⟨(R Z719 u70 70),(R (R Z4216 u36 36) u100 100),(R Z7333 u92 92),(R Z719 u70 70)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5061,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u49 Z2524 49),(R Z5840 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u63 Z3266 63),Z6540,(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨Z141,Z3572,Z6692,Z141⟩,⟨Z974,Z4636,Z7734,Z974⟩,⟨Z2029,Z5235,Z2029,Z2029⟩,⟨(R u113 Z2743 113),(R Z6067 u70 70),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨Z386,Z3760,(R Z6985 u70 70),Z386⟩,⟨(R Z1179 u88 88),Z4796,(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2214,(R Z5400 u106 106),Z2214,Z2214⟩,⟨Z2977,(R Z6195 u82 82),Z2977,Z2977⟩⟩,⟨⟨Z587,Z4032,(R (R Z7176 u82 82) u92 92),Z587⟩,⟨Z1402,Z4954,Z1402,Z1402⟩,⟨(R Z2369 u38 38),Z5686,(R Z2369 u38 38),(R Z2369 u38 38)⟩,⟨(R u127 Z3166 127),Z6422,(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u79 Z745 79),Z4296,(R Z7424 u92 92),(R u79 Z745 79)⟩,⟨(R (R Z1734 u36 36) u38 38),Z5087,(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u113 Z2540 113),Z5863,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨Z3317,Z6567,Z3317,Z3317⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3378,Z6611,(R u65 Z25 65)⟩,⟨(R u32 (R u15 Z766 15) 32),Z4422,Z7592,(R u32 (R u15 Z766 15) 32)⟩,⟨Z1885,(R (R Z5151 u36 36) u100 100),Z1885,Z1885⟩,⟨(R u113 Z2621 113),(R Z5984 u92 92),(R u113 Z2621 113),(R u113 Z2621 113)⟩⟩,⟨⟨Z194,Z3639,(R Z6767 u92 92),Z194⟩,⟨(R (R Z1019 u82 82) u88 88),Z4708,Z7777,(R (R Z1019 u82 82) u88 88)⟩,⟨Z2083,(R Z5296 u106 106),Z2083,Z2083⟩,⟨Z2806,(R Z6098 u70 70),Z2806,Z2806⟩⟩,⟨⟨(R u65 Z446 65),Z3848,(R Z7030 u70 70),(R u65 Z446 65)⟩,⟨(R u32 (R u24 Z1202 24) 32),(R (R Z4866 u36 36) u100 100),(R u32 (R u24 Z1202 24) 32),(R u32 (R u24 Z1202 24) 32)⟩,⟨Z2254,(R (R (R Z5466 u36 36) u100 100) u106 106),Z2254,Z2254⟩,⟨(R u127 Z3050 127),(R Z6222 u82 82),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨(R u15 Z634 15),Z4112,(R Z7240 u82 82),(R u15 Z634 15)⟩,⟨Z1482,(R (R Z5017 u36 36) u100 100),Z1482,Z1482⟩,⟨(R u127 (R u79 Z2446 79) 127),(R (R (R Z5773 u36 36) u100 100) u106 106),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨Z3219,(R Z6472 u92 92),Z3219,Z3219⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3463,Z6639,(R u1 Z42 1)⟩,⟨(R Z885 u26 26),(R Z4486 u106 106),(R Z7655 u92 92),(R Z885 u26 26)⟩,⟨(R u102 Z1952 102),Z5179,(R u102 Z1952 102),(R u102 Z1952 102)⟩,⟨(R Z2671 u36 36),Z6015,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R Z270 u38 38),Z3688,(R (R Z6884 u70 70) u82 82),(R Z270 u38 38)⟩,⟨Z1065,(R (R Z4741 u36 36) u100 100),Z7826,Z1065⟩,⟨(R Z2133 u106 106),Z5326,(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u24 Z2866 24),Z6140,(R u24 Z2866 24),(R u24 Z2866 24)⟩⟩,⟨⟨Z486,Z3879,(R Z7111 u92 92),Z486⟩,⟨(R u90 Z1320 90),Z4904,(R u90 Z1320 90),(R u90 Z1320 90)⟩,⟨(R (R Z2294 u100 100) u106 106),Z5593,(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,⟨Z3096,Z6266,Z3096,Z3096⟩⟩,⟨⟨Z688,Z4172,(R Z7278 u82 82),Z688⟩,⟨Z1520,Z5046,Z1520,Z1520⟩,⟨Z2502,(R Z5817 u106 106),Z2502,Z2502⟩,⟨(R u127 Z3253 127),Z6512,(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3517,Z6670,(R u1 Z103 1)⟩,⟨Z952,(R (R Z4572 u36 36) u100 100),Z7690,Z952⟩,⟨Z2002,Z5205,Z2002,Z2002⟩,⟨Z2700,(R Z6042 u70 70),Z2700,Z2700⟩⟩,⟨⟨(R u79 Z341 79),Z3727,(R Z6960 u70 70),(R u79 Z341 79)⟩,⟨(R u24 Z1090 24),Z4776,(R u24 Z1090 24),(R u24 Z1090 24)⟩,⟨Z2150,(R (R (R Z5375 u36 36) u100 100) u106 106),Z2150,Z2150⟩,⟨(R u113 Z2940 113),Z6168,(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z545 79),Z4000,Z7152,(R u79 Z545 79)⟩,⟨(R Z1364 u31 31),Z4933,(R Z1364 u31 31),(R Z1364 u31 31)⟩,⟨Z2347,Z5638,Z2347,Z2347⟩,⟨(R u63 Z3127 63),Z6328,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R Z723 u70 70),Z4248,(R Z7340 u92 92),(R Z723 u70 70)⟩,⟨(R u32 (R Z1629 u31 31) 32),Z5070,(R u32 (R Z1629 u31 31) 32),(R u32 (R Z1629 u31 31) 32)⟩,⟨(R u113 Z2528 113),(R Z5845 u106 106),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u63 Z3270 63),Z6547,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3589,(R Z6713 u70 70),(R Z163 u36 36)⟩,⟨Z978,(R Z4652 u106 106),Z7741,Z978⟩,⟨Z2040,Z5244,Z2040,Z2040⟩,⟨(R u118 (R u102 Z2782 102) 118),(R Z6072 u70 70),(R u118 (R u102 Z2782 102) 118),(R u118 (R u102 Z2782 102) 118)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3764,(R Z6989 u70 70),(R (R Z402 u70 70) u88 88)⟩,⟨(R u32 (R u24 Z1184 24) 32),(R (R Z4803 u36 36) u100 100),(R u32 (R u24 Z1184 24) 32),(R u32 (R u24 Z1184 24) 32)⟩,⟨Z2223,Z5407,Z2223,Z2223⟩,⟨(R Z2990 u26 26),(R Z6200 u82 82),(R Z2990 u26 26),(R Z2990 u26 26)⟩⟩,⟨⟨Z591,Z4040,(R (R Z7190 u82 82) u92 92),Z591⟩,⟨(R u32 Z1412 32),Z4979,(R u32 Z1412 32),(R u32 Z1412 32)⟩,⟨Z2378,Z5699,Z2378,Z2378⟩,⟨Z3184,Z6430,Z3184,Z3184⟩⟩,⟨⟨(R u79 Z749 79),Z4300,Z7437,(R u79 Z749 79)⟩,⟨(R (R Z1762 u100 100) u106 106),Z5099,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R u49 Z2545 49),Z5872,(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨Z3324,Z6572,Z3324,Z3324⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3345,Z6587,(R u1 Z6 1)⟩,⟨(R u79 Z754 79),Z4320,Z7469,(R u79 Z754 79)⟩,⟨(R Z1788 u36 36),Z5125,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2569 113),(R Z5956 u70 70),(R u113 Z2569 113),(R u113 Z2569 113)⟩⟩,⟨⟨Z173,Z3613,(R Z6726 u70 70),Z173⟩,⟨(R u24 Z983 24),(R Z4672 u106 106),Z7749,(R u24 Z983 24)⟩,⟨(R Z2054 u38 38),Z5255,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u118 Z2790 118),(R Z6079 u70 70),(R u118 Z2790 118),(R u118 Z2790 118)⟩⟩,⟨⟨(R u1 Z408 1),Z3794,(R Z6997 u70 70),(R u1 Z408 1)⟩,⟨(R u32 (R u24 Z1191 24) 32),(R (R Z4828 u36 36) u100 100),(R u32 (R u24 Z1191 24) 32),(R u32 (R u24 Z1191 24) 32)⟩,⟨Z2237,Z5414,Z2237,Z2237⟩,⟨Z3002,(R Z6207 u82 82),Z3002,Z3002⟩⟩,⟨⟨Z606,Z4072,(R (R Z7228 u82 82) u92 92),Z606⟩,⟨Z1452,Z4989,Z1452,Z1452⟩,⟨(R u102 Z2389 102),(R (R Z5762 u36 36) u100 100),(R u102 Z2389 102),(R u102 Z2389 102)⟩,⟨Z3200,(R Z6451 u92 92),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3420,Z6619,(R u65 Z30 65)⟩,⟨(R u79 Z788 79),(R Z4444 u106 106),(R Z7639 u92 92),(R u79 Z788 79)⟩,⟨Z1897,(R (R Z5156 u36 36) u100 100),Z1897,Z1897⟩,⟨(R u113 Z2633 113),Z5994,(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3647,(R Z6822 u92 92),(R u1 Z206 1)⟩,⟨Z1037,Z4720,Z7793,Z1037⟩,⟨Z2096,Z5309,Z2096,Z2096⟩,⟨(R u127 Z2834 127),Z6108,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨Z455,Z3860,(R Z7050 u82 82),Z455⟩,⟨(R Z1259 u26 26),(R Z4883 u106 106),(R Z1259 u26 26),(R Z1259 u26 26)⟩,⟨Z2265,Z5485,Z2265,Z2265⟩,⟨(R u127 Z3062 127),(R Z6232 u82 82),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨(R u79 Z656 79),Z4128,(R Z7247 u82 82),(R u79 Z656 79)⟩,⟨Z1496,Z5032,Z1496,Z1496⟩,⟨Z2475,(R (R Z5778 u36 36) u100 100),Z2475,Z2475⟩,⟨Z3226,(R Z6484 u92 92),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3489,Z6651,(R u65 Z65 65)⟩,⟨Z917,Z4500,(R Z7668 u92 92),Z917⟩,⟨(R u102 Z1961 102),Z5189,(R u102 Z1961 102),(R u102 Z1961 102)⟩,⟨Z2682,Z6026,Z2682,Z2682⟩⟩,⟨⟨(R u15 Z305 15),Z3697,(R (R (R Z6905 u70 70) u82 82) u92 92),(R u15 Z305 15)⟩,⟨Z1074,Z4750,Z7836,Z1074⟩,⟨Z2139,Z5349,Z2139,Z2139⟩,⟨Z2891,Z6148,Z2891,Z2891⟩⟩,⟨⟨(R u90 Z499 90),Z3885,(R Z7117 u92 92),(R u90 Z499 90)⟩,⟨(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R Z4911 u36 36) u100 100),(R (R u90 (R Z1336 u82 82) 90) u92 92),(R (R u90 (R Z1336 u82 82) 90) u92 92)⟩,⟨Z2304,(R (R Z5611 u36 36) u100 100),Z2304,Z2304⟩,⟨Z3109,Z6292,Z3109,Z3109⟩⟩,⟨⟨Z695,Z4190,(R Z7284 u82 82),Z695⟩,⟨Z1536,Z5052,Z1536,Z1536⟩,⟨(R u49 Z2510 49),Z5823,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3258 127),Z6522,(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3546,Z6678,(R u65 Z117 65)⟩,⟨Z966,(R (R Z4584 u36 36) u100 100),Z7700,Z966⟩,⟨Z2016,(R (R Z5212 u36 36) u100 100),Z2016,Z2016⟩,⟨(R Z2724 u54 54),(R (R Z6055 u70 70) u92 92),(R Z2724 u54 54),(R Z2724 u54 54)⟩⟩,⟨⟨Z354,Z3741,(R (R Z6977 u70 70) u92 92),Z354⟩,⟨(R u24 Z1130 24),Z4784,(R u24 Z1130 24),(R u24 Z1130 24)⟩,⟨Z2155,(R (R Z5380 u36 36) u100 100),Z2155,Z2155⟩,⟨(R u113 Z2953 113),(R Z6184 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u79 Z557 79),Z4018,Z7159,(R u79 Z557 79)⟩,⟨(R Z1389 u92 92),Z4939,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2354,Z5650,Z2354,Z2354⟩,⟨(R u127 Z3152 127),Z6340,(R u127 Z3152 127),(R u127 Z3152 127)⟩⟩,⟨⟨(R u15 Z732 15),Z4264,Z7365,(R u15 Z732 15)⟩,⟨(R u49 (R u1 Z1679 1) 49),(R (R Z5078 u36 36) u100 100),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u113 Z2533 113),(R Z5851 u106 106),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨(R u127 Z3291 127),Z6554,(R u127 Z3291 127),(R u127 Z3291 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3355,Z6592,(R u1 Z18 1)⟩,⟨(R u15 Z759 15),Z4340,Z7485,(R u15 Z759 15)⟩,⟨Z1809,(R Z5131 u106 106),Z1809,Z1809⟩,⟨(R u113 Z2575 113),(R Z5962 u82 82),(R u113 Z2575 113),(R u113 Z2575 113)⟩⟩,⟨⟨Z181,Z3618,Z6747,Z181⟩,⟨(R u24 Z987 24),Z4682,Z7754,(R u24 Z987 24)⟩,⟨Z2065,(R (R Z5271 u36 36) u100 100),Z2065,Z2065⟩,⟨(R u118 Z2794 118),(R Z6084 u70 70),(R u118 Z2794 118),(R u118 Z2794 118)⟩⟩,⟨⟨(R u1 Z423 1),Z3808,(R Z7017 u70 70),(R u1 Z423 1)⟩,⟨(R u24 Z1195 24),Z4837,(R u24 Z1195 24),(R u24 Z1195 24)⟩,⟨Z2242,Z5431,Z2242,Z2242⟩,⟨(R Z3012 u106 106),(R Z6212 u82 82),(R Z3012 u106 106),(R Z3012 u106 106)⟩⟩,⟨⟨(R Z615 u92 92),(R Z4096 u106 106),(R (R Z7232 u82 82) u92 92),(R Z615 u92 92)⟩,⟨(R Z1469 u31 31),Z4999,(R Z1469 u31 31),(R Z1469 u31 31)⟩,⟨Z2401,(R (R Z5766 u36 36) u100 100),Z2401,Z2401⟩,⟨(R u118 Z3211 118),(R Z6456 u92 92),(R u118 Z3211 118),(R u118 Z3211 118)⟩⟩⟩,⟨⟨⟨Z35,Z3437,Z6630,Z35⟩,⟨(R u49 (R u1 Z821 1) 49),Z4458,(R Z7645 u92 92),(R u49 (R u1 Z821 1) 49)⟩,⟨(R u102 Z1905 102),Z5171,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨Z2645,Z6000,Z2645,Z2645⟩⟩,⟨⟨(R u65 Z237 65),Z3663,(R Z6828 u92 92),(R u65 Z237 65)⟩,⟨Z1052,Z4732,Z7807,Z1052⟩,⟨Z2108,Z5315,Z2108,Z2108⟩,⟨(R u127 Z2846 127),Z6128,(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z472,Z3866,(R Z7070 u92 92),Z472⟩,⟨(R u90 Z1265 90),Z4890,(R u90 Z1265 90),(R u90 Z1265 90)⟩,⟨Z2278,(R Z5493 u106 106),Z2278,Z2278⟩,⟨Z3082,(R Z6248 u92 92),Z3082,Z3082⟩⟩,⟨⟨(R u79 Z660 79),(R (R Z4150 u36 36) u100 100),(R Z7253 u82 82),(R u79 Z660 79)⟩,⟨(R u32 Z1502 32),(R Z5039 u106 106),(R u32 Z1502 32),(R u32 Z1502 32)⟩,⟨Z2479,(R (R Z5782 u36 36) u100 100),Z2479,Z2479⟩,⟨(R u63 Z3242 63),Z6495,(R u63 Z3242 63),(R u63 Z3242 63)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3496,Z6656,(R u1 Z89 1)⟩,⟨Z939,Z4512,(R Z7674 u92 92),Z939⟩,⟨(R u102 (R Z1972 u70 70) 102),Z5195,(R u102 (R Z1972 u70 70) 102),(R u102 (R Z1972 u70 70) 102)⟩,⟨Z2691,(R Z6032 u70 70),Z2691,Z2691⟩⟩,⟨⟨(R u15 Z318 15),Z3706,(R (R Z6914 u70 70) u82 82),(R u15 Z318 15)⟩,⟨(R u24 Z1078 24),Z4756,(R u24 Z1078 24),(R u24 Z1078 24)⟩,⟨Z2143,Z5355,Z2143,Z2143⟩,⟨Z2902,Z6154,Z2902,Z2902⟩⟩,⟨⟨(R u15 Z518 15),Z3978,Z7130,(R u15 Z518 15)⟩,⟨(R (R u90 (R Z1340 u82 82) 90) u92 92),Z4918,(R (R u90 (R Z1340 u82 82) 90) u92 92),(R (R u90 (R Z1340 u82 82) 90) u92 92)⟩,⟨Z2327,(R (R Z5615 u36 36) u100 100),Z2327,Z2327⟩,⟨(R Z3119 u92 92),Z6310,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z710,Z4204,(R Z7295 u92 92),Z710⟩,⟨(R Z1550 u96 96),Z5057,(R Z1550 u96 96),(R Z1550 u96 96)⟩,⟨(R u49 Z2515 49),Z5834,(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3263 127),Z6536,(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3559,Z6688,(R u65 Z128 65)⟩,⟨(R u24 Z971 24),Z4628,Z7713,(R u24 Z971 24)⟩,⟨Z2025,Z5219,Z2025,Z2025⟩,⟨(R u118 (R u113 Z2733 113) 118),(R Z6063 u70 70),(R u118 (R u113 Z2733 113) 118),(R u118 (R u113 Z2733 113) 118)⟩⟩,⟨⟨(R u24 Z367 24),Z3756,(R Z6982 u70 70),(R u24 Z367 24)⟩,⟨Z1171,Z4791,Z1171,Z1171⟩,⟨Z2204,(R Z5397 u106 106),Z2204,Z2204⟩,⟨Z2961,(R Z6191 u82 82),Z2961,Z2961⟩⟩,⟨⟨Z580,Z4026,Z7166,Z580⟩,⟨(R u32 Z1399 32),Z4949,(R u32 Z1399 32),(R u32 Z1399 32)⟩,⟨Z2361,(R (R Z5669 u36 36) u100 100),Z2361,Z2361⟩,⟨(R u127 Z3163 127),Z6414,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z742 79),(R Z4286 u106 106),Z7389,(R u79 Z742 79)⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5084,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u113 Z2537 113),Z5857,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u127 Z3296 127),Z6559,(R u127 Z3296 127),(R u127 Z3296 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3373,Z6607,(R u65 Z22 65)⟩,⟨(R u15 Z763 15),Z4356,Z7582,(R u15 Z763 15)⟩,⟨(R Z1815 u100 100),Z5136,(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u49 Z2597 49),Z5978,(R u49 Z2597 49),(R u49 Z2597 49)⟩⟩,⟨⟨(R Z191 u100 100),Z3633,(R Z6757 u82 82),(R Z191 u100 100)⟩,⟨Z1006,Z4696,Z7760,Z1006⟩,⟨(R u102 Z2072 102),(R (R Z5276 u36 36) u100 100),(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u118 (R u102 Z2798 102) 118),(R Z6090 u70 70),(R u118 (R u102 Z2798 102) 118),(R u118 (R u102 Z2798 102) 118)⟩⟩,⟨⟨(R u65 Z437 65),Z3842,(R Z7023 u70 70),(R u65 Z437 65)⟩,⟨(R u32 (R u24 Z1199 24) 32),(R (R Z4863 u36 36) u100 100),(R u32 (R u24 Z1199 24) 32),(R u32 (R u24 Z1199 24) 32)⟩,⟨Z2248,Z5442,Z2248,Z2248⟩,⟨(R u63 Z3037 63),(R Z6218 u82 82),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨(R u15 Z619 15),Z4106,(R (R Z7237 u82 82) u92 92),(R u15 Z619 15)⟩,⟨Z1478,(R (R (R Z5014 u36 36) u100 100) u106 106),Z1478,Z1478⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R (R Z5770 u36 36) u100 100) u106 106),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨Z3215,(R Z6464 u92 92),Z3215,Z3215⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3458,Z6635,(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z853 65) 113),(R (R Z4474 u36 36) u100 100),(R Z7649 u92 92),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1912,(R Z5176 u106 106),Z1912,Z1912⟩,⟨(R Z2668 u36 36),Z6010,(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨Z261,Z3670,Z6865,Z261⟩,⟨Z1059,Z4736,Z7819,Z1059⟩,⟨Z2125,Z5323,Z2125,Z2125⟩,⟨(R u127 Z2852 127),Z6134,(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R Z483 u26 26),Z3875,(R Z7108 u92 92),(R Z483 u26 26)⟩,⟨Z1274,Z4898,Z1274,Z1274⟩,⟨(R Z2291 u106 106),Z5505,(R Z2291 u106 106),(R Z2291 u106 106)⟩,⟨Z3091,Z6260,Z3091,Z3091⟩⟩,⟨⟨Z680,(R Z4164 u106 106),(R Z7267 u82 82),Z680⟩,⟨(R u32 Z1514 32),Z5043,(R u32 Z1514 32),(R u32 Z1514 32)⟩,⟨Z2498,(R (R Z5786 u36 36) u100 100),Z2498,Z2498⟩,⟨(R u127 Z3250 127),Z6504,(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3503,Z6662,(R u1 Z100 1)⟩,⟨Z949,(R (R (R Z4564 u36 36) u100 100) u106 106),(R Z7681 u92 92),Z949⟩,⟨Z1983,Z5202,Z1983,Z1983⟩,⟨(R Z2697 u100 100),(R Z6038 u70 70),(R Z2697 u100 100),(R Z2697 u100 100)⟩⟩,⟨⟨(R u79 Z334 79),Z3722,(R Z6935 u70 70),(R u79 Z334 79)⟩,⟨Z1084,Z4769,Z1084,Z1084⟩,⟨Z2147,Z5360,Z2147,Z2147⟩,⟨(R u49 Z2921 49),Z6159,(R u49 Z2921 49),(R u49 Z2921 49)⟩⟩,⟨⟨(R u79 Z539 79),Z3988,Z7136,(R u79 Z539 79)⟩,⟨Z1345,Z4924,Z1345,Z1345⟩,⟨Z2343,(R Z5632 u106 106),Z2343,Z2343⟩,⟨(R Z3123 u92 92),Z6319,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z720,Z4224,(R Z7335 u92 92),Z720⟩,⟨(R u32 (R u24 Z1617 24) 32),(R (R Z5063 u36 36) u100 100),(R u32 (R u24 Z1617 24) 32),(R u32 (R u24 Z1617 24) 32)⟩,⟨(R u113 Z2525 113),(R Z5842 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u63 Z3267 63),Z6542,(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z146,Z3575,Z6700,Z146⟩,⟨(R u24 Z975 24),Z4638,Z7736,(R u24 Z975 24)⟩,⟨Z2030,(R (R Z5237 u36 36) u100 100),Z2030,Z2030⟩,⟨(R u113 Z2744 113),(R Z6068 u70 70),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z397,Z3761,(R Z6986 u70 70),Z397⟩,⟨(R Z1180 u88 88),Z4797,(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨Z2217,(R Z5401 u106 106),Z2217,Z2217⟩,⟨Z2986,(R Z6196 u82 82),Z2986,Z2986⟩⟩,⟨⟨Z588,Z4034,(R Z7177 u82 82),Z588⟩,⟨Z1403,(R (R Z4956 u36 36) u100 100),Z1403,Z1403⟩,⟨(R Z2370 u38 38),(R Z5692 u106 106),(R Z2370 u38 38),(R Z2370 u38 38)⟩,⟨Z3175,Z6423,Z3175,Z3175⟩⟩,⟨⟨(R u79 Z746 79),Z4297,(R Z7429 u92 92),(R u79 Z746 79)⟩,⟨(R (R Z1735 u36 36) u38 38),(R (R Z5092 u36 36) u100 100),(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2541,Z5864,Z2541,Z2541⟩,⟨Z3318,Z6568,Z3318,Z3318⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3380,Z6612,(R u65 Z26 65)⟩,⟨(R u15 Z767 15),Z4424,Z7596,(R u15 Z767 15)⟩,⟨(R Z1892 u38 38),(R (R Z5152 u36 36) u100 100),(R Z1892 u38 38),(R Z1892 u38 38)⟩,⟨(R u113 Z2622 113),Z5987,(R u113 Z2622 113),(R u113 Z2622 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3641,Z6774,(R u1 Z195 1)⟩,⟨(R (R Z1020 u82 82) u92 92),Z4710,Z7781,(R (R Z1020 u82 82) u92 92)⟩,⟨Z2084,(R Z5297 u106 106),Z2084,Z2084⟩,⟨(R u63 Z2814 63),(R Z6099 u70 70),(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨(R u65 Z447 65),Z3849,(R Z7033 u70 70),(R u65 Z447 65)⟩,⟨(R u24 Z1205 24),(R (R Z4867 u36 36) u100 100),(R u24 Z1205 24),(R u24 Z1205 24)⟩,⟨Z2255,(R (R Z5469 u36 36) u100 100),Z2255,Z2255⟩,⟨(R u127 Z3051 127),(R Z6223 u82 82),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨(R u79 Z645 79),Z4116,(R Z7241 u82 82),(R u79 Z645 79)⟩,⟨Z1490,(R (R Z5018 u36 36) u100 100),Z1490,Z1490⟩,⟨(R u127 (R u79 Z2447 79) 127),(R (R Z5774 u36 36) u100 100),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u118 Z3220 118),(R Z6474 u92 92),(R u118 Z3220 118),(R u118 Z3220 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3464,Z6640,(R u1 Z43 1)⟩,⟨(R Z886 u26 26),(R Z4488 u106 106),(R Z7659 u92 92),(R Z886 u26 26)⟩,⟨(R u118 (R u102 Z1953 102) 118),Z5183,(R u118 (R u102 Z1953 102) 118),(R u118 (R u102 Z1953 102) 118)⟩,⟨(R Z2672 u36 36),Z6016,(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R Z271 u38 38),Z3689,(R (R Z6889 u70 70) u92 92),(R Z271 u38 38)⟩,⟨Z1069,(R Z4744 u106 106),Z7829,Z1069⟩,⟨(R Z2134 u106 106),Z5340,(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u24 Z2878 24),Z6142,(R u24 Z2878 24),(R u24 Z2878 24)⟩⟩,⟨⟨(R u90 Z488 90),Z3880,(R Z7112 u92 92),(R u90 Z488 90)⟩,⟨(R u90 Z1321 90),Z4905,(R u90 Z1321 90),(R u90 Z1321 90)⟩,⟨Z2295,Z5595,Z2295,Z2295⟩,⟨Z3099,Z6267,Z3099,Z3099⟩⟩,⟨⟨Z689,Z4176,(R Z7279 u82 82),Z689⟩,⟨(R u90 Z1531 90),Z5047,(R u90 Z1531 90),(R u90 Z1531 90)⟩,⟨Z2503,(R Z5818 u106 106),Z2503,Z2503⟩,⟨(R u127 Z3254 127),Z6514,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3519,Z6672,(R u1 Z104 1)⟩,⟨Z960,(R (R Z4574 u36 36) u100 100),Z7691,Z960⟩,⟨Z2003,Z5206,Z2003,Z2003⟩,⟨(R u49 Z2712 49),(R Z6043 u70 70),(R u49 Z2712 49),(R u49 Z2712 49)⟩⟩,⟨⟨(R u79 Z343 79),Z3729,(R (R Z6971 u70 70) u92 92),(R u79 Z343 79)⟩,⟨Z1093,Z4780,Z1093,Z1093⟩,⟨Z2151,(R (R Z5376 u36 36) u100 100),Z2151,Z2151⟩,⟨(R u113 Z2943 113),(R Z6170 u82 82),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z550 79),Z4002,Z7153,(R u79 Z550 79)⟩,⟨(R Z1366 u31 31),Z4934,(R Z1366 u31 31),(R Z1366 u31 31)⟩,⟨Z2348,Z5639,Z2348,Z2348⟩,⟨(R u63 Z3128 63),Z6330,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u15 Z727 15),Z4252,Z7346,(R u15 Z727 15)⟩,⟨Z1659,Z5072,Z1659,Z1659⟩,⟨(R u113 Z2529 113),(R Z5846 u106 106),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u63 (R u32 Z3271 32) 63),Z6548,(R u63 (R u32 Z3271 32) 63),(R u63 (R u32 Z3271 32) 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3591,(R (R Z6714 u70 70) u82 82),(R Z164 u36 36)⟩,⟨Z979,(R Z4660 u106 106),Z7743,Z979⟩,⟨Z2050,Z5245,Z2050,Z2050⟩,⟨(R u118 Z2783 118),(R Z6074 u70 70),(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R (R Z403 u70 70) u88 88),Z3765,(R Z6991 u70 70),(R (R Z403 u70 70) u88 88)⟩,⟨(R u24 Z1186 24),Z4809,(R u24 Z1186 24),(R u24 Z1186 24)⟩,⟨Z2224,Z5408,Z2224,Z2224⟩,⟨(R Z2991 u26 26),(R Z6202 u82 82),(R Z2991 u26 26),(R Z2991 u26 26)⟩⟩,⟨⟨Z593,Z4046,(R Z7191 u82 82),Z593⟩,⟨(R u32 Z1413 32),(R (R Z4981 u36 36) u100 100),(R u32 Z1413 32),(R u32 Z1413 32)⟩,⟨(R u102 Z2382 102),Z5704,(R u102 Z2382 102),(R u102 Z2382 102)⟩,⟨Z3189,Z6432,Z3189,Z3189⟩⟩,⟨⟨(R u79 Z750 79),Z4302,Z7439,(R u79 Z750 79)⟩,⟨Z1765,Z5100,Z1765,Z1765⟩,⟨(R u49 Z2549 49),Z5915,(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3325,Z6574,Z3325,Z3325⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37867 ok37867)
