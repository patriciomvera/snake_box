import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s37529 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195149) (lf 120955675049996) (lf 57349)) (node (lf 1319069) (lf 92365419511843) (lf 14093582418) (lf 1319069)) (node (lf 516143) (lf 756690504942682140) (lf 516143) (lf 516143)) (node (lf 15638257863) (lf 981890278326222912) (lf 15638257863) (lf 15638257863))) (node (node (lf 11342520453) (lf 3408193) (lf 107758045659156) (lf 11342520453)) (node (lf 32438747488267) (lf 878304194132918326) (lf 8117513251714218213436) (lf 32438747488267)) (node (lf 15772377291) (lf 6715389554328785485864) (lf 15772377291) (lf 15772377291)) (node (lf 7584211047) (lf 860285394758287372) (lf 7584211047) (lf 7584211047))) (node (node (lf 44531361898505) (lf 3178857) (lf 103359999082532) (lf 44531361898505)) (node (lf 133602945163411) (lf 113260637421646) (lf 133602945163411) (lf 133602945163411)) (node (lf 64327672045651) (lf 783720898799976492) (lf 64327672045651) (lf 64327672045651)) (node (lf 136355885498596) (lf 12819333180) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 14698127515) (lf 927831143100301328) (lf 6936804527508742930474) (lf 14698127515)) (node (lf 12953526455) (lf 7084324422609508073488) (lf 12953526455) (lf 12953526455)) (node (lf 68725718556701) (lf 1116988373153251374) (lf 68725718556701) (lf 68725718556701)) (node (lf 114852675792889672658419804) (lf 122610311200848) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1335435) (lf 3391773) (lf 97859890610196) (lf 1335435)) (node (lf 3020201989) (lf 878301994438541356) (lf 828760193340211250) (lf 3020201989)) (node (lf 1153027620231151776) (lf 8855211860285916020764) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 13282196226605860044840) (lf 963883576398102606) (lf 13282196226605860044840) (lf 13282196226605860044840))) (node (node (lf 11476787339) (lf 3293511) (lf 1098999263142838292) (lf 11476787339)) (node (lf 8633913990596238000266) (lf 100066497888310) (lf 8560280149878373056580) (lf 8633913990596238000266)) (node (lf 129755929673868) (lf 9150368779262130241576) (lf 129755929673868) (lf 129755929673868)) (node (lf 62129856946281) (lf 103360468844564) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 3539313) (lf 115454627168292) (lf 1543675923)) (node (lf 7852154901) (lf 1080981569252753494) (lf 7852154901) (lf 7852154901)) (node (lf 102762974726248130400518164) (lf 864785694777147436) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 16577880247) (lf 15570821224) (lf 16577880247) (lf 16577880247))) (node (node (lf 85837127663781805736280076) (lf 756690501989851164) (lf 134152364916786) (lf 85837127663781805736280076)) (node (lf 94905178124558541550600218) (lf 783705508321542160) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 106390194929471084095471648) (lf 864791189650931766) (lf 106390194929471084095471648) (lf 106390194929471084095471648)) (node (lf 2105595) (lf 74769206771720) (lf 2105595) (lf 2105595)))) (node (node (node (lf 13221568645) (lf 3326247) (lf 12348489748) (lf 13221568645)) (node (lf 127005875364007) (lf 107213927219244) (lf 1098976173398622258) (lf 127005875364007)) (node (lf 11953940565910645915652) (lf 837755300919853084) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255283307) (lf 1080983764853276756) (lf 8255283307) (lf 8255283307))) (node (node (lf 10537246859) (lf 3244369) (lf 11945787428) (lf 10537246859)) (node (lf 130304812884139) (lf 1116994973108994106) (lf 1098999263142838352) (lf 130304812884139)) (node (lf 999912930287337614) (lf 7896071247040891846696) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 1990771) (lf 122607492284452) (lf 1990771) (lf 1990771))) (node (node (lf 3691175955) (lf 3506557) (lf 103365233573926) (lf 3691175955)) (node (lf 30239992635415) (lf 13087244384) (lf 30239992635415) (lf 30239992635415)) (node (lf 1108007568553853078) (lf 981879285088993324) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 113643749955257345633878072) (lf 990896933328093234) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 270363) (lf 927848736091652124) (lf 115461338054716) (lf 270363)) (node (lf 35738222026797) (lf 7600923328666862616592) (lf 35738222026797) (lf 35738222026797)) (node (lf 1990891) (lf 864793388674187322) (lf 1990891) (lf 1990891)) (node (lf 8658067577) (lf 9127526408) (lf 8658067577) (lf 8658067577)))) (node (node (node (lf 13355901063) (lf 3391797) (lf 945853783786012692) (lf 13355901063)) (node (lf 57728185999369) (lf 95668451049518) (lf 9002956965054864048184) (lf 57728185999369)) (node (lf 15637995657) (lf 1116978477548601372) (lf 15637995657) (lf 15637995657)) (node (lf 62129722712109) (lf 1080983764853325914) (lf 62129722712109) (lf 62129722712109))) (node (node (lf 5301739535) (lf 3178845) (lf 891810587452260388) (lf 5301739535)) (node (lf 131403384971431) (lf 1080969474624847936) (lf 131403384971431) (lf 131403384971431)) (node (lf 102158438020455122562727954) (lf 92367298920488) (lf 102158438020455122562727954) (lf 102158438020455122562727954)) (node (lf 16309182643) (lf 12819152934) (lf 16309182643) (lf 16309182643))) (node (node (lf 10738647176) (lf 10939760707) (lf 9002857875967457067046) (lf 10738647176)) (node (lf 9076653869361651925158) (lf 9150287701274697891856) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 121510733439179) (lf 837765196524503086) (lf 121510733439179) (lf 121510733439179)) (node (lf 8389615723) (lf 122608163684412) (lf 8389615723) (lf 8389615723))) (node (node (lf 1269903) (lf 774711499381112872) (lf 120959567364166) (lf 1269903)) (node (lf 8389107757) (lf 79173159387152) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 9150666026733141884986) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 990868890009763852) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 155659) (lf 3375377) (lf 6936804511016068513804) (lf 155659)) (node (lf 1581217) (lf 1080956280485314600) (lf 134154512400466) (lf 1581217)) (node (lf 1564847) (lf 8855193845887406506012) (lf 1564847) (lf 1564847)) (node (lf 16577781959) (lf 1116998268757999680) (lf 16577781959) (lf 16577781959))) (node (node (lf 1187977) (lf 3522881) (lf 108857557303316) (lf 1187977)) (node (lf 90068884532266470469812234) (lf 100066497560630) (lf 8560280145480326545468) (lf 90068884532266470469812234)) (node (lf 14832722117) (lf 774711500521963560) (lf 14832722117) (lf 14832722117)) (node (lf 7449731119) (lf 122604942458892) (lf 7449731119) (lf 7449731119))) (node (node (lf 10035389073414974177288) (lf 3178861) (lf 107758045659172) (lf 10035389073414974177288)) (node (lf 1089971177395601554) (lf 119859854393428) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 64327135158293) (lf 783720901484331052) (lf 64327135158293) (lf 64327135158293)) (node (lf 8121147507) (lf 14966882372) (lf 8121147507) (lf 8121147507))) (node (node (lf 14698111115) (lf 963859940119330832) (lf 9002857878166480322602) (lf 14698111115)) (node (lf 16711622839) (lf 774698307187736592) (lf 16711622839) (lf 16711622839)) (node (lf 14832844956) (lf 981880382721572910) (lf 14832844956) (lf 14832844956)) (node (lf 114852565098911132447113276) (lf 1062964968028889170) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 7158066364012550996100) (lf 3359007) (lf 5369004052) (lf 7158066364012550996100)) (node (lf 30239724216359) (lf 864785697394393132) (lf 846774591849726002) (lf 30239724216359)) (node (lf 581699) (lf 783712102706954268) (lf 581699) (lf 581699)) (node (lf 16712016103) (lf 8855419053356566134862) (lf 16712016103) (lf 16712016103))) (node (node (lf 13624500363) (lf 3244363) (lf 11140382756) (lf 13624500363)) (node (lf 24741897609229) (lf 927843788759089210) (lf 9003074065242245660740) (lf 24741897609229)) (node (lf 1695823) (lf 819747496795750440) (lf 1695823) (lf 1695823)) (node (lf 13577312605488510992464) (lf 122609640030228) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12013723795) (lf 3375481) (lf 127550328864804) (lf 12013723795)) (node (lf 7852204069) (lf 119857706958938) (lf 7852204069) (lf 7852204069)) (node (lf 65426915254343) (lf 963864884029325356) (lf 65426915254343) (lf 65426915254343)) (node (lf 9150697582724241866934) (lf 16376127604) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 121506572230797) (lf 774704900767768604) (lf 111063023042616) (lf 121506572230797)) (node (lf 103916399583387) (lf 7896026197850478526480) (lf 103916399583387) (lf 103916399583387)) (node (lf 876647) (lf 9150512902146787754038) (lf 876647) (lf 876647)) (node (lf 2105535) (lf 9127100424) (lf 2105535) (lf 2105535)))) (node (node (node (lf 2617319431) (lf 3162411) (lf 13556596756) (lf 2617319431)) (node (lf 8486322021408760414342) (lf 1116999921515298860) (lf 846777890384609336) (lf 8486322021408760414342)) (node (lf 12027736550504854511682) (lf 864776896805077020) (lf 12027736550504854511682) (lf 12027736550504854511682)) (node (lf 16040960235) (lf 136347495694420) (lf 16040960235) (lf 16040960235))) (node (node (lf 95118293082253) (lf 3391829) (lf 13288128548) (lf 95118293082253)) (node (lf 129754989961386) (lf 927847087293972544) (lf 1098993765584666706) (lf 129754989961386)) (node (lf 62128917192783) (lf 9150449844055423057960) (lf 62128917192783) (lf 62128917192783)) (node (lf 7986896947) (lf 122608700391460) (lf 7986896947) (lf 7986896947))) (node (node (lf 1237139) (lf 3408255) (lf 11140726822) (lf 1237139)) (node (lf 93694038668630720082395158) (lf 136350381604984) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 66526963769431) (lf 9150666019036560490540) (lf 66526963769431) (lf 66526963769431)) (node (lf 141303956283625) (lf 1062954527366152242) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 221207) (lf 981874339434151964) (lf 129754989428796) (lf 221207)) (node (lf 4094124061) (lf 864770299735310352) (lf 4094124061) (lf 4094124061)) (node (lf 1990819) (lf 9150449853951027707962) (lf 1990819) (lf 1990819)) (node (lf 8658034801) (lf 134149546344456) (lf 8658034801) (lf 8658034801)))) (node (node (node (lf 9740061023700435124228) (lf 3424567) (lf 1098976173398310932) (lf 9740061023700435124228)) (node (lf 10920940896786378424328) (lf 981880387217866798) (lf 9003056044246666379320) (lf 10920940896786378424328)) (node (lf 127556637982856) (lf 9150548916650155622428) (lf 127556637982856) (lf 127556637982856)) (node (lf 68726792429613) (lf 1117024657037197408) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 9731956871) (lf 3408225) (lf 990889780730806308) (lf 9731956871)) (node (lf 1071961176664260774) (lf 105564056027200) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 133605092909203) (lf 963862687556223016) (lf 133605092909203) (lf 133605092909203)) (node (lf 8389566579) (lf 1004410480183771174) (lf 8389566579) (lf 8389566579))) (node (node (lf 12349341832) (lf 878294295977984016) (lf 103365502009386) (lf 12349341832)) (node (lf 1515577) (lf 6715371526736136437776) (lf 1515577) (lf 1515577)) (node (lf 9224371956933029609626) (lf 8043645202929371578414) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 8255332411) (lf 1062957271447494724) (lf 8255332411) (lf 8255332411))) (node (node (lf 1564823) (lf 878301994170105896) (lf 13556645962) (lf 1564823)) (node (lf 106115557187741) (lf 981863891926204432) (lf 106115557187741) (lf 106115557187741)) (node (lf 16443613413) (lf 927847082797678656) (lf 16443613413) (lf 16443613413)) (node (lf 3260675) (lf 93467883945996) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1204357) (lf 3490065) (lf 8560136003903971360780) (lf 1204357)) (node (lf 319523) (lf 1116985074618228776) (lf 16375513176) (lf 319523)) (node (lf 96718788228421268288241696) (lf 6715389547731715719196) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1908841) (lf 1116998269026631744) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3227973) (lf 115454627168276) (lf 2885787659)) (node (lf 102815948431499) (lf 981884785264377910) (lf 909834882237677636) (lf 102815948431499)) (node (lf 14832722061) (lf 8855211866882985787432) (lf 14832722061) (lf 14832722061)) (node (lf 16175194287) (lf 105014769303572) (lf 16175194287) (lf 16175194287))) (node (node (lf 79724190736521) (lf 3342701) (lf 1098986069003108388) (lf 79724190736521)) (node (lf 3825623077) (lf 131954482479188) (lf 3825623077) (lf 3825623077)) (node (lf 64327403610181) (lf 7084387488397454164012) (lf 64327403610181) (lf 64327403610181)) (node (lf 7986896951) (lf 1564752) (lf 7986896951) (lf 7986896951))) (node (node (lf 51129237069837) (lf 89619862126608) (lf 101167015591986) (lf 51129237069837)) (node (lf 16711622825) (lf 6862972500923845558288) (lf 16711622825) (lf 16711622825)) (node (lf 778327) (lf 1116988373153349678) (lf 778327) (lf 778327)) (node (lf 1056879) (lf 129757338239064) (lf 1056879) (lf 1056879)))) (node (node (node (lf 4630585349) (lf 3178789) (lf 127550328438804) (lf 4630585349)) (node (lf 56628540203047) (lf 927848737165393964) (lf 9002857882564526833714) (lf 56628540203047)) (node (lf 1630403) (lf 783712105391308828) (lf 1630403) (lf 1630403)) (node (lf 16712016101) (lf 113258019946574) (lf 16712016101) (lf 16712016101))) (node (node (lf 15944059559941) (lf 3359055) (lf 11408850980) (lf 15944059559941)) (node (lf 59926403964941) (lf 963872585778118714) (lf 1098987168514900038) (lf 59926403964941)) (node (lf 100948774286038799349235726) (lf 819747499480105000) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192107241) (lf 129749620613140) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14161436819) (lf 3506553) (lf 1098999263142838308) (lf 14161436819)) (node (lf 7852236821) (lf 1117012567442522202) (lf 7852236821) (lf 7852236821)) (node (lf 103367511432038939215151126) (lf 1116987273641623596) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 66528306077753) (lf 860290894866645042) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 121508719763613) (lf 783715955829489692) (lf 120958627840056) (lf 121508719763613)) (node (lf 138001260109979) (lf 819734305340571664) (lf 138001260109979) (lf 138001260109979)) (node (lf 1925349) (lf 963870382258569270) (lf 1925349) (lf 1925349)) (node (lf 2023663) (lf 93467615510536) (lf 2023663) (lf 2023663)))) (node (node (node (lf 4765048839) (lf 3391789) (lf 14764703764) (lf 4765048839)) (node (lf 22542605918217) (lf 878301994572759086) (lf 8560181064089500958776) (lf 22542605918217)) (node (lf 15503843527) (lf 927827290783072284) (lf 15503843527) (lf 15503843527)) (node (lf 16040943819) (lf 136347764326484) (lf 16040943819) (lf 16040943819))) (node (node (lf 10537246853) (lf 3424599) (lf 720932) (lf 10537246853)) (node (lf 129754989961356) (lf 963875884313002048) (lf 9003056064037875679324) (lf 129754989961356)) (node (lf 1513271053890756686) (lf 8855364989270316662824) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 16577896691) (lf 122609640030244) (lf 16577896691) (lf 16577896691))) (node (node (lf 12282159251) (lf 3539327) (lf 127554489745446) (lf 12282159251)) (node (lf 101717107957927) (lf 6420169578360718196752) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297300) (lf 819750796135940142) (lf 1549304248956297300) (lf 1549304248956297300)) (node (lf 1153058410315284712) (lf 1099000916571226162) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 778263) (lf 1080953531236483100) (lf 13154058308) (lf 778263)) (node (lf 68723570860061) (lf 927820693713305616) (lf 68723570860061) (lf 68723570860061)) (node (lf 7852597349) (lf 1080966172667183162) (lf 7852597349) (lf 7852597349)) (node (lf 8657969217) (lf 9395404812) (lf 8657969217) (lf 8657969217)))) (node (node (node (lf 1188972292932182022) (lf 3359035) (lf 882808885621522452) (lf 1188972292932182022)) (node (lf 128105521160329) (lf 95663954616366) (lf 8117450201319434911804) (lf 128105521160329)) (node (lf 1663051) (lf 981870488995971100) (lf 1663051) (lf 1663051)) (node (lf 13429788193594314358828) (lf 122604673597448) (lf 13429788193594314358828) (lf 13429788193594314358828))) (node (node (lf 13892706443) (lf 3514795) (lf 846777889042399268) (lf 13892706443)) (node (lf 1466419) (lf 963883583041880142) (lf 1466419) (lf 1466419)) (node (lf 1089988771729391762) (lf 981877086065737768) (lf 1089988771729391762) (lf 1089988771729391762)) (node (lf 8121131109) (lf 12819185706) (lf 8121131109) (lf 8121131109))) (node (node (lf 3959660571) (lf 819744752043212816) (lf 11409162282) (lf 3959660571)) (node (lf 35737953558569) (lf 756683907872915472) (lf 35737953558569) (lf 35737953558569)) (node (lf 68725987057755) (lf 864786794288775214) (lf 68725987057755) (lf 68725987057755)) (node (lf 16846250203) (lf 122609103142986) (lf 16846250203) (lf 16846250203))) (node (node (lf 8191210140627507527822) (lf 878307491728326696) (lf 129755928952906) (lf 8191210140627507527822)) (node (lf 105565801365676) (lf 9150666003643397701648) (lf 105565801365676) (lf 105565801365676)) (node (lf 7047274567) (lf 981890277923520576) (lf 7047274567) (lf 7047274567)) (node (lf 3326211) (lf 8117333081340843999244) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1204359) (lf 3227925) (lf 8707854071681992327180) (lf 1204359)) (node (lf 1400995) (lf 107213659013160) (lf 129757942218856) (lf 1400995)) (node (lf 141300197728441) (lf 774704903452196892) (lf 141300197728441) (lf 141300197728441)) (node (lf 66528037642281) (lf 1080977167783460942) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9597722763) (lf 3162439) (lf 120952453791764) (lf 9597722763)) (node (lf 129205167022219) (lf 1080963977066709046) (lf 9002956971651933814852) (lf 129205167022219)) (node (lf 15906414733) (lf 7600842277067709333544) (lf 15906414733) (lf 15906414733)) (node (lf 16040911023) (lf 105015306240020) (lf 16040911023) (lf 16040911023))) (node (node (lf 87970662170764) (lf 3441009) (lf 1098989367538040868) (lf 87970662170764)) (node (lf 4094058517) (lf 13087244372) (lf 4094058517) (lf 4094058517)) (node (lf 51132995510293) (lf 7896071249239915102252) (lf 51132995510293) (lf 51132995510293)) (node (lf 16712130791) (lf 1564760) (lf 16712130791) (lf 16712130791))) (node (node (lf 51131384569869) (lf 1116982327450206224) (lf 11946033202) (lf 51131384569869)) (node (lf 32439015923739) (lf 7895990169053459496976) (lf 32439015923739) (lf 32439015923739)) (node (lf 1827023) (lf 1116988373421981742) (lf 1827023) (lf 1827023)) (node (lf 1007711) (lf 1099008066416705644) (lf 1007711) (lf 1007711)))) (node (node (node (lf 2483200005) (lf 3326245) (lf 846767993437601812) (lf 2483200005)) (node (lf 96218610196615) (lf 963877534184423468) (lf 1098976173398556722) (lf 96218610196615)) (node (lf 1459221260487139394) (lf 7084387479601361141788) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 16175145129) (lf 117654187327572) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887652997285959254020) (lf 3490127) (lf 93463857414180) (lf 9887652997285959254020)) (node (lf 59927477723149) (lf 102265520914490) (lf 9002956974950468698186) (lf 59927477723149)) (node (lf 113813078204559) (lf 9150422822457658785832) (lf 113813078204559) (lf 113813078204559)) (node (lf 132507124990184) (lf 105014769303588) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1946329093) (lf 3375485) (lf 93469628776486) (lf 1946329093)) (node (lf 11363716799950563344404) (lf 131954482479200) (lf 11363716799950563344404) (lf 11363716799950563344404)) (node (lf 135804116066455) (lf 9150548925446248644652) (lf 135804116066455) (lf 135804116066455)) (node (lf 113643749955258445950943288) (lf 1004413779524010034) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 990895282853224602) (lf 878304192388087836) (lf 107764756545596) (lf 990895282853224602)) (node (lf 9224227824150619963546) (lf 837748701971038224) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1925351) (lf 1116992771199860790) (lf 1925351) (lf 1925351)) (node (lf 1958079) (lf 107761266884616) (lf 1958079) (lf 1958079)))) (node (node (node (lf 13355786375) (lf 3457327) (lf 846774590507466772) (lf 13355786375)) (node (lf 57727112241161) (lf 864786796906020910) (lf 9002920936257845018680) (lf 57727112241161)) (node (lf 127008023109831) (lf 963856087936303132) (lf 127008023109831) (lf 127008023109831)) (node (lf 15772246187) (lf 1117010363385905238) (lf 15772246187) (lf 15772246187))) (node (node (lf 1171471) (lf 3359067) (lf 16375513124) (lf 1171471)) (node (lf 11142328850567594852390) (lf 105559559241763) (lf 11142328850567594852390) (lf 11142328850567594852390)) (node (lf 50033618231379) (lf 981877083783987240) (lf 50033618231379) (lf 50033618231379)) (node (lf 16577880275) (lf 129755190755364) (lf 16577880275) (lf 16577880275))) (node (node (lf 14429905047) (lf 102265520676922) (lf 9002812839971183280166) (lf 14429905047)) (node (lf 135802102669479) (lf 7600761199080276983824) (lf 135802102669479) (lf 135802102669479)) (node (lf 51133398212635) (lf 837765193840148526) (lf 51133398212635) (lf 51133398212635)) (node (lf 1153058410315186360) (lf 122607895248952) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1319055) (lf 89620667662364) (lf 134153572876356) (lf 1319055)) (node (lf 35738221912093) (lf 981863889644453904) (lf 35738221912093) (lf 35738221912093)) (node (lf 7315693637) (lf 9150566947541339553850) (lf 7315693637) (lf 7315693637)) (node (lf 17248952513) (lf 801717702841630732) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 11342520455) (lf 3506491) (lf 103359999082516) (lf 11342520455)) (node (lf 1044936279962468488) (lf 1116988376039227438) (lf 909830484191166524) (lf 1044936279962468488)) (node (lf 12175328519691862294538) (lf 9150666010240467468316) (lf 12175328519691862294538) (lf 12175328519691862294538)) (node (lf 16175177901) (lf 105012755857420) (lf 16175177901) (lf 16175177901))) (node (node (lf 7600842263877932630150) (lf 3260771) (lf 1062950674377408548) (lf 7600842263877932630150)) (node (lf 3959840787) (lf 113262784675918) (lf 3959840787) (lf 3959840787)) (node (lf 48933972369477) (lf 9150666016837537234984) (lf 48933972369477) (lf 48933972369477)) (node (lf 112434676557187077582389332) (lf 1099000916034355242) (lf 112434676557187077582389332) (lf 112434676557187077582389332))) (node (node (lf 6107389979) (lf 864770297587589136) (lf 127554758180906) (lf 6107389979)) (node (lf 8120705081) (lf 8855193839290336739344) (lf 8120705081) (lf 8120705081)) (node (lf 68725718605853) (lf 963865983540953134) (lf 68725718605853) (lf 68725718605853)) (node (lf 68727732084845) (lf 1062972121162809418) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 6509830173) (lf 963862690173468712) (lf 14764703824) (lf 6509830173)) (node (lf 105565801250972) (lf 6420223628153316507676) (lf 105565801250972) (lf 105565801250972)) (node (lf 6912794663) (lf 105561438453824) (lf 6912794663) (lf 6912794663)) (node (lf 3227913) (lf 103363488743436) (lf 3227913) (lf 3227913)))))) (node (node (node (node (node (lf 90117) (lf 3244301) (lf 127552744914956) (lf 90117)) (node (lf 10805813393) (lf 92369916264488) (lf 120960372670546) (lf 10805813393)) (node (lf 1581247) (lf 7895963154052764991516) (lf 1581247) (lf 1581247)) (node (lf 15638257831) (lf 9150566950839874437184) (lf 15638257831) (lf 15638257831))) (node (node (lf 1122437) (lf 3440961) (lf 990899676335603732) (lf 1122437)) (node (lf 58827831894059) (lf 864791194952532022) (lf 9002956967253887303740) (lf 58827831894059)) (node (lf 14698504331) (lf 6862963506918730334248) (lf 14698504331) (lf 14698504331)) (node (lf 7584211023) (lf 1004400582834143244) (lf 7584211023) (lf 7584211023))) (node (node (lf 44531361882121) (lf 3211625) (lf 990895278289027108) (lf 44531361882121)) (node (lf 133603213598867) (lf 113262784905294) (lf 133603213598867) (lf 133603213598867)) (node (lf 51132995624981) (lf 783720899605282860) (lf 51132995624981) (lf 51132995624981)) (node (lf 16443654372) (lf 12617244732) (lf 16443654372) (lf 16443654372))) (node (node (lf 12550627475) (lf 927848735286345744) (lf 828755795830571050) (lf 12550627475)) (node (lf 136902151184567) (lf 7600833256674315042832) (lf 136902151184567) (lf 136902151184567)) (node (lf 12839492372788973043740) (lf 95665833803822) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 114852675792889672658419772) (lf 134155384815696) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 1597579) (lf 3473693) (lf 103358119837716) (lf 1597579)) (node (lf 6778363941) (lf 837764099630121004) (lf 828760193877082162) (lf 6778363941)) (node (lf 1153027620231119008) (lf 9150359765465805717532) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 13282196226605860028456) (lf 8855401038958056620110) (lf 13282196226605860028456) (lf 13282196226605860028456))) (node (node (lf 13624270987) (lf 3342663) (lf 1099005860212703252) (lf 13624270987)) (node (lf 8633913991695749628042) (lf 107214598537270) (lf 9003002007648207601732) (lf 8633913991695749628042)) (node (lf 129757137682572) (lf 783718702461075496) (lf 129757137682572) (lf 129757137682572)) (node (lf 62129856946257) (lf 107764957872148) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 3422724115) (lf 3391859) (lf 990907372917112868) (lf 3422724115)) (node (lf 4094107685) (lf 1080981571400237142) (lf 4094107685) (lf 4094107685)) (node (lf 1761367) (lf 927836086876094508) (lf 1761367) (lf 1761367)) (node (lf 16577781975) (lf 15570108511) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663780156267462668) (lf 756694358065217564) (lf 103366441533496) (lf 85837127663780156267462668)) (node (lf 103916399648939) (lf 6863008529720864587792) (lf 103916399648939) (lf 103916399648939)) (node (lf 106390194929471083827036192) (lf 864791190456238134) (lf 106390194929471083827036192) (lf 106390194929471083827036192)) (node (lf 2105591) (lf 9126969352) (lf 2105591) (lf 2105591)))) (node (node (node (lf 13221601413) (lf 3375401) (lf 12616957972) (lf 13221601413)) (node (lf 6715398561535624495238) (lf 1080958479508570156) (lf 9003001997752602951730) (lf 6715398561535624495238)) (node (lf 1876165) (lf 7600923335263932383260) (lf 1876165) (lf 1876165)) (node (lf 7315742795) (lf 1117012562409111636) (lf 7315742795) (lf 7315742795))) (node (node (lf 11610988683) (lf 3342673) (lf 12348489764) (lf 11610988683)) (node (lf 130303739125901) (lf 1116999922454822970) (lf 1099005860212703312) (lf 130303739125901)) (node (lf 1071978770998050958) (lf 8043645199630836695080) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 8255348851) (lf 105015977410596) (lf 8255348851) (lf 8255348851))) (node (node (lf 5838659603) (lf 3539325) (lf 107763280150566) (lf 5838659603)) (node (lf 65424633258023) (lf 1117024662070427760) (lf 65424633258023) (lf 65424633258023)) (node (lf 9076798001593970114710) (lf 1080958476085887020) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 136905775554793) (lf 1004423675128807474) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 270359) (lf 89620667334684) (lf 12617187388) (lf 270359)) (node (lf 35738222026781) (lf 864770298930003984) (lf 35738222026781) (lf 35738222026781)) (node (lf 1925315) (lf 8043645209526441345082) (lf 1925315) (lf 1925315)) (node (lf 8658067569) (lf 120955406614536) (lf 8658067569) (lf 8658067569)))) (node (node (node (lf 13356032135) (lf 3424565) (lf 97862440861716) (lf 13356032135)) (node (lf 10920724715757726105608) (lf 107214061338670) (lf 1062950674377670712) (lf 10920724715757726105608)) (node (lf 15637979273) (lf 85770229153820) (lf 15637979273) (lf 15637979273)) (node (lf 68726792478765) (lf 1117012562409160794) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5301723147) (lf 3277149) (lf 97861903990820) (lf 5301723147)) (node (lf 131403384971407) (lf 1080971125838446656) (lf 131403384971407) (lf 131403384971407)) (node (lf 102158438020456222074355730) (lf 963862685677174824) (lf 102158438020456222074355730) (lf 102158438020456222074355730)) (node (lf 9224480056519836713138) (lf 14966636582) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12349341846) (lf 734172510832263184) (lf 91265371340838) (lf 12349341846)) (node (lf 9076653869361651925142) (lf 702640715028725776) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9224371956933029675210) (lf 7600923345159537033262) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 8389615707) (lf 1099000917242314812) (lf 8389615707) (lf 8389615707))) (node (node (lf 1564827) (lf 878296496611885096) (lf 127556637229126) (lf 1564827)) (node (lf 8389107741) (lf 963849491537641488) (lf 8389107741) (lf 8389107741)) (node (lf 15906709733) (lf 1080966173472718906) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 1098955282677268492) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3408145) (lf 828739303156154380) (lf 77978150488493595035746308)) (node (lf 12953329809) (lf 1080971124227833896) (lf 14764703832) (lf 12953329809)) (node (lf 1581121) (lf 9150341751067296202780) (lf 1581121) (lf 1581121)) (node (lf 16577781927) (lf 105561438552128) (lf 16577781927) (lf 16577781927))) (node (node (lf 11342585993) (lf 3547567) (lf 1098987168514752532) (lf 11342585993)) (node (lf 102816082665643) (lf 107214598209590) (lf 9003002003250161090620) (lf 102816082665643)) (node (lf 15906463941) (lf 7895981175048344272936) (lf 15906463941) (lf 15906463941)) (node (lf 16175194347) (lf 1099000914021089292) (lf 16175194347) (lf 16175194347))) (node (node (lf 10035389081661512728588) (lf 3195245) (lf 990899676335603748) (lf 10035389081661512728588)) (node (lf 1089973376418857106) (lf 10939531348) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 51133264076869) (lf 7084369473998944649260) (lf 51133264076869) (lf 51133264076869)) (node (lf 8121147479) (lf 13289119814) (lf 8121147479) (lf 8121147479))) (node (node (lf 14698373275) (lf 963877532305375248) (lf 1098971775352111146) (lf 14698373275)) (node (lf 12953526441) (lf 8855211853688846254096) (lf 12953526441) (lf 12953526441)) (node (lf 1826911) (lf 8855419035764380090414) (lf 1826911) (lf 1826911)) (node (lf 114852675792886373586534460) (lf 1062972121699680338) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 872488965) (lf 3473695) (lf 115454224138260) (lf 872488965)) (node (lf 25841275035655) (lf 864785690951942188) (lf 846774592386596914) (lf 25841275035655)) (node (lf 614467) (lf 783712103512260636) (lf 614467) (lf 614467)) (node (lf 15638257833) (lf 981897976786665550) (lf 15638257833) (lf 15638257833))) (node (node (lf 7453250302387237781643) (lf 3260747) (lf 801731996492808228) (lf 7453250302387237781643)) (node (lf 59926403964965) (lf 927848738104918074) (lf 1098987168514834502) (lf 59926403964965)) (node (lf 44535523139655) (lf 819747497601056808) (lf 44535523139655) (lf 44535523139655)) (node (lf 13577380161132323242064) (lf 12818513940) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 14161207443) (lf 3408249) (lf 129749620555812) (lf 14161207443)) (node (lf 7852204053) (lf 119859854442586) (lf 7852204053) (lf 7852204053)) (node (lf 48934106488855) (lf 981879282807242796) (lf 48934106488855) (lf 48934106488855)) (node (lf 2039929) (lf 16375513183) (lf 2039929) (lf 2039929))) (node (node (lf 121508719730843) (lf 774708756574732316) (lf 12348686392) (lf 121508719730843)) (node (lf 138001394393259) (lf 819734303461523472) (lf 138001394393259) (lf 138001394393259)) (node (lf 942183) (lf 100062001266742) (lf 942183) (lf 942183)) (node (lf 2056439) (lf 801715503818375176) (lf 2056439) (lf 2056439)))) (node (node (node (lf 4764803079) (lf 3244331) (lf 655380) (lf 4764803079)) (node (lf 8486322024707295297670) (lf 94568939749420) (lf 8117414170323392626744) (lf 8486322024707295297670)) (node (lf 12027736546106338197510) (lf 8855301932278463594524) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 16846266603) (lf 8322285652) (lf 16846266603) (lf 16846266603))) (node (node (lf 10537279629) (lf 3424597) (lf 13556596772) (lf 10537279629)) (node (lf 129753983303820) (lf 927848738507571264) (lf 8560280157574954451026) (lf 129753983303820)) (node (lf 53331750412305) (lf 864783495753891880) (lf 53331750412305) (lf 53331750412305)) (node (lf 8255332403) (lf 122608834625572) (lf 8255332403) (lf 8255332403))) (node (node (lf 1237127) (lf 3441023) (lf 115459861659686) (lf 1237127)) (node (lf 93696104730989123407855654) (lf 136352529088632) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 66526963769429) (lf 1080958476891324460) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956283577) (lf 1062947375842844722) (lf 141303956283577) (lf 141303956283577))) (node (node (lf 221199) (lf 981891931620196380) (lf 134153036005436) (lf 221199)) (node (lf 8389107771) (lf 8855301925681393827856) (lf 8389107771) (lf 8389107771)) (node (lf 1597603) (lf 864793391358541882) (lf 1597603) (lf 1597603)) (node (lf 8658034785) (lf 9002812823478508863496) (lf 8658034785) (lf 8658034785)))) (node (node (node (lf 1188959098322862084) (lf 3473719) (lf 846777889042399252) (lf 1188959098322862084)) (node (lf 101716168335497) (lf 981891932828155950) (lf 7305793462074738245692) (lf 101716168335497)) (node (lf 127556637982856) (lf 963856090486456348) (lf 127556637982856) (lf 127556637982856)) (node (lf 13429734148749317144620) (lf 131949717749856) (lf 13429734148749317144620) (lf 13429734148749317144620))) (node (node (lf 11745239183) (lf 3440993) (lf 1044932977064558628) (lf 11745239183)) (node (lf 1071961176664260750) (lf 107215269625920) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 133605361344659) (lf 981877084186689576) (lf 133605361344659) (lf 133605361344659)) (node (lf 68727597867093) (lf 1004411579695415334) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 1269787) (lf 774708755769425936) (lf 107763548586026) (lf 1269787)) (node (lf 4362543159) (lf 6862945479326081286160) (lf 4362543159) (lf 4362543159)) (node (lf 9224371956382669815962) (lf 864786792409727022) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 8255135803) (lf 1099000917779185732) (lf 8255135803) (lf 8255135803))) (node (node (lf 1826967) (lf 837761900606865448) (lf 13556711498) (lf 1826967)) (node (lf 103916399599773) (lf 1080943082923098128) (lf 103916399599773) (lf 103916399599773)) (node (lf 15906676933) (lf 8855365002464456196160) (lf 15906676933) (lf 15906676933)) (node (lf 3285391) (lf 6936741460621285212172) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1335429) (lf 3522833) (lf 1044912086343942156) (lf 1335429)) (node (lf 352291) (lf 92367298560035) (lf 127558113624156) (lf 352291)) (node (lf 11806492703664705601568) (lf 6862963500321660567580) (lf 11806492703664705601568) (lf 11806492703664705601568)) (node (lf 66528037642343) (lf 963883575726997582) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 5033271307) (lf 3260741) (lf 990907372917112852) (lf 5033271307)) (node (lf 129205167038635) (lf 981891933365026870) (lf 945863679793578052) (lf 129205167038635)) (node (lf 15906463885) (lf 9150359772062875484200) (lf 15906463885) (lf 15906463885)) (node (lf 16040943823) (lf 1564692) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520417976457) (lf 3285391) (lf 108857557303332) (lf 88520417976457)) (node (lf 3825623061) (lf 136350381572180) (lf 3825623061) (lf 3825623061)) (node (lf 48933972254741) (lf 8855274919476792344620) (lf 48933972254741) (lf 48933972254741)) (node (lf 7986798647) (lf 778320) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537050976269) (lf 107212048171024) (lf 103366038880306) (lf 33537050976269)) (node (lf 1116998273120780456) (lf 7084333429808762830864) (lf 1116998273120780456) (lf 1116998273120780456)) (node (lf 778319) (lf 95665833902126) (lf 778319) (lf 778319)) (node (lf 1056863) (lf 134155384815704) (lf 1056863) (lf 1056863)))) (node (node (node (lf 1409392645) (lf 3195173) (lf 129749620129812) (lf 1409392645)) (node (lf 88859811120682653817520134) (lf 94568939421740) (lf 882803389405626418) (lf 88859811120682653817520134)) (node (lf 1663171) (lf 819740899725983772) (lf 1663171) (lf 1663171)) (node (lf 15638241449) (lf 9150666037728258162766) (lf 15638241449) (lf 15638241449))) (node (node (lf 24740957921293) (lf 3408207) (lf 846770192460890148) (lf 24740957921293)) (node (lf 33538124849165) (lf 963877535123947578) (lf 9003002008747719229510) (lf 33538124849165)) (node (lf 100949364644900102929465358) (lf 7084387486198430908456) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 141303419347177) (lf 134153237331988) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 945853788618670227) (lf 3539321) (lf 1062977062656868388) (lf 945853788618670227)) (node (lf 7852040213) (lf 119857707188314) (lf 7852040213) (lf 7852040213)) (node (lf 103367511432038939215052822) (lf 94566322176044) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 66528305946681) (lf 882810542271004722) (lf 66528305946681) (lf 66528305946681))) (node (node (lf 121508719730829) (lf 819744752848519196) (lf 127555697705016) (lf 121508719730829)) (node (lf 7010609527555859234970) (lf 7084387473004291375120) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1990885) (lf 8855401025763917086774) (lf 1990885) (lf 1990885)) (node (lf 2023647) (lf 97865662087176) (lf 2023647) (lf 2023647)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 15570108436) (lf 9597689991)) (node (lf 57727112241189) (lf 837765199141748782) (lf 9002902921859335503928) (lf 57727112241189)) (node (lf 13893165191) (lf 7896134290838605381660) (lf 13893165191) (lf 13893165191)) (node (lf 16040943787) (lf 981902372954128470) (lf 16040943787) (lf 16040943787))) (node (node (lf 11610988677) (lf 3490135) (lf 14764703780) (lf 11610988677)) (node (lf 1433647) (lf 963877535526600768) (lf 9003074085033454960744) (lf 1433647)) (node (lf 1513271052884099088) (lf 9150512894450206359592) (lf 1513271052884099088) (lf 1513271052884099088)) (node (lf 16846332147) (lf 14965997604) (lf 16846332147) (lf 16846332147))) (node (node (lf 14429642899) (lf 89619861889040) (lf 129753513033766) (lf 14429642899)) (node (lf 101717107957911) (lf 6715317483540607893520) (lf 101717107957911) (lf 101717107957911)) (node (lf 1794139) (lf 8855256906177794457646) (lf 1794139) (lf 1794139)) (node (lf 9445854497302812360888) (lf 1004410481391730744) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 86441664369572614215221262) (lf 1080971123422527516) (lf 120959433146436) (lf 86441664369572614215221262)) (node (lf 4362575917) (lf 9150512881256066826256) (lf 4362575917) (lf 4362575917)) (node (lf 7047258181) (lf 102262903570490) (lf 7047258181) (lf 7047258181)) (node (lf 8657838145) (lf 990868890009632780) (lf 8657838145) (lf 8657838145)))) (node (node (node (lf 1188972292932182020) (lf 3391803) (lf 891816085010481172) (lf 1188972292932182020)) (node (lf 101166412513416) (lf 107214061436974) (lf 8707746011679214305340) (lf 101166412513416)) (node (lf 58829979639883) (lf 1080949679992864796) (lf 58829979639883) (lf 58829979639883)) (node (lf 16175177963) (lf 1004393985495842824) (lf 16175177963) (lf 16175177963))) (node (node (lf 11745222791) (lf 3539297) (lf 101160438923300) (lf 11745222791)) (node (lf 3959873587) (lf 981897979403911246) (lf 3959873587) (lf 3959873587)) (node (lf 1089990970752647314) (lf 1080956277062631464) (lf 1089990970752647314) (lf 1089990970752647314)) (node (lf 8121131093) (lf 860285396771553322) (lf 8121131093) (lf 8121131093))) (node (node (lf 6107144219) (lf 878301992559493136) (lf 115460130095146) (lf 6107144219)) (node (lf 66524816023607) (lf 7895963147455695224848) (lf 66524816023607) (lf 66524816023607)) (node (lf 53332555816989) (lf 927837186387722286) (lf 53332555816989) (lf 53332555816989)) (node (lf 16846250171) (lf 1004418179181199434) (lf 16846250171) (lf 16846250171))) (node (node (lf 1318945) (lf 927833893154439208) (lf 134153975529546) (lf 1318945)) (node (lf 105565801365660) (lf 1080943083728535568) (lf 105565801365660) (lf 105565801365660)) (node (lf 7047274535) (lf 105559559405632) (lf 7047274535) (lf 7047274535)) (node (lf 3350935) (lf 9002776796880513089548) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1335431) (lf 3277077) (lf 9003001976861882023948) (lf 1335431)) (node (lf 1466531) (lf 783720904101576748) (lf 134155988795496) (lf 1466531)) (node (lf 869299194305118368) (lf 7895981168451274506268) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 13282196226605860044900) (lf 1117005965339295822) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 10403029131) (lf 3211591) (lf 127550328864788) (lf 10403029131)) (node (lf 6862972516324592599178) (lf 1080971125167358006) (lf 990899676335767620) (lf 6862972516324592599178)) (node (lf 15906611341) (lf 783718699776720936) (lf 15906611341) (lf 15906611341)) (node (lf 16040714415) (lf 122607492284436) (lf 16040714415) (lf 16040714415))) (node (node (lf 87970662170760) (lf 3457393) (lf 120952453726244) (lf 87970662170760)) (node (lf 7852236851) (lf 981902379597906006) (lf 7852236851) (lf 7852236851)) (node (lf 64327672045589) (lf 864785692898099244) (lf 64327672045589) (lf 64327672045589)) (node (lf 16712130775) (lf 1826904) (lf 16712130775) (lf 16712130775))) (node (node (lf 85835946946058649289785356) (lf 1116999919636250640) (lf 11946098738) (lf 85835946946058649289785356)) (node (lf 67623924949035) (lf 783705506442493968) (lf 67623924949035) (lf 67623924949035)) (node (lf 53332555800657) (lf 837769592691966006) (lf 53332555800657) (lf 53332555800657)) (node (lf 1007679) (lf 630578715964833800) (lf 1007679) (lf 1007679)))) (node (node (node (lf 4630683653) (lf 3162407) (lf 91265370996756) (lf 4630683653)) (node (lf 127005338443943) (lf 981879287706239020) (lf 9002956961756329164850) (lf 127005338443943)) (node (lf 1459212463387459588) (lf 837755299040804892) (lf 1459212463387459588) (lf 1459212463387459588)) (node (lf 16712016041) (lf 1080981565829988436) (lf 16712016041) (lf 16712016041))) (node (node (lf 9887652997286160605188) (lf 3539279) (lf 945849385739436068) (lf 9887652997286160605188)) (node (lf 11068532865973856059404) (lf 107214866743354) (lf 1098989367538155594) (lf 11068532865973856059404)) (node (lf 131405532717199) (lf 837761897989619752) (lf 131405532717199) (lf 131405532717199)) (node (lf 140753663541484) (lf 1564708) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 5704491029) (lf 3391869) (lf 6936741474914936373286) (lf 5704491029)) (node (lf 11363716799950965997588) (lf 136350381572192) (lf 11363716799950965997588) (lf 11363716799950965997588)) (node (lf 1108007568553951430) (lf 963864886579478572) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 113643749955258445950812216) (lf 122607492530226) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 8117414157133615939724) (lf 864780749122306076) (lf 108864268189756) (lf 8117414157133615939724)) (node (lf 9224227823600260169882) (lf 8855274904083629555728) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 100063880413238) (lf 1990887) (lf 1990887)) (node (lf 1827007) (lf 108860778528776) (lf 1827007) (lf 1827007)))) (node (node (node (lf 11208351879) (lf 3506479) (lf 882803388063301652) (lf 11208351879)) (node (lf 31338833158153) (lf 864786790463569966) (lf 101160975990840) (lf 31338833158153)) (node (lf 8486466157489704943750) (lf 981870486714220572) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9224444023324234301610) (lf 117656066457686) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140973579) (lf 3391835) (lf 828760191729549348) (lf 1140973579)) (node (lf 11142328850567594852366) (lf 105564055797824) (lf 11142328850567594852366) (lf 11142328850567594852366)) (node (lf 47834460741651) (lf 92365419872296) (lf 47834460741651) (lf 47834460741651)) (node (lf 16577880243) (lf 129757338239012) (lf 16577880243) (lf 16577880243))) (node (node (lf 12416376969) (lf 105564055560256) (lf 6936804525309719674918) (lf 12416376969)) (node (lf 100617327796375) (lf 702640712344371216) (lf 100617327796375) (lf 100617327796375)) (node (lf 104575551798932480008470554) (lf 837765194645454894) (lf 104575551798932480008470554) (lf 104575551798932480008470554)) (node (lf 1153058410180968632) (lf 1098983324787834936) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1564833) (lf 107212853706780) (lf 13288210502) (lf 1564833)) (node (lf 68723839311917) (lf 79171280338960) (lf 68723839311917) (lf 68723839311917)) (node (lf 7315693605) (lf 1080966172667281466) (lf 7315693605) (lf 7315693605)) (node (lf 141303889133760) (lf 846753699786424332) (lf 141303889133760) (lf 141303889133760)))) (node (node (node (lf 1122439) (lf 3522875) (lf 1044938474622779412) (lf 1122439)) (node (lf 127555698237576) (lf 95668451377198) (lf 909830484728037436) (lf 127555698237576)) (node (lf 14698537163) (lf 1080949680798302236) (lf 14698537163) (lf 14698537163)) (node (lf 15906676909) (lf 105012755988492) (lf 15906676909) (lf 15906676909))) (node (node (lf 1187857) (lf 3309923) (lf 1098979471933243428) (lf 1187857)) (node (lf 63225878437907) (lf 1080977171206242382) (lf 63225878437907) (lf 63225878437907)) (node (lf 64327403610195) (lf 1080956277868068904) (lf 64327403610195) (lf 64327403610195)) (node (lf 136355885498596) (lf 12819251250) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537361555) (lf 864780748316999696) (lf 129753781469226) (lf 10537361555)) (node (lf 8120639529) (lf 9150341744470226436112) (lf 8120639529) (lf 8120639529)) (node (lf 68725987057749) (lf 981880382318870574) (lf 68725987057749) (lf 68725987057749)) (node (lf 68727732019293) (lf 1099000918181838922) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 4362346513) (lf 963877533915988008) (lf 15570108496) (lf 4362346513)) (node (lf 532543) (lf 6715371533333206204444) (lf 532543) (lf 532543)) (node (lf 108203214782563847118569510) (lf 8043744292016778559552) (lf 108203214782563847118569510) (lf 108203214782563847118569510)) (node (lf 3293449) (lf 107761535320076) (lf 3293449) (lf 3293449)))))) (node (node (node (node (node (lf 548869) (lf 3293453) (lf 129751768203276) (lf 548869)) (node (lf 12953329821) (lf 92365419733032) (lf 127557442535506) (lf 12953329821)) (node (lf 1564859) (lf 8043537106642709839900) (lf 1564859) (lf 1564859)) (node (lf 16040911047) (lf 981890280205271104) (lf 16040911047) (lf 16040911047))) (node (node (lf 11342520453) (lf 3473729) (lf 1062957271447273492) (lf 11342520453)) (node (lf 90068884532267570048622626) (lf 878307492667850806) (lf 990895278289256508) (lf 90068884532267570048622626)) (node (lf 129207314800843) (lf 7084324435803647606824) (lf 129207314800843) (lf 129207314800843)) (node (lf 7584210991) (lf 1004411577950584844) (lf 7584210991) (lf 7584210991))) (node (node (lf 10035172900632860393480) (lf 3309929) (lf 1098981670956531748) (lf 10035172900632860393480)) (node (lf 837769598262853778) (lf 117658683621460) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 64327135158341) (lf 8855220876281263800364) (lf 64327135158341) (lf 64327135158341)) (node (lf 16645005540) (lf 14966816828) (lf 16645005540) (lf 16645005540))) (node (node (lf 14698111123) (lf 89619862028304) (lf 8117414162626811232298) (lf 14698111123)) (node (lf 12416639145) (lf 774698306382430224) (lf 12416639145) (lf 12416639145)) (node (lf 12839492374438441811996) (lf 963865984212058158) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 114852675792889672658288700) (lf 122609640079442) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3490077) (lf 107756703219732) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 878304193461829676) (lf 9002839868166017318962) (lf 88255274378863047984037892)) (node (lf 1597507) (lf 774704906136551452) (lf 1597507) (lf 1597507)) (node (lf 136905372803303) (lf 9150548944137946316878) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 11476885643) (lf 3162443) (lf 1099008059235991572) (lf 11476885643)) (node (lf 1417261) (lf 864793393975787578) (lf 8707908145663846449220) (lf 1417261)) (node (lf 1062970471896088716) (lf 7084369471799921393704) (lf 1062970471896088716) (lf 1062970471896088716)) (node (lf 62129722695761) (lf 122608834625556) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 5570207763) (lf 3277173) (lf 1098993765584617508) (lf 5570207763)) (node (lf 7852236857) (lf 1117010368419266646) (lf 7852236857) (lf 7852236857)) (node (lf 48934106587207) (lf 927836087681400876) (lf 48934106587207) (lf 48934106587207)) (node (lf 16577781943) (lf 15571083368) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663781805736230924) (lf 756690503801831452) (lf 107764488110136) (lf 85837127663781805736230924)) (node (lf 103916399648923) (lf 7084369458605781860368) (lf 103916399648923) (lf 103916399648923)) (node (lf 843877) (lf 8855301946572114755638) (lf 843877) (lf 843877)) (node (lf 2105583) (lf 801715503818244104) (lf 2105583) (lf 2105583)))) (node (node (node (lf 107761535877253) (lf 3424553) (lf 13153894420) (lf 107761535877253)) (node (lf 8486322024707362447522) (lf 1080971124496269356) (lf 9003056040948131495986) (lf 8486322024707362447522)) (node (lf 1613957) (lf 864776895999770652) (lf 1613957) (lf 1613957)) (node (lf 7315742763) (lf 119855089664084) (lf 7315742763) (lf 7315742763))) (node (node (lf 86321394720901) (lf 3277139) (lf 12616957988) (lf 86321394720901)) (node (lf 130304812884109) (lf 102265521143866) (lf 990907372917162066) (lf 130304812884109)) (node (lf 1071978770998018190) (lf 864783493874843688) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679251) (lf 122608163455012) (lf 7852679251) (lf 7852679251))) (node (node (lf 5838659591) (lf 3359103) (lf 108862791794726) (lf 5838659591)) (node (lf 65424633258007) (lf 131952335093872) (lf 65424633258007) (lf 65424633258007)) (node (lf 53332287348821) (lf 1116987273641721900) (lf 53332287348821) (lf 53332287348821)) (node (lf 136905775554745) (lf 1044940128856637490) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 270351) (lf 107212853379100) (lf 120958896275516) (lf 270351)) (node (lf 68723839311931) (lf 7896071233846752313360) (lf 68723839311931) (lf 68723839311931)) (node (lf 1925283) (lf 864793389479493690) (lf 1925283) (lf 1925283)) (node (lf 8658067553) (lf 127552476479496) (lf 8658067553) (lf 8658067553)))) (node (node (node (lf 7305658333200028598407) (lf 3359031) (lf 1044932977064558612) (lf 7305658333200028598407)) (node (lf 10920940896786378440740) (lf 963865988708352046) (lf 1098979471933505592) (lf 10920940896786378440740)) (node (lf 15570878660) (lf 963856088607408156) (lf 15570878660) (lf 15570878660)) (node (lf 68727060930661) (lf 119855089713242) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 5301985295) (lf 3318163) (lf 945853783786012708) (lf 5301985295)) (node (lf 131403384938639) (lf 1116998271643877440) (lf 131403384938639) (lf 131403384938639)) (node (lf 133605361377491) (lf 8855401018067335692328) (lf 133605361377491) (lf 133605361377491)) (node (lf 2007157) (lf 1004400584578973734) (lf 2007157) (lf 2007157))) (node (node (lf 12349259912) (lf 878287698908119056) (lf 1062940778772955174) (lf 12349259912)) (node (lf 9076653869361651826838) (lf 6346436645261274316816) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 8191345281055680184474) (lf 864786791604420654) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 8389615675) (lf 1004418178778546244) (lf 8389615675) (lf 8389615675))) (node (node (lf 1826971) (lf 878297596123529256) (lf 129755660517446) (lf 1826971)) (node (lf 68723570745373) (lf 9150548910053085855760) (lf 68723570745373) (lf 68723570745373)) (node (lf 16443580645) (lf 1116994970491748410) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 6272640659568023879692) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 1106053) (lf 3440913) (lf 8560117989505461846028) (lf 1106053)) (node (lf 1335331) (lf 1116985074618007587) (lf 15570108504) (lf 1335331)) (node (lf 11806208975238779568160) (lf 756690507627036700) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 15503777959) (lf 9150666030031676768320) (lf 15503777959) (lf 15503777959))) (node (node (lf 1384585) (lf 3178821) (lf 120952453726228) (lf 1384585)) (node (lf 96218878664843) (lf 963870386754863158) (lf 9003056046445689634876) (lf 96218878664843)) (node (lf 13624713357) (lf 8043555127638289121320) (lf 13624713357) (lf 13624713357)) (node (lf 16175194343) (lf 12818087956) (lf 16175194343) (lf 16175194343))) (node (node (lf 10035389081661512728584) (lf 3244397) (lf 1044942872669356068) (lf 10035389081661512728584)) (node (lf 8929061901273685835922) (lf 13087014996) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 64327672078421) (lf 8855256905078282829868) (lf 64327672078421) (lf 64327672078421)) (node (lf 8121147447) (lf 14966898758) (lf 8121147447) (lf 8121147447))) (node (node (lf 1286173) (lf 981874338628845584) (lf 8707854088174666743850) (lf 1286173)) (node (lf 136902151184553) (lf 9150359758868735950864) (lf 136902151184553) (lf 136902151184553)) (node (lf 794719) (lf 981880384600621102) (lf 794719) (lf 794719)) (node (lf 1056891) (lf 1099000918718709842) (lf 1056891) (lf 1056891)))) (node (node (node (lf 1409359877) (lf 3490079) (lf 5905874964) (lf 1409359877)) (node (lf 56628003282983) (lf 878307491996762156) (lf 8117414167024857743410) (lf 56628003282983)) (node (lf 680003) (lf 8855220867485170778140) (lf 680003) (lf 680003)) (node (lf 136905372803301) (lf 1080977167783559246) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 1155085) (lf 3293515) (lf 846767993437601828) (lf 1155085)) (node (lf 33538124898317) (lf 102265520816186) (lf 945864779305205830) (lf 33538124898317)) (node (lf 61028197556295) (lf 8855256902879259574312) (lf 61028197556295) (lf 61028197556295)) (node (lf 13577380161132323209296) (lf 120959097602068) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 12013756563) (lf 3424633) (lf 134148203937828) (lf 12013756563)) (node (lf 4093943829) (lf 1080983768276009050) (lf 4093943829) (lf 4093943829)) (node (lf 65426781003799) (lf 94564443127852) (lf 65426781003799) (lf 65426781003799)) (node (lf 66528440295513) (lf 16376389748) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 103914654638221) (lf 774704902311346204) (lf 115461069619256) (lf 103914654638221)) (node (lf 102816351084699) (lf 8855256889685120040976) (lf 102816351084699) (lf 102816351084699)) (node (lf 106994141370981130044981282) (lf 1080963973643927606) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 2056431) (lf 1098953083654012936) (lf 2056431) (lf 2056431)))) (node (node (node (lf 2617434119) (lf 3309867) (lf 14093533204) (lf 2617434119)) (node (lf 1384489) (lf 107213927448620) (lf 9002857885863061717048) (lf 1384489)) (node (lf 12027736550504384708614) (lf 9150449837458353291292) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 15906726091) (lf 1117024657037197396) (lf 15906726091) (lf 15906726091))) (node (node (lf 11611021453) (lf 3359063) (lf 655396) (lf 11611021453)) (node (lf 1062952877763674252) (lf 105564055699520) (lf 9003002015344788996178) (lf 1062952877763674252)) (node (lf 62127843434513) (lf 927833887852838952) (lf 62127843434513) (lf 62127843434513)) (node (lf 7718199347) (lf 122609103093796) (lf 7718199347) (lf 7718199347))) (node (node (lf 1499287) (lf 3473791) (lf 11140792358) (lf 1499287)) (node (lf 93696104730989123407855638) (lf 6198808649475800924176) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1549291054346977364) (lf 1116987273910353964) (lf 1549291054346977364) (lf 1549291054346977364)) (node (lf 136905641238713) (lf 1062972119552196658) (lf 136905641238713) (lf 136905641238713))) (node (node (lf 778267) (lf 89620667432988) (lf 13153992772) (lf 778267)) (node (lf 33539064438813) (lf 9150449830861283524624) (lf 33539064438813) (lf 33539064438813)) (node (lf 8929278100447367282850) (lf 8855364999165921312826) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 8658034753) (lf 1062924286098538504) (lf 8658034753) (lf 8658034753)))) (node (node (node (lf 9740061023700435124228) (lf 3506487) (lf 101160438923284) (lf 9740061023700435124228)) (node (lf 128105521160359) (lf 95663954444323) (lf 7748515319844572790844) (lf 128105521160359)) (node (lf 15570878600) (lf 981870487116922908) (lf 15570878600) (lf 15570878600)) (node (lf 13429788193594314407980) (lf 136347764326496) (lf 13429788193594314407980) (lf 13429788193594314407980))) (node (node (lf 13892722831) (lf 3473761) (lf 1062947375842476068) (lf 13892722831)) (node (lf 1071961176664227982) (lf 113260637093966) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1089990970954113218) (lf 8855419032465845207080) (lf 1089990970954113218) (lf 1089990970954113218)) (node (lf 8389599349) (lf 122606687289382) (lf 8389599349) (lf 8389599349))) (node (node (lf 1946378259) (lf 878296495001272336) (lf 108863060230186) (lf 1946378259)) (node (lf 3825655849) (lf 7084306408210998558736) (lf 3825655849) (lf 3825655849)) (node (lf 1810525) (lf 8855301942174068244526) (lf 1810525) (lf 1810525)) (node (lf 16846315739) (lf 1062972120894373958) (lf 16846315739) (lf 16846315739))) (node (node (lf 1564815) (lf 878304193193394216) (lf 120959835799626) (lf 1564815)) (node (lf 106115557073053) (lf 1116971880478933008) (lf 106115557073053) (lf 106115557073053)) (node (lf 16443547845) (lf 9150512907644345892928) (lf 16443547845) (lf 16443547845)) (node (lf 3293443) (lf 7231889365801174908940) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1597573) (lf 3178773) (lf 1098955282677694476) (lf 1597573)) (node (lf 417827) (lf 92369916493864) (lf 129757136912476) (lf 417827)) (node (lf 11806492703664705568800) (lf 7084324429206577840156) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 62129454243881) (lf 981897974504915022) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 2885902347) (lf 3293509) (lf 1062964968028782612) (lf 2885902347)) (node (lf 102816082649227) (lf 100066497658934) (lf 8117513256112264724548) (lf 102816082649227)) (node (lf 15906611397) (lf 774711503206318120) (lf 15906611397) (lf 15906611397)) (node (lf 16040943791) (lf 778260) (lf 16040943791) (lf 16040943791))) (node (node (lf 720655664502898824) (lf 3375473) (lf 1098987168514752548) (lf 720655664502898824)) (node (lf 7852204083) (lf 136352529055828) (lf 7852204083) (lf 7852204083)) (node (lf 64327403610133) (lf 837764097012875308) (lf 64327403610133) (lf 64327403610133)) (node (lf 7986667575) (lf 1826896) (lf 7986667575) (lf 7986667575))) (node (node (lf 51129237020685) (lf 1080953530431176720) (lf 107764085456946) (lf 51129237020685)) (node (lf 1531963) (lf 7600842263873569800208) (lf 1531963) (lf 1531963)) (node (lf 1827035) (lf 9150666020136072118318) (lf 1827035) (lf 1827035)) (node (lf 1007735) (lf 1062972122370768988) (lf 1007735) (lf 1007735)))) (node (node (node (lf 2483134469) (lf 3227941) (lf 134148203511828) (lf 2483134469)) (node (lf 88859811120685952352403462) (lf 107213927120940) (lf 9002893911361545863218) (lf 88859811120685952352403462)) (node (lf 1728707) (lf 819740900531290140) (lf 1728707) (lf 1728707)) (node (lf 16712081641) (lf 1080977168588996686) (lf 16712081641) (lf 16712081641))) (node (node (lf 9887652990688889487364) (lf 3440975) (lf 882798990016725028) (lf 9887652990688889487364)) (node (lf 59927477723173) (lf 981886984287633466) (lf 945866977925791818) (lf 59927477723173)) (node (lf 100949364644900102929432590) (lf 837761896110571560) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1153054011731837160) (lf 134155384815636) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 1946329107) (lf 3187075) (lf 1099005860212703268) (lf 1946329107)) (node (lf 11363716799950966112292) (lf 119859854671962) (lf 11363716799950966112292) (lf 11363716799950966112292)) (node (lf 135804116164807) (lf 963864884700430380) (lf 135804116164807) (lf 135804116164807)) (node (lf 66527500640313) (lf 1004410480989077554) (lf 66527500640313) (lf 66527500640313))) (node (node (lf 846764701413228684) (lf 878301993364799516) (lf 129754720993336) (lf 846764701413228684)) (node (lf 9224227824150620029098) (lf 837748701165731856) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1876163) (lf 981884782647132214) (lf 1876163) (lf 1876163)) (node (lf 2023615) (lf 101164197019656) (lf 2023615) (lf 2023615)))) (node (node (node (lf 10134560903) (lf 3408175) (lf 15838576660) (lf 10134560903)) (node (lf 31338833174537) (lf 878304193596047406) (lf 909828285704781880) (lf 31338833174537)) (node (lf 15503909063) (lf 927827291588378652) (lf 15503909063) (lf 15503909063)) (node (lf 16846250187) (lf 981902374833176662) (lf 16846250187) (lf 16846250187))) (node (node (lf 11611119757) (lf 3211609) (lf 15570108452) (lf 11611119757)) (node (lf 25841409253391) (lf 981890282822516800) (lf 25841409253391) (lf 25841409253391)) (node (lf 1513271053890756624) (lf 927833890537193512) (lf 1513271053890756624) (lf 1513271053890756624)) (node (lf 16443662547) (lf 120959097602084) (lf 16443662547) (lf 16443662547))) (node (node (lf 12282159239) (lf 92369916026920) (lf 134151559610406) (lf 12282159239)) (node (lf 135802102669491) (lf 6862891436130552741904) (lf 135802102669491) (lf 135802102669491)) (node (lf 51133398278219) (lf 819750798014988334) (lf 51133398278219) (lf 51133398278219)) (node (lf 1153058410315284664) (lf 1004411580903374904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1319067) (lf 1116982328255512604) (lf 127556503011396) (lf 1319067)) (node (lf 4362575901) (lf 927820696397660176) (lf 4362575901) (lf 4362575901)) (node (lf 7047258149) (lf 963872581281824826) (lf 7047258149) (lf 7047258149)) (node (lf 17249018097) (lf 747674506507878412) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 9731907719) (lf 3440955) (lf 103359462211604) (lf 9731907719)) (node (lf 127555698237606) (lf 1080959579020197934) (lf 9002893916859104002108) (lf 127555698237606)) (node (lf 50033081278475) (lf 1116978477548699676) (lf 50033081278475) (lf 50033081278475)) (node (lf 15906726061) (lf 12818907144) (lf 15906726061) (lf 15906726061))) (node (node (lf 13892706439) (lf 3162467) (lf 101160975794212) (lf 13892706439)) (node (lf 3691405331) (lf 981897981551394894) (lf 3691405331) (lf 3691405331)) (node (lf 8929206034056095482002) (lf 1116985074618466344) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 8389566565) (lf 1004400584847409194) (lf 8389566565) (lf 8389566565))) (node (node (lf 3959644179) (lf 837759150552727568) (lf 11409227818) (lf 3959644179)) (node (lf 66524279136297) (lf 8043537100045640073232) (lf 66524279136297) (lf 66524279136297)) (node (lf 68725718605909) (lf 927837187193028654) (lf 68725718605909) (lf 68725718605909)) (node (lf 16846119099) (lf 122609103208522) (lf 16846119099) (lf 16846119099))) (node (node (lf 2214830097) (lf 927848736896958504) (lf 14093533264) (lf 2214830097)) (node (lf 864795044787617948) (lf 1116971880747565072) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 7986798663) (lf 1080969471202066496) (lf 7986798663) (lf 7986798663)) (node (lf 3178761) (lf 97865930522636) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1597575) (lf 3326229) (lf 9003056020057410568204) (lf 1597575)) (node (lf 3020234789) (lf 878297596391964716) (lf 134156257230956) (lf 3020234789)) (node (lf 1153027620231151800) (lf 8043555121041219354652) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13282160193960349040680) (lf 113258019848270) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 11476770955) (lf 3227975) (lf 129749620555796) (lf 11476770955)) (node (lf 8633913991695816810658) (lf 1116992774085738550) (lf 1062957271447437380) (lf 8633913991695816810658)) (node (lf 129757137682628) (lf 8043564134837543878696) (lf 129757137682628) (lf 129757137682628)) (node (lf 8855513644349823500462) (lf 105015708942356) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 87970662154376) (lf 3482023) (lf 129749620490276) (lf 87970662154376)) (node (lf 3422855189) (lf 117658683703382) (lf 3422855189) (lf 3422855189)) (node (lf 64327135043605) (lf 8855301941074556616748) (lf 64327135043605) (lf 64327135043605)) (node (lf 16712130743) (lf 14967079004) (lf 16712130743) (lf 16712130743))) (node (node (lf 85837127537679366701088780) (lf 89619862355984) (lf 127555295051826) (lf 85837127537679366701088780)) (node (lf 94905178124558541550665770) (lf 8855220860888101011472) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 106390194929471084095537232) (lf 8855274924974350483510) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 974959) (lf 630578717038575624) (lf 974959) (lf 974959)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 11408850964) (lf 4630814725)) (node (lf 100616656707719) (lf 981891932693938220) (lf 990889780731117618) (lf 100616656707719)) (node (lf 1459221259480481796) (lf 8855274910680699322396) (lf 1459221259480481796) (lf 1459221259480481796)) (node (lf 9150666052579048063144) (lf 117656066375764) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9731940491) (lf 3178833) (lf 990885382684229668) (lf 9731940491)) (node (lf 11068532865973856010252) (lf 1080966176089964602) (lf 127550328864848) (lf 11068532865973856010252)) (node (lf 131405532684431) (lf 7600923341861002149928) (lf 131405532684431) (lf 131405532684431)) (node (lf 140753663541480) (lf 778276) (lf 140753663541480) (lf 140753663541480))) (node (node (lf 10182981046450943836164) (lf 3416479) (lf 97867675353126) (lf 10182981046450943836164)) (node (lf 1499191) (lf 136352529055840) (lf 1499191) (lf 1499191)) (node (lf 999917328870719638) (lf 981879283209945132) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 113643491687329514818043960) (lf 1004418177570586674) (lf 113643491687329514818043960) (lf 113643491687329514818043960))) (node (node (lf 990895282651873420) (lf 878307490923020316) (lf 111063291478076) (lf 990895282651873420)) (node (lf 1548349) (lf 9150422809263519252496) (lf 1548349) (lf 1548349)) (node (lf 1892547) (lf 9150666024534118629430) (lf 1892547) (lf 1892547)) (node (lf 9445859000902036996286) (lf 111059801817096) (lf 9445859000902036996286) (lf 9445859000902036996286)))) (node (node (node (lf 13355835527) (lf 3522863) (lf 891810587452260372) (lf 13355835527)) (node (lf 57728185999397) (lf 878307492130979886) (lf 1044936275599687736) (lf 57728185999397)) (node (lf 15637995717) (lf 85768350105628) (lf 15637995717) (lf 15637995717)) (node (lf 1941613) (lf 9150666042126304673878) (lf 1941613) (lf 1941613))) (node (node (lf 1140973575) (lf 3490139) (lf 846774590507466788) (lf 1140973575)) (node (lf 11142328850567594819598) (lf 105559559266368) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 63227757748243) (lf 1080956277062533160) (lf 63227757748243) (lf 63227757748243)) (node (lf 16846315731) (lf 134153237332004) (lf 16846315731) (lf 16846315731))) (node (node (lf 12416458889) (lf 113260637044803) (lf 8117414160427787976742) (lf 12416458889)) (node (lf 135801968418983) (lf 702640713149677584) (lf 135801968418983) (lf 135801968418983)) (node (lf 104576584825608357357961242) (lf 8855274920576303972398) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 2056315) (lf 1099000916973879352) (lf 2056315) (lf 2056315))) (node (node (lf 1826977) (lf 774711497837576227) (lf 115462009143366) (lf 1826977)) (node (lf 68723839311901) (lf 1080943082922999824) (lf 68723839311901) (lf 68723839311901)) (node (lf 7852564549) (lf 1116994970223116346) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 882782497342259212) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11342520455) (lf 3350935) (lf 1098981670956531732) (lf 11342520455)) (node (lf 1400875) (lf 107214061666350) (lf 1098981670956695612) (lf 1400875)) (node (lf 15772278987) (lf 1116978477817331740) (lf 15772278987) (lf 15772278987)) (node (lf 1080994218402152620) (lf 122604942032908) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 9346855575561) (lf 3342691) (lf 882808885621522468) (lf 9346855575561)) (node (lf 102816619585683) (lf 1080977173353726030) (lf 102816619585683) (lf 102816619585683)) (node (lf 48933972369429) (lf 1116985074887098408) (lf 48933972369429) (lf 48933972369429)) (node (lf 136355885498596) (lf 14966734898) (lf 136355885498596) (lf 136355885498596))) (node (node (lf 10537361547) (lf 864770297789153296) (lf 134151828045866) (lf 10537361547)) (node (lf 66524816023593) (lf 756683910557270032) (lf 66524816023593) (lf 66524816023593)) (node (lf 53332555767837) (lf 95663954755630) (lf 53332555767837) (lf 53332555767837)) (node (lf 68727329366109) (lf 122609640030288) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 6509830161) (lf 981877088682983464) (lf 15838576720) (lf 6509830161)) (node (lf 516155) (lf 6862945485923151052828) (lf 516155) (lf 516155)) (node (lf 16040927463) (lf 963875879816708160) (lf 16040927463) (lf 16040927463)) (node (lf 3326217) (lf 9395896332) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90119) (lf 3326221) (lf 134149814779916) (lf 90119)) (node (lf 1319057) (lf 107213658783784) (lf 129756465823826) (lf 1319057)) (node (lf 1564855) (lf 756690505747988508) (lf 1564855) (lf 1564855)) (node (lf 16040911015) (lf 1080969471202164800) (lf 16040911015) (lf 16040911015))) (node (node (lf 11342585993) (lf 3506497) (lf 1098986069003108372) (lf 11342585993)) (node (lf 90068884478223274941366282) (lf 927841589735833654) (lf 1098981670956761148) (lf 90068884478223274941366282)) (node (lf 8634058124478159274122) (lf 7600833269868454576168) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7449927759) (lf 1004418175020449804) (lf 7449927759) (lf 7449927759))) (node (node (lf 82209907356971112272592904) (lf 3342697) (lf 945863679390810148) (lf 82209907356971112272592904)) (node (lf 1089973376620322978) (lf 117660831105108) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 46734814781461) (lf 9150368781461153497132) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023543) (lf 13154902084) (lf 2023543) (lf 2023543))) (node (node (lf 12550627467) (lf 107212048072720) (lf 8707709972986590625834) (lf 12550627467)) (node (lf 136901614297257) (lf 7895981161854204739600) (lf 136901614297257) (lf 136901614297257)) (node (lf 14832853149) (lf 8855401021365870575662) (lf 14832853149) (lf 14832853149)) (node (lf 114852675792889672121417788) (lf 1004423677276291154) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1597587) (lf 3522845) (lf 108856349065236) (lf 1597587)) (node (lf 1368103) (lf 864785690750451747) (lf 7231970451485188653106) (lf 1368103)) (node (lf 565315) (lf 7084333436405832597532) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 981897974907617358) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624369291) (lf 3195211) (lf 765703198936973348) (lf 13624369291)) (node (lf 33538124898341) (lf 878307492936286266) (lf 9003056050843736145988) (lf 33538124898341)) (node (lf 129757137633420) (lf 7600878305864728363048) (lf 129757137633420) (lf 129757137633420)) (node (lf 13577380161132323242088) (lf 122609103093780) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 5570453523) (lf 3252619) (lf 120952453791780) (lf 5570453523)) (node (lf 3825508373) (lf 117660831416406) (lf 3825508373) (lf 3825508373)) (node (lf 48934106587159) (lf 8855364991469339918380) (lf 48934106587159) (lf 48934106587159)) (node (lf 16577650871) (lf 15838576735) (lf 16577650871) (lf 16577650871))) (node (node (lf 103914386186381) (lf 878294296783290396) (lf 108863999754296) (lf 103914386186381)) (node (lf 138001394393267) (lf 819734302656217104) (lf 138001394393267) (lf 138001394393267)) (node (lf 876645) (lf 9150449851752004452406) (lf 876645) (lf 876645)) (node (lf 2105567) (lf 1098953083653881864) (lf 2105567) (lf 2105567)))) (node (node (node (lf 1543577607) (lf 3457321) (lf 13288128532) (lf 1543577607)) (node (lf 8486285992611741450374) (lf 1116987276527599660) (lf 9003074055346641010738) (lf 8486285992611741450374)) (node (lf 1630279) (lf 8043645193033766928412) (lf 1630279) (lf 1630279)) (node (lf 7181262891) (lf 131948912312404) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731940485) (lf 3293523) (lf 13153894436) (lf 9731940485)) (node (lf 103365704237196) (lf 107214866972730) (lf 1062964968028831826) (lf 103365704237196)) (node (lf 8781650092016033906830) (lf 8855301938875533361192) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 7986896979) (lf 107764957872164) (lf 7986896979) (lf 7986896979))) (node (node (lf 5838921751) (lf 3383707) (lf 111061815083046) (lf 5838921751)) (node (lf 65424633159703) (lf 131954482577520) (lf 65424633159703) (lf 65424633159703)) (node (lf 66526426882133) (lf 94566322274348) (lf 66526426882133) (lf 66526426882133)) (node (lf 136905775456441) (lf 1044932977064927282) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 778273) (lf 963877533110681628) (lf 127555966140476) (lf 778273)) (node (lf 4094124077) (lf 8043645186436697161744) (lf 4094124077) (lf 4094124077)) (node (lf 1990851) (lf 8855301948771138011194) (lf 1990851) (lf 1990851)) (node (lf 8658067521) (lf 129751499767816) (lf 8658067521) (lf 8658067521)))) (node (node (node (lf 1122313) (lf 3408183) (lf 1062947375842476052) (lf 1122313)) (node (lf 10920940896786378440712) (lf 963877534318641198) (lf 9003002001051137835064) (lf 10920940896786378440712)) (node (lf 13289160840) (lf 8855401011470265925660) (lf 13289160840) (lf 13289160840)) (node (lf 68727060930605) (lf 1080983765658763354) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956875) (lf 3375457) (lf 97862440861732) (lf 9731956875)) (node (lf 855780147877691534) (lf 1116999922857476160) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 120410953375891) (lf 9150548923247225389096) (lf 120410953375891) (lf 120410953375891)) (node (lf 68727329415253) (lf 1004403883113906214) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 101165808402568) (lf 756694357259911184) (lf 101166478721066) (lf 101165808402568)) (node (lf 9076653868811560468630) (lf 6420223621556246741008) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9224371956933029675162) (lf 7896071250339426730030) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8255332443) (lf 122608700555332) (lf 8255332443) (lf 8255332443))) (node (node (lf 1237135) (lf 819747502097350696) (lf 134153707094086) (lf 1237135)) (node (lf 106115557187757) (lf 981863890047156240) (lf 106115557187757) (lf 106115557187757)) (node (lf 15638241477) (lf 927847081992372288) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 91268860657676) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 1138821) (lf 3457297) (lf 9002839847275296391180) (lf 1138821)) (node (lf 303139) (lf 1116985077504344104) (lf 15838576728) (lf 303139)) (node (lf 11806492703664705601592) (lf 6420241642551826022428) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 9076870068535266164902) (lf 1080969472007602240) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1138699) (lf 3195205) (lf 134148203872276) (lf 1138699)) (node (lf 129204361732267) (lf 963877534855512118) (lf 891820484265033796) (lf 129204361732267)) (node (lf 15906611403) (lf 774711501327269928) (lf 15906611403) (lf 15906611403)) (node (lf 16175194319) (lf 14965571604) (lf 16175194319) (lf 16175194319))) (node (node (lf 10035389081661512712200) (lf 3309933) (lf 1062957271447273508) (lf 10035389081661512712200)) (node (lf 4094107699) (lf 131952334995540) (lf 4094107699) (lf 4094107699)) (node (lf 51133264076821) (lf 9150404810258172526636) (lf 51133264076821) (lf 51133264076821)) (node (lf 7986896983) (lf 13557555274) (lf 7986896983) (lf 7986896983))) (node (node (lf 15944730714125) (lf 981891930814890000) (lf 9003001993354556440618) (lf 15944730714125)) (node (lf 16711688377) (lf 774698309066784784) (lf 16711688377) (lf 16711688377)) (node (lf 778331) (lf 1080959575597514798) (lf 778331) (lf 778331)) (node (lf 1056887) (lf 122610311200856) (lf 1056887) (lf 1056887)))) (node (node (node (lf 2483101701) (lf 3522847) (lf 120952453365780) (lf 2483101701)) (node (lf 30239724199943) (lf 927836092177694764) (lf 8560136024794692288562) (lf 30239724199943)) (node (lf 1614019) (lf 9150368772665060474908) (lf 1614019) (lf 1614019)) (node (lf 16175145189) (lf 1117005965339394126) (lf 16175145189) (lf 16175145189))) (node (node (lf 15944059559947) (lf 3342667) (lf 1098969576328445988) (lf 15944059559947)) (node (lf 59927477723179) (lf 107214866645050) (lf 9002956972751445442630) (lf 59927477723179)) (node (lf 100949364644900102929465414) (lf 9150404808059149271080) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577380161132188991568) (lf 127556167467028) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 14161240211) (lf 3449251) (lf 1062970465587003428) (lf 14161240211)) (node (lf 7852236837) (lf 1080983770423492698) (lf 7852236837) (lf 7852236837)) (node (lf 103367511432038939215151174) (lf 1080958476085788716) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 66528306077785) (lf 860288695843356722) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 121506840682637) (lf 878296495806578716) (lf 12348751928) (lf 121506840682637)) (node (lf 138001260109995) (lf 9150404794865009737744) (lf 138001260109995) (lf 138001260109995)) (node (lf 1892581) (lf 1116992771199762486) (lf 1892581) (lf 1892581)) (node (lf 2056383) (lf 91268592222216) (lf 2056383) (lf 2056383)))) (node (node (node (lf 4764917767) (lf 3326251) (lf 720916) (lf 4764917767)) (node (lf 31338833174565) (lf 819750800632234030) (lf 882806687940509752) (lf 31338833174565)) (node (lf 14430101703) (lf 864776898684125212) (lf 14430101703) (lf 14430101703)) (node (lf 15906726059) (lf 131949717749844) (lf 15906726059) (lf 15906726059))) (node (node (lf 95118293049477) (lf 3408215) (lf 14093533220) (lf 95118293049477)) (node (lf 1062952877763674252) (lf 107215269298240) (lf 1098999263142838360) (lf 1062952877763674252)) (node (lf 62128917192721) (lf 927833888658145320) (lf 62128917192721) (lf 62128917192721)) (node (lf 111830139851395719213236274) (lf 14965932068) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 1761431) (lf 3506559) (lf 120957419880486) (lf 1761431)) (node (lf 93696104730989123407757334) (lf 6346382602065745772560) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1549304248486510676) (lf 819750795330633774) (lf 1549304248486510676) (lf 1549304248486510676)) (node (lf 141303956185273) (lf 1098983324385181746) (lf 141303956185273) (lf 141303956185273))) (node (node (lf 188431) (lf 107212853477404) (lf 115461874925636) (lf 188431)) (node (lf 68723570860077) (lf 864770301614358544) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315726437) (lf 102261024522298) (lf 7315726437) (lf 7315726437)) (node (lf 8657969249) (lf 76968230027276) (lf 8657969249) (lf 8657969249)))) (node (node (node (lf 1188972292462395396) (lf 3522871) (lf 101160975794196) (lf 1188972292462395396)) (node (lf 128104447402121) (lf 95668451147822) (lf 882808886963765308) (lf 128104447402121)) (node (lf 15570862216) (lf 8855419025868775440412) (lf 15570862216) (lf 15570862216)) (node (lf 13429788191944845590572) (lf 1117024657305698416) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 11745222795) (lf 3490145) (lf 1098976173398310948) (lf 11745222795)) (node (lf 8781505959233624260750) (lf 113262784577614) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 981902380672499858) (lf 9150566937645734903848) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 66528306045013) (lf 1099000915765919782) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 1946378251) (lf 783715955024183312) (lf 111062083518506) (lf 1946378251)) (node (lf 8120639543) (lf 7600815242275805528080) (lf 8120639543) (lf 8120639543)) (node (lf 53332555817045) (lf 9150449847353957941294) (lf 53332555817045) (lf 53332555817045)) (node (lf 16846315707) (lf 1099000917913403462) (lf 16846315707) (lf 16846315707))) (node (node (lf 1826959) (lf 864783498371137576) (lf 127556905664586) (lf 1826959)) (node (lf 864795044787617948) (lf 79173159485456) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 1892455) (lf 963875879145603136) (lf 1892455) (lf 1892455)) (node (lf 3318163) (lf 7748398199865981878284) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1138823) (lf 3195157) (lf 8560280119092047478796) (lf 1138823)) (node (lf 1368227) (lf 92367298781224) (lf 134155183489116) (lf 1368227)) (node (lf 106115557171361) (lf 7600833263271384809500) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642341) (lf 113256140800078) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 5033517067) (lf 3342661) (lf 1098993765584617492) (lf 5033517067)) (node (lf 129205167055019) (lf 107214598307894) (lf 8707809066472044118084) (lf 129205167055019)) (node (lf 14832672909) (lf 6862972514117985091624) (lf 14832672909) (lf 14832672909)) (node (lf 16040911055) (lf 1826836) (lf 16040911055) (lf 16040911055))) (node (node (lf 79724123619464) (lf 3408241) (lf 111056580591652) (lf 79724123619464)) (node (lf 4094058533) (lf 10939760724) (lf 4094058533) (lf 4094058533)) (node (lf 64327672045637) (lf 864785692092792876) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712130803) (lf 14094426194) (lf 16712130803) (lf 16712130803))) (node (node (lf 51131384569877) (lf 1080971122617221136) (lf 108863597101106) (lf 51131384569877)) (node (lf 33539064487979) (lf 783705505637187600) (lf 33539064487979) (lf 33539064487979)) (node (lf 1827031) (lf 1080959576402952238) (lf 1827031) (lf 1827031)) (node (lf 1007727) (lf 1099000919389798492) (lf 1007727) (lf 1007727)))) (node (node (node (lf 4630618117) (lf 3309861) (lf 11140382740) (lf 4630618117)) (node (lf 100617059377319) (lf 963864889196724268) (lf 9002902918560800620594) (lf 100617059377319)) (node (lf 1613893) (lf 8855256896282189807644) (lf 1613893) (lf 1613893)) (node (lf 136905372803241) (lf 981902372551442516) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 9887652997286160605194) (lf 3457359) (lf 909820588183601188) (lf 9887652997286160605194)) (node (lf 59926403915789) (lf 981891933633462330) (lf 1098989367538090058) (lf 59926403915789)) (node (lf 131405532717255) (lf 8855274917277769089064) (lf 131405532717255) (lf 131405532717255)) (node (lf 1153054011731837160) (lf 122606686879780) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 5704425491) (lf 3219847) (lf 1099008059235991588) (lf 5704425491)) (node (lf 11363716799950966112276) (lf 131952334995552) (lf 11363716799950966112276) (lf 11363716799950966112276)) (node (lf 118211661586583) (lf 8855401020266358947884) (lf 118211661586583) (lf 118211661586583)) (node (lf 113643749955258445950943320) (lf 1004411580500721714) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 990879889489084556) (lf 837759151358033948) (lf 134152767569976) (lf 990879889489084556)) (node (lf 9224227824150620029082) (lf 7896044212248988041232) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876131) (lf 1080963973644025910) (lf 1876131) (lf 1876131)) (node (lf 1958111) (lf 103363220307976) (lf 1958111) (lf 1958111)))) (node (node (node (lf 11208302727) (lf 3440943) (lf 16375513108) (lf 11208302727)) (node (lf 57728185999399) (lf 864786790262095907) (lf 8560199078488010473528) (lf 57728185999399)) (node (lf 14430036103) (lf 8855364982673246896156) (lf 14430036103) (lf 14430036103)) (node (lf 16846250155) (lf 1080981565830070358) (lf 16846250155) (lf 16846250155))) (node (node (lf 6346382602072256233604) (lf 3277145) (lf 15838576676) (lf 6346382602072256233604)) (node (lf 61026049810471) (lf 981891934036115520) (lf 61026049810471) (lf 61026049810471)) (node (lf 1728595) (lf 963862685006069800) (lf 1728595) (lf 1728595)) (node (lf 16443662515) (lf 122610311200804) (lf 16443662515) (lf 16443662515))) (node (node (lf 14429642887) (lf 94568939282476) (lf 6936777503711955402790) (lf 14429642887)) (node (lf 101717107859607) (lf 7084252365015470014480) (lf 101717107859607) (lf 101717107859607)) (node (lf 67626206978123) (lf 7084387489496965791790) (lf 67626206978123) (lf 67626206978123)) (node (lf 1121531563521933496) (lf 1004418177973239864) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 1319063) (lf 1116999920441557020) (lf 129755526299716) (lf 1319063)) (node (lf 8389140541) (lf 963849490866536464) (lf 8389140541) (lf 8389140541)) (node (lf 7852630117) (lf 8855401027962940342330) (lf 7852630117) (lf 7852630117)) (node (lf 17249018049) (lf 9395535884) (lf 17249018049) (lf 17249018049)))) (node (node (node (lf 9731907719) (lf 3473723) (lf 945859281344233492) (lf 9731907719)) (node (lf 127554691580040) (lf 1080971124630487086) (lf 9002902924058358759484) (lf 127554691580040)) (node (lf 12175328513094792527882) (lf 85770229252124) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175177957) (lf 1004411577682149384) (lf 16175177957) (lf 16175177957))) (node (node (lf 13892968591) (lf 3228003) (lf 1044936275599491108) (lf 13892968591)) (node (lf 7717969971) (lf 113260637192270) (lf 7717969971) (lf 7717969971)) (node (lf 51133264076883) (lf 92367299018792) (lf 51133264076883) (lf 51133264076883)) (node (lf 8389566549) (lf 1004413778987139114) (lf 8389566549) (lf 8389566549))) (node (node (lf 6107127827) (lf 878304191582781456) (lf 120957688315946) (lf 6107127827)) (node (lf 4362543145) (lf 756683908678221840) (lf 4362543145) (lf 4362543145)) (node (lf 51133398294557) (lf 8855364992568851546158) (lf 51133398294557) (lf 51133398294557)) (node (lf 1130536563082215610) (lf 1004423676739420234) (lf 1130536563082215610) (lf 1130536563082215610))) (node (node (lf 4362346525) (lf 107213658685480) (lf 720976) (lf 4362346525)) (node (lf 103916332482716) (lf 6346436651858344083484) (lf 103916332482716) (lf 103916332482716)) (node (lf 7986798631) (lf 1116998268757901376) (lf 7986798631) (lf 7986798631)) (node (lf 3211529) (lf 101164465455116) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1204363) (lf 3375389) (lf 294932) (lf 1204363)) (node (lf 2751766533) (lf 819749701120606252) (lf 6936804531906789441586) (lf 2751766533)) (node (lf 9445602264933595545760) (lf 774704904257503260) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 13282196222757368004648) (lf 8043744299713359953998) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 13624254603) (lf 3260743) (lf 134148203937812) (lf 13624254603)) (node (lf 8633859947400709554314) (lf 1116999922186387510) (lf 1098986069003272260) (lf 8633859947400709554314)) (node (lf 120959836651660) (lf 783718700582027304) (lf 120959836651660) (lf 120959836651660)) (node (lf 1974385) (lf 105015977410580) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3506545) (lf 134148203872292) (lf 1204243)) (node (lf 7852154917) (lf 117660831187030) (lf 7852154917) (lf 7852154917)) (node (lf 102762974726248130400632852) (lf 9150449846254446313516) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16577880279) (lf 15570108479) (lf 16577880279) (lf 16577880279))) (node (node (lf 85837127663781805736280084) (lf 107212048400400) (lf 129754318340146) (lf 85837127663781805736280084)) (node (lf 94905178124558541550665754) (lf 9150368766067990708240) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 106390194929471084095537184) (lf 7600923349557583544374) (lf 106390194929471084095537184) (lf 106390194929471084095537184)) (node (lf 115457138689183988937637950) (lf 76974940848136) (lf 115457138689183988937637950) (lf 115457138689183988937637950)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 11945787412) (lf 9463472261)) (node (lf 100617059360903) (lf 94568939520044) (lf 1062947375842787378) (lf 100617059360903)) (node (lf 11953940565910645915652) (lf 9150422815860589019164) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1925227) (lf 119853210615892) (lf 1925227) (lf 1925227))) (node (node (lf 95118293049483) (lf 3211601) (lf 1098971775351734308) (lf 95118293049483)) (node (lf 103915460059277) (lf 1080971125435793466) (lf 134148203937872) (lf 103915460059277)) (node (lf 1071978770998051014) (lf 864783493069537320) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 140753663525096) (lf 1826852) (lf 140753663525096) (lf 140753663525096))) (node (node (lf 1237015) (lf 3441021) (lf 101166210285606) (lf 1237015)) (node (lf 31339772796967) (lf 10939760736) (lf 31339772796967) (lf 31339772796967)) (node (lf 1108007568553951382) (lf 8855419034664868462636) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 113643749955258445145505848) (lf 122607492595762) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 990895282853224588) (lf 927831143905607708) (lf 12617121852) (lf 990895282853224588)) (node (lf 4362575931) (lf 837748703850086416) (lf 4362575931) (lf 4362575931)) (node (lf 1892515) (lf 1080963974449463350) (lf 1892515) (lf 1892515)) (node (lf 2105473) (lf 9127460872) (lf 2105473) (lf 2105473)))) (node (node (node (lf 11208417415) (lf 3375413) (lf 97861903990804) (lf 11208417415)) (node (lf 57727112224777) (lf 927837191689322542) (lf 1098979471933440056) (lf 57727112224777)) (node (lf 13356277897) (lf 1080949679992766492) (lf 13356277897) (lf 13356277897)) (node (lf 68727060930667) (lf 1080981566635507798) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 3154255887) (lf 3539291) (lf 882803388063301668) (lf 3154255887)) (node (lf 96218744414351) (lf 107215269396544) (lf 96218744414351) (lf 96218744414351)) (node (lf 102158438002440724053245970) (lf 1116985074618368040) (lf 102158438002440724053245970) (lf 102158438002440724053245970)) (node (lf 16846315699) (lf 134155384815652) (lf 16846315699) (lf 16846315699))) (node (node (lf 101165808402568) (lf 10939531331) (lf 8560136018197622521894) (lf 101165808402568)) (node (lf 7010591510958326464662) (lf 8855139796094808195088) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 104576584825608357357895706) (lf 9150422825756193669166) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 8389615731) (lf 1004410481660166204) (lf 8389615731) (lf 8389615731))) (node (node (lf 1269911) (lf 774711505823563816) (lf 13288276038) (lf 1269911)) (node (lf 4094009373) (lf 1116971880478834704) (lf 4094009373) (lf 4094009373)) (node (lf 7852564517) (lf 102262903668794) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 945832893064970252) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9731907717) (lf 3375425) (lf 945863679390810132) (lf 9731907717)) (node (lf 32438747504683) (lf 837769597188259894) (lf 945859281747066940) (lf 32438747504683)) (node (lf 13893197963) (lf 6420241649148895789096) (lf 13893197963) (lf 13893197963)) (node (lf 1957999) (lf 12818939916) (lf 1957999) (lf 1957999))) (node (node (lf 44531361898509) (lf 3424615) (lf 103359462211620) (lf 44531361898509)) (node (lf 133603213631667) (lf 1117005970372755534) (lf 133603213631667) (lf 133603213631667)) (node (lf 51132995625029) (lf 7084333445201925619756) (lf 51132995625029) (lf 51132995625029)) (node (lf 16645005554) (lf 12819300408) (lf 16645005554) (lf 16645005554))) (node (node (lf 12550643867) (lf 878307490117713936) (lf 6936777505910978658346) (lf 12550643867)) (node (lf 106115288719529) (lf 6420241635954756255760) (lf 106115288719529) (lf 106115288719529)) (node (lf 68725987057693) (lf 1080959575597416494) (lf 68725987057693) (lf 68725987057693)) (node (lf 68727329235005) (lf 14965997648) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6510092321) (lf 981891932425502760) (lf 16375513168) (lf 6510092321)) (node (lf 516151) (lf 7084306414808068325404) (lf 516151) (lf 516151)) (node (lf 16577798375) (lf 8855401031261475225664) (lf 16577798375) (lf 16577798375)) (node (lf 3178765) (lf 9395961868) (lf 3178765) (lf 3178765)))))))
set_option maxRecDepth 524288 in
private def p37529 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4094281910aa7ff152c2a38dfc8b4716342d153fd8a96151c67153fb8d1a1a2c2e653f9880e05341af53f783f215f42c687cb10961cdc9fac8eb125b24bc49653f38b1a07e42be859ea7e3180c31e5299a10e4a7c27e9298a54742849518507259913c637084f0a7df05f405f81b4a7db165c39184550a814fae2cb92eb27aa1c8c2a053e99d6a3e342838f6aa7cf476482b8507241113c609884f0a7cb16343e9859f26a61c129f1c17309b2156a9f0c4330cb217329efc5bd003a09221dbc405076d4f7632280910b5a0a1c47e884f90fa213a9edd3d127a94f6627e8ed2a7af4f5c27f84f722114f5e890850b220d4f5602b8248a7a716542cb84eca7a3182c30387bca79f0a2c1da415f8402057a942c2b91fad49fe93f928109fa4a1293fc50f0a06065c93f53cda79a40ac27f902ea79b14642839122a79710d427853c98be2012c30f806f278f24143fdc8e50ff54f161038166a61b085c301824490a74c3442953c381be0b72364c5f70d920d0c2d682330fe623f21dcc40507714f060bf81baa77f196405482a0a77b1f043768784a777080c064811885db102417653b98806081420d53b78ba6187a9dac2e90d331a6434a85cca76714942a7443b884e10ea9d8c21301220a229c2c645042602449c2828926121ffa9d7c7ab0f421d629d6c7c30f094eae0a7853ea753101436986d707754c162158647260a4e8a9d3c1d503be05829d2c4050da61b5c1da53a38426025c14444418bb2110244ac8e511294e860ea81df02cd4e7e2f486fca73b225c40ec87d10394e6e2dc85bb0eed4bae30692eaa73304ec0cf484b8a96167a407c4cf03fa1f3c2c686850802037c1ca88e711da251c48e882910a62514407891b272e0b74085810d0d561ab413e85f30092024401586450b9e0a24426884b11ca249c3f688f7107a002c2d6823302821c440e9879f02d61d741dc53978d0a4e5620080df05b54e4e49d893d122d4e46075811888271f141fd81ff07b6104a9c7c6850cce1aaa9c6c7c708214e2e2c687cf099e16829c4c20b08414e1e21385d908794e16048890ca70710c42cc859708b54e063a3874f0f79047604b8286822f04740ec8116a5534e042ef85db25514e0688785d7222105a68638251228505960b281d702d113d609884f4869b0ffc1a6537f806210f403587f78fee223a9a7c3fb269d4df6018843ca6f710c402e80f708b54de61a892eaa6ef00a40a8830106c54dd643f9373928e214a9b8d01f04a240da0cec58d0b4206749b7c8e926db24f4410536b829e059a9b4d30d11614d9e10580eb02354d96866914904a23efa9b1c6510d39091e10b8246a5d7085c975442388061f5c1c18422a6c3094488e535f8806108a9aec20b02394d6e0b9855ea6b31a1435653578d0a08a416e44c38b3203dc26153558b1a07fc9a785a126a7221c477c8f111dd4d461ff8371269f07fc20a534d829a08241c08166a6971dac0bc839ea69310143b9868b0f7906fe3708131061106f60de81d5037d4ce62d693390cdd4d1e2fc805108994d16128822500da4d0e41987f7926e1fda9a0c6910d751d6e031846a8eaf1d6c3d18756a67f4ca441a533d84be0892486c02b020602d23f3c7e7121a19aa99dc7df11194ce6484893511e94cde15b93358d4a190c33553338412058a998c20102c54cbe1d481f0a65b10f4337932b91224ca6493890ca64b06b408980d690934c944245265863e4992993c72702b20d8a452c8a5264b24d444653238bba00ec28e8440a6431acc35887bca63f1b7c3ba830aa63b1c9c0ac853e9037244c40d531b81724c6645289350ffd4c5e34786baa62b07640eb82ed0f620d9235fc69105d919c604e80d68cdb180c136835700be09222d3c6710b4e19b235cc6b90f4a1afa989c6430cdd4c2e2d4861c9077187c985883a89871a6c261531188120baa983c5990d36131a002c00500064c1a420c59909851fce3f9884091432394450530f8f3e1ab44a2930d928e245244cc93511491f7e3ef8898a61724d448050b78c8a190c85b5309926a2122481c89b114d23160a781f08fd71fac46247e38c3e1be63f189028b57187c2d586f891371f8c44d53078c8611da982c4770fde2132981c66f2603229449a8908915b1f0c35642e788120b9a3f7c7ef11594bfe49a883aa5fb249c42552fb8be6187a97cc10f25ef23b497ac91d101d4bce0a98157005105460aa815100514bc60a58149005110862018420a5df037c08652ed8d76178c35e52eb80c60922974c59508f6130a6d3c3e9040a1082657c871128e24e2382c3fb08251bfe38285b30dfd3296652837906d60ddc6574ca5994a369c1b68cc8994b0dbc1bd8ca4a5cf3fa415b917aa5cb3f5c86b82b121614b8610b82df0535489615b9006a1b72f7c5ed854917ad0c960a68166864707640f081ba844b083c112430f861e48949709105062248c2187d0db064a0c3c19190eea5bf4b7c192832321b14b8e3d487a102fe0eda970c31506524372926d0c5063e464a912d24d21b7489418d832f21b5489687d831724494b7e861832f236d4936878921f063e493296ed1c90d4a471a96dc05b00be07c27e7c4f90a16424a7cec4270a2610ea7cdcf9d1f3600ac0178fce9f373e747d080351f353e76016803300723e7296cc2b9055e3fa296bc2af056a42c296ac1ff0821) (ReplayFast.packedGroup 6 0x4d4c2d0547581c212caa39d2f5021951c60769416a8df246c356546d82e20682490c889124151aea2e85a2a8d3072c1d0546782e651963b1946389b21572a30c6830d59517e2d0945d91de247aa2dc8b1101151663489310a8af1a6c98854558d120b72a29cfc11f7214447e45451821a4fde9fb86aca89f4bd4411544d87ce0c2aa25c7630ab94e4e9c98786a8932344298544783ce059aa22c787288724944745441a71650fe97b810ca87b096486a484f909e20baa1dc8f911cd50e6029805503e150de3f6882ca86b178c31e52f9899e4be49c5542b83a623f2a01c10b0d564fde4098920a7d7178c9f853e38d1e1ad29eec44f0a814f6e070810ca79f431c2ee90d8a7871f142bf859ea76b1414822538f8cf24d029c6c91b0d554e1634882e8a6ff21ec479537d82621b8418553778f0a175c3c3480f880a203a9adc21327b94d562039376a65b109c99645ab8ba216aa175c21705d54d4610b942aa68b1c2ca0146c984221b22992c40927694c5610b93da833b07e40ce5305884e4dfa96ac02f26894a662a593f6a50b085c9f5510ba1224a627cec58f27c5212e3e5884a92a31f0c9c7494f87f64d524a6c58f2215252e15893849293025c9824947856a4a124a2c401278524f620493ce92770fec9c64441884e110249bc42726f90476323811c926b1f6435d492f8b1e4d6a493c1db262924763e9935091e300fc992441587f6105216dc40105b50a1610982848513084c144428784260a1a472c1fb25dd16862c685a0889310a4224444d885211321a7c3ff069d08ce1088232846b084411a42dd88020b7223bc42b08ed0d2e1ff834a86930ffc1a4439d87fa0e7216cc40105b123761fd92d488230fec208440f87f6103a206c3fb081910f6213843c911700ec7ce4439884e10e226fc42d09bd112e214844a89c710b4271455b8b1e156a2afc58f0abd12ce2c984b29053222c41448899116222243dc88b10f521be445886e90bb222c42e48139116204a0e9c8f103a520964788824917323c445c487d91e22372408c8f11021002e43e800a907321f441c480790fa201a3fec87d0ff91fb647287ec900b239440248c791ca231a48dc91d123522de48e88b690b3247442c4847923a211a2fdc92f0bf5232e49788ca90c724bc43148d1925e2342367c93d0d9d249649e893a91b724f446d48c9927a2322439c93d10e5218649e886090a324f442848f9928e23e23f8c9470fe123664a388d8919b251c46648b1928e22c2438c94710e121964a388649227244c49248e39226238a46bc91311ad230649388c09153249c4544803924e200a46ac93711a922fe49b88be91eb24d447a47dd926a1f723cfc94d0f3d248e4a8879e91ff25243cf48fd929e1e7a47dc94b0f3d23e64a2879e8d9f248c36745fb91fe17ea2d6c8f90b5923de47b85ac91eb23d42d6482f91fa16b2416c8fb0b59074e41681d2905720ac0e94829905e074a3f8c82903a5002e3f8800a8fdb1fb400547e98fd2002a3f2c7e500151f863f0800a8fbb1f74005482183f216342d088e9127a20840b8819f12761d943c288e7128e21c4190839f87fa0e7a1d0c3fd074115762c7855c8a5f164429745318b2214c2299c5910a6512c62c984b0895f164c25744b58b2612d223cc42b08f1138621684e08b3f16342cf459d8b1a16727e7c5131f9d503e0ff940ea7ab085c9ea53ab8b2e4eaa9f0c21927c14de63069378a71707f49c5534f8fa64d3a9d1c64727454e46105939089eb1b8427a5323884e4c8a98fc21b263d4d2e1fe934aa68f10a49a346bf88121afa174c40905d10bbe20482ee898f1664263429b84320a6a14fc219053d0a7610c829c8ac716542b144878866121a260c599098112fe2cc84be898b16642624361880e0d821b2c40706c90d9e203836689db10d427643bb880a0eea1dac40507690ece20283b28493085c1244245842e0912125c21704950a8610c82a0a5c30284970430584360c12184c21b061113be21a84ee8487085c12145438b2e150a2a0c5970a8114fe2cb853e86bf101c1af4363880e0d8a6d3c4051b4d0c3610d830c860f086c183430b84360c2a151c2190545116e218845a89e710d4279453b8b2e14ea29ec5970a791076201841c883f100c20f441b8806106aa0bc68f25d115ae2ca856a8acf16542b345658b2a15922b4c5950ad150462189416a7bf0e24a0853d3886a4f4a9dfc219277d172e2e593dea63b165c98e41bf843606fa993c407264d19b610b866ca867179437e54318d221af2a17c11b285b016c12342eb8486092430382eaa8574bac124860308d550a601d843ea84f179431e94258b761bf2422c92f1089234e47888d290d324bc43454238d221adaa10c0eb283f081c08d541d82fe06d2421d3731085506e1028420a8330824210475b80ae1d6aa0bc0630c1a116aa0ac0f301de00a221fc427087d504e2de801d048d5046203871d029a0d8aa07c58d0fa6167aa06d051238a064c800540ba7f61ad2848d09109f61454288907ea1234244284850521014246848851d252513c621a84f0a813102407586bea80f053c9f6540583ee0f0c0b8819ea8071f2c2c8910b09b2236446d8947127a239c467884b038614c2a00c7cb0a9615f49f993e583f223cc0cf88279116209a9e6c1ff27c9442e0bc876b09b21572883d3cd220e)) (q (ReplayFast.packedGroup 6 0x584e1c69612aa0f0f9413f9506ac4315fc0d0561f90d221d2b0ec839105d586e2bf8ce0ac33096c86a54c78afe531ab0bc5e1087d5856a21878aac271f5c9af54c787a2531ab08cfb52366097c861560f8af215dc725548183f205cc2b994810b3d5836386834eac17400c15b90d4ac133fdc15b90c292631c2cafe893111de234c2d181c30a61581eb038d410ae63092b03c5710afe3072a30c61928c15816868920f056e3ffab01c6670f1558060ac8542abff1d8ca5655fd8e161ceaafdc17b036957e6097812b03e14eb63b18575275957de202817f03e1553e07a868f2a9d57d60c084810ad157ce3d0876f0ee64bb42e655f18ec61f4c0bc855f11be2364444887b127223749a583150f0957be70d84cb17bd57b63b185710f0d38ce10081b89c5f032c08b4bd397a639a45f884cb1c652f4e5e984cf099a38ba5e9cbed09922f4aaf5c69b01ee1312a4ec0f1293957a68628ff9055245a2af3c45f08ba09daacbc1472b2d57961e0827f2985578e1d095e30e0952160ff827f07821dac0bc94850742578e4398880abc30274aefc64f053d57769ba82daabb707fca4254c18ed65302aecc6d70e01575e0fd93970fa24dcc43f8414abab05cc2bb9398aa6723e4a9955d381c207d426595d1aa22573e97b810aab9b0a2c1dc550d8f9e07f4a8655cb828e1c540e9886d06995726079823f05d920ae415810aab8f00fc06b55bbab76061418255c5809208caacdc69b2b35570e17381e706cd56ee0df95bb060d570632b82a0ab7f1bdc90e55bd8ec61e1aac0d581033d56ee36f8566a63f1eac98f8362ab7312cc45bc8b711d956de06a83eb278156d60dc95b381aa0fc2ad8c0d5036956be179934aab5b05642a055ab843a4362ad4c14f0a81569e2bd938cab4b167cad1d4430f0956861a6886f124552b63e294acab3f10d42198564ab3b0bcc8c9559b81ee0bb2accc6d7273d565e38a834cab2b130c9df9456ab270c549a5558988f65622850c6f702764282ac8c7c303ea199c0599402ab1f20a445d558d828e1c54a15558b80ce0432a2dd45b021956263d087a52b0f15a40f088409bb31d943b18dd8ab0b0dfc9af87a30f4a55daac1c943034156064128878a98f05c43b294c703414e3633384cf0f8a4e2ca2288ed0f2e4e32410c57f104155fe1469310aafb053c9ee557b85e20d8aabcc1730ab955d611b82e905ce1ec4aba551b896a12cc2f8951b08f155de11b82ed2aeb079c1b2557382ea0e7aa84c3e72a1155c6145945781ee515aab7c8970879539609a94e4aadb1be4447556b8cf224d2ab4c44f0989549e2029526aacf113c25f5565a50e41e428e926eaac7510c2cf556183c2046aaafc87d02e61d8c0e985270ab9557622984c0aab74c34aacd2eb08d9555e0a68162a8f707fca3d55558b62554e2e08700aaa32344475554f88a61312aa6c44f08c9552e10081baaa93236c47455478e0a0684aa2c825110d550e070810aaa1b1a0c0709402aa135434145842103aa0764a8455418f5a5342a9fc23f05fa00a2a9ec7d9271154160b89504aa7705ec0be8028aa73060c0f8550587a25412a9bc55d09f61e02415d2f5105554d611383649167236c4595533922a1aaaa98c5ed0e01547e34280df117622c4409885d122a547aa97c68501be239c476937325ea246ca8fd3972a3e042a488c807122154b613f9168aa571c7c3de55298d1212caa93c76f076e1b6e36d87bcaa4b0814a91c7d90841548634482daaa3f0ac435548338df220caa8ec88711de168aa8dc7ef105954663b983b8aa2f037c3429402aa2b0f743e38704aa27037c08555118afe543e3e285a0aa1b0a2c3d087a507720784a68550b91da246c97a88e726e6037c3429359128a09640865509a9a21eb41dc550782e254163b283a0aa07193c14e54c581965312462c597118954063e394fca9ff1f6435e54fd8e0a1e1ca7dc925110153a634894e8a9f309fc1d048018172187c37c8800a93f0604a4f546ba8d61aaaa22c7cf288a4e2aa7bc471096553d617382ed0d2a0a82a79c839112d53c697b85a2a9df4dcc40454ed81ca12d2a71c57f29c553ae3ba856aa9d318e435e54e784120e2c9af54e582da067aa71c1f9099e02cc9c5948311da072c97a810aa9c31c540a38532a9bf19e435c4115810e081c08a54dd899e51eaa6dc14d06c551d63419474a9b3037ca6bc7052912042aa69c76f29a55356074811aa9a7060c18183baa99f1a14a6754d185164c42a67d48f299b248435554cb91b2207aa64c6390d71531e3c38943904e250aa62c08b022d530e0bc876b074153060bc855ea97f0a8c16554bd84fa0b2aa5dc1d903ce0582a5cc14d06c952de044941ea96b015c12354b3853a0a6c9df86730182128aa58d33b089552be1559138a95b51142d054ab8c06091aa54d4890e09529e0c08568a94b1a0c25954a382e615e4a50c7630abd527e23d8568a90707e4a41548b8196080ca45549d88fe02aaa4dc47b098551a63b289510d0a09fc48a937310e251a416d549981960462a4bc91f0d59525623d949383161dd42b45491889e13023c8c44f098a1abe3d885408d531abc3c886a8a91f07dca46c7d10e09522e0768118a9132044443548781d64c42a42c7d30e09520e9c59481a6de0682a3fc8ef10b551f60759458a8f71f4ca3b8704a8f305940a68392a8ef) (q (ReplayFast.packedGroup 6 0x218419d52d580924b52733ce670ae639aab92c4ab2e1155b6ab6843eae33173c7c19719266a5c8e2559721921222647a2571f88be3b2a99ec5d52679563e32782a09d6f17cc2f88eb728223b2aa78c1ff0fa610549a9940e9d373a6c18f8e8e9d5f563c25947e9899603840fe94f10219049e2158eaf024e1fa2b8ec5590aae50aab8dc5491c6d5c662cb85991dde50447b7556f806e02e4403956eae2f193c33e5715a8ba1aaab89c57b1c555c4671f857f1c895c3e2be85811cc95c362bd8be8ae1731b42bd8c709d5f1554757570980a217e422547e98fd61fa2b83c8a91e895c169fa873ea70701649c1531ba63611e262dc0ad03ba07942ca8195036e15542818c5aae0716546318e450ae6392ab80c39507e54cb62ec932cadff16542cc96fd8152196424356fb8dae0c2ab7cc01701ad5bde32e878aadeb0e8c1f856f38b2e1654b6456f187460fbab77c2512c5d5bb636b8702add70394a9056e983f25b9eb6c85a0adcb165c2ca85710af638dab71c5970b2a38f42b78e54a73b4e7409e56e191aa223aaeec0e50d125772b6fc7b70f4e1adab6ec7d10d0607ec266946fa8de1052b6dc7cf099e4e2cb6cd45d0d595b5e0249304adab1f44207546fa8de2212b69c1ff0fa61d8c2b883d72c9e5b46a7d8784ad9f1ff4b4756cd8d3e19f2b65c6d527a55b2621a84f4ad8f1f143c556c598c65b0e2b88c5aad831dd40c583b8a9fb1f1c3b194fcad671764b5956bf84120e3c9af56bd842e09d2b5dc58d0af61bac42596b9a7ea1ceab5bc7d50eb15ac61c28364ad3f55b430e566b8ba6585e39a82570c3d3eae3018f2e9f4b21cc1cf4fa19f4a0c7c1908fa09f4b3e941998faaac0316ec12455c5853e16e4123554790660892981c4a91e893d3e04980b49e9306042b54f4581263d0632184769e6717c4b4f4f318c8a0ac49d84f2f86a20922779c5f32b893b762f8861e9d670d441844ead8e4e5802755c45b00b211ba751c0930c864c0c23b4e9f8522061c1d94e8d807a585a740c16104e2058a73dc7d30b4139e675d8e7b1cf23ccc18e8ea29cf33a7c75d8e7b1d1a3a0418e8e789d3b545474cc7f110fd3a367468e9d1d3214647988f409d3b3a3418e8e9d1e623ab274ec50b1d553a460fb95469d1b3a747468e911d3a0c747794e9d857e59aa746ce8d1d3a3a641998f4e9d3b3a3418f831d1d653a362f0803d080a100c7468e99087e225c41c8e9d054a0fc2746cf2f063a10142018e8d1e913abe0938edc9d3b178401e8ee1080e100c1128311049a094c74e83930e9a3aba797c2ab063a178401e8ee1080e100c21f889710720894193824d04a63cbc1c9874d1e893cc6202840303660fca76ec6cd09c13a7e75d8e7b1dba3cc418e8e9ead1b17a43814edd9d7639ec76e53238bc200f421e4edd862e0cb474c4ed98c8a19ba76ac5e92cc53b1e44489329d871f3420a4eb98cba0b22746c2c507e139eeb4696b11d1a39ea40ac7dd10293a367638405080e10242018305060e007c74685c10dae0a8c76e8eb91d860fcc1f881b3058a4c8c76a877d1db14c8e15282c51db21914991890f0cdd3b0e76e8e8d06623b0ab58d68d2d62177476356b58c8a19aab59c43f265619aab58d6af1e514c8e44a9322ad5f10142039668ad5b007c182568d9d2610142038333060e1b5c7944f5b856e0892770cf5b1df65a34770533fa67e19aab4fc04b2d595a4e03693c70c3959ee3fd968e9eb73aecb4f8ee12cf60c4418f846d2d3e3b843d484070f6a102402b969304963d6c2d785bb0eb21c02b56c4ab08955aae0498476ad5317c430e49118172244498956a78956191c3ff889908ed5a964818476ad4721344029666ad431b549e5569f880e3b84204930d04de076c13681e902cd5a762e082a2ad371fdc21f5665acca0892b4cc8a11059213e323884f27452126424843cad2f4c241445695aca2214c4a2569384d65952b41d68308795a4639586fead1f012c037568d880a101c204968b860e0c142dd801904955a2604e82a2ad0f101420496858cb202a41515683912e1ff403756818c8e11da26fc4df2cff1fac44f5343a6860892b3ec59301ca074ab3dc407081259e6306806304955516aa2819eacef025c3238478aceb06d424b81b8ace71b5437d567182621b8418654bd815a52f2b37c835016959b642e8922acd710142049660aa0710142049502acd31b5c1835667812202e241ac8031069599641b88950879598e36a8702acc3027414d565f8be25976025844ca76f17c49db565b8d9a049c26f565988c21502b2bc7a90f6a1d42b2ac4070812594e02b8242aca31a14355564f87ae24eab26c3fd0eca23e2ad8c1d903c256c2b25c3c5028e1c54179836b069a24ec432887eac931f44a6bc1fb29ad53ce01e843929e60892b23c219042e0ba2b22c4e90a85590e3ec94e6ac831f5431b86b68db71b7c36d563f8eca1e1aabfc029282a55fab1ec1d9108158ee32e86baab171844ac5846aaa530394a945639829e0582b1bc7a30f621adab1ac5710ec61f140fc951107c6568ab19c0a301321282adcc1fd01c256e42d156318412106ab17c049006201bc3fb843aab4b062c3ba856681cf1f14ad2407f81ce03a4014407580fe01d4014562da9121052b15c1710eca0e7ab14c7c50ae21682b13c3ed084158960fe84cb2a85588e38a8147069d) (ReplayFast.packedGroup 6 0x152449855f187ae57c2af9c7ad2be554fe10d953ea6b70ac49ad53558b8e4d529f4c71f27d13dd60fd8f74ae8f00dc21e511b8f82446aaffc5712bfd53ce2f094f2ab73132cadc56958d0a5a52b72d60b2431580e3e19602aa1b1334a86562183f25882a67c7d1299d51a61e79468a9b307eca6c50a18b0242829a2c549268920861e58820a62b595498a55ad8a2256b27c3c5fd1f0d3d960968f649ea307f47a84eb78ae63ada7adc0351eb550a62e99428acd717ccb3556e3adca5b8aba2c5d926254cd62e79334acfb1004b3e560f8ae6583aba0c1fb2a25538e1f294e2a9bb07f4a6e54678aee519a7cec5771f39212e2c6884aa6af10049ab428785620a1ab97c7d926bd08f60aa823cae430f64a47533d805e4cf2779c2591de55ac60a696b0ae331a3c26256458e3e5912b15c3d12c5557d62c395f4aa2b07dca8a551183f25442a4fc587293d0476109811c91bb1f4c46e55e185865782b7fd6ff2e322b141e189d8ae330f141ee89b6adff2a9457483d113755b7e10d82192d8b0fc4b5fc3f92d7705fc1dd56278ba624da143c0910c8a0a1ab0cc513087d56b62ee843ea7d317242e392f30052115c2a053d988fe03c426053378e4e56b2922c5fd0bfe1ef291cc2052c4d446e2a596baa1471c341a6508f813a0264988508d8b4222dc25a50638d72126408b4f978302159a7cac7b10f5a1b8c9fd4f8f8eda3e3a7c8c1df03ae06da7c7c18109ca161c2b34f878c92178c2e6405d80ba07c211ec23d06c93e1603396111f030984b0c4f7fa3ee3df67e081031ffd3dde7bb9063062e40b27bbc32d0632439a7bac40d26ea25127b9cf73063a0ccc91c4f73a11e0c7c82f4f719ee20c7c18e908a9ee3417419992369ed73dac922833320c93dae18f831d21453d9e9e892db04913d960f281e31ec71b6c1854e298a9238a27b0c58d0b2239627afc2f3066d3d66846911b06664b027a9c6930b993d4606f84cf2b9e4e2a4a7c7d3129d3c5607084cd0d0612d277cc09d05413bbe3eb96be9daf1a0cb6d4c6789fa14542898eef1ed5314e62984c918cd3ade0b98e369d1707e40cf4e8983fa132cb144e3783f20682714c7cb2bf9388e4798889269d387e7bd96ff1df1316e19983211d8113d673981dd03ca3d44b658e231c3e3a247c28e9709ea38a40db86111d2e3e3c0ca87b70f4e166462d8c5d18a23dd42458f7f0d6a132462f4e298f6e1e9c2cc8611091212547ba8f910d6a38dc7bf4e1f9ea25b2c73987b70f4e16643088e291c3e3e1c74b8489092a13d47b98f8b0d6a3df471bc4ab0d4a386270fc6111ce63d4429285970b323a5c27a8e1f092a384c71c96df1c76132478a4e1f9d2e3d4471484371eaa387c76b4e299ce6388c71484f70a4a15b42cb81dd03ca38dc0db8c589c6f13dc29285971c6e15cc71c4e298ada388cb6581dd03ca3a1c74b819509ea06dc7458f7c9c473d44b658e73092e38a424687b70f4e165c2cc861109321ad475b8f811f0e3ddc7ca86a5095614947114eb78f6e1e9c30886b50b323d4cb978f591ee63adc7be4f598b2e149427b85551c761a947b84f539c6e1edc3d386110d6a16547c58f7d0d4a166c7304e378b2e165429284f71c6d38a67a88497091a5b2c73985950b3218447ba8f8f1f0a155424c96df1f223dfc35284ab1c513d4673984470c2211927a1c38102c5335e66b854919b53cee1de81b49e6b1b5c7594eefad963d92776d6c518b93ba646689289dcf386472384cb17b93ade2cd86a5095638b2745c59b18b9387e3dd81ef06660cb4193831d1c3e3bbc7b18f5d1ea2015c1358e7786a23cbc2dd8e769c3f0c74193832d1d6e387c7748f5f1ea63cd413586d71d15387e2f6831d09ea39cc3db87a70b2e166430896cb1c3e125c2448495266e1ad42928e3b1c2638e426496ed1e75387e2f696cb1ce60c74b768e1e9d171edc0f780571d15387e2cb81dd03ca3d0c79e85251c3e3ce424681b71d060654632859b1e75387e2cb85950b32155470f84ab1e753ade18e8327065a1edc0f78f591dda3d8479f826b00ae1b5c745c35104860c1c1d1931089eb3a2c27a96cb1d6e3d9427e8f669d6f5b2c28985071f0913d675b8e8b09ea0ccc7b544f59d6e3a2c2cb85950a3a4fa421a84f51dcd3ade7458eb71d92147476f4eb79d6e3c36b658ed09d6f3a2c2838ec89d1739cc75b8495092e12247868f970a2a13f499b96cb1ef63a2c7cc82b72e313e5e2ea8f751d123dfc7cb8f90a66f17547438f731efa3e2c7cbc4ab2e424cda786d3d91da63b4428a96cb1dbd3bae76f8ee7863a3d4275bceb72d963b947cb85151f1d3b9628d850f1f253ade75b850f0a063e1275bcf8709fa3e3a739ce731e1939de18383a305d539ce2cc859728223b8a2f7c5ef0be617c4ba08e7327063a5c2f985f12e8239cc2f78eeb1d6e0c741938e771dca3b9aba1c01906115d060338f5583d607740b04e778b2e166473b4ee584d6015c7974e779e6e50447724e738b2e166473b94111ce53b9e2cb85991eaa5044773573f84d64f52b9ec25304be39ca75bc5970b323adab9dc09d053d5ce63fe88a2ae275c4c70a573786a20c1ab9ac5950b32027c2434eab9d561192b99c7df268d4be60fe92f8ae630c241dd572f9ef215547c54e679cce31eab96c6a50b36391ab95c5790afe38fab94c82712455c9e3798e4e90c3)))) (q (q (ReplayFast.packedGroup 6 0x20863e784cf1abe20846cc4fa5b0de2d5c1e88bb290cf3e944334caf995e5412c3bd3ed0b9961d61e483cb189d61ce40e8906b0af1f34c2b587181c2037c6ba586f878a0f745aa52bd8dda1f040fd83792c9e497e76395fca4bb4974397925ea4b7496c95f87312579370e3b18dc2b0db023413b4c478ae2311a878d06b243e0c74878586b83fe168ac34d7b70051619e13d827500f2092abafc7cb0e161524baf5865826213cac31c8f90ef21cdab32c5e12cc961863e2908cb0bf1bb43798be0b0bb0f5c1ea8b62a6874d0c0374ba98e162ea2c2dc45300c95f6e3d687b12fb561661799580b0af1f0470557b78f721edc09497b6b0970294c255855989237141e88e0aa1db181422d5033a1da40cac29c6d70611614607684c0b03f607c2cf584f8f961f347035067863e419abc5c7cd2f1561361f18e10b097194c1514dc79c1e312c1e88dc6b093313c2b98e04847b08f49aa4741affa1d02c23c3bf07aa0f5c620580f83ae603ac22c2cb05a20fac151584384320b2ac20c0cd022d5d762ec975cb07f0f541eb8c7cb07b0f541eb8c7ab0631ee43d687b70f4a60c2c1dc09b013207c2c1cc04301ad53d63dc87b705c20b8ca7a532f8f721edcc1197dd265d0e9609683a5060960de329829eb06b0bccacb5833814a07c2c18d3d10495512647584d7289158560fc9614b05f18e413d56f78afe1f2c375854b25324fcc30888e90d722494b7b556183aa5582c16c027004a534c9fd582b82b256141b3582983c20eeac13c21904362b54bc98aa4995f32bcb1f5825827e0d9a4a1c7630af205cc4a14c9d8ae23272c11c653053960861fc83b6b03f1c2cb8255c38432085c10d95c2b03b0f54aea581b8452588ac0cc8b9110d605e0fb83d5082160560fe84cb0b455f462bd97d0b02716ec2e0869c9287067c4a193bcb0231bf4187415586c60d840aa8246b01f079c08d580b8f5a1ec417f980b06cd5f5e2c097d6afc31f040fc97e0b01b05c41e49398b017077c1dd58098c9219f2c03c6532e7560169fa873cafc30f8c2bf86ed2fc2167a2fec5fd0c795606b1583d102e256027a9c6971ea5600e61083dd1a9542563e086eb0e75421684a84f9210960061f18c14afff10d42188a391d5a2882bf9c7a50f6218ecbf957fd886a10c429d5585843610d437085cc924f0dfcac28237124d5fee5238a490b99290651f8a410b995fe63b581790ab95fde10c82172eb11d0697985408e7b1d043c7873cafeb0e1412557f387221d62bf8c181036d5fbe3758784afdb023413d57e38dda1f2cbf157eb83f22d5abe6c62f01125f342f5846eafd31bdc09d851eafcf022408b57e58de61bb467057e38b3a5f8647588e9125a249439d879527795f7e26b856aaf831504be0853aafbb028414f57db8ad6077c2a157d98ec605ccbebc7851286067abeac6ed0dee3602be9c76507395f461eb9768af9f18bcbd457cd8c5e1ae2a17d4b5285d5f2e1d1829caf931f2c2d157a98cee1ae2bbac15906cd58561f197a8aac7558cb6353e58f961bb4813511f91ea1fd2875c1470a61409e2bf951107c658527d6d3e50b412e0e26784c917053dae7b5902721d644d27b9cf73223e5dd48144fa19f423eb2be3c9252d8d43ae190833321d55f163e2857b0b3d5f0e2bf83dd2ed15f060a984f2af7f13c42b557bd83be0d9aa36c1f9079a51b2bddc5690ac606149e557b987a65472a3bc7d328ee2372b54c7cf0b4540c63e7859ca04f3dac8184f719ee2409aa7ad4f503e101b6025806d2d515ede09681f0af6b4c249d857b3888611a2bd8c15906c95ebe0c683f8accb00f4b325781825a5e02bc1c1f71f970f7449d483591b6220205bc035016e20d41124fa782e6560cade4fa19f423e9c18e8fcaaef35e0c2b441a5aef235220d1c1a303820692b94c58d2e525882bd6c171280304eca0057ab871e1bfabd4c57f2a224dbc0d257a78f8a2082bd2d41126f60b9abd1c7a529cd5e860d983f8823303ac08c579f96f22dbcbcec4c916ed5e6e02f8248af33056c0f85027a22a409c19090e0aedf026cbb75797a6fa0d9abcac17d030e0fdabc9c18b07755e4603182468fef1fdc039576d80be5db2bc7c0492eb93eb67d08facaf1b37ac2658e06af171044bc4cec70e7d5ae637696b90b455e1e3769634ae4f1bb4b9357858e1a446aa7ac1e129ea0b9abc1c18b03020fdabc0c3a506155dfe17990a2aefb1b9419a577b8f821bb439d57798a9634babbbc66d03e15be600696f8aed71bb47514d0faed6343c1b58d1eaeeb0c84871577387463be2876c32121d942ae19090aaaee31fec426576f834e035a450c83f11424d1abb6c35704914cb6018932caa3b07fca8e54f587520294a7a576b86de0de46855769a81e4d4c46e551d8fa6547446e406da78e01b2bb3c20b26bd5d9669986ed1a615d8e00f80d6aec3032c1fc575fae0a168a41ec803107902ee386873e816f02ec00180b6aebb00c4bae4d278996349a08cc20702315d7603687f7126d5d6e9fa85a2aeb303ac173575787ae3252baac3d71a953456170869c9a2334441eb83bf1a29344668883cb1a415d4e07582030235049e0498126aea31bdc3798d4cae9f04a4184569fad3e10f2ba6c5f30c395d2e66583e517fd5d0e1a897431e5d5d260bd8132824f0854093484f8856213aabfd6472afd572e2c895ca9263) (q (ReplayFast.packedGroup 6 0x655e07782a0b2ab180c124595389aa654646088908da31b4c36887bcb29f1d3437f525f83f61f3492f8414b29b07d41f280b30341652e3b185750f0165260fd83db0e09651e31a86b4b28b1f549a055a38f8a15ec37b87652b461672a2ac0e528a9650e34482291289650638c87170b9964fe34184cd0d5564ee0fd993aa8a307ec07087d10d061334a28593d871252e298cc44f27ba079c2624f4f8c6a5ada7a2cf4f26323d12c9dd62d021963f63e798fcb273113caf559378c321f2406f935910a64d5ac7fc7c9099e63f447588ed125a246c39b879d0d5963f60fe84cf0b450af610e82bc89d71c6c2a0407389d615aa038c073000201c212bd8fd31fe097412b90a8b26b1934243592b8c121ef2bf2d7e5325564ce0819006b2634e9c0db592f8c323daac96d6470052505402b82ecb257337c37b8cfc85df085c177592983f663d2c93c3cb07ae3702c92c1fb0e09648e2ba84d9259959b62c984010d1259b416e58f9ac5a042aaa9c5e92aa619f2c6cc433085e170c2da867d0939635e36a84ecae671a1447c54a9ae666364c6b5489a952043a083c1fb020e5224208451db1f2474c90b851d20a164862d785b90cf9647e2669648b1fb46ccc7e90c2b23b15d437592a2a40b48148ea850720a55e26bc48414b23707d41f280b31f4d6236325867c90cf070c0e08866869b220c43f886910e262341a659198f5a1e8435b579782b24cdc98e97912f2d645e06a81bc859b02b4166591584524502c89d2dd237d64463d687a10d75643e0a68366abc70f0413f87d10d0a643c16d81c50396578ac87c85526e621cc43f83a10382523227ac4f51e4953363e894cd081d64363ea86bcb1f7178c2dc864b270218f2b74c7cf2dd106660ca8199208532ce21898fa97ff2ffc66583d1196562761e28c7ab0ab6274c2a590b85c23f7ac84c7cf0f8a383ac83ce611cd615e4639590599d633dc2bc8c06980b15f46025903a0060aa48bc5619805a5862c80c5d92e8d4d162b793449a2b194c68a51338bc244cac63c65d318d615e3e59856b09f1f24c2754ed8d1253b2ad6c0312b593d6e2ed8f5aaf631c9cbd857918c1a5e42b22c1532c8957d63b895f4ab171a94ac5571d8b1e5c72aafc58f2abd3abe2c98eaeb1ff454412790d4b1fb094c89f58fb8c0a1732c69c7cb0b3d4b9ec5687330e6a486a972d2e526c24b9c1549004b057094c8a95733b1ae14442899056a5b32c8c59784d916213fae96c82b91fb60aac7f542b9856e0ae2885d82b263942fe9b99356a14f113c99b5097a216424428984f9212d3fce868920d04a645327f7d0d124220ccc8274fdf80ae638a7eecfdd1fde42fc1568fdf0a0a3f8a7f7c2b3054e3fbc2828ff29fdb5ccc4464fd59faa0ab48534fdd9fba0a9c1598feca51b4a348b0825322094f9e0288234a76b634c9da93e69fcf400c1298fe6b1e763cc8e358f9b1f2415c28b9044b1f3146c28c91d8b1ef43348fd8253229163ce862825322815c56c79837106fa36e2818c7cf2e2a40c2303c6070489517e3e7945f0d5562bec5798b29a2b181c68a5361a5ca0aac9735165a2ca486215cc2b1057242ca8b2cfc704be435a7e6d16526c23f32c7ad8af291963ce70483751b4563c66628cab06e633d2c77c1ff03f22ffac76c25d21a162be49098aead03025cb4050b589fa143c96650938a2a143427d90929fbb42d41568fdc9fcb0acc1538fe4a17f42fc85a8505217530162b78c04a86f0144a1b58eba12244b4885909109f24492c74c5dd22693ebe12d8faeb1cf177c90e52d38baa4b4a899c5d90ba644ca952c5d50bb6178495258e581d650bac71c607048d4f3e9e785df0bc2476229bc5370ad563860259304b1bf1ff403558dd855640f2c6dd1750556483ac6cd2110a3a413ac6bd1d923a2145482258d1a87a3f14c688fa8a87b635ca1e90a8b1af097c1289150b1ab3f1412e8fa8b1a74f9c284851d239d634612f82531f5d22964528476b19f3f1c7d482ab1f6163367e0914d04a24342c65d1fd055645c2c64d179238e0a9c86a58bb878662eab73c7cf2dcd2c4e1709836960b2c4c585854916091fde49b80310fed61a610d9868b0cb1b84c3258c78bb24aa2c62d0cd056e3ff2c5ed17b3179630e86a917905564862c60d16b0556431a96bd0c9055645b28bdd2d722f60a9c86b58bf8ca61a72c5ed16923920aac86258bb82e23a42c5cc87710b25baac5bd5f909dd62d62f0978eb1671f4420a58b1a3a2599486858af8fa21aaa9dad3b520995176a2e86a8b15b46bc9068731242162ae9b982dca8d71f3ca3558a983fe1f4c2d193532bb5629e3e886a6b14b1f4435398a392425232297c70b0a5d6286218842f08d5627e218842f08cd6276c4e83c507ba30eac4ecddf078631dac4dc0cd0941626605682c6b12f1d8c0b985790ab94dfea88937f2a0937966f283c507ba30fa6f2cc7d078637923f0c6f90fc15ae63e596b8afbf05acbef58958dda5d6e3e585492eb638a2c49c1df03ce02ac9785891b0960b2a433c8672145612e3dc87b70ca60a8cc2580a103e121be1fe870d06de0bcc491886f10f6623e851988d83920e7ac45c2cb07460b42c44c08d04e5621e375854b0af6039ac42c5492f15620ea2193bcb1033b1cbbd587f8cf2610ac3ec219058d61ee1f18bceb0f34df4756423380a208cac37c63929bd) (ReplayFast.packedGroup 6 0x663632782c31df15f263ea863528615e6e0fe97c8a00b0534bcd4947928e435c1599004aeeb1c9cbba598ba3420c7482b5087a10e4442b51d6a31e6166263b983bab30f0a3c992561f87960bccad7961f2b2d585e2f99616b30b0124cc244dd809610b43ef87dd09ba597a7b2cf652821661612a806eb3030924986805b262148c62f68702a0b30c7c197833320b141a6834831d065a48c2834d07d062e41a2c9ec71d327965ee2a3873eb2f315f44a7548983f60f640599488b2ef0e2cb18597187c61bb43c559658786523acb1c17107a206827d3c5791f4d3ac63eb8eb0b0f361e499352db853603c496d59358b621704381591fb08e61d461c552b8b8213caa7bc8871172133434180e129ee03842668887110a204448d810b327e02b432e84a2aa0b13d436853778b2e54aa1cec3210f090d2617988eb11ce21a4438839f073a072413e8349044e0ba26eac4cd31e91c4e438857f0eca05c4a8283d12c9a58fc9bb96210e221c4c9ad4539840a37520e2c53908b5043e1db876f0e05042608481c5021d63a6287850d20ad076e0ed81e902c1623e2cf85211193232447458738f8e05cc2bc8e90b0670384c8f545b81c2516c78a57db8b4255242af577b89965442b6cc32121b1560ec909434aaf33a3c62d8edeaad3181c98686bcaacf16bc2dd8702aac70f849c6545d899e51749c5554d87960732a1bc29b014260ca9a9c37d269d4cfe11480df0d0a2514a77810ca58f093c1288fb49f5f3ebc89f52b18d0a1f3cc7e84cf2db14ab63e798fd099e54ba94ec61904cd48d624f9935094d421e8129235063a421a94bc5d331d14a3e2dc85b10c791386270928ea14712ac40c509d8b7a16d431e50858b7e16dc31e42ef84320bba7b2d31d25d53d7ea9d81b49dbb02340b248a58bb64cfc7ad48758582540a437c86f213a4a7428392c690df421428984fd252d219e0a684070f7a0d9c1d88f64833306647e881971ff1217e10894369033229499147e78f8a558a270d2b10a0a4ab21a5c6c509c107462ea825f267a20cc76e41cd86de0bcc38687650f821bb49a9885f125224e47af83352ef61ce43c287830072143c2e781d110ea58ac1cf839d039a05d432282ab10de1a8409e87e71031074637687650f820bcc1b7935312721e0c32e87850e1a24a439c85cf0c22217c7af977b0a1e0cd401c834d10ce24ec434834b2146094c2f9813f03a20504437867f0d42559caa68df326670e2c99955678a1e15fc09e98730c3955366798cc50fb21ada433c36f05e6219a9a9c86510e2623a7c4c57f03f2039a7a5d8fd26a662ca74ac5751299236e2bb95788f1f1e3c3c684d90a621574467c8db119d14de9fd86bc825716442c68593025638847a5871b1d2a14dc7b4c6d5275514de29b87031d293d2e37f8e949e4f0624cbd4e2d807e658a6eac3ed2a4536c60a78799840205823c9c4590f0514de74a85e91e4e3a542f28dd502563a542f485e50b26163435c8e2c890b560c3c2412b82564c6429b4459a9f61c12095ce950a6e116436a812b089e65b2095c12b0b1e163423d8e3e88b314dc74a84590bda1794aa644598a6e1e4c242812b0b1616345858458890b10d421984312fb511667a9845932f21dc42e68485108207b4ab487bc8f2704ac2c7858d1c7d14de2c8858d1c7204ae74a96910255071e0c594eb09e23d2a095c5371d2a1b943cc81cd038e1e4c2c8858d0256319409d8db1077a5f5c72d4ea187e611eca754db18b2214dc2c6812b18ca04ec6d88ea09ec3062c7a5c775076d3ac61c7841c9b630f8c72d412b8a6e3a540958db10e061b4c2c685910a6e163ca4f8e529b633a542c8858d0bda17a42f28eb132ca395c6ea8f890a0e3da2095c2010b1e16342c88e5303023d8474a858b0daa13c49e5870327be04ac2d885e90bca659472b8db10eea0edc1dd95f707d603dcbee4f478eea527a758ce950b2216342f485e532ca395c7588dd58d4a3c8a6d8c5910b1a37546d8830705e63d1c3528f4aa7bb1c6c9ee4537aace14dc0f38e950b1e16345958b29089e65c42f685e508c955a63d5853532ed559eab4847b2acd55a629b81e70f6212f42a045379d2a14dcab499810daa660e2279974b3031ec422797c0b2df10cccb74537a5d21eb4cc081df08f614dc26059818f624f7298cc7a50f464c6222cc5bb0b7e1164cbc597f8c6a1af2cbec44f2afa1ec425f597b830a00a2cbccf53097e131424281e72b821732cbbc1e1097215aacbac53d0a76079c3d884c4b2e7114434b84c4b2e357049ee87b10e3e12fccb7c47d0b9965b625f84c10f62079c2a1596b8196127aa75c18b29d55f6ebed84be8ee31db43b885ccb2d31a3c42045ff8bfe1c7c2e648c191822272cb3c8bf114d65962c985910b1a38847b0868f1e571f5435a4ebd8faa1c6c3a84e959e563af41998e94b2c7027c014489f91ae227acb0c099013e2102c3bc42f088661da04ad309012a0a240ba87dcb2bf190c23c595d8afe0f74a6e58238f9e1682a3bc1ff28ed4b6ec119685108143e610e866721f118b631686250b99416e96d824aa04b4094199831f20b557063918540a1bf0eacae05025a04a0c8486f59578d221afccab82e8b2b71b6c1835777aeee2c643798b4aaeef1bdc3768b148dbb5ddc35f40ef802e03bc12486be8db31b7436c87bcb2b31c7c3de86dd0a85))) (q (ReplayFast.packedGroup 6 0x25b2950c6192dd1208e21a843329d6263c0b983df2802261a211c4c71306164c2b68433086a108c4b983ff1046266c3e5870d2836265c34184c92b3e239c47c875d1e924a82acfc7cb0b3a1524cf6898aa8371f646d3941b2b3e267a411c56d084608142e187d72c26172c41189438a72369ccab48238fae16d401185c32472369ca0d896d0cfa0a840d992e48847081441184231335208e21884351d5a262c38585490f96249c4b484c713060decce7899709921864b82859c879352941e48823339e250a4e5c7d92831250e41187d92832267c777899b1046264c3ec85c7004e16d42198435077a567ca758da7131e272c4b283090dfa07e4376894322620c74921559f877a25cc0e6897690473bbc411909d25a30234965c38b02c9208e4cd8997104618644b4808d31414a864c78763133d208e4c989870b8e16d4217843510464b2c95085050e024b42411c57d0ade2594a42898e8793529441183c8aa87550c59e87cf1685550e3e487cb1671520eaa68a96a1f316d42e1867d146a27dc5888a8b16320db487c48238b6a520ca4285c70e06208aa41ceef2eed208e2178433086a14748f992172412155458443c9a94a131c011801533b602b406b950934020f24d0194831046567c777938f2a8567862e385b50e05567ecfe8b40aa87427450c8b471696186490948239396208aa41d9ff057e567a9c7c7d9271d208e0fa882332c62aecae98aaa904707d4411936d25ea23a4a88954315f10f26a8480ad098e680ccf083c9158e5444474936d29060ef4cbb5483ac423adccfc43c9898e680c49381f502e25e9c1e49a070ae63adca41881f26da21c447495af0b422a6c3e586910cf2590454f5a07886610d459a94e70f42158acf0c92703ea54240568abb152e2d04cf09963103e21c4d02c2f32c55680e2178433093a19e457e8b39099a2be257ec4cb099e2bf2d00c4c71382008c00a99db01ae10bc219849d015a197433c89d32a1a273aacfc433086a567c2b181e10f5a4c42cffc433086a567c2b181d50f421082cfec573166967ee8038ff5063e3f5acfccab702d6567acfbc68328d567ce059821d1fad6786a8499e09397272c2bc857f1655272e4e785711395678649399e1139e26e44da85712a9a272c4eb959f03aa584acf0c5790afe2cac55d8a972b3e55340ea96131679646ec8d85810afe2c32c8dc9c50af6273aa52d91b0d226782497c7dd0fea01ba459d4a5116624bacf3c71b2ff9677e21884350e1a1c2c5428ead15a5646ecf0897f098e2b2c217843315be132ccf3849d03fa197433c8a2d15d61f14cef88e9124a646c4de948515ae15c4cf9591b8afe646acefd5112c52677acfad48515ad679e2638acb12fe678456f84cb03fa15b4cf3865d0cf228b457587c50b4223a4492991b137a161c56b99f387c256f2c8dc1fd0f8a1684474936d086610d41f2994d323652b40b58ad70eba15aacf3d9e133ce67c63ea9946b3cf2bac56f897f098e2b2c2658acf0b8e16d457386fb33cd5f5e09d86f72fad6786cf499e0b3df18ecc5044db8fba050c26d8530b3db10c421a99eb829e14f2cf4c067313d67862638acb15c625fc57599e115bd679e37591feb3cb161ca4244c78d36131acf1caa70ec653ac56b59e181c213340fe810d25ea23b49c58e892a2215b4cefcad7290a26f2263c431086603dc263529b885e10d4962929b0a0a4b3aaa5c68f097d52160c0959ea60f2714ced954b03022c240bf8aaf03c22c34cf08acf33be1f4c0569307290a2bbc26580d5146a0f04a6b5485886210cc263869b14c65214cec59e1aa4a6782a77d62529de5baacf0d54b03c2032c4c39307161a07f4056842f086210cc58887cf099e13045778683093a1974a015307886210cc06f80e1260d677e0658986a5c74b8ca0d59dd8cba1272cedc42f0866127acebca8b1d5a2c1a983caef260e298aaa5d54b1632675c1f099d981aa28d2cebcb0d1632567c58485712389439e19790e6a81716bc2dd862528153af631a8ebcaaaf0e24aab59d5a5d6566ace9c587036d674610095f6b39f08243ec838126bd5fc610097f0b39b0f14c435905a0420cbc8345021b20a40d418d9020b20b0c6419890ee980b3014c8259cb891e2102ca8d95109a567261f5941cb38f0e049fc59c583f215cc7d657c7878a58faa56c57f03f252b2843c65707560a8a812d025210d3f2e2bf8fcb07ba5f1c44059c38c92192c3de59c1af862d32cdfc549257966f62bd8cdea2171154393910ab37719ec33a85ccaa730b7ca9c958eb3731e8c9af59b78d3217343279310b36b1e8437145618ac21622cd9c6490c9e521ac4ec589093d371e6e3989d187a0f746f1589d87866272693cb8b1a4e350acd8ccd1099633cacd7d77502624c72cd6d1092242141c81657d18a8a5f42cd5c6d509e54a963d887a50eb1443e9529133221e173c88659a987da4ee2ab2c4cf2f4d376eaa68ddaa0fb5594cd490710a2241f2cd4c5130a2a49d2cd3c3e31b9566963d2948699cf152c2a28ce6b3470b04aef59878b82661acd0c03b087913a6218845502a614fc27485cca1f7174c2f9969ea1ef43dc39790fab2a7654c21c599f96da0dcc5b4599d998a0dcc655599b8f461ec435e5999893606e2ccbc68f21d966568ff91f70a224732cc9c0ed32d166460a7871b0a7d663e0fc85730b41) (q (ReplayFast.packedGroup 6 0x18d4232442395be27042b689b90846045452e86850f8a0f244de85cb0b0e2b5c56786ab28be40c448f8917038221f4492953693832b7c1e489bd290a2b5c2b889b9079226f4217843332d5108e21884330992108a4dcc11514ba1a144bf899783fa133ca2f43c987922b7a2e5c433086a1d94cf143c992860f2457387c133be045452e8401086610d42c681f90afe172c2cf88e711de23f4b2699e29287045452e8431086619fc34484bf1595172e2a499ed15a5150e26786ac8847614456543c995be07e43e28433086a2b3c1e494eb154e106e0b883d10eca5f5a1e4cacf15be2b5c17a99e715a50bd62bf81f90f8a1514a3395490b3d080e06682c6822b0bd41018115137a10d421983c929d62b5c0b98aeb0ec62b7c3e283e303f25f5c56743c985ea080c08a8aa715d626f42638acb0046170c217843315be5e9c2648ae328fa0a8433c989a869326e44ed954d136904562e380270692542418580eb003a16f41b1811504925d6417687a527120afc9c8411581d6539ccbb81150f4a0afca4343498692021c9b343498792521c07582ed0692082c00e85bd04920e041b183a308350f263d2869129ce0f24777909c879310bc21884648693082c01185c307ee0a84cd28420861f10bc21984a084070bd410180eb29310bd6a5283c90a86265c2e58943084615b4219843505ea0c3ca8483ed335248e41b487a10f4a1f5c7a4834932ee28621a4c3492a9a65dc4f6434996862cf45618dd927160f2c1a4430f85ea08142e3833d004e0c2418789e32c262934524954d144a26be1f492e2861f16d410284230b8e170c33e8587135e1c0c18749af968e282c59c8b2f16220f84b0981fd0ec6621c5a1430f8ada10bc21a830f276a2c62187c66707c24e34adf8b0c85eb0cf42da85c7004e0c24211856d098e0bd410e830f07da48e43eb86fd134f4164834430f8b8e16d42e185bd1462291452080e10d0613340fe938b2db623b412f947285eb0cf42da85c7004e0c2417a81b30e064084187838f2eee441217ac5b50b8e1c0c17a92390fae5ddc86c42f58b8e16d43818587003a0cf42de824d0492009c18485c3084a10bc2188433086a19f44d399ed213a5ddc8879137224a446488a90ef226a44447f190af25b2190c17b82f50c2a00dc049885e934f171c2da8703085e10d41c798eb21f1250e2e589431dde276c4d389d30b8e16d44eb909d0dfa1864376921a92870e2c21185cb13a6131c4e084cd0ada276c4e7843504124d7cb09841b0f46275c1de836f2fc615249d589c68b970cf44a185cb2c86269a2e5c7d90d22170c10285391b4e5cbccab85cb04da1af24a1c7d9003a170c2de824d0492250c00e85bd049a092435f8423098e27044e784cb139e0764a9183bd2e5e0da40f3856d1dde275c4d797e313b526be21884350a9214f44e349978a8652941e484230ada10242e3801d0b6a008c2e185bd132e26bc4f481b307d20fb41508a2125ca19f4348995728b2161ca7f81ef0eee09b49908a9f86b209224f4cab714420e042e385b515460f84758838b0dfa2a7c4f486ed043a441255bc2052a1210843eb853915fe2adc1c08a9a95ff0e0454b4ab7a71623a4492838115462a0454f876507964ef2510c381144126be10285b50b865cbccd4867d0b8e009c01185c3277206cc1f482a106164b941b18a20932f131c2e38027138226d4104892707025cbc4d389d3099a265ca84899b86160d8a4cbc9d313b616d42e189af0cfa0874333911c8a8752941e485432a12108c263899701c22c0c5558eef1336553457f49978a865424211856d132e266e0fa85c7004e3bbc185899b06c62a7c5518a810f821d941e897d715150d8e1048381029a66e41b1499b804e10cc21a816b02e605c455b8a810ad60e040a6931e932f131c4cd9509003a16f42198435067a0ffc4cb816b02e605c455b8ac7155615ac777875d0f421eb456194e728320f8c3e0870d277a0dbc3768249127e24e4174892d11f20b0439c86830c22508c55f499b886210d42c8859333d62bc24cbd50903ea131c4cb88f31dde266c09f8147254225cc77783d1039a2cf4bbd8afea54310c421a853d1565266e1ff87f103a6207c436887913362b1c1f19399155d266ed028b4b06de5dfa4cbc3ff2a1207d4414814712e63bbccf68ab32a9a2c924b9d9ed164d25b626597a68a87108c0fa84c70b8e16d42e185bd086210d44b68a31149a164c0708973124e28841ff8a410996544447389970fe204fc0a394e714721e8c2a14997886610d40b98171147a53ac5124973884625b4526856d0b8e16d42e185bd1482131c51880e103ea10bc21884cb0f8a544447692f5123625cc5228ed72b1664fa4b9c5bd0b8616d42e38a41003a10cc21a8eef339e5fec124995729d65e1c51e496d831a008c00a80d70846131c4b6897333e6281a4b9c18d0046005406b897333e627d24b9c0b309963ff24b6c96d0fb253a24b6c18d0046005406b85b50b8610bc219867d09412596a278eb68e272a5c7568b1e8847264c3898997271e1c4c4cb87d90846008c2e18965054251640ec83f7084125962118435086653ac2c447138e263bbc4cd48238cce58fa389c82312ee1f3c2b6842312ca07e4263898309921684474892526da239c341859305a610949508969124e25cc389899e9047108c4b295091046) (ReplayFast.packedGroup 6 0x25b45784b25823206cc4fd830f163e2b5e7588b2493f72c7c5928119163e02b42b68b2707ae27ec547906115ae271a830c1af2aad2b5e1ee8ad7313e2bc404495d31315417610081b52063077c0b14fe38a8a152458a4b25960e152c5924b3d811a67ba57fc55108775b8421d49e987223b7208cc9e9085e10c408c8aff0a8a1524232863516292bfe08c89e9085e10c4232863515d72bfc59e4119885e10c4575811908c937661fd8401022a29ca575c9e91672151458849bd965653ac55d46a985a20b2c1f382a28d4f1f44356411995d6046453989e9137a0bc421784330942293432e8b430c2210bc21884331326037c23380670d52133457c84c1097e07840f387b10f5a376448a86a70f862d026ecc433086a15ac59580df08022d0c2c89373272e0b7413e822707760d9c55d8a970ed61c549ab88f9140e18ecaa146a98ada1aa448f881110fa04340e081f5139e161c7ee8b0d28ca2caa08ccaeb0c22131c08a8af90232264ccf4945096871a0c3428af9098e29ca575c61113d215b42178433149a2baca2e865d09412bae2a28986949b10bc2188a4c93d367b44f48b1e93f72b5c578989f011202344c589fb09960dc4a3b4adf877a2baa4f4cb070a962c944f483bd1bb127a6583854b164a26f417893df151e10cc21a89e929d60bcc55949e9960e152c592856d085e10c42198b1b16862c9a4dec9bd33da27a456f89c71fc640846eccdd9164d40865838b250a962c7a7f1cb07164e171c2da842f086a3f8c59286fb0dd64a0c27c92749fc72c9c2b6842f086210cc2c38b1f16362d0e3b1846508ce128431a80890cba2c8ca22898a95bf26f42b685c70b6a10d47ee8fe315be2b3c28884f90e064a0a567cacf16853f8e6ec8fe30a8a151c59e4fe39bb22b3c58a4fdd9682151458c4dd99d620f5c1874ae788ca119c046909c93d327a4573854915ff151c5864ae793d267b458f854b160d27a6cf689bd0ada10d44f48aff15be2d0c57384f920ed2d0e2178431162a2c34758830f08ca119c31a8089162253744c34aff95fe2bac58a4aff8a8a2cf4575ceb107aa0c3a4f4c56d160e2c9458f8eb1061e0f54758830f0fa610bc2188ad715e22b9c5758b1b02e627a4ce24aeb83f210cc21a94eb156656045934ae7885e10d4571c4fd0a2649b256fc42f086210d4936852524d52b5e218843315ae61444c54ad7a9ba26e45914ad3aa8a6492542c3fb2abe221ca8a4a5d885e10c448b4a4d8112119a4f4c4c9122e2c8a4ded9ed137a0ef42e380270b6a2c1c5698b150e062934184838913d129365268a5d06662a12569c9bd160e2b3e2a48b0c959709447d94ac383ee05cc0cf4ab78ec61f1c3c24aa7812600d42f082a90c8e10fcb4b888c950b10c421a923b0a4a48da52ec431086a439429290e0949b10c421a90610a4a41724f4c56d086210cc21a8ead029a2c1c0b181d5040e08241008987161a0c3c2c494dd0a9215ac5888b150c6a4eba4dec42f086a678484b422384464342212d8db21a1088e8ba82a91ffd08860f287bc842b29344f185c70b6a10bc218821504420874111831d063e427c840906f211226f437e874d213655b49db4215886a44843668a4d21ea0854212912d064240b2212c9e90862444c2199117085e44244f182a50b8e16d42e18425205a1bf43a691290ba617c4a14888d111e23d437c86430c365b348954a4d86260c448164a49a1a2093c8a64a318e3a0d82516c11514c528960bf83b2937b171c2da8703137927b6777830e93c727b48688a250b8e16d4381989f086210d44f1815b137a14f451a8b19161a2c1c04483ed07d6261c1878aaf03fa4af4b258b1507122a2a512c9ed21a2171c2da8703137a271458c89e306d2289458a97e1161928961b4838f061e5f0c58649e38b8e009c2178433144a0ca4188924125764a7c1859323072a0e8c44689e3231528962e38027085e10cc516924f06164c8c1ca83a3111a4c245124a2da4ca488a512d2552746460a4f6d0d113da6784943833320f128861c4830893e3203c267950a93db4344197832d0b8e16d4381909e93d310bc21a99ac883b1f5c20e49e3a6124e8a4ebd33b087d274e3d587a10ea927061f68eb0846717e411949bd885e10d4848929f213e141c964497f95463ab459345cb8cba4d82211c0cb24690f26218843330a10c3e5758423061e2b7c1e489bd0ada15c4cfa44238846197456f842f086627042e5897e9383133c2658ae313722b2a187cadf0f8a045452e89c112fe037c0fe85a111da4bd418780ad02150c3e211865d061d2706211865d085e10cc2e5c5cb0941250e0fe95cf0b41172e1e480cb1379108e5678adf079226f44e9948515ae15c421189430f8a16342e5811514ba10044e088fd11f223bc43e89390b4216743c081c109f615724e0cadf079226f44e9948515ae15c421187c50b961c1c4e0859d11d224944eb49d395be1f142e5856d159e274c4ebc6f70f01274e567856d0846250c56f87c50b1a172c08a8a5d0802250449c88ef11f2167438389c18a8a5ff456944239286108c5718adf0f8a16341e489bd0b96045452e84010046170c217843313722b2c265897f298a032c4f894130942127c33c856d053e28b456789c112724dcc47c945533be08a4573993d1509270621784350f0e1e043728fdc937310c4219954a922f))))) (q (q (q (ReplayFast.packedGroup 6 0x8c58a8433086a37545578b1929d61f04584858f0ec6145c2ce8aef14722c322cec517163210d42198023155e53ac58487630b1e2c543e08dd509c2005458685710a0a239c479888911f21a245318a670229145e1fd8401145913860118b15002a10bc2198435025613846ea8aaf163253ac3e08b090ec62c342ce8aef0996145c4c389c50b12127c05680cd29020f9451a459d898e28e42008a628a2f10d421994eb161215c400a842f099613244c38b110196128432e8679146a2bac18783e92a79138628b89730b3a171c2da86fb004600542178431086610d42c494eb1576234c55584ab09c1145e46785c70b6a1bec00a851712fe13fc94d45178b8e16d437d80150a2e4a6a4b9c973131e52142e385b50df62c54217843512ee6474595497792e6263cbbb94850b3a171c2da86fb004610c421984350af64acc96684ab131626e4c2884c132da4b640ec84cf12ee56dcc6c498b9316136457a498f885e10cc24f80cb01aa267cc6c8b41099626e45814973aeee171c2da86fb12e625fe21a920892e7161c467859d0b8e16d437d8507131e25fc26c8972931f10c4255908a92e725cc4dc898a92e725cc4c5d9ed15e125ce2188433086a0f24cb6898b12e62c7a4bfc431086610d457a83c9137265b4595898f12e7133c96c48cf802a10bc21a88cf2525234e1e489b912ee133c55f48cf8b8e16d437d88cf002a10bc94f48cf80462c5421984350dd62b1ca758b3509b225ca2cec5c70b6a1bec219977723e514163e5859c869310bc21984352522141495a41cda4e2141494041c38cba1ad2011c9db039a0e5458a85c7004e008c4e789c511a60c3c18583630691008e4ed81c3290a008c5868b2b0aea233a011c1c3290a276c58a897f161215c4011954d151525fe58a89db0b8e16d437d842f086a1bac2bd92a2838715b42c399ed0385234e3b281ff3399233e4ed8b150046520a0e1c02313b62c5400a81c311a62c7c3898b2b152e388c4678e9491a7276c58a8023038629acaa68a8e838725fc58a89db0f821d941fe80151baa2c345848b07151628e40bc8aef0386221c47e868914c604541e28b2480472c544ed87c10eca0ff400a8431086a3ab44bf80231baa2c345848b0702f228e457781c310f2221c47e868914c604541e288dd06fa0e841b489f704fa55d20e1c8ef11a621f42cf859d2942070c25585329473005426383c91372298c4c38b1131fa1a14a1d4023886210d4756897f162a276c3e087650b8e16d437d83fd08661bac0118b1f0e262cac74a84d910fa4ae495788fd095a2d0c57c89b91671008e4ed8b150dd610c421a8ead067a1f043b28a6b163605e451c83cf310e1e140ff8939022a21c4a7c80229473276c3b28b15147203541e5988703fa07fc4c5830f01124d72535c97f13b62c541e593450e161bac3e08765310e1e140fe81ff1272263c08a964d079229ac3448af493b707344ed99e516822cd458a8b19268a25ca592c37311b9073658a8015039a2c645928b410f9607e47144b258afa2d020e6c18d32360f4458a87c10eca0e5400a85c7004e2c946ea977706161e140e6893f151624b439d837906c60c3a592c5c70b6a1bec5924dd5962a10c421a8dd49e933f947ea4e29a7e623a49b6980c9c4713648754dd58e161c34ceb4b4b899e1aaa598c1712fad2c562e385b50df62c54592c42f086a4ed2575c7c507b6503ca2195bc95cf388cc354adf87d2289256bd16721860aac8da4acf83fa4ab2559c38114a9299e1eb837911b929562e3802714a926f6219843511f259343b189bc94ab0d8ca26963094a307f4a1f4a45886610d447c964d0ec62954a758a6a8ed7171c2da85c30b7a5fec3b58a44943b0df4be14713886210d4385870d0e2525fe2c8858f16351dae50e84010d0a23f4385870d2ffd12963e58015086210d439d8e290e1a25fa011c431086a29447568a66802b67b400a8b41002a2c34011991b094900563b585450a92005458a49c786da606a00ac76b0a8a008c4e28adf138e15cc3b58545002a2974567842f08661274c6c82c5093d271e0fc99e10ed6151400a8433086a2c24a758563155e3f744e9838f07120c3cb258a8a8ed72c1c58f8023138e15f4252c015085e10d42114023802a10bc21a94850ed6008c58d8b07163e15bc211cfcf210613f494a4023802a52142178435004615147e78b2b09b241fc287929480470054586818d260e0ef4a428b09004610bc7ee85710ec6297458884a5288a261c1e48422894b10bc219865d0cce6764252476b8ed6408248bc6831ba91dae7f18015290a171c2da84350e022c342a38b3116965ddcc91411989ee41fa00ad9ed002a046448b8ab316721dac217843115cd1dae056842f086210cc59e8a07149a264c3b589cf03ea3bbc2328467061e1844033945115f2131c2608a7328260364c9e8105152e42fc404476b968637642c88433086a06cc0d490611d622a5c18787150fa207ec1b88415110621fc43488f92b2e1d741788f49076e2cac3b58aba9567245ccf680150a8a2c44cf680150a8a0464056856d085e10c4233806701124be44c349fb84920bb248bc42f0862245ccf6801515d667b47f1801492db0f74c394015963e27ec1878ad7164e2c7c59289c713f60454533830f023202b42b68023002a29344c580d71ea20f9c59189b91566) (ReplayFast.packedGroup 6 0x1e2c530c4cf099a2bda52fd0e321e60c4c81443c392f625d41e1896294bb132ca3d4a59a9ba51ec52ac4c91301294e2bf947a9243629c49096d49473086c10c96ba946b0f145114a1b94522ba41e78aa485df086c10c83b3076a07843d682ee922f07ec48b496f931a171c4ba4819878a64923c5c0f70d360bba064c81901921e2c4b78a690b8e0fc24b7ca7b146a29ec3b1878b14b21f1c4b78a390e0a220449288190192286ca7e865d0cce29d452996df277a1eb4ca38a7894a72064064878b0f425b7a527d05521ae0c748cf4a398f1629640ff8a6e946b15d4530481992de032450d821913622064c5e49b1843257a240cc81912df032450d878b07a6296240cca35136208640658499092629bc4b791bf22d243148de91b90996025c3238818946b126c53d8a6f0afe4712064c219146a0324389419f84320b24163865d015a3e9a064c0c9033d282e32e9842833f29ec4d8878b07e6067c2e38a68819329bc0648a3914f503265038a53146a28b41de8a7b141625bc064987e94171d943c58a590f8e07ec5058881124a1e1437b8a60949b18d49f14a49843629169459103063e48b251aca210f16296453d8a35136207dc1ee8a0b110e21fc4128871033e29a42e38a5307e658ac5228a3d864227b20cfc78b14b207dc5058881124a221c43e8825110621a451e83dd042e05cc2bc876314324ef40cf855d14f20c8426b993d3322293cacb8a64948b1e2c52c83dd03ee05c40cd80ad30f928d651a8a3d8f16296410b837906d629e4c9e8a4e946b035453d878b14b2281c52983c514ea28d44b78a6f29ba28e62bd8a60946b29ec5038a530f1629641e28a7530861974a458a5f0d0653342648a6e945b0354c3e4a218b9216dc3814a198af22ada505c78b14b20f5c10d821712760da41b593f9149d281e10d821907d6289213cc39104f127fe056984293ef085c8a0478b8436085c3c599c7149d1e2e777878a93eb421412b478b94f21e2c529954d14f5080e10c820290471f0c41149ed843641a4882478b94f6086c10c8adf136217242db8a610e0604ec37b998b2069171e0c585c68f131e2c3c6878893cb0bf41dd40bb8f9602ea4f1cb7b16e615245bb49db8c0609bc9ea49cf876e0ecc32b973a938b07fc2648683003926f69fe8cd69373434427e90ce936b17cc2ea82530c3d26be2f085d321a9260e01d8982933f413cc74905093371ec43d28750932747fc4c7d04b13170ccc8664987807604944c1d39d087d25fe3e396d1081d25de00a876f0ee618b24b9c645265925a62bb970e83330664a06486583f207dc0fa8bc88b8f086c10c87750775170e0fb81f512f516d634784c78faa65fa218c57f0f0d08560f38162804f0f5c1ea8c628047336c6008cbf2f86338200ec7d128dd005626382a5003a1a7c2da85c30cfa2194333843100461cac00a85c7004e08549318a21247d219643284c70862008c00a8b412f7227b2432c4c7003a008c00a8a4d167a2194267884712d121960118b3d098e00545038847843a434237dc1fd0b7b133ca8b44c7802a278a219c38d0c6e09d208ac7d5284500762638433003a1bec2de824912e62a6c00e86fb0b7a09242198015004625cc4bb8b390c2267b4591872b042a67a4218959710d62194423887f04ce08a453b891d022925de00a8ff292e7005401186351fe510ce2198a0a91a71f541c797668ed71f4c5734753857e437a389c67905911bee0118389086200548d746ef8e2a388a2cfc57d301910c621884c7967a008a218ca4d086210ce52e802288630054c4f89e300ce10c44b48a07141607f43e78acf0a0a279426389f488630054c4f80670866131c08a843113262be459c98ed28a110ce00a9413149110c600a84310866131c8ef91eb23ee2bf425589828a2f1f5431b875284f318ec13c450581c2132ca1f981489c318ec13d44ada58e3eba252c8992d0110d61fd81731d3910be3e2859e86931bcc1bc925e861f00c4b41402380460c3c5a04023885e145c58a86eb0f820c3c1a4859309c2171c2da86fb004610c421984351576376438994eb1656652c9558939137a12b495b442f886610bc252856d33b912962528517162a1bac3e0830f0692164c0118015086610d455d8dd90e2653ac59587630f0a24fc49c892d137a42543448a7306f20452252c517162a1bac2e385b50df61bba187c015162a138428b84a50af61414479888911d624b4bbb80230b8e009c219843514ce0c3c3b58309119e2a04a758a932c6a26bc4da48cf8e1a0dbc84a476b802a2c542708517094a15ec28288f31112299c18785c7004e10cc21a876b29d6266a3b5c015162a138428b84a50af61414479888914ce0c3c08a88ed123623a449288eb125a23bc47397770f960d242c9876b0f2a1e5c3cd8763148a233c84a837b13fd233e1c0964314aa2cbc4a88a3c8ed70e041048785077a0f8420f87d915661daa252d7770a2e13842e385b50df6008c58a8015086210cc21a8ac729d62cd42b7850511d624b4252836f06f20dec551830f14323ab4cbb8b2707d213642c492cc8ddf00544f182b52259167626c83c98a620724a25434989c2171c2da86fb002a4afc28b84e100462c5400a8431086610d437586ef06922b1c5818b4129d6131c1e489b9097e2cd453e899f168e19fc2b78acf1ea207f4751945e8a2f)) (q (ReplayFast.packedGroup 6 0x4bf453587ed11ee0da410f86f502720cea167c7c70436086420f87850cba1b9416780ad13fa068a166c38d033e0634b7f89b3042e0b3443c8887128254545528adb0eca58ac3e281f90afe1e1419098590dda2a0cc9e8ae4859b0e340cf818d2dfe26cc1ce88250e2621c443f89392a2a08645528adb0eca1f14b1082cd08611c4e412838d033e0634b7f89b3073a08643898adb31325882389c825073a086c10c9515110224943898ab90afe588474580ad059e1974b6386e513fb416451e90dc8e27545444089252c561d943e389fd0e261e0a4fec9fd0afe085c17986ed152a64f459d439d9452288c51f87c72a2a1d940b8857f110e21fc440882510e22494745839d2c5527f6a8a8881124a1f1c0b882192f8e0b3474849b3871a067c0c696ff14962b144d982190592471424791bc936705c41c68ae903ee26cc5508b3f0ae62ccc5378b0113fa132c4ce8a75819a5f9a537c47b24f2166c93d49fd8192039434484010436085ca948eaf117604fc4448a7506bd26ce50a80c9042e64520cfc19f142a29f4550821b04320ecc0bf89d9019208a41c68ae9042e0f548a0419f843608641d9817f071a067c4d983d7137526ce1f1819e8e27086475c419f871a032438989f70452067c4ef4713843608641d9817f076a1d7453e85c71506287c54889b303ee15e4389419f843608641d9817f0b8e27bc4fe89a30f8e07dc0cf4713b0e60b34a80441f83ee54021c6c21b04320e3410199771516277c38983b50f42107a389c38d04062a2c064871332ee277c114821b042e288c53782f322ad1c4e2db85c5071a54f4101867d151e1c4a1c1c21b042e0e0a545c5b70b8a0e34a9e82030cfa29e253ec21b042e08641da83b30f565ef253dca472a9a288a53cc21931791c4e10c98bd143d0e36389838b071a29de2e4821b0b6e60421c6c38d083927b654789b2859b1974166471394ee1c4c2e485b71d622a3c84286fd14f2285450786ed14fa27b253cc5b70b921bf410d8a79169264bc5a24a798192086c10b9905251a1bb482c8a8b153929de53b80c90b6e171410c8a790cfa62f44ef8a4b12d6290c3e281fd099e542c9c595112c5215b44d58a3b040a06040dc4a798fb229e420f89de87070e0c5184a7994f629e2547c21b042e671a53dca6f0192086c01082170432004c56f83b50766035c3d581df1e920d9c53d8a1504522a8253dc0c914f60f9411489b2951708a4856441f8192172410d85b7042e292c1048eb1083e291c37e83810dda287c114915922c20c5c8574a81936e02cc4ba428385061b2253dc21b0432277c1f283cf14f529f610d821907960f8c53dc9eb15be268a53bcb3f14ee086c10c83cb07c62ae456f89cc94ef280c10b8a77147e1c4c59b8a7b1d622cec842861922bd29ee50180c90436085c11499c715291c4e10c871294ef2cfc53b8b3714f30a9401080132a4a035c4d84a77854a16dc2e2869f0cce19f48e44a7586d21032539c37127f22a52505c0ad141529be53783cb07c2288a537ca4b078e2b12535c21b042e4fe2275c14f09d5298e3e7868327ee589248cd7a713390e5e294898885df0354c214279842e09e2064c0c914de0bbcbfb8a6314ea132c535899485df29bc48c80c905de086c10b82192fee591c9c282e712ce1ec433f87a50f5a26540f095c30776539c4ba821912f607fc1cb896b078245c486682ab31e90e5e4bd8971072e26741b59477078715ec4c24397877a28b41e142ef9232032410d82170432591c17387b10f5a0784ae183bb05de27ac53989e685df032417796470f62570c3d2839729ce2a0a1cbc0c92c8e085c10c82ef072e086c3d682e703c20eec5528a7385e646621cdc21731110e5ebd1964685df29bc0fe80fb0b1a2464064878b042e08643e982ef14ee0e5c52c95db14e6591c17387b10cfe0364ae1839b150d0e5e177821b043246641cb917094ef29d45358a0914ee0f145a24a7781c207f410b82192c8e0b9c3d8867f0f5a07840f395c3153229dc1b4988894ef1f4c1fd88dd28ee221c2b688b9096a12cc22384710a8215a45908b2d0e2a051cb8e42ef819229bc177821b042e0864b23938505ce1eb4c148abc94eb1e2c10b8219270a2bea177c7d303fa1e2c177947b2bb629cc55485c715e615c45804a738ada53da177c78b04320ef41778aa914e6288cc3e82c9015a1974a864a73843229cca8682af056a42e2539c219055a0acc85c4a6f81921e2c57b8919140629ac59b86830b26086c10b82192fee591c173899114c61ec43d287ad01b20784ae183bb152a2ae41cd94e715b50e6e1ff821b042e08643e881fb233245c48a4839907360d041a1942a94d7085c10c93849233032410b8219270a24624b7d7c729fa25ba534c54b2f8927163e39948923303243c597f714d22464531899509962bea48cc217049a63dc8428eef14d20324b2387b12b86086410b82e701b25fdc48c899515c22a643e9837126ca019cc9d491994d21f3c10b98f70c22086c06496470f5a086417381e107761ec4ae180d90cfe5fdc9b290cd22921ab40338461049e2464ad489c5327621a45688aa5306a2a0a534c0c92fee09343c5821715ee2cdc4c88a6326ca43348a498f700ce094c8428eef28a22b6a532c0e132752716064878b132226044e2897a94c703243c58a6314ab29544c84a638192) (q (ReplayFast.packedGroup 6 0x85c1c9839d13ed28b60fd841490331f1c40c4a1987ba28622cfc1f90b3d1a9e34286a6944b0ef4c824a1b9dc25412503c1ff1e9527f6a7a884e847b172411e49f7adbe05b237ec5c90df927960c189e48c131f4cc3541c58c1207124eac5e1252d06160fd98b280e7061403949c38fa664223a9c09d0ea526ce0958f129363005416980c9282924c60fc8fac90ef15e4bec485386d24b9a427c653265d08f6390823c90471f1481342138426213a3c4c3ff2b951e1e3e589308e2715c4af846fd8e424d5237dc5152169157e1df9874895b03d4c2d441f83ee60721d0d4572f490e763d58366871b08a454e42bd82da0ef415e4343895a42a486182551f510d06c6590cc85af086c10b9775146e28fc2e485b70b8a16fc2a4839c81db03b442042a79fd20a9c7eb42d58f9e1bea13cc08d04f10b36aed937505b90ae62c680c90802086c10b87d32bb6221c43f81d3059a23e2101c6850f9e4e5c4298b4a82db03240b6820304fe086416a916885072b6c4bd84cb1591080e16b828304062ae42bd8aac840705b410c86fd071a0b5c15c8aa504060b5414191c50b0e2ae455a81ff29f90ae616a816d019208641a1420385ae0b540b680c90432080ca9689b68407080c16b82d5050605b41c680c905722a9413f81712a0e21e443b8871104a216449c994d104625ec57094712dd62b2215cc2d705aa0a0c0b680c904325454443887f110220949b9887110a2541c15c834105623fac15581a32206125c55c8aad21fa144c9e6434185065454440892506820b5414187890dca292215cc20305ae0b540b682a5019216dc2e28219230a5bac55482b9230e0aec33e947115010ae616b828302da0a9401082190026199c7f58abd01ae1244cc9420385ae0b54141816d071a032410c820307420e340b6828305aa0b5c10180c904320ae4552834384fe46141a0c34109360d0a101c0c9137627244db876304fe57940bc95e310f221dc43889d110fa216443f855f2dd6080c2389993137d0e8656a8ab50f8e09fc65798bb056e42ca15cc17305aa0a0c0b682190f8e07dc74882b929f90b5e10d8219076605fc2e3828305ae0e661d0857f07310b5e10d8219076605fc0b68341015a0b5c14187c702d60ed43ae82d51d22107c37ec65d3179107ea8081ff13990e864e4857113990e662bc8b2885af0d0416b834394f205b216bc21b04320ecc0bf80ad071a26ec14185c715aa15e453e8a8302d60ed43ae82d50192100410b849b245a46148ae8adb06860b5c3e2972886830b544d8816c85ab0a0c0b682a5071a086c10c83db07ca286c51289ba850705b41c6821b04322ba414183c107b22b1451289d8850705b40648219050628544fb8229154229f4a968ac4850705b406485c9043616dc10c8283158a09fc8bf90b305e60c7c5509189068a1bf2141c21922d20a0c1b4838d15d2032410d8219076605fc4ec81f7081a21fc2e38b330b1e29f455083b50eba100410b839116921f3438688f905ae4502141c16d01920e34574821b04320b5413f8ac50b8e0ecc53e817f166605ac55089d90b1e07dc1b58283110e103216ac21b042e086489d917f23020cfc9fc8aa0859f1d743b18765304d0a0e06484010436085c10c836b243e456c8c0834105aa074a10fc87f26e6221c20080df03f625141a381d284071f1cc92951512c5067e1cf8283074105b61c6821b0432067c1018a4b02da107c1ee83b302fe26aa0b6c16d043e0e442e485b70dfa0b3c8e5421f873605b2101c19f02da087c1018a76843f17242db821f145a27641ea82cf23960e4437e421fb0fa035410f42cf8436493210fc36907ae087c10c82c904364934bc18881124a07dc3e3865d1f960b3c3c1421f87ae0e442e485b70dfa087c4ea42cf843608643ae8765076a2ae20cfc16d033e0e641c882ce8733080c16743458436085c1c38a30859f0e3457485c90b6e2b9437e821f8dda472a101c63b2d79067e1c68a29043e0e345148ae9140e0f8c4dd416d871a067c0b6820315d228a455283cb071a0d144f742038732080c06482cf033e0e342e4821b0b6e171410b85bf0432292c511841f0f8e450478190c522d208a416b824f143e103cbba887f146e5934385839db27a5fea1ccc2cf02da067c1c683991496288c4b5841f0f8e07ecc928f0307390e661c6987d068a0354b7f434584320b24c3e8217228243148b498f304a2191c04b8fb7093211848df91b9214646ea167c19f0192100410d8217043228544ef89eb059e1f1c101896722823c0c8b4919301be07ec40c82d70732221c43f81d32c9a04fc1a2870706ce279a218c8a92d01107e51a8a2882db067c1c6816d1452292c4ef8a23147e1f1c1e2858d03fe576c1cec88710fe0324200821b042e08648a09169232608a416b82d50732287cb2681d3059b1c1cc12416d833e0b340b642cf942a0f144f542cd871a087e51696fe82db05b41c6821f145a26ea10fc16d043e28b44ec421f82da1f1c1668881124a087cc3e80d5139a15ec4e142cd8436085c20795db06d229cc501421f8f8e05b40cf8219043e3ae43c3421f84321d944db80d5058d05b60cf838d019208340c696ff13660e7416681cb02e205bc0b68aa513d6256455c95150afe220c443887f1102218c4129373124a0b3c3cb87610ebe0b7416d8229045a08ac1448a7f109a) (ReplayFast.packedGroup 6 0xf9c4bd899d0fa651dcb1a832b3389013e005804f12c624644c8404f82ee002c17c816d077a0324200820d01be08cc2c681fd057219e4c2180ad0216202440592f526e622c49b688ed043e05c4a888eb70fe2066c5808961027204d4a9494ed2dd6013c14087e4843f102c06489bf043e650c4f642b980165c040b642558192037c0b683bd06d61034443881113fe042a119c2f902ee2bdc00589cd12be2cfc657804c843f26ecb2189a282ef002c0b6839507ed05d65478a1e801705b4064821902ee0fb41f4800b149605d4562400b82da05dc1f483ed05f2008406482d3003603e41de823300162bdc51f8ab904fe5bac42a88732fa60bcc5478a94801705b41f483ed040a100c0c680c90436085c0058aa914460954558977514fe0ae410f870d158210cc4f58229043a42a215cc763156a0604462425582da0fa41f6818d00162aa412a821f0eba1d8c55a85230b9200942c393cb1f2d0956385871515820e0c53f421f81921a243e281fd0b1a100447c892311fa239c404885d11723a24b1293db0056087a005c0c90432002c517817584fe45c2005c7650f8a163406484010436085c344800b10b623f4b75827f02ea28dcbba8a1f13a2650c21989de82eb17242db85c50b7e1c2c38a97fb0706287a005c0c90d121d943e281fd0b1a037c20088ef102222e474498152c4a4f6ca9494ed0056012c00581750a52248c42e821e82eb4d1c22685f52cd9002e215809302da0ef4064820d11462274403800b115202e40ba9677317253e2119c16d077a0324200821b042e26044c8896b12ea164c34487c50eca09fcb75885b10aa216447788b910e61e7ca7697d329f20bcc0e089710b465dd41cb417785f205b41de8177132225eca3d83c3133905de12a8ae9167e2c04064816d077a1f4ca6c95db110e2044472802b10fe4dcc45c947b31521a24a9494ed2dd6515404981770aae087e521823282ef012c215816d077a576c44487d303fa163406480df080208344918529268e228c44e800b115259dc0bb856f0572087c54442558192037c10d82170c6e20fc2c681fd0f8a1fcc56482cf15061a241a2977513de2b4445785a30a0a239c12a98aa915f085c10d977515a229ac2a4838915c9095610b943d04aa096431a975f15c91fce0b683bd0192576ca3d888710fe15ec2b8881111724dcc4728aed0467019c06482172a5253b4b7594552cee22bc3f99365046520fe0b683bd0192085c56d8af70f8e5364c92888710fe204445c937311ca53b4a2a806700564d94119967b107d18de0b683bd019210045148adb15ee1f1c2c9868929b26494443887f1102204445c9373124a2394a9496eb3286019c501863715720fac51c85c7147e1d7459482b111f256f42ac821e8c6f085cb26870d167618dc13b4a29819205b41de87c51452576ca3d94d9110e21fc2bd8571102222e49b988e500562bb4521d52929da5bacca196772d9e22ba514c1fd02da0ef40648ac914862a941f585c714522b54b1495ff11ce23b49b992f52dd60ac4b124a43872a05b41f882ef8cf20bba1a2c0c90802086c10b9775068a2b4457285490e1650ecbcd49d1949629ec50f42f985f227440648afb166e05b41de8b450f8a335c57083ed07d2290c55e876504fe5bac42a892514922c3a66bcb37168a05b41de947b0af62c3a17cc995166e2bec5a2816d077a574c2bf80b328f6290c57083e72f4e2af2026c17103ea164c06480df02da0ef4200820d021620ac404880b26e621c4458936d2dd65154b15952932c6066c140804d05f215e409c87e58fca22a4b3b4caf815a61fa530c27713bd29565308a54969351a44ba4b47a8d22ae25a1ca9702c12d062f287028c5b5a343a8862d167b178c33e4b398b0e0304241849e80bb018402e4b358c6218a42e647838f861bb41bc878329f65b52598c18b0eea569427883b6965f02cca6b4b2d8af633a2595caef036d19660548659053d2c9e10093a103692c96882832121b92c8e07a8028964307f4c434b1f877607c416f942c963b1d945984b1b82e607e4bed4b19899e07f4a204b15899a5e72463c53b266e1c7c18448a1ad32112a032c0650051188e463890e8c43228411945a58c461694310402d805a01ba588c60532552c361f093bc96130de4c40964e802b0054cdb4b07802a66ea582c01528152c0e00a998695fb00547164771802a1dc22ffc0150bfd2be600a8f2695eb00547af4537802a14da578c01532592bbe00a953a95d70054ca0462d802a18b2573c01530d12b7e00a9892958f00547a94abf802a3e5255dc0151f0d01d600a807495670054abf407f802a01fa34cc0150d312abe00a95f295570054a9f4aa3802a4fea54dc0152649054600a8150952f00549784a93802a4bca014c0150051173600a85cc94fb0f2cad745a78efa169a53cca7914fa407a548c31f22a929e6510821b14f23dac1298a87adb2430253eca8714fa086c1298a8b863a4672543c21b042e2a0689e90a9063a40da53ed01f04a6414a53cc21b042e29dc857831d22b129de10d8217066642aa4c4c989132207fcc424a4d8faa2932539c21704365dd458e816d077a0534c9e836716761c1c3d187b10f9a1ad4308997b160a5e2a537c5493151292637b857b0f0928f62ec9304946b2a544b884cb150d28c63d686bc8443078c110439d8436)))) (q (q (ReplayFast.packedGroup 6 0xd1c1b385411519080e0fe80c901be1f3c2c6868508025894531882b10121844295937311f229e416e83470c41004e0bb800b009e2c04a3a804d03fa032406f87cf0d0a080c42d891f272e0b74b2886ad0be618442e780132cee08cc45588a7159e54bc47186f90b4229e42c1854b0c3d004e06480df0d0a216c16e8f1500a24e5ca3a80970f9e247cb2886ad0b9e10ac00982339db24c04b3b4013831a032434287cf123e1ab42e786110c8a216c16e858d0802086c010820d00260a9415882ab01ae546c7ec8a790d961b2447e420381922c040fe80df1022042c08687cf11de1684c7e858d080251d478a8093046614ac2a281d30322160c470889932be59dc101423381be1a14119891526e64e5c16e967712064d1a119c6852ca21ab4caf89032cbd05de4ce804f801601340b683bd0466013c1e18a58809f03244bd804f12c65444476891b12a225ac0bb97a712e908ce005804d0f9e0324342869f02da0ef406f81fd04660b34355946b0b7a57fc48f8915102222e49b9810d00560ae412a824d14f23bbc84242b981922b244578a431505095602681fd00161f3c0648233059a16f406f86850d56247c408810d005624549b988b9015a517c2bf816d077a57fca35869f0b6e171410c82b90cfa4b94064825505ae290c50f42b983fa1f3c06482cd0b7a037c34286ab123e2044086802b122a4dcc45c945f0afe05b41de95ff28d65a542c682a507da0ae412a964d1e2a290c2948620859b0b34333865d019215fc7a880ad01be2c6403386852db618440fe87cf2a22542c10b984314c10b3633380c90d0a037c3e78255059a525c06480df0d0a07f4166885b05ba4e5c32f86650cce1f3c2c682170c220be445d8813021a042c033825900920b3c13b895485f3032406f8685059a216c16e93970cbe199433387cf0b1a100410694751e2a10ac04b805105f2096416796251ea220242b8877b11f2546c388870f0c410be6064885b272e51d404b842b01be1a1416e85f30c22197c33287cf0b1a10041068b190ae21dec53c96772a3623f445387090fc50b3e43c816d077a0324200820d00560964b5196670eca1ffc47e8095033d0b3632f866703fa23bc40888b92c520434085802b28ea024c98d425582da26fc56483ed145d084e33286670d0a07f406f87cf0b1a1004443887f11de20449b998fd0b420434085939705ba1dec0158259012217cc10988f8846703240058685009a037c3e7858d02da0ef4200995d3252592452c98a92bb60b3433386650ef6221c43f888511f220449b9891b0bee23949cb86a70056096404882138e5a2002026c0c900161a140b683bd1322037c0268adb167e64a4b24865d0cce02b4c218a3e809b0134005816d01922cfc4e683ed07d22d1c51f404f82da03241f683e9169225aa026c991009e01340c683f702d9039606480df0d0a05b41de80e4809b07d4005804f02da0ef40268b0115521f0c58e8aec809b2cfc2c981f501921a14200821b042e1f0c55c81710eca257c02680ad30861974b4a993f2a66247c383967d027e0d1c1b38a948337415c81f831f203d04e68428a78826b0fcc0b640e5b252282cb24404f801605b41de804f133a03941f3823315d21f44c928887104a107c58b40e5809e292c027899d03ea03242e3816d077a02cca89880b26da2cccaea8b16809f002c3e185c7072a0324342816d077a013c07280df03ea564410f81730ec65f5c51940e58f8605b41de80c9131a25ac3b185790cce4e4c4a8404f80161f0c2e3839501921a140b683bd08020a941f385c3009e26044c6897b0b2603940b987630af253f438288b30cca221c43f887d11724dcc47c944b29da5bac2fa8134809f1f0c2e3816d077a013c2b6857915aa2bcca7b9924809f1f0c2e3839502da0ef40278ad5059e05ccbeb8acc826b1b1c109404f8192037c3e1868502da0ef410699292c92649432f80af0162221c43f8825102222e49b994e511ca4e5c16e8049276221343f684291e2a2572005c16d077a002c0278139033604d455c89cd0b8e0f9c0fa8b2915b62cfc3b1883f0732540432e8254826b0a9406480df02da0ef40fe82b905f204d41f38aa9158a1a242bf951130c2239c474937311624db4a9494e52ba6515405780b112b2032410680510fda21349d196ea826b07f42c680c901be05b41de840112b62b2455286890b8e2b5457481730ae654443e282cf026a57fa17cc16d077a51ec2bf85730afa08cc55642b982da0ef44db85c707ce27644dd839928f5066e09c804f001603240cd8a3f1572273405985c703ea544c5948b3f101605cc1cc8281a6da65320cdc0210016004c06b8139009e05b41de821903fa066c4d589b70b8e27244ec85cb2bfd066e0fe80c90336087c059951310164bd49b688ed2a2208cc140857d15590a060b683bd034604ec55642338b8e2cca10fca230b8e28ea0cdc1fd0b1a032406f816d077a10040b98573033628bc4ab8689149654443e295ff0ec604d6c30963511ce2c6cce2864311f21bd409a419b83fa05b41de80c901662594a894139809e002c0b683bd019210044b1898112a626444ba81f90b26039434485c7131a05cc2b9817712d62674a8887c52bfe1d8cc30963511ce2c6cce286690cc623e409ac6e914ee11d409c81350bea217a0bbc5c7131a15cc0b9816d077a) (q (ReplayFast.packedGroup 6 0x83633986770b99080e052815d2f31070e26584cd1c8d067ebc8933682a7231c0a9853c82eb17943a695d882731cbc21c81359126223c48986f90b5504ae0df94ea81cb221448d87c30d0a133ccae965104261ab2038c16b0eba0eea005c0b32ba100060388a210192025409a8001140608a454a400180e203945108095026a070c095800100161a3c35d813902ea2854376921082eb01c40728a21012a070c0cf800b019208a433c8aa102ea1bb4ad541c381920e34507413980e2288404a81350002032410d82190a92152c09c957d029e1e443d581e107762a2411489eb2a9a285209cc0c9151a08a44fc4135826a1844072816d077a086c10b977527f22a3c0a6836906ce1c1c09c897b1312266209cc217043605341b3870727f20da45479775026a1844072807102da0ef409c89ef1406283c4fc81fb310904e60a68a8f042e086c9fc8a210002002c12a80950d1e04ac35d813509520324116822b0272080c081817708c611849e790251ee252c4ba3413981ca01c40b682c5073904ae07280710016288410d82170f461f64095413581ca01c4000800b0d1e288410d82170d7a53fc3d1812bb21e067a072c0010b6a002a038c00b042e18e4c364013ac3a3d6a005ca2100162654009899900e2259c842827e80e3085cc36800b132a03941b4816d077a004c4cc838b12f65b54442891b110624b443f8a21012a09343e480c90d0a1844138817712421a9c095838506d226644a980c9080208344b8870d046223e439c80710c821b0c378911e81cb002c009839b042e27d44b3401380162884064821b27be25c404a80e5045204d41c889668017086c10b80130466002c54e93f9070a04e4507400b84f2004c10d821703865dd49fc8385210a29e40b683bd13de27e4501800b14dd09fe10d992e838709e451080950026085c0cf824d011a05dc13b8049038509e61198a21151e2a6454a84cf04a908ce11980131442032404a822901ca04d41c58a0f210a09e486c90d50e5e434213cc21b04f20c7ccc54279a3424674397919a81cb025410d80e484ab086c7b942339442004c19e819f019202541178229042e02340bb81c304ed080e10d99fa8387288404a80010952086c0e190d921820c8480f41c3805e01bc3fa87fd0fbe225cb84932303860c7c8cb845d2329070e8f3845d23b1067e1c98ca50269004e13c801281cb0cfc8d083292181004e5108eef012a086c9ef80c901ca002c11480131531039606480df02da0ef40e1822915062a640fd819f0d0a0394aeb98af2c920ac450f41c38192037c0b683bd13de28240fd819f0d0a0394aeb98af2c920ac44ef40958436085c04a419f86ee0dac4f3417784363e8209ac21b009f46dc861831f232101360fe810a80431f3c3564013899e2a52005ca0912ce133c50140019442008400080c90026002c02782830436085cb218a8f009a28d41148095a27a2a4485440218026002c0008021009f2bec2658b368043004c0fd840b000205b41de8021009e01341bb840d07e227dc44188810b8e1e843d6884510a2249435e86bb0c22197404a84cb0fa62c04af68af2812b17242db85c50b7e290415e821d020609a2027c02100260004205816d07e227dc2e3875d0f421eb40b683bd009e2bdc5808aed0fa6576ca7d8a48809f07ec0b683bd09962cfc5948b0b0aea53f431c81c280430bbc010404d9406132c4f940218026102c000816d077a00840268679009e132caed8887104a610c0568eb715e6171c1f9404f804200040098679019207ec0b683bd15ee1a24c378a0306ee10347ba8883045224b45398a34809b004c00089bf09962732010c40b07f205b2009c01300162654b218013133a03244c0800102da086c00d80210b8a085c2df8967009a25d42e383e7090e25ac10e90cb215212ac11490c912e25dd422d404d809a2a3c4b8404daa9a3bbc4cc40138016265402682ef009a25ec4ce89810016265400981ff1321004e4b5897b0f8e004c4ba85c7147226343d087ad009e15c44c8404f92f61f1c0b683bd0e0a2204492963b12dd01364b185c3133a25ec3e3816d077a04d42e3898d0ec605ccbeb8984802705b41de80c904fe5774382400b94aa0006064800b009a013c0bb800103fa037c3e78685117622c4a8f885d102624549cb82dd021a042cb2886ad009200ac32285cf04b219bc48787fb00dd0006005804f02ee2c0402681fd01921f3c2c6868528ea3c5400982b90002517ca3585570ab20952000c0c9059a11cc23a842b01be0834000938b16323d4476b88e70056012c2e785f111b219bc99c89090ece025426e855c8003032416681fd0ae6155c2ac80012c4a080c97a88ed2d51000621581fd0192037c3e7858d0d0a05b41de840100024ac4b5485050b9e239ca85802b00964dcc43888f92d46067c16e4001888e1f3c2c680c90d0a100410d821700021ab4987891f122a1c1c294967d26e604fc11982dc800318442e785f114f24c4c484890f12161f7c40286f92cce187c000854908990b3623a81fd01be1f3c342939729de216c9b988ef10222454cc7810d2ca21ab401585cf12210ae62a9804d02ee07f400587cf0b1a03242e4802504322b3ca9785a10aae15642aa820304aa0adc15884f32175095622380c90d0a100410d82172d2a1aaca99891f0e0e14a4b3e813f0467) (ReplayFast.packedGroup 6 0x5ce426e41379d2e0bbc09b82f903de051423081e50a4a3dbc1998eca83cb04dc17782f909fa165c2cc8e131c720794265808917ad079609b81e4828b023409b87a70f661d440a2839703df04dc7c983331da507967c183331d9d051609b82cd03ca164c3dd81ef049a10cc77180571ced04de2c996cb1d2e04dc279850502ea3c9427a85ef1da23b4c76485070076174c21f888d112e223c3ef87fd0df213747658145270616bc1ce4145828a39c415e802c8a0b16ac09b8ec089e704dc2d585ed0e061b5c7604137826e3d52226c2b72cc904de09b8f090b8e3c9427a82530baa17bcb6585ab0dfe17b422f872b0e06187c36b89011e7a3cfc28287df09b904de78d84370b8e13d479282530baa17bc09b8e9700725b2c633843f29e6223444b888f0fbe20e437c89b50c3a1cac34f844d2b3257642d7938309e60adc74384dd1d0911362e384f51e4a094c09b81e50b563a0c7ad82a91e9a3bd42f4844c826f079409b8f1d0b2a06cc2c441e583ca3c141968e96873b5764395839c83cb16f47aa8ed30b563b0436b85cb1d2e0bbc76884f51e4a5a342fa84fd1d8a04dc78e87b70f4e165c0ee81e50b32125cb3a971f1cfa149476786b50326314c71c45f59db6173c7688ed309fa17bc76485f5007610fc9c1888f0b5e1be4aec8ecf0e561a9430d45f59da23b2c76d8ec909ba176401d89d68b9716f42e3c5e50b261d342d595d91df916f62de8f2c8b8b015c2db45bd8b7a3c122e1c02f0092094403745bd865e0cc474745b784da3eaa177c4d72d960bba2dac01f054116ae74b831d1d7d0e5e2cb8397137a16766738cf48b2707ac0ee81628b17137444f93b28b070aac76c45598c02116a2abc52509ba59fcb2d453d85a20b2c14983f28a0b3a9418e8f36873b0e7430f44f39f163db426ec525268d11d62928fec889b193c160867c85df16542cb82ef2d920be4754434bb2be00241a544339e4a0e761298ebe873718ac2e643998386385a1cbc597137a337a1c1cc5d06cb31642a48c60828b089cb9e82591ce104de09b8365028a5c0a1b2c59512d20d942b7857518ed0d962ca89692e150d162b785750aee31da0a2c1370b2a0514b618c5c828b1654b9541438d0613243e7947526d22d2a09bc137028605147bd8e9706663b320a2c143026e3a5c2b681e503ba06dc1b28493068a15b40f281dd036e050c249814501963b6c7678edf0efa0e5c72543458666387c1558f98828715b40f281dd036e04dc0a184932d1a3b3436b8382867f132c6f341438ada07940ee81b7073204dc1b282a5326a5cd47668f7905563bdcbb98382826f04dc19f8143026e0e6c238856d03ca07740db80cb0b2a16641a28e1517b2132c7674143826e0e6c74b85951c7e15540a1833f05f10e6e74b85031e1a05167728e96828704dc23896cb068904de74b856d03ca07740db80cb06ca165c2ca81430a1e04dc2bd85751ca62f9c10e8ceb028a380495e89e91cc505160f59332826f3a5c0a1856d03ca07740db80cb015a0d941cc81eb028a04dc705821d266633da09bc3bd0b322fbc71885951cca0384215858b0ab211d40fd83fb0072083c193821d026e1034443881103a6041411ec047125d05160a1856d03ca07740db80cb0b2a15bc5f4856f0b2a1664715856d03ca07740db80ad07320ef407084cb086615bc74b85030a360d942cb8595064e08740a28dfb19861e1c7018391047905160f58595266633c20a1c143089a050c74b856d03ca07740db80cb015a0d941cc85970b3215542ac8e4b028a0e6c5f08e3d072e0ccc193821d03fa5d6c670961307390e6e2cb85991bde379c5e18333064e0c7410e81fd01c2132c3c48cbf2eb636846fb8387047b3d74b658f56828b0ef419388dd110e204470e962517c1050e74b8039041e10ac2b681e503ba06dc06580d101820d941cc818d0b2e162c2ca859909ba2f6c70b8e3f1c720c9c10e855508ea156466d823d1be60e6c0a28143102a04f211ec5971c72165471f83e91b9e587c6d5837f047a4f4c7ab44dd9d2e15b40f281dd036e032c056836507320ef42ca85990ae21f141cb96e31c2a2f641998327043a03840fe975b19b20e74a6b96131be111ce07086830cce500a226c5951c8910ce3e994d6873b16541ce441f80f600a21cece491c8615c4728439b87f603844e281fb1d310d961ce839b0aea0d942b681dd03ca06dc06a8d4687370d942b681dd03ca16541cd8d3c86cb0e741cc85950af615bc20f83651a820fb4702441f8b2e165472a4365873a15142b7857b07320ef42ca8d41083e5474304836906ee239c678937306ca0dac6da43658b32165471587b703d61ecc1b29577044e51546c6441f83de4eec1cb439d8ada07740f28595073a0e6c695441183fe15243858b08873b15b40ee81e5073a0e6c69943c38a9239421cec56d03ba07942b88d2d073703540db43998ada07740f281b8872f16641cb856f0ae238742658be0872f16542cc838d09965c4a1c6d70d17b10d3638a836b05e60d3420843839e720c7475343478d9e23fa1a2cecd0aaa3b4219fc5970b2a5bccc6b957885f33e341998ed085df0b3474d8eb4859f07fcc7a42cd98b63baa15ec049009639ca15cccf70dda33d2141c54b27e509fe070952084f31bdc2c0878484ab250443e893f11a21672119c71521d5084e819833320cd))) (q (ReplayFast.packedGroup 6 0x46e2567d20f056a4342566d0c5239625c61999042849725c412542ad87a60f7c1f08c4e854f57a415382b3055a42c24a3c947218a3fe415b91c89593174c2e791d6958b00ec80f4ac18bb6639a55ec64d10812ae6104972e956b2744a6d4ab183ce07640b146378812020c0ae89b10c6d2ab60f3866d05d903be15099570c0603ba555c3a3060e170477c4297852e0e8c4e883669553161cbf8465b8cb6173203fc5cd29a601fa552c7cb03f23e9a274d3e909d25912550c1bf14d51dce3b9876f16692a7e03b94d4953b32d43b28cf680eb01d403f941e8e7f1f2439f4a998f961f047354a958bba1784c63913693e70eec3b789f2952317943804a8f8a0a0fc2546d4d300512a26733857f0ae231ba543c7b10f4a1d52541ce790b51288630095c08a0b101427a8505144129fe3da81e90a8129ee32d85fe933b1dbc1dd46c3933a1b0a53ccaeb0ea129de2bf8c4694e717a4537c6c90cf9298632b8a6094d71dd4bc94a638d921dda36cc7d70db129861d5829c94b318749e54a5588fe2102105c6ed1c1103a61fb820b2f5202f40639561146253fc08d83bb305a03a410d802894631e845184731a0261cc480a4a43a59611da520ccf918125f8467d4a3d9cd2376c6db4a3b871609ea23bc9bd08ed28e602f8242946f1eac1d3836689db5eec2764a3593a213d23d9c3f105fe1eca0a8c24105a6032420483a3052a0ea40a88136931b005c4c640c5818a2642519c2a507f128be0a682df06cd28a62cb824882a706fc0a94a23826600a2325c64b14431dbc2e6498d801a2632391d3770e46173250fc70d06de5ae250ac5c10541282e5ad8bc317b65f0c5f04a0983fa2c843ca911a940715d470049ff97c22f7c5d3954d176927e6aca941093ef15bc2bd8e04871b0e342b7857117c127d6a6983bb13e71dcc2e649efa9a60eec3ba84ec93db2f442648bda93d716a49e549e7a0161cbc80649df836619c22b0c561094127667248e510afe31824ebcc7d0af631d24e8c7250e4217324e7c2d30192102414a83a9152e07c24e6c7710ad32be42b446558caa13d2380c5f70e0127269bb93e0937f1d143a584f4937708040db49b785a6032416f829512c51ca639484f4934f13d41dd85bd0e510fbe1d483ee93470ea4052958e933b0ea40f84999840206d214dc09d139e0a6a4cac09b01ad182e3058a9e86bb089c77085bd06ba1b242e6499184922bbc0a881f0931b006457849898bb2654449b41af83c207640dc41a9835e06a40f8498589ce16224c0c16d01d6260400a497792ee0f6c1ec8c6293031a44a3e95610b3a66324bdc11f027925de6fc83e5188925d613693f092e31a44847803f15e210240b6998d0d96060c0a8812913b60edc3d086bc92df5d2c1ec83db1819230646084d28f7b56b439787bd111d25ae18185cc92cf03aca5b4965818e126455592eb08d12136426927c92c72a5c36341358e5e144409a95ac922305b44884961809228f24afc5f70b99257613594b492b7174cb4f495982ba056c310495782ba056c0f84955870a59e24a9d5df04070284101495186a259e248cc0490be65a4a489d8131575092e01f80572e7602742dc824b0535244655783b8921f1f5435e87b11e9d240e31080d715de666247ed6b70eae17a4575424b82da00a4125818305fa273a47bcaef03e123862a2884b2aa214ba242c1730ec61212433c867150d231e2f6966286570c9c19590d891772a5c99848b38b820c1a457d0d9244a4872455d8c523f922a606184a301520b2a2b1c7710ac5229e3d187b10d75228e58185cc913f0b2c1d482d08f5f1ebc2b448678666662a42fd2d723c9217686991770556485242ad6092369077634581dc909b0ccc83a483f86664a1a415c5bd0611205636083089027195424347eb8ee215a22d6c40512ee13d21a5d0d92196435c85490d3219e08441a54555a6fa524cb64434b8bae190c21585550d8a23dc2d688a90fd60d2a26fc525024a1b1426f84dc89072be424180aa90170cb41979056900b2014193831120bd2016836831d2441200624185648fe71fcc81d824f20dd1fce18e832724451fb685e8fe1056244ba3f2c1870fc7060c01447bd8df216923ddc1d9288d1ede203814d03e11eceb5f83b48f4f081c07581f08f23269c59290228f0f17fc3a0470f87464df22a6c50b0a99017e02f805b03e11c2609886e11d651c161b588dc8deb03dcb8c46f1814a07c2374c76507a23e2236ec20502fe0fa40da46dba1b2486c12f8fc88db31c6c3ac41598e4e0564bcb99af005201fc0c381f0826f04dc58f405d826e0172368c1371621080e09b82028d9f04dccad46cb826e54e2364c13733851b1e09b99d08d8704dca1b4689826e219a337c137316d19a609b99588cc704dc7b14637826e1b72310c1373075187609b86d88bef04dc36845f5826e416a2f7c13731f5172e09b8f668b8f04dc92245bd826e1b6a2d5c1372bed16a609b95f88b3b04dca934599826e50e22cbc13727a1165609b93148b2704dc9c04505826e4d2227ac1370f7907c609b81f089e73e04c6a44778b3a337a219c7c12fdd0e760b8876509090e5e1008f9102c50be62d4847684df015c13794aa85df0f74a3b42cd899e333a15ec5f911e907beb9284ab2e0e22720f5c173338907962d9863c83bb19cc35d413783d6077409b8160828b) (q (ReplayFast.packedGroup 6 0xe5403f821f1496291c51f8aa513552b56077824d07251896044942115aa0934bc88089130103be044824d15c22c04312900501de4f12580c08901de13ca57dc6910c0d03be1268ae1071203ba570c63515ab0224c684ad186f60ddc68f4a8d874e0c1a53dd01f04a640da531c62f0b99213642690fe9303418c23441e38302078a2d6c3f9234503be3ea82172ad251f43489945336650c497685ad01dd259631a890e8b2f1f2c37998050505078e0f1822102fe298a1e0c3d707aa309215ac70b0f9a103c763997a833f1eac53d41138226067c6a285471a69067e0cf85451a71044e69881131a5905662038158841f2bbc107424b844e09147708596833f152c089c5491a5103160cf9774812b11b403bc45b02c10016002824b00ee558435985e32fce0254a9e86271302578448882b5000a5f9c04a824b0bc601dc359862713025784570869f01f645a48df80c51f6e431422e979115a202f6128914080ef092c089947d04de5f9c002803f012a54f40b680770c4e11842498965019602f41068a8d078125968b491bf228246ec32391bc84970224bf38095000a2b841528a312ac2092c32795e11df20274a048965076d092e044956114625f9c04a953d15c21a7c07d947d31920ee412582b581960f02125d0c51f6e2b542ea802f2f220ad48a04113afce044c04a8005054a57841259408818b124c8dd80c523791ebe0f187ae95ef586c6004af389e24ed2578c333243508ae11587dc9183022423740e986125b1204ac095054a022446094ff26ce045cc0380e895db15f42bd8c0c868b2bb41a2896918d92bb67258aed1c7d13ce279961095db15c42bc834518b903a606580e8957f19a4ae085cc95231a447ef4a3395ce00a42d48abe9313329c1b98cbc92cf401c4b0d0d9055245f24adcfe71fad025631a80948b5b2bac2d64937a19a412c19391aa82ef43348a4824f23550256bf380cb000a5f9c4608089283e4d9caf086b10d66100c54882a50bc603ec1fb8499018e19cc9e7862700fe086c0bb809500924c148124919880a07c2460d7e7019628ca42fc1691f711e9e8b391ab227e46a432391a68d9b3fec86382a922d5001600286b889ab15bc638445b80c2053c22d43f5a95e42a217fc03d0be6094c4ad42b584b22462107c7e507e904462d7942480eb029c57c8486800b18d400290d700ea2b8408889672f21044607d800500ea117423091d71f8e454c2f082512f1d031625584d332ce5a0203ac00523ca5f9c86b91fd0d3e03ec03a84631f8e00bc025848d23e212ac26998df118501d600291d7018a259c5708074818b00148fe80fb0d3e0a9486b9323111e22fc26984ab23e21784a04865915e500161078ae1000a5e44230956132225d4ca3e936725d618bc31382a5018a4efc9f082ff304103161078ae1000a5e4423097532fce1a44847806308ba085c313999308b63d94063849d130a00a2002c20f15c20ad408884632fce031434f80fb219a43247d4848d009600148654111854a044406290cd0d3e03ec49b80891f510316062820f15c20ad6a3e8075a956006400b800d042e01d2062c20f0c4e031423182271dc22b84ab0980f040e05463d3942e818b0a94062811192ce1962062c0fb0d3e0ad4062820f011204440a882a52fce032c04e8b13126a0fe20a8d1bb237a26248dc41119f7a3eec57d8fb8818b083c2ed862701f603148e68fbf31c2476a062c2a52fce02745898935044e3b8410b8ae1007e044c088826f13b62634c888aed02a203141fa420f90be5f9c107845d09aa1b348588645091a2c0242fc20f08ba13541a086cda8120a9434f80fb0cb2432c86690a91182432226ac2ab041e1174bf3869f01f613541a0913910be2304246916e89ab083c2318ae108ba603c4538541056a5f9ca0482a50d3e03ecc038659126a1354bb091bb237a23048a044d5a6ca11dc8fb420f841e135436680fb15d22584854420f8d9a2ba4366820f0bb22bc4579d7e70d3e03ec212849110ba142c2cd995295e31354366820f216e42c4c678461160113563668ae90d9a03ec57b82ab0d9a13542308fb089ab5f9c36682ab2272083c34f932301f6223c45f84d510be45d4460859b22de124442e46cd8d9a02247d490c70bb203ecb6b90a8926f431c864898921952306b9284ab11811b3610797e70d9a0ad41529409300e24d434f80fb126e2bccbb091b8926f176c07d914d2286450449b888f117e13542cd97a1229d1b36bf3820f054a5024c03893501121a7c07d8fb915e23f04991888f117e13542cd97a11f85083e1a090cd2fce0a94a0496612e7618fc10780fb1f7e452412880492eba4732107c09d043202b401f81130222118403b90cd239a45248ed8aed0052083c99185db084e17e41d18a83111a23d48cc86cd23e92c06854885f1602432a323c6471603025c25596a52e492bee255995126452bde155913915d22bce02482512eb92bc67d48fc7056a3eda576d0cd237e0ad48fe43cd952e058a1e0c3cd078230e41e78c4e800b12ac26988bd118622643fe800500d5262625589888a0b0d642824ae9b182475a56ad0c5238e3edc12f8ad495cb0294150829f03061a4457843c187820f6c62043cd87b20f941e68dca95c3022c31c906301162b6e31c846e95ab43148e38fb723761754017806c95a343148a08fb7316a) (ReplayFast.packedGroup 6 0x1f7cb844bd1899267da35ad9970d6928962648bd08f2328943c841e383c606d2751c7cf0f86392a626cde518993a7634d90ec9d3705cc2ad4e9988a265ba57ac1df15e93a5e0d881ab03e13a2e74591b29d2340f480f82ab20a925c64b890c487eb0fd48a949f58252066a0c1c18313e93a3e3b88566835b1a9490a41a7835a069c0f84e2da3ee38b49064e3597e639ac2658e348663412c19891fe9c3f412c8df832d21992a9670f901e825304a45524e8b8d4a46d2744d1e722aa45f432391f28f531ed43d487589bf70b2c6fd82d09c53411c71491e69d0f614c36b8919825a04a448c83069d0b0ccc8684e83865a39da11ac5f3046933c667884389cfb4b941d189469cf33e5c1f94e77863a464a6dbc5e91b6d39ce86294f3237139c63a694269ccf144c8204e65a34a430c8d3913f169333c4991432b86562d2232ad8130bed194632886549cc7317c5ad84cf18b93956a9584869ca7336c66e84cf16e139461a8819a9c8b411c8f38331237531be6338c6e9c5b1a94907432b8656407c19490569c570c748cc4e2986664322711d0cb0666412270fc33121b1386e4da85d52a8d3816278819a95e32bc486a4e0384a645526fdc28b07e537be26084bf2bd607640f3984a9bcf622c1854ddb8cae194c4df4d8da0960ccc8ff4d2b9b1a41125c2cd2b17092f462678bd09bb32c1426784c930ba2f026eac253206e0c7489e4db7b26a19f2578caf120a536d64298bd2957f101c38e86c88337219c0cd46af8d5e2afa51ac4071469363627e91ce9a836754af54d3daf22119269cc3ad2d3a0c32633c03d18cd1c9639294b49a6360ac86b4d2b9a5a133c6974d298f621eb43718ac69a47323c5b284cf192133c699d970883cb16ec0f240b78baa02da673d0372286141c8a54cd79372407a661d8e9133e145490b4557a292476c8cc855723e932f67788f0b0c8e3c3a657d14f2426094c8694ca78b6619f262dcc5b23a9214e42998ad23661cbc8db4c5798ae2d7c2658c72859b5e7ccd8979f162a0b32641cac7098931c634c82ec98df3fec019904498cf00dc7eb4c5ba286094c86340c5a63a61940624c598c322f7c2668e1a987f186461f4c53af2218341d04c47a3864844198904e98833104196831720c93106917831d20f52a2e8298a8b21a92cbe6968b850996348a581d6670172024c8b74af583ae06d2555c3d9165d2a6e2c097e88693151c1a4427987c609e212ac57504a9261e283898694931f14524443583ee10d200ac08500290ab60b68af4843f0ab410f49df857e277a54cc2bf1555244e35889128b07176c2c14a8d8b622c0a4d1c0851535093e1278efe8dbf1b7c54648018f922a623b6c1f9278506260c4880085071f2c141420d800a08320e2c4cd28e9022e16089a280c301840e240738eda01ca002c00500010216bfb800080fb021403e808b000200a2569c5912b192a160fa8ad28b1f15e454244358b1e10d261dc3e32fad043e0bf810e98731f24a304c35a2164cda5ffc7c132e1229615b88a497d30f2cad14b4b840264c22f7c6490bdd2d2682090c3066646da5a3d01f207a0aa47e84b45a41a43448e882ff22992cfe8ef917523ee47ac323914c96774c9c1209584959f2b3c8e14b37a18e475c15b8ffa9667407c82a82b71fa12ca604e82bf2d122c960148935830624d258fd0c9219642a4866864721612c7682290c7063a465232dc2d70002196a58dd0c320820c748c84b09a3b2431c1999044947f1b5c51f4b05960a0f5c5844b17865e0c6c8744b118596622c1514b0bb09a3132584c3e318912c1663b83d51c152c066fc83e31889082e1058e0a95c327941f94ad58c3a14fa49ac16d126a0ee2552c12d03e1093e770824f1d752a8e00f81872e612a7e6558cf719ea553465a4a9398ee30d4aa68c3a94973ddc83c9101063a48aa523ce4b1b9e0f146f942d781120b5a519cd931aa23644aa68d5a93031f04376873892d733dc1f18c06926b0a4c4b583b691a71ee451948c18abe669a427c61d0ac51c8e549853e8cb72a8c32d4625814a0a8a1e0c70b32f503367e1914f04a2434a002c005019a61fa1b3d84717fd0b5ec20800482b30de464940cb86d63202002c005019503ae275814f08c2059a063c6350d71021e39184f480ff1f545824005800a021c135826d070a507c075807e810f00140438603018d021e0028089018e18344c0407facf22602002c07f000a021cb218c95000a590c03f953d11a6324c1c08c812a9a320c1f48bf70e1a0ef4002807f191e5bdc6444087810e18e416b807f000a32546428c93000a01fc1038089191e1044b1c8c8a810f0564043827682b301fc00286b90cba28c4a0497e7011202b4af08e2f2ac2323c1fc98ef0772056216bc6350d725f9c24c88c0843f0f04c008d2082b332546428c8f17ee320c3e394c682a35edc182407f80fe032e55894b680ff1894044824d00fe180c33682271dc2081cab08150818f081cc7294b680ff01fc10397e7153e031c06540ef880e1acc339820d13a216f41b340cb849a50240778089040e0014c6682d702b2044a03fc21f0112502431282072fce52dcbe686272ac2603cc888ad52a7a24d4427868b018e032c1fb807f04360eea51fc6d50265087ea0480890c4a045caf080ad283e178c32e80ef000a189c56a953d077a031c33980cb07ee)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18ec37f87db08de0b1c32780bb13920e1410081bb091e193c10081bb0b0e05b42f1862b08ce2c1c03bc077040265f42ce87b10f5a1ee425e866f0dc605441d68998939302ec237820104da566c315864b80ee119a05dc3851dd21f6c23782c70c9e05b42f1862b0176127c23396872d0a192c49a8f5d139220ac1988b311e9a29147bbc59b06893d7625b869c817711bc1c2824d0c220a9432e83690ada123c233844706623ddccbe8e73160a3bf4a2e983d1b4a37fc05d8e0c8b3b05b442081e101e216741514ee988de0b1c136824d054a0a2cacd88c11eba3de41984b2582da5a140548b248a673f2c78340bb8e1a15240a385331dd202ea7e5d4f31d753abe757832d062e417a728ce5131a10b96b4586cf05ca054262ccc591dcd3ef6bc898d09f7756c4ce599169b9b2d345bd97e116f92fb626784cb1b992bb65768af697cf26c417349d993b22f6a5dcccfd19ea15fc60549d997de15d45f349d793b2275c2be85811cd92eae5f68bef175655345dc4fb9a6f60bb27d7d1b92cca4312739d1b9239639cc28891c2837706ec9e08624870f09dc1c396789f5b033c0144fa7817e033c7d34fab86a25a2a741c60d00c60e8218cc3191d0643027d3c20116850e8662983a12fe925564aa82769f4b27447b64f99898212fc07a98e29f2f040c7d44f95a1b259948ec4e159fae53cc7fd4aa7a19a47347fe9171154e47a241ecef3005620f4b3341b583c207640da4df19c2a2f646f889171c810d4e6e983529803338466d8cdd16e232fccae8c009f2726c49884f8fa1a659948e947b5a1a6484c12f8fc287634eac3da853e86a745047db962f237108861a98355076208840f84b0bb07e2c2a2a6d6e10a992306c8f984711813e3626484cf17813e2e2bf85791cc23804713891717cd3e1e121930d0eb53e0e0228f6e9f0313346f44e9f9d3e00a27bdc4cf15113de65ea86ed17a53dde5ea8bd317c61bb47ae4f7190021f143e78e6e964703c45914f6f95be05825acc4c916b13db6c8783929ed34f5c8934f678d0a1a0c64c407380e60c127b1c60108dd0ec60f883b11d71311662f8c4516b6245c62841938326405a7afc9d50bbe17549534e1d9bf2393c70e891717c13d76882966524e91806a1a860108cd07360e6928a9ba7649c6fc83bf1ba53ad675a83d7077e377a57bcaf719b53d5ecc8931d072514fe0a7853f010f1e8c0434f5583021592501ca031c1531b663b857518d9021e3d587b1010d3d4e184814902c130ce7318c32962f127c25b9234948b2c5c5224c4198823d5418e92271ea6455a7aad039204641c47a9c2532cc92c5e58b9131062e490a7a6cf4d1ea60c6c8734f53a4820c5c8964f4da50e48ac18f910098ab315c5ae84cd18a931863d587b10f6a021a48cc919061121364268e4a9867318462f8c3318522d6cc9b8c009e97440c81181951fb53766991888d0fbe376419991612e1249da6ecd0392e1241ca1e1ce3d0786392a426cdab1c72373cb0f8e3e86630cc44264be397aa37641f18c5695a3276c975846482b32b440ac4b2797c619aa0afc15f164d37de3b8856a9b5f37dc1bc836b1b5d3d2601880492d0537de6d0836f1bed3cfea5c8ca49e7b160460349899312334a77cc7330e6a4072005c1fd001525b64b68e3e9da357d47c785cc8cd3053c334459d8b3a3be4768415982b2321279ccff9237e040c7db4f3793a252e252cc40514b253aa0afc0cf017e2a5c0af4f2d8afa53c2378c0a10de13b462ce8ed09e4f0044bb14e25894e389425046c3afba1b0a792c0d101822a5a78ecb5b17b215e45f04f1b87b625fa789cad52eae32120f1c1b90936078a3c9c7c70f253c3660f8b4f0996305a784cfa91f620aa47cf442f83fa10ba782cfd10206412a781cb6d16ee67045be4efdb0ba61ec5ab4be58c8a5aca5f1d32b08792b561f083d319952726b4389c88e6f24a439b4a21944217342ff8ad48abf157c8d14b01a1b62f945f1854717d9157e2af98550a962c0277cc2930b993bde06980449c4b11ec2c44e1397ca37962658de50a9615147124be58a9615145f24de5abde132c2a48e1280cb02ac56f8064960337945804ef5a4ae1cbc92c4eeb892a11ba772c1290611330633988fc9967053c04386af0f623da46594b2d8a8a33945b98cc1165a5372654cca906d632fa771c14f266e57041244edf8c9a2cf276dd0cd2cca473275fd99f16f539a696f8e691d7e472a76bc4c501ea52aa12dd0cd1f7e096c8d54ed39b9233e2768d5190b993b3e301998086c327441b0443b8876153a766c03100d53b2e094830c9d375e4423349f993f25e424f3c4711d351c664f3900e8e2f1c6438b4ec98e9217dc5a04eb781663ada38bc71704193b1618a90c09d8304b41dc4ebf8652431275cc129061539a696f91a29c232b1c25f4dc999ea133c5bd47e3876a0edc14a87e2989b62cc20a984f1cd113564b4857b09a92c066268dc907a23842013c02716013466bad8d1888473f3c21181198a1e046273cd5a51cf1329e2e08ca69d6b37141e58e0a9d5f48a418e90749b83602c1f9455f8abe611c6e04e35b0e264ea718c4fb0a2a40aa6e3d8551b8e133c7d2433f97860cfc6f94bd59c6a2f545f784cd1c612f5626484cf17a928965128ee69d5b4484816850922591d463a8861d16693aa668b894f1a593a9e24185889d4b) (ReplayFast.packedGroup 6 0x24846f849d998de0ee472989d908c62d2a4ecd8d11336117c25f499f933e066c7d58b1f1d120ccc71189c9208e191c81e499f8c76117c1c3462b8cba02dc160807709160ef424a8993054a0fcc1ca9493133e18ac5ea499f89520ee4731899f0586583c7bd8e3e933f45dc4a491ec8eff197405b82c100ee122c1de849513260da4a2b819b05e21dfc1f5937d1eaa0ee46f8833f1dce5b54490c87f10e24d2c5da8bed1b9d1dfe05b865d058201dc24583bd092a264ca2b8bd507e6524c315c3b91cc637c419f862b10ca53f2315cc451f16387200ac00100ee17ac00a848b09321254315804108c6117c0ae83930772264c03d8e5316562bc40cd8e6318b20d440cc84bf1c220b046e0462b816e0b0403b8495093200540ed94bb274e2d2c3ed839307e6053431583b90efe50d49f58a370b8d1dfe2368fbd180118aea6882e70f5a0d441dd43b99986267c908851b24150196490872f1d1100560008077002a02dc16084950932122c04684452bce09dc31594bb274e2d2c58383b900c902de03b8495322e1264055cc470332264c6618e62802b09b4135800100ee02dc16282c1091619d422289d908da09b413585eb12aa1834a0894bb274e005438f80ab09d102de03b849900ee122c136826b049a01dc1528495322e06644ec877f1e7243147fc80b7238d1dfe5f1877e93b309b41358385098625544ec477fa09647fc8fc877f0a36318a637c4c32f223e62619cb2316072b1c420477fa3fe1dfc8fc49d9897e130402d9830939340dc19990a8924347bc8a891790c8e478a34ecfb11fd2040c8b846899f86040c8004533a1324b3c28492c4837706ec16341e39efe3c0a093c1e3024d108616f82428773534c1f942c3871a2762093cfbf219a476c8fc919923d23ff48fa802f0096049a0f1d1ff23f214048fa41c3b26647fa03bc077011201dc299827102ba070c1c7838103ca509c4e494272952079420184210f421e441838309025a3b94a8483b92b620b0c619869d0331070e299807704e239c403b853308c2078c1c481c305820b141de800102ba056c30882a50cba0da4314808329523fbc9e78c6f13262c1c0cd81bf074a1b7c5848439111a225c3ef881d100e1a242c981f10cfe2c0c19f89211dcd2c0e59184bb023e534c1f9818d027a2c0c7e846899dc23c2c26e8f1683c7070c162800100ee14cc138815d02b6178c1c9928f286a4fac0f284071c2a5e040f187db0b8d078e51b83f333a64e6a0e1c0770a66070c1c493cf1fde52a439584610f2206fc5848e450872224c46b93b32382433c196904c8387000403b853304e205742f1846107264a3c9f585fd03ca4cdc4e88e1515e63fbc4c987db16021a2458481c303c6009c6ec90c49c2b3e941c94defa08639dc8624dcd9d6616ec79749d59ebe275488885d1221932ce000802904062f9a620c051219114ce2998464980b0d541d384f48c932c8c2624605880a0c12299c0770112000429986050c921ee43d687a50f6230149d5867b196656140cd4c0580ee0234041853302ba056c00086050c921ee402c82a51d3a43b4bc88f5d097a07c45778af9160e30140cd86ff071e162424f82c3058a4e944608c412189301657380c33139289657c8df68a6701dc0448077054a0574602838f07220e24512874b1b9a14ca695c2cd1db514ceb4685f7143634ac2994dcdad1a3b5450d860119ae094c9024d2b9e42094c75d4a25acae3fbca5492eb0e5601640418993279e0004729819b161210e444b8893100e235c2a88a250cea0a94228959b160e295400f830302520a8c6e984b931e60b141f98c6f12b606345814a5580522c8c52a4c058dfe01dc04680012952264c7f7819b26f230142018381037e394c578867b0cea14fc1e18c5908a22c1c2de841931e63eec1f18e62980b01dc04682a52952066c4c98393080e301400087db0b7a2bc4583845118b13016bf28f948a675a3429985f6817702ec5e54b31a21248cc18b926e964b0f9c1834b179d0a413a57fc2c7164a13046f7893516452a8620c87da948b301457b4069805e01a2520c9a329a62f9a300d8b119ae599469545ffa1b245541288fc8817b17fcad4407780ee035423780bd071e0e2c30040bd80ee0b1423782a514821d341c883890936119c97580bd0a3a009a520c46f0c0201dc24d82a5058a093476d98b11f1e3ebc2cd8b0493930f9c183819a8d3b123c2c48791025704ac18344839482133c6e6407780ee3bbc237869d0c01055e9f697c10e82079c0ab84828dc711dcc58469d871601da2ced6851bdd02ee7c68bc880ef045c03b82c1139200042ce838908de02ec34e862900021d3439583f30dc6147460098cd10be03346338aff0b364d92371c5e3091e16240c58aa11bed01de000859d08de0b1c3278b35054a1d344e480bd0c520e243a78a45040201dc28e95b71ba501de100864f0bc6123c23385870dc601da522c74d2952009a4e4c59d071202ec97584668dc70804acd864a817b43147db80bd1ce516762378601017711bcca7984108de18ec00080bb0582167434ecb4b0402123c7c1459d870a11bc126826d01760b042ce83f3080a19d43ed80010582178c37183a50dbe06fc2e3853f134e1a74a4e8ea108ce162458b46e394d616241528f8f0a3a385478e902529e63e5c7b9459da9760b9a05dd84108de)) (q (ReplayFast.packedGroup 6 0x1dfa1acc1131fdd017600a800108de178c31386b30d62119c1ac835d00ba0534077405d88de189c23383930412100c358800129764e9c0b0805d0292116ccb48493008a29521aed76d06ba120a1acc46708de1ac431385e3002a00044e58393029a03bc35886b30c4e178c1ae850513f1019635886b30bc601941c08359151d019635886b3049255a4767801700ca563a241c60d25d65e444fc838107f24dec363435d8bc6089cbb6835d1dc228821aec2271dc2193c36483591d9d0b966e583e11819093e6d582291af903ce1d1819a80cb0924006801901e6273c7c94015802a019431d97ed002a0e4403241879dc232f478840b78a26412a032c01500ca3b7203bcbd50dd60e62032c679002a1bfc1c580b6802b01dc032801505820a94000818708c601ec041846105ca18d43148eef160e0d7400f93d90906093c6954483950e1b5c9ef89db17ce244a1aec02929a622ec1f9424f80ca093c03b82e51d920caa172c077030e118423185e3054a000433a80bd0dc601dc33c943500ca4fac00085e303ca05dca1382e515623702172cbd317aa0dec37691b6815702ac79b4077802a061c33c806505820b943ab92a500ee0d7422f848b092a231c25f95672d1a0b3436b93df27aa2cfc2ab91f909ee47d21aec00100ca0b9400a81870eae17a433a8aeb00ee4a943d4867905820a941ae8b071db61b543008e5286bb00041ae868880ef01941728015030e1d5c2f492a5275e1ea4777808300f60b14160800104ae19d41ae848b15be559ca5a93311f260fcc4f2807685cb0b9433c80650906125437f867b10a63b4a33dc6ff176a33f467a8cdf0af65f9496044838cf20b941528465316234ac211c44f08ed0b9600a806505ca095c12781870cf20b0400086750cf60d742458c6f0dfe36d21aec46515a25e446298b3b0a7d0b968fd90cd04ba46aa0f1caed1e7a33da0c3c06502c901de2028ab105d501960328015058a0b04000867900ee122c7388463016e08242228f6e80cb0054162800100ca19e403b8201092a11145a5807b1655019600a82c1000219e403b8065088a5eacb4683f32752534c0ea81870052057e03d8b4280cb19e403b85eb0916005416282c1000202dc20183e7071e0e0410484190cea12542228adf06d200040b0845f0d5e057c6368c6f03c63fcc657806513ad078e23b848282bf3dcc7ac95bb05ca63dc52241558cf201da00ac01503c6055404684e10dfd05560f1963102aa0054000816500f6020cb4686d30dae057c3f188c11bdd05560f180150bd20004c9a8ed52d1a559c36986d702aa122c24a8499088a158c16387f32c6205941ae807b1d3d055600a95672d1a1b5c0f18155048a3b54000963102be37bc2118f6111811fce00f89350545108eb1882a502be37bc2c48423004d1a26307825708a234aa0f1c0150dfe0e440f1435db22e066446084d52389078e00a85e90cf2000403b8499092a1bfc3a6874b2d1a1b5c2459567118e158c163835d0fe61b4c222865d322e078c03d845f0d1224f4acd88c11a7263cc16641e386d2634452281e3180206ec7ab8efd165a2dda3f9ceb10dfd1a26369800115fe195420287f31e210d761138c6f1a2a286a00ac67900290c8e0fd962d020906ee34491f881570d7455a40159b8e387424a848b093239a400a94190f4a02ac22f81bd097e2cc2055cdc71cd20054a0c87a504120e046f88e1d092a126433a89ed01560c8c17681ba9c3b01dc7344df1b2ee02dc7344dc78cf239a475880b6966331b419847f397aa2d646e38f8b238915662ac84668847441c21187f31661315662a83989b8311446414c658a96151c6324d39a0ea43fc18e922896633da4b328b3098e32bbc09944738f8611ca0c1c0a51a7102160428c70804b00940c149ef89e227ba688cdc11a2103d607a955c8843016c210407f8b7e01fa546c08515191c863298720961f000416b8b0e93e31f3c4f84dd98f82618a594c219165103be00280ee934f10144d34991842e2642274c5b309d104de2028136914310a445046cb803e1b2a0cfc7b1033d0a5e10c829692a7540c4a944858af212121aec21b06b911ce2668472869b0efc1a6478387ae1e0a569c3ff15a5163e0fb858e96772cecbd845978a96165a693d71531e127be09789ee8e53329cc4687db0e5131b61cc8b5921422f52241c483153d135677684d518d927b69f5955887333b9c1cc89ec9a4b1a6c62bca5508a7114c3244b839a4e2e0c5c484cd1a4931565ac858117a92d6662b8c55099e315c5ac8c548733133c1cc4dcb87c60f7c64a4dc187a60f1c1f08dca99870c24760830698c741ac925819520113186591884082731744288813898b309b4135846e988b566cbee84c0856743648e582b3200d27264e491548e430b8cbee4325870a0c9218dc31b218105562dd872102a930ce34c931082bf08040af93ef019e22ea0afc20102be4fbcafd8bed8106107a5f1c7a318c12ed692d925d0e661cd496149d983fa5faa4cfcef524a924861be83751749213e0948304907f1e5ca6646979c62449427e903488ab114434b84be82af173422a81568f5f16ec3d7884e8eff41e441f91008dc30ccc7d4462b8dc204c461940b780ee122c05b82c1058a0ef400a865d06d212544c9877f0c560fac4cf89d917aa066c1dc82f126fa0cfc7aa87c7081e) (q (ReplayFast.packedGroup 6 0x308c3d287b102362d3c3ac8369071e305460c8c1f099e18144a746f582362d3c308867f183e1814b6d44db983612a4347869b1842307c48987c909b61bd23e4c6f5184630843e78c0f03fa5fcc5fb950b0b46151460c44db982e1a6c60780df0f62307c26d804d2afa4bd460d88ed0a925e6a26dcc170d36303c06f868f18421f2433f87b103fa55f460d85492f364ac447588e711da542c30988d126e64bd45fb8945021a089c024802b00de5ac43fa8c110fbe112ca7044b5934e07f422893db01c21f2c33f979b2b72239c45884b5088e012cbcd88eb11a2024c01587b1135a26a4ad48c1b18321c2c05c84db0ffd269e2a58c1888a3038433f87b110124bd445888ed096a5e6c22385492b52306a076cc1f01da11440558c211227133c37ac11b169d1146244848b1832046c5a784cf184267c4611854b241503b660f80ed108212fc5a780f1099e308422780ab1836111422f8c1901ae15147be40ab983e0b5c786868f05ae2d3c0fe89a70156184431a8c23135e11849ec84bf08e211ec23e86f5183902aeaa7868f05ae26ac2378465011a113c2288bf70156308ccf88025198102ae60d844705ae2d3c0fe89ab0a92634c47588f311a22224a709353182230543ec83810d6a19cc33b80aa8deb1a3c16b8b4f03fa26ac30886350c4e18bc61185cd135e020c23086490f0e131437a8c1b2fba1524a6998d31826244c47349af8f96119c0b2844f06d2306c2a4981e934f1a3c16b849f32c2571ca5d92e92c0d127e2b6868f1356269c23d849f2b0e11542218770934f30742b78c18932b0faca5f45598ab211ba2dad2e51cfa16d41824971860a0c1c00f8a1492bf191414445ef8bde2cf2489c8d92981240ec5186a69167524c1fb41e383c62bda415c6eb300a5f12402c4f506aa1b3a3f9c03504491f8e01793428f67014c07c47a9a33a3ecc12f90c0894b0784252477f9fae3e7c12f90028e8f1e8ccda472986a22462392cc1f31523052371d8031a391b862eb85cf24351956a138b410e921952368c3a3109d1b360898d1729e234b21afc35f0e4a536a08dc0890235081e24b83b88237081ca5d811a8d971c0c3ab46c98bda1d2c6ed895e8d5f15b475446898c5262fc2c94031809200c233dc37706da3682302c6050afa15ec61242138426491c89b831d214919d654a92a88c0b351c2c08c1e875b0ddc1b68d0a814b02941d68a151d7118061d6884e80633b34018969a8af3201452f45578f561e84539453f9582435c2e790d48a0b48f4967831f224d060ec4588b3162104a60f88129030512de3868ba8894b079c0998b22892715e42bf8cea85270a4c16444839b962fda22dc26f1d3510ee3e285a2876b3234647857119290e8653b9848816f473405b91f686bb26bc86385d523a90d4e8f1934722a1061ec8190d482a74cdc0a940e9804a0234012839101d200540c39552862f0c5c81f43319f461b847e4412d97060cc2074c187004a093400a8001194e64842378c590c662aecb8b988d070a0e2c3ed835301d20fc41fc96c5025a36c44d34353802a329cb8b988d000211bc55d84673242330c1da835d0e52113c1a9851d332a126c1538b8286bb3aec780832f1e510c3659583f885ab113c70840bb81765e342678f8085671d8c700418795b600920abc001005231c406b40ef8c0a20aa012c01500b2009431a87470e9e03bc23085e3167a29bcb8b864d030d03be01280590e9e1d1c3a686350bc6005459e8ca714de5c5c3268abf080a3b847838f190422109c7948e751de23c3c02495ad0062025c44687dd023e0c3477d831f1d75016601280ef0e9617a400a846f08ca01643818ed5194e1af4cc8999681df00941c4801508de11940ae89d52cae266c4c994a9321a329c7298399170a066c58484a91a820874772843912a6436485884b9111a1294711405d9d5e4332012c02500ba019600a955280bb0194012808300f6056c0ae80153242560c23280ef02ae148c22794a900ba47fc8e690cd23ee47ec825872f007210ea0abc7b908ca000475584b7097a07c45778af9132a6272077c025002a560c23280ef089e01744c940ef80ca009400a958308ca6484041807b0cba00047558a55023e03bc7dc8993295227545c28e53043a2c245788ff3203e43641e18b0113061cbcbea80b31c9a0b5472440ef82b60574b2a94b50d960e82051c399132501960128f6280bb2e0c7bc95ab0599009637f805d004a020c03d815b02ba0acc00a869f000219cc33b83f907e20e4c363835d00ca275451889e5295200a459c80c10146055a032c6770c4e1ac403280ee86bb254c16f829682af00041c989d107e20e541fc818d2d8a27943d98aa706a261945918157168a2cbc23b86cd168e08744c390ce804b017415983810fb2100c00086730cee00940cd81bf0d9e14fc347868d0d623aaa012c6770ce60e0403d87d90806000401281bf074a0e8c36f853f06ba1194ccb86bc86bb189c35889a6804b19dc041807b02b6105c3ec8403002a00041ae846514621af436889fd00490d7633b8673010601ec0ad87d90806005400086270d620834557861d004a080c5728a22804b0eec012979500510ace02e80150002272c0ae815b00f6020c1c98407120601744e58393010601ec0ae8015055a19cc33b879106a230d4579802706ba25c4159435d8226) (ReplayFast.packedGroup 6 0x16641b4800100522c8c4ac8399036e16d435740598402555c18481bf00b2088408f818d0e5647dc8fd904b23ea433401c84fd0baa04f44c18817239a235422f93b323b5016613f83a707460804aab8309003e06fc1c783911eae08840ad86c7040205fc20285992aae046c00080590e9626fc2e582950f66093e25e824f158d0a5674e89a3049f17b4232405987d6088408d82012aae056c36383911336643402c965301ee2e0c166821d19ae0e6202cc11b05d21ecc12781b300b24b9414a84890eb1016624a8058849f0ee472989c91fe632bc2cd824e84ff244c100817f037215b41c882210236555c184801f071e06fc7ab815b0d8e10142cc83690e9659d4074827f326a559c2328ad126f61ad414f98bd052a02dc7544295970a335c673886f240a1a941298c9084ff08040bf96750442046caab830901d2007c0ad86c7059210141d7828b137e1ecc25e8464844308843cc814b29760e44100955702fe1014c6882eb147226dc2229350844318b43cc8149029652ec1c7839106d20804aab8405023609fc4cd82951ea6373411085c10b661efc3ea867d1e260bb42c88c8516ca32546488c8f18fe039420745918236000479285b4852b066c13fc62d0f3205241c7839106d20804aab817f080a046c37298531e26164414a8c8516ca32540fd87c7127621fc4409373124a1c041dd89bf04fa1a443478c7f04fe321a380cc950eba1dd41da8784852b0e4410095570f320524c2982948b230e4410095570f320524c298591052b0a54ab3976c8b230e3c08d862d07220804aab87990292614c789874b029636c4a5d817f080a16446f785cb07560baa316c201023600047d399c88b230da42028f130e0232046428c8b16ca3254648871503f616446f787c7081a21fc316867f0f5a23e43b18c8d2d42161c73c462d937e0bb43ae973318fd0a5614a87d5054a1e640a48db129760e3c1c883690d7e18b432c89ad134e33646708cdb197e5b4c372819a934f0a940bf84050402269c0db83b91bb65cea4d6d4eb14b25a844cd49a79dd61ae214ac391071e36c41b4829519ba33ec6638ce52fa233ca14ac11b0f32000431689a7052a2a5c4d58445008926ae3cc87a182360004792462d854a1e640bf811b00020eec4ce99890f561e843168f2525c9269e15284050336376cb9d84050dca09f41c7811b054a0e4456a879906d205fc4cc8f9114c215b44df867f134e5b545b68ccb197e569c66249a790fe22049b989252c06328c9ca8b7c8edf4ebc4e9876f168124f625f872109811ebe74383ba8b7b0facad842218b7a0882380c3ff07f6342a359c035056e59bc7ad461d806a094c70d453b849216ec76542cf8d0613241674475a24613f48174407aa8224f20eec7cd06fa5e22093c639010f0b5c0ee80e908ba118c3138635080e1acc35885e3000219cc24a848b0932083438087af0c3a16f4043812708ea0b0c7be8b4b1eed11d690581bb160107760ee86270c6a101c35986b102ca118c23089db1572083430e8ca52186469c8d291af227e46b423a932283bb1ac40ee82d70002189c00a86b30bc6673c1f88aaf0ce628d20eec6b303ba269a043c0870a7526a60008b2f0a0202f40894501a4224804280920a934f1ac435984070bc6189c16b80010b9a17dc2de87908f4f32943d344078c6a18e420384030726100c2038ca51dfd249e2f4988d301226fcaa947e38baa097c02587e2923b046c00a48038bb22c9a05cc09125fa200c9948f3101720f4476c49198f461f647b64913959a202c552483d80be65523ffc57b19111f26bd8979130f11e0659194908eb312fc420845f29751c9600a82d08cf719ec65447178f9a1ce237ac04904a21f8a0d0d0df0e4213d207fc1cb01fe068228bc2a7033202aa26dd0f70e6a1ccc89a42218442246224fc5b30b5e5d0a228c6a5164d10ee0df95a52b7510268608acb22790dce0b994628617411c4c391dc82173ae4185801f0f6502ae60c80ab183d03b6113959a8157046c5a780ed0156133c61040ed82362d3c0fe80ed0a9615146118c1b0e3613ac0a793dd088e305c0708c250c0a1f14c3085a10f2e1a0c4748c21124a3af47a786e5071e087c3c240ed82362d3c0fe810b1842309421d88e726e6127c07683732c86136a1b9c11b169e303c6088bf70452650c60b954f0486458a076c49f1822309408d8b4f03fa03b460a8eef143e308a076c409093e304408d8b4f03fa309421d88f3111223a449287c502163084228891d0ed62fdc1b98c232c82197438b83910faa309422884f50a2e1d7437280ed0f01127e24f84db843e1c9225ac8f31112299a24fc10b339e3082085c49f1846046c5a781fd2d5223cc4448c2509b630443768a67182a042c4938bf70c3263fa085c11b169e07f4b5484db11da4bd44739373181e12d4342939701be4ac44a2883d0215136e612849f1846046c5a781fd143d127e08d8b4f03fa5aa447988890f9e3bbc08d8b4f182a087cc9240ed8c0a3062055c2d7183e11444d580ab1e1a1114076954f14aa3c9c24f44b5a5de303a228c7b10236136c25a8c21183e3c342288c231e9e30641b4838f0c0a253c60a445189b6046c7868c1f182e11445a744b5983e1a7c37a84db182e046c5a784cd08a303840fe8451096a042a37acc210eb21bd460c44db8f6255f426d47599842)))) (q (q (ReplayFast.packedGroup 6 0x120432d43b591ce4dcc479840110520b7409f9534868b0ffc3e0870d0f3d0a86378829e810f4f1c0164025804a021c35c4151853a0a8455686f0810f009445380870fb21184ad48ab902b63bbc10484030c5e020c03d97ab262e4d0435d815112b21bc416592e506b1054616b80010f66234a043cab92f561f64ce780250d76272c104819b010e0f9ca5d8150810f673c4e58eef2c8600943ec86bb15f618bc04388a708ba56a40cd81bf0d164c5c9a0820905ae5f2c0b094bb1326052c0a88da7088a2b9c1a2848d092e2c7c59f89a9043a290a1a2c1bf000216d475389a8810f1f6401286bb0d1a4c5c104864a804b0094b2187d9010e1af2012c6b1004a590c34887ad1572272c77786790fb20b5c074848b092a1264bbc86ff2fca485c80381e3076a369ca598960804b590c55c82d7004a590cce78afb139663dc268867904123fcc3d682d70002122c020849509325de4657859b00f62cac1a244d18fb2673cb2198d115f61af21cdc633073512f632782c110ea1b0a235c0ab0c0a34cc2bf8d2c88930804595442b811a1e620dac1970b361a9463941af835e126c0da441f8bd2103e00a867c85870e645ea857b0aea0b0c71384cd1cc1101637d8532801300cc21e8897103a55bc004813c805f00bc11292d51062133475243b78d4a12ac99a83b712150eeeb0b93c733090ede2f8889b0df222fc224861b0a921342185c5d50d4a4c2c45243098baa1bd2181c311234104ae2c4848900e706fc09594eb00e50bee0de851685f307840ec81b685d758f4595429b837a02aa025c8990fbe012c25582f908950a665449906851303040144119851204648e8428989fe142c900427f90c224aa001c901120a4c243fd8289000601ba110c49901d107a68699001056e48520edc25910763bca087c76905f655ca051c15309e1023e08d80011f4d016605080590402555c4f4811b0e96028c110827f29761e640a58149011e0004173828d08de1114014408f83d209fc0ed804513d20804aab805901421d2c08780a30442046c00a9669054a1cacc6882cb1bb65a144ca808f15023e6c108829921aa407c86090d721963ea42f981230b9e10ac02487e10c3d0a6654585d50c3a1bd47cf427f83d2028c15280590e5609fc7708ebb1cfe1874790427f82360004041807b03d2080459580a102b6028c0878015008a07b413f89bf31220a5617182ca84ff1b4cc9a85870eed0886110956727a908861138ee125d608049d3846b0b961b4c91841ed8402046c000808300f6056c74b8b2a83d30354051415782ae1464289920a82af413c2859050821f028c07cc20127de035405fc201023600044cc95fb17da4e9a051c0a1071e0114100955707e259a46888dee8137080408d8001037206f49d3809b02f600fc20f40a1926e27a402c875702ca046c000820102c6020c0a4814f02964a94aab80990142117cb5086490f423e4424a839904ae594c5598b8319ae215412e96e481432b4412b40998002315c1664059840227a4022811b0002016404c874d02c605940f48083152e3bbc05087a107e24172050c461002a02fc165828d0152130432a40998132080402c9557008a076c427819a8133016423184610656046c000808300f62bbc100815b03e21ee426294a907323c4202cc2012aae27a4022818d023607840f694bb156220f423184610e9a009433a8059095252a40cd89c9161259c4678830a80b352ec08d8ab108c61d3402ad4a901450116100811b000210140bf955700aa016402281610d8e058c740859908c618d431887730c52020c0128593013226c40148b230406604c5514099831a0284a54809881430fac49a4099823e19d408d80010e42534c14d8ac71706264a022c0550c6a015404c816500b20804aab8405023600043b9859302ca19b40f3817f080a080408d80011226066c7a986d105ce604c0508f25293a011454b40a183ce1174260811b00023c942448f90813301640ad832a80b30154100874d02c602840b2955713b6079c2f2817f080a046c0008e87326a559c087870313e63b2423081e70236000431a8083152e273c0548c453025015602c81650106080402c81632aae1d5c9d781e70132028495280550faa046c0008a97053223f435b40a18402046c00083eb33924fbc0678a9680ab0804aab80590eae4ebc0b181e7013205240b28055254a05fc202811b00021e8482e83a3326a559c05089cf0bea619c12b8c57059a15e2050c00f010227ec14f409982fe1eba02cc059033609fc02c822102b61b1c0bf84050e8a1d2c04c899901420eec4ce923101f25a34c8c40a18142068207cc17f00b20eec3d6827f0722101410095570442056c363892714d61d142cc96330106046c00080292e92635c942957d05d203e204cc74b0e8a1b94110839104fe016408d820102b61b1c0bf84050b320e3c1b4803f0132055c4638025052a06840d983bb14d60bac40984b908c90bae463849c85372ba44c18e90852b05fc0dc83b3076e0a6c2b6875d01ee651402e8bd501763c6c5c1427f8442056c2de86c680b3046c10095570442056c363817f080a16641c7800100b217042d983030dae29e43ea827f07d667249f78fac84ff16cc10085990dae170408d80010cfa09fc0208029164625644c985b5170509fe08d86d70b8206fc10093b50106) (q (ReplayFast.packedGroup 6 0x1141fc412985160b2208ec61b0de20f32085c61b040223da05ac14d2661025e2bf82ee80ab251c0cc829a80a7186c02a800922f2014c90c864521aa192cc6182350072454410898d104ae3fcc0ae811b000202d462d84270a262f9421f83330d3e2234448921b15160cb418e93290dae63cc2c1978112ae166409482cb007e2564014811f021663dc0ca91ef012e08ac08e419589720e62094c61b31a2095c004805500a6630c05a8c5b21aa3fcc11a851315160ccc90d86d7065a63ccbc0895722f248643258039087e22449948583111a226418e8be50d3e191408d810b31ee03ccb4091ef09722e0a079c69f023603ca085c7c30fbe45441088f1f1e460d4c8f185250a520af4b84875f0d060d1a05ac00931a2117c8f1805500a6630c86a917922a208d4c7b864723de02d424682ca816b1ae408d80b501e712a45c140b58bf2014490c86450c96084445086c1066648c490d405380aa00248bc915131a2014c8ea845f23c663dc323848b23dd014e12b811b086e03a2004c10b31a2046c12b80671fe608d402a805312b603cc62d835d01d200cc21f88912652224c46b8897100e223498481a101224b946988009050e5ad405a80df0c322c642a8410b8216014c4ad8235025232bc0ca98d108be01540d08091006663dc2458b1f0552094cb3391452d4e451a094c4950217014c02a82cb1a624b9407998f70d721a9469740f3846a0154c688ff30a2a144c28780f318b632bc2f6845f09122c7cb768dd480a708d47f980530a26143c0858c5a80a7186cc68825700a604a462d823500760d74c79811b12b200fc02a800100f603a40148d3122f6047c0cb41298932186cc68811b04ae256402a82c92b8e045624b809a80a73fcc02984991a62125c08a98f680a7186cc68811b04ae256401f823502b6000462d835d025206340d3898300a6172a094c61b31a2095c08d895900aa0684ae382c51a62191409441a1a272094c85841298c36634408d825712b2571c1628d31054a0d7462d823500761144c7b41158d725cb4657410b892e32ba079d0d91c06486a02ac61b01e6634408d8257040608d40ae8af1122627240cd82530be6084438783a321b2433c4dc85d1085a1b1408a895b00aa668cb4282a31a62432c31f85c1105a042c3f79302822b00fc15f998d13be4efc1a540f38c36634408d8257040608d400080f331e60684094832d21aa0454152862b007e5784698807b036a00a462d811f226600ec0cbcff3046a144c196843f130622440cb83e3265232bcba284912195045630d8203022906d6c68807b007e34c4c79823504ae3fcc0ae811b0002125c3468caf31ee1ae40da41298c36068407998f331a2046c12b8203046a376c15181290f660c6430d80010dae0ebc12789be8253186c12b98d1034264f407998f3046a056c0ae81290631068630d80f331e6634412b815d0dfe64f41c781a10d220b8c4ab860100b20a520d0c61b04ae1bfc3a580f30bee068214ac8c10766087a0d0d8f3046a3fcc9188c5b0a2617d418c4115aaaa0a7a079c6ff0c36634412b820302b605743a587451bb603cc15089fd03420bb2079c61b31a2095c6ed838f058203cc4ab83a90c4a045402c83f281e7186c16098d104ae046c101874b0e8a03cc6ed82950f66421c1519845137e12ec251858929d6231c25042958c360784101874b0e8a03cc6ed838f02ba0a2c17185f7137e1ddcce983f281e7186c08d803f057e5dbc0d0895680ab03cc30d98d104ae080c0ad815d00aa27f486f819b0c36201420c83f080ab186cc688257010601ec357823502ba046c00a8055052a27d211aca7b20a50156c68811b2b3608d422f94df00a908d64ad8033049a634408d80150a7e2a34152825700f61abcacd82d30d6e0d5462d94a9087e223457889c925fe08d41298c4086ab046c00086b90336187418083550c1e110c2e646b7849a046c00a82a504ae0cf435c819b0c3b186c4c9811b02621b3c20c83930e562bc44e483990c3a26e235acbdf1c9a133c72446b19d322c0a357c61b023632ca346caef2ce90ab610082ac8d17553463c466d804a0e4a004c19500111966af58659127919a634795eb1dad0c2e18588331eb5196e3979056823b1764424811c8cab0aacb5a464f823603a2150c61b0541101e1458a4087670a2c1d981e1080d076e2f981da8c97176c2ea92188c67037c026462b82361c920aac1550595186e749861b2d5e3ca41998eba8c373bec18e8eba8c0b191440145f58dfe3ac4c9e8027008a59a22f8c4c516b117763e898168b0b1524c69451b8b3616120c9c193032e0654808419383264a22281c5d70bba49ca202c4050df6146c28192c8876f173c1db45cb823e00a22e4c127321916f65fe8c3f187901ae081802b0ffa201c035800712190af621482bc86af0d5c51c4469af2252ac23445919ece51aa2bcd1a3218a0c9c82142dd8d0a0b7219acf3b066915de19d833906d255ea274c5c109d1114e09388fc86e715dc1b9401b8036114a2bac1492e91085e12485bb042e16bc61982428a6707fc08d89d88a3307f44f84517a69e3132285cb292e750e1e1c3827a81f703ec6f244e98b9213a2229c00d08a5086e10d862a89ff27dc5014319877a0c62106c68f280e65f4227957d263229fc23e866917c60834317963689a3046c5b244038b9a) (ReplayFast.packedGroup 6 0x157c41e86030dfa18e441987d90abe5f24652455f907620cc3ec86392f921a44424884f0f764e8435f94d10af208041f9855e909f1a444ed8ab105d9212641987a32972180c37ec16515625164146828f01061a44ae482d700021bf4531483ba35e20cc3ec87a3024e18e40b2883d13b620ec05a83f9159e032a41ed7c91e7d20ee558869102ca276c05a88330fb2534446083f320860c9c8804833824e4d02415c67308a520a61ee8a528e872dec5e68371175d0b3e12f830a840b081416744319e6612ac218889c8de30e04b1846bd824e1af22c6c54b10550d2e36f83a506950cbe378891286370cbc18d435d8e860d742c6407f849a18d403f9423102f091402948138f2e0b6a403c68f2ad5138604684e08db31524c7e40eb84120e3c07586d8900b075481847f1ae464cd23f0d18f20360aa489847c1841205347a147b98bf24f9a3d7c6d724611e7e6a082428f0b085c02947779dde1dae37f832a8ed3020c55947559a8662a468e475182ae411428791d08e9b05cc0e9474585ae000452a466b85e64682311d21d055645f225dd4170b110a86311866a81df03bc25d82a08ac712042b14739813a571a392cac70f650a8e00f82fd05451c8623e8e108e074bdcc7e47019e4a058a37dc6d7062d1bc6b34831685ef26cc17b434593660d121dac9b307691b4e4d9942a8da326cca9946cf93663762364c9b3261d1b164d9964c8d8726cc47d41d39366074a360c9b30fe11aee4d9879e8d6f26cc49146af936623fa346c9b311f11a269728b828d0f1a1c56290c68d0f00f401c9044863318e413b43179bde0c6418b901e80f308040db8f9103c201e49d0466f9f2208040b081b703c201e20acc7590731032e0ac81a1075a032c642466388c60582328c2df0589191e0cd83510655017e02f82488c7f0b040cd4621829a042a144c62100020a22312c11b171108ce4d9814707fe23ac47388d10fe25f7c11945a79e4a1e62110c127121e0b5c110424b86a2092a2c6c5e505361732259c5d3087d12c615b933c85ef0bdc3af95a088e71d946e14355810622ea167c17f07d206e20eec1fb03b9096ea3c879882bf003400b815e848f0614c0c8f14842b080408d800127de2d0a0bbc1fb31f102fe4cc817d017d0206100821480f3046c000808100f2042a0a1c14f2661032608d80c9002a12cc6bf84b1172e35f426781430c76326c1238d6502ee096c8fe84b106d21d344a791ff0efa360a0bbc4b1028618ec259811b1afa2e5c6bf8c9b099e09bc86681770e9a3632123c0c9096635fc258811b172e3ac44e083e7185218946c141438962050c64d82cf00f6014cb298247071216bc2dd86ca859f11b4bc88052828727a425840c982362e5c2598d7f096235f426781fd1a0203246c194e30cce30a40228d59079e57fc9c68d7b0ada57d40a19589293e11ec3d587ad1eaa01641aa414382362e5c2588d7d03fa34046c184b31afe538c61480451ab20f3c2678765271a15b433387cf0b1a06846a783ff1ae60b3c341847302863594a9980ad08e20e3c3eb870709460d4c3aa44b3896218d435c84b10faa18d408d80c9002a068433984530722326cab48052896312c46b280250c7d12c66be8647023619449a7888711de326c5cb81fb0c7e360406484b1099635cc347820d1af21c2c2a4858503ba15b430886bd2b1219ba258c63f0c8e046c328934f110e22e44088883125a326c6c087cd0d3e2e5c064894f0ed615b42a48d79280e08346b980e114ca589403380ad0cc60a9400a84a308e212cc258879d0d0e111cb2e933708da2274122861126521ce42d38fcc8cc7046c5cb8647269e221c40880c90c7e36043b585491af208346b99625015a1f34532806701c2253c6808aab18521a2409388aa8ca3191c32886631852025c6c146638ca2023431f86391b02191c33185491af2253c344d407019211bc2218ed10cdf35ec2b88d828cc7191c3b546518c7e360408d8b970192132c6b9820d1af266fc6c146478c7e191c0128d648c970234236464786f2360231fcd7d1afe046c5cb84cf1b061bfcbea91fe8c4b55946ac40098c220022167cd831ae60f6c33382ce8c43022471743d387a60f5c699461d87aa0f4c055434b80be0d2a30dd7271c99183e333945e8bbb0b749ba85dc8c0357bc72445f796b631442658c5c8aaf2cbc75445018746155a23ac47509ee143c81544058a02101484990568beb435c2f7c3332439174605581f703ea2e022e5c3510dbd0d5e30d835682a3186c0a845c78c36255a29dc61b0a7507b630d81ec8b53186c4ac45998c361bc22c9c61b124d160e30d85ee8af3186c41e45578c362012052c61b014914fe30d86d08a53186c36444f58c361a2226ac61b109d12ee30d8c048353186c0d444b98c363b22216c61b1d2d0ece30d85568753186c4f541a78c36069a1aec61b0ca10d5630d875086a7186c539434b8c3628a21a3c61b137d0bbe30d8a3880bf186c02f42c58c362642101c61b04050b0630d86ce857b186c33742a18c36198a14fc61b0c410a6e30d85f6852b186c46242878c36171a12bc61b0b51094e30d8598849f186c2c942358c3613d20f8c61b03e108ae26a960f12d25c420dac57f03f254449b79962834306d40cb8eb11a2206820dac1971d62011410f81a1871215e20ccc38902c9065e777819587e2))) (q (ReplayFast.packedGroup 6 0x255413d435f8816145a07fc1f501fd08660a6835e83ab086429440a583aa029229cc78b1a49108e23d8c6e883b170436b8ab4850333d429c841d1992108c32b400b801654440e5828111d1107667e8539181610743078cf905ae2dec64980b32ba6334c3ec85788c1f33f429c8c0b083a324c307811b1b91107667e841d19721d9429c8c0b02e21f140fc8c3b19bd108e29c8bb919fa108c605441d8a722ee467e8c0b083a332432b84238d7e108c677441d87ce2834508853917720a9435e8ca114ea2dec20e802519f11af667e85391772302ca84828b1992195c1ee82d716f6515c35e46518ca24e8229cc53919f21b2c66486fb19f91b2e29c86cb19f114e667e811b16f666f429c9563192514e605b8cfd0e8e372467c853919921bee37d87428e8f0b5c67c84c92916334a365c2d716f61f6436580b68e87337c67a857b05ae2dec507947b279a132c23b820d19a51bee1eb8cfc8d97132c2bc8cd28d7f05cc3e982d716f607f41ee8341279a2a1428a8cde884733d416b8b7b19fa0f74a3d93cd0996334c347847b084612fa35eca5d19a5195e67c8cfd1992302c67a995d02362dea307c3e503f215fc333860f0f2e52b215dc3d901660aea329d2510e5e494a303cc6f00a516b604e98388af31a3c35e93168a6f53cc27cce67235d116606088ba82330464901920b09f2474a20ec80f2715103e31d846e875b4064154918c86c3436490e91d9200e1b6c226428f8ca6195c127404f809e0a3c76290d8848316bc2dc824106c10ea69b6859e85cf085c17340a78c4e298a01cc3f90af2251c0654035964600a40538840806700cc01c80351fa500ce7f08033205d0e7e10f83f900a903be0778f7283e358cc053c0a703e1094e008826e801b005c00688f102365dbc12943418f8e116455b4313970631bc0298d2283271d9417983cb073d05b6ba89764825b0c747d141158c8e272202ed7910c0e131202ac05500ba39a42f695d900aa0c4a044ce1109821b5436b84a480bb410c02a845f08c605b4952805d022a04b424c848b097e20ac044412d88c6117c02a9043022a017402087570bda4ebc95299f1025a123425f80a102da0d0403d84eb0ad2635a096d2a533e21d5c0b6812d0112131432481e103ce28fc3654089837a410c0448b5918c63d2c0c9825d011a0b32096c1152085017602a849720ba017208ad0ff064e492202ed04300aa118c24a8497083a0b444a3805d03420eb48d1405588c6045402a98f3208604b424a805c825b118c02a98f3022a1afc0b6904300ba17ac09685ad0faa1bec29b412d811202348e180b7238a143c729405db2261ae40468cdd0276302202ac1150d7e0e2422f808900ae09acb9f82430f3e3b8c0ae90430b5e16e42dd97c9025a103c02a85a930720b24145842109aa0ea41a0805c825b1254ab3849705a2251c096411580821d0c02b811505591d0e35f845f08c663cc3a38743093206f23a3c46331e61afc22f84950e87644c35c808d19e6337402c84eb188e15146724741899a395a35fc6ff12250d060448b5924fe0e62189d04321e20c9c18990dc816f43344c791ff016e17b482596ed1c5502de49b80b70d7e412a05bd04b219a38ac49b90cd239a02dc825803b23f612cc44786f90e82263c8ff86d70e86452402989b529e61cac70f82a5273e0d0445595552ee51d0e135835115a11d06237904b131e47fc866831d233205d449b47258236277a2dbc0630b6d1bf62f696728d7f1afc866831d02ea466235fc98b23fd1a660a6974e8ca301ec04187e48c6f34a463045ad824e266c2e4459d8a6621946244579843e16b22bac0010d321c9226fc46302c90d6623d997c828b1f343e38e6e80ab0b4402a402d80a2051401643038a2a137a14bc12f059506b60d69212851f0ca418140e9802a03a424a8499024e1a7c14780532002484c869914f0baa5d3448388390fe625bc1fc91c4851f014c0f1420f9d7e24843a1419f833e1d02097d5eb0b390046348898d041e1da41078639004a157cbe482d7000218bc31380110b8a15e44514011824e18e416b9911041e1a449a080110abe0574313801f051e00944c68aad2f92000448c8297025e04dc1f9865101aa0b2a14bc011026615d43f283f2851f083c31c80250abe0574348898d08c6049cbe482d700020a5c559862f0c4e4d0416482d1051e02b42e685790dfe0d622bcc30107250d663a38e1505be2a0a14bc03f05a1083e2af97c90af20a5c1ac8175062e020c0128691131a2ab416b8001041e18dc2f0ca3f28650a5e16b81270d22263404184630d0e000414b920f23a2413cb028acf084a4e1c84780d713be225c014818d02ae20744bd42978c720b5cbe481270d222634012855f0106189c317991102ba2ab400085e1211e035c0148aef07260a5c32ac9132bb20c5a14bc3f113ca0bf409b82968bc3020c2318687004a1a444c682d70002251c59b8b33041e144c4458637112e047c40e97af027915e62af8691155a049c45396588abf20cc3d181650abe053cb2c455f8abe059423182d71076049cbe486910d3e15e48d290c3236a17849918891265219548b386bf10aa044a35fc16500021ce484783548af318e42af816510661f643d1812705ae20f4301900526620fe42bc89470e7262f22bcc6390abe20cc3ec80ca8abf20cc3ec87a30c72) (q (ReplayFast.packedGroup 6 0x53c08d8b7903ea0f8c0d1828109d6111c9ee8cd1059a038484695110f2e23a44928a4888071db44648a9a8347337437b813b07c615f408d8b7903ea282442598870a960dbc47588e90ec21f9c656886326da1c9c2bb88a503450fae2b8842e87930f9c758400b8afe002a1e3c1f70ae639ea1d2c4cf0fa252241b9c06702c90cd6a02936f281d0ba634187cf2b710b1639e93f510950a862d495c68507046c58080fb0e82388212acc6518ea151463440398342059403d8039254a1d5c1749567049100e60b281a113b600e454382e8807305940d089db010600e400f8be6807318d402c816500f6020c00095c70052095459a8b3d29a60fdc758803884ab1a5425c42198432594a0f5c1710eca1b4a0e7c5db25a503ae222840330ed01fe6a18d2f02362e2c0758d3703fa15146a597c511ce23a447988d9124a222403f80ab039e344c74a8765103234fc68e858705420ef452441cf80fe02ac697811b171607f40758d370a8a352cbe288e711b223ac46881eb170601146a4870b058a3d1c69f407f9a5e046c5c581fd01d634dc2a28d4b2f8a23ac46581eb1706073c69f847b04aa01fc68942558f8a07f420d41cf9a5e15f408d81eb17062e2c26580eb1a6e15140fe8173039e35240d08d0d028e1bbc3c788cd11ce4fca0e7c17301d634dc26c857d0a8a0a0c385934511c223ac473844711a24dcc46c95eb0a62156c1b98d05039e252440941eb9a96350c0758d371a5e151412a80eb1a6e34bc0f580ab1a86151419a83e91a262fa46a5433581d634dc69781eb0156350c2a2811b17163ac46a4870b2f3623ac47388d111b20a842c38d3f1a960b1626c85450af60f22150ceb11a92350c69780eb1a6e08147198d1303024d1469f41eb9a96350ca8888e9124a23ac46587c501d634dc69785450b02046c5c5813b0dee09e441196150a421d840588802834b1ac464140eb9a86352c075857b1a5d03ae6978d4b034a02ac3e2811b171607f429180eb1a920a0c2a586eb11d6239c474892d26da24941f18279027607ac5ff81a30f2a1e5c3cd8761311e1b3c05882ae81d7352c0d2814f023603ac9ee8d1d0dc62e0ca3d41eb8f8a07f42d188e9124a4db447588cb07c609e409d86f7153653943f381eb0ebe1d84c4784e30bb20a820d2c11b171607f40a18369034a34741c783811a923434bc28d2e84ab34741eb8754834b09540d28d370a8a34ba0d2c255034a1c6c08d957d1706253a12ad7552ed106be1308259069d06260c48015041619340d7424187f20b1a105c015031212fc34981af967a11920c4c0150bd6122cc0484be82ff231c0c44161aa2a20d4a51407fa9d6135c54d407980fe331404694bb00f103063b18b0c80f3080403f8cc5064a368c03c811b0002035406080d11e4a346c4b181a702c237141e3959c80ff01e408d80010b4e09040bf807f00f2056c01f85a904aa082c03d81af0236000401483f113ca28dc37f8646835f046c0008079007e09040ad807b0216082c0bf8d1b035e62f2105c07b02fe346c120821d00f216a401f815b00fe046c0008aef0052382c10583e121b24314aaa85e107e25cec4db805284ab0904126807f0725090603c811b04020004380423f849a1e12110c11b00022a5c03d87b3021505fe06a807880ff01e410089e92aae33140bf87d5044201fa0bfc17f00b2244a0bfc07902fb0114ad940798ba60ef412a88df10f601e40228dc502fa2aa4700417da69656bc17893df1b4501e612a88df10f60cd42e983bd04020e940db97f100f207840bf817d274238046e2934b2b5e0bc46d193f90432090411f808305890e96704825511b224e42e983bd0ada382c9de8763074909567058df307d615b412a80451b8a0e944a697f91bfa135ccc8425587d6161c70485d307d615b46f983bd1c021d8c9de843327fe37f4385825488670cd40a143eb9be61bdc19a8201036e5fc403c816b02fe380427f8473198a15746e2894d09ae37f4cc88e090dfe0dec93343a58b0e380219acdf30ba60ef41008e0b0dee0cd40db97f102f605fc70084ff08e637141f583a507123824219894110fa5fe426b840487d7382c1b486ff07120fac6d143358ba608040d583350dfe559cca783890722331402f805287d73804cd5860e866b37cc70586f720ae219c2e98df31c161bdc19a83851b460e44704954d1b8a0fac68d83a312cd0cd62c38df31c161bdc1b48e01066a368c1c980451b8a0bccb0f91a11bfa6194cc843359c1638043b18cc50ba606ac2b68df30dee0da41de820107123824219893f1272218c438863305e24d2c19a8dc5043a0fac68d46339c1637cc37b886720ad0e966d183a50cd5183ecc8961f1bf9174e6f9899903020804afd941d1d6a410c9d3805520fa66acb7d8ae3149516fe11086b88b57014c4298280842b1524afe93f50b09057e08d800102bd05d618b8175122503e61f680f882c316ac26a40cf8402058410a80cf15e90eb63f683ad05560adc7f845b5816e014c16645b38a2e11b22bcce471c2e5b746f9447f88fe1282294c62321b10c6e18d924c883b16cc20e440f811a103a274c68f0e891146267863286af18e433441df83be0d5a201c71f09d109062df8240828b1f440a240a583c2029200dc01900350016002840285f70a942da42c7858e0bea157c5d308a102e615780b88a2f) (ReplayFast.packedGroup 6 0xef4a6b41bd9c9e391c3e9811b17ba07f41008399040a06f4720857104163744adb83d30c360d02105c5711c9a046c5ee81fd078a05e40c3888700b624ea102c40b040252540c095b52fe1069e7278e470fa6080408d8bdd161e04bc720949503025fc46e881b9015a3c940d383c529b203dc064412f9c9e102c08d8bdd03fa58a42b888e711d223cc43889251112104c69795b71ba63744b279593156d00567778e4d02362f7407380f91c8e0e644008e4f0c36317c0fe83e30afe0054242839d1c82374408b847b07ce071a00ac11b17ba02b408180150dfe186c7e440158236039c00a80f90732389422f862b05960f9c09741d99c9e0f742bf818d0f8a046c5ee83990ade38ec0ec8589293611ec064845501ea64944418869040a103c0608423138e64f46d642059c762c3c2228443144a13c49ef89e91b5a271c06041d987ba1f1408d8bdd073207646d693df05e2082c443887f040a21c4720962b292a3742105c11b324a2f72102c3dd11de2094a0780ff0b1d07661ee83fb02362f741cc81fd0e0a592c0a388871ba22094a4a80ff0e9a39020dece4f040201140509557013637441c78dad07e21d946fa80d5069a3e440ddd3dd1c75061e477887d0b0a38ec227997d33d611c426b855a81cf061c62f81bb02362f7472383991dde393403f81fd1c9e07642c38e410ec6186c1f080e7037a15246e88e3b0dba1244cbe41d9830e317c0e4ceef1c9a08146e881bd9c9e55343e08dac8377061c62f811b1c8e0e64777856d1c9e15c47208181022e11ec2b285550dfe066a0c3ce47030e15fc727418780fe0f7c7238eef1c9a061c0d1c11b17ba02cc723946d1ba20e640fa8e371d6e07240b58e410eea045c23d8e3b0ad61c2c2c285492891061e9b688e9103e236408d8bdd03ea0e647778e4d0b0a38ec2279975022e65f426b89e71c81045e08d83590731024e723811b161e18241cc80150126390423d80f508aa1274251804308862732049c11b17ba0fac727405b86f23932019c78d0f2e1ab200bc64f0932005c0498495006606f47c882f90716016a049c6790125005e049867900660e2c32780930066005c1cf8318802f024c00b84c70c9e17ac1fc8654802f00cc327809309321a4424a83853062005c5898240812702dc327811b002a122c2f580010066024c24a8445194e62342c984ed080a0e640c484c3034a12944a895e681d3151c14140938c9e046c2458093089e082a036c8c100a900ce01980b680972d345bb857f16f900ce08d80150066049c2c1403380960094019864f0932125417c811b002a06f47c8805b8d8e0fc2025c03300b6046c00a864f0bd60004245867d32426024afa84450932125402582cd0586014ca5a87b4809703d417540338236005432785eb0932122c019804b06265c5c153404b82360054019864f092a1264339805b0916012c1159493053a0b1a025c04b0c9e00cc24a849900b60b1c08d801512a61ed2025c64f0066125408d801503c6068c8e240338c9e1254245811b0932016c1b483bd022e012c0f190d3242647b401985d501d25e4403691e10b9212ac1408c6f199a333c5b78a0919a903a608d802501d101b634f9791152247847e181bb00d9012e08b805b023600543278495091612640299791030e2a44c7187b50efe005c23598370095061e08d8015022e53fc1fc411780b6046c00a864f092a045c1668b590732014cc908bd512ba16043da4117823600543278495091631bc0298e53022e1ec43d283530771045e02d811b0c9e122c2228499000212fc420845f03b2079c25e8f6e8117368c38a8dfc80b7045c1d4811b002a193c0008499088a125404582c728b24e140ec805b0619022e08b864f0d2217242f586550c9e046c00a8499092a0ea404589bb07f1045e08d864f0916130c049c495085e0e62025cf09030e012c86590c9086242c2025cf090552045c34e864f016e0aa424a848b22ee45bc049822322f211748b684ab009622f4269869f0b05088e12f82230b362dda2b7c71b2af9070e05b83311e0a040c0e183331fad14c626693da89ff01ec04182ac89c7089c00444b98d461de435b44839a820172239c14902650176121805b00b910ce48e80c3094510be48e859307710ea61d4838f004a0ea408d864f123a122c2f584952aa660241dc8159016d100ec32840487532474104935f0fb21f5caa9832a866b2aec95242e59b6a02da0abc1570ea2474a032c11b00c9068e1728482818333ec06083bd066a33b40d18c0919e6337408d8b790ec60ea45908cc708060a02060ccdd19e60cd4676811b16f203046638cfb0ec610bc14083d7164110be67d80c1198e0cd467681a3181233cc66e840381420da437b96d2818333ec66e81a3181233cc19a8ced0ade046c5bc81fd1d620a0442588e9124a03e4060807e866b068c6048181066a161c719433599f60ef41d48335198d0ea61de8cdd03463024679811b16f20fa465b876516420a041c780a0866b3374679811b19f615ec9e6947b0a8a0b341ac8ce48347337408d8b7903ea0cd414081a3196e33cc2be884b075223a219ac335034733740d18ce519e6151408d8b7919f61f141f182f50dee100c6768f8909ae53ac3cb847108f656e4668433599ba068c6728cf30a8a15f465b813b066a3bbc66341a399f633cc3e28cdd0afa))))) (q (q (q (ReplayFast.packedGroup 6 0x6b4060409b8236555c04d85ed0dae04ac00b838f30a63a1cb348f53003e01142ba8347074e0ebc164839e8257026c36b869902c5026e095955700be0e3c21d81bf080a05ec0f094bb08c606ac04d817d036d06ae005801700be08ac0d680b682f7017c08d800300161f3c0df99910876135402285330456009c05b8e63099e2f645f08bc3174e2f5ca7e83412a2a0fec38a8889097104ae0d5816480bf095410282590712088c1c8811b025608040228305060e59a40bd85bb00be12244cd87590b6904ae12c8205071204aa12cc11b0002081412c819b0e9617b414d99352ace17320e7c5df039d0966111899b04aa08141c7811b000217b42448059118e559c2c494eb1bee01b49d342558446081400b86b88307060c16582912d59088e102874f329e0e2408d80010446093c3b9863e8447081423194bb329e0e241118201008a090626a819a84471224102846308ba52ec26087ad0c6a653c1c88389002e125c10582230d2a046c17d80b706620b341cc8b59170604ec16582e126e1088e31a8017023602dc27a82cb0d11082eca7819a840b137c3ab820509124ebc40288c70ad5081695284951e5602842c441f78ada035433741db82e2074a0ecc4fd09f6415a0e4c6971d59071637593ac837b5864b70854e83771e0c1eb883e837313bc20241b18546379a031c05700c611b20d5c4630ead041600b891d020a1bfa0d4d68d123a329a0d3c08d0501068e6fd83f883430d44b294199838a22dc9c5418781be2c62036c3f300d905e68d7904109fa14549304161851629aa08bc7570b550416c9a84531b6d03c6349884081db36a41b88dec81cf09541c140d18e2e3b1c76140979a32347a049c5c108fa0b52038d8dd203d016e0fd81f716bd000e7778df317b6000c6e78e4b103221fc4388a4700b6080403880931b56064cad7816b33a638fa049c389014101c602d80031b9e3bbc5ed8df3015a01c46d580d5034101c640c887f10e2221c40881fb0326592c0e58e39020a019c6d8405b8006373c7778df300163174cb2887f10e2392c0b8962b03260bc49ef8daa802b4e5c064400397b63bbc6f9800b008a317400183990ade38e400a80c90986526c2388e3f02c2392a00ac1fb008a31741ea948d10fe4dcc4418869110e1f441fd868501be25149cb822704fa64f46d5836b028e1c54acb81d30d1a003e17880708007002c7778bdb000603240228c5d1be61f4400a80e11c2e003ca4495711a59003e5ed8eef0016000c064801501c2385c2b78e391be607ec0228c5d07aa52344418869001e36ac1b580ed2c4500566f981fb0016011462e83d5291a221c45c8811110621a43e8872b1556535c0868d2d0162003c6d5836b2ae215e470b89171e2a173c22393c909d60964b118e38801f019c0cc4003808a31741ca8df30fa22f6c0fd872b0d0a037c55583d5299e5234481888710fe173c4089373000623940ed8944800707ec48185cf01be1a143e8836b2bae64ec7ba864504b208c411780030c3d002e0058eef0125002e726800b01a2393a005ce4d0126003c62f8e4f0c361bfc0059509002a3744bd38e468017024c104805b01820dec0058381236d002e064800f18be0f8c005809300b603046d6954d045237441f3818b05de4582005ce410126003c62f811b17ba393c723809701ce002cbd38d2f07923742073c0150125025e0078c5f1c9e024c30d80152c69024e7278e4702362f740078c5f03ea37d402d83d501820ddc206888711de025c726841102f238ec0498e4080b7393c72380e7001e317c08d8bdd00b601fc00581d901e1039e02d8e4f1c9a03460078c5f00fe0f9408d8bdd1c8e15fc00580e7034637d49b688811389016e727805b1bea00540078c5f32ee391c1f397a71ba1024e0078c5f1c8e045ca88405b8126016c1b484e08127061c71d81a71c9a034444388ef02362f740078c5f03ea391c2a485850ada024a0c3c187034f391c04bce4f001e317c0ec8096830f003c62f8e4d01a2221c72381791c82045c04b8e4e82f3391c477811b17ba003c62f81f5078e15cc0b98187073104be2cc82ca81a31f34007981718bd003e727811b17ba391c0fe812f0ada003c3e285a111ce23a4476887111b2249497a81a71bea03e403f858701a2390436e87631ba20f3c0bc94c12c7e530ca7c847105620324b1284c31c31069e08d8bdd1c8e07f4097856d001e1f142d088f31112080420581a71c9a27a4aab867b2c9d069e08d8bdd1c8e07f4097856d001e1f1425a85a0801f391c00780d1017d003e09780d10b0e0ef4720811b17ba0e640fe856d0362393c3e2800f1a5e0fb4ce48df51ba20fec0bc871308e2130c06480df324a0d049e688870c3621f40e997f9027e149c0dd400f801e393a078c0151be9003e08d8bdd0b0e39043b182a5073207f42b68b0f01ce08046fa841307b6540444383410cba21f437280bf0356003c07884a108e253046e880450c3503c615284890eb2130cc1b92e4801f003c00f80f108fe527405485390f02110c96d83a3057a18da068ce471c9e1f1409785871c8215b408d8bdd03fa063458780ad0936034479281a9092e03540d980d900fe250c07383991bea2c8c08f83db20860d042818983237104be09781c91be904be72387d30402046c5ee81bd025e069c7208e1903025fc407081b9015a) (ReplayFast.packedGroup 6 0x11f4053830187260c042d542eb85d60fa6231808885d752ec121971885af658424a406b820601ac46184d2848711740444223848624cc175842d05ae088c30783e8894b08241c5808d26d50fa63e5870d094a1cea121c2eb085a0ef44448243044223741114243904e088c30d83ed07ce090c1f4859f0739186e11182eb085a0b5c20e860f235e0e2c42382ee8c1f152c1ce442d86de0b5a15ace0b1cda0ad472d41a3834610b45a542a383f60a8a306d0530cb6413a08dcc3718f61a2c61e400180022fb204cc11b0131016e08d805a8c13000474740938002024a19ac0010669000e08d80028c030004328404b8236012a172c11b05c9155e08d85568543046c15040eb800203aa22cc00108b1062608d81888bef046c5d540a78002029a2f8c0010e4100d600080348b5b046c2d6459d823616722f6c0010c6d067e000819e8bd7046c39c435d80020d722b1c0010ac5174608d85d08bc3000431045df823618022eac11b0bed174e08d86b4823b000408e410b8002042a0d2c00103490836000820c873700041cd45cd823660e220fc11b083d172e08d87b2896f046c25b40bb823602ea2e4c00118ad16d608d8b84817b000405e45ab800238522d3c0010c9116660008a54876300041d8459382363de22c7c0011edd161608d8f26841f046c10745838236384a2bcc0011bed15d608d8efc80eb000403a457382365be219fc11b067d15b608d8bd48ad7046c73145698236394a2b2c11b16b10e6608d83988ab70004391455380021faa2a7c11b13fd0b3608d82cc8a4f046c5054503800222ea27ec0010f0d0e3608d838c89f700045a144f582362c52277c11b10c913a608d89e2898f046c5c144c580022bf225ec00130ed12d600087708963000457744a58236617a24dc001158d126608d976e892b046cae3448b82362f4a242c11b0ce111e60008a9681af046c06b447582362e42229c11b12f9112608d897880530004014444182362dca21dc11b16cd10ce08d8b688863046c5a6442f82362db220ec11b171d104e08d8b80881f046c5c6440782362eea201c11b17450ff608d8bbc87d7046c5d943e982362efa1f2c11b176d0f8608d8b6a87bf046c5a843d382362dfa1e7c11b17410f3608d8b92878f046c5cd43bb82362dba1d7c11b17290e9e08d8bc0873f046c5b8439d82362f821c1c11b174d0dd608d8bde86e3046c5ec436b82362f0a1aac11b16010d4e08d8bd6869b046c5f5431982362f2a189c11b16ed0c3608d8b9885ff046c5cf42f982362e1a177c11b16f90bae08d8bb085af046c5fa42d582362e92163c11b16ad0b0e08d8b5e8563046c5aa42af82362d4a154c11b16c10a8e08d8b5c853b046c5f8429b82362eb2148c11b17e50a0e08d8b9c84b3046c5e2425582362f22125c11b1799090e08d8b628447046c5f7422182362f3a10dc11b16e9086608d8bc68003046c0004205af7e29aa0edc3fd03b507862e5824a836f00ec09e881b112650a42209218835b190c446889908f2154c2c4403d807a0aba0d5c5ff06620ccc9b8417d86ee0de4140417b8c7202220bcd8832a1d058e2e7802b0775056635290fa80ef018c08d8076825704ac02b826b2086470c28999011126235c6f789130e124de479791c1237604440a1c72b276504ae8e38fb72c4e225c41c84b12189049e04680b5825602d44b28126826b58cc110412b84020b5c000807b0106050c57780b715620d548d7845912ca1edc27f89bb003e0ef437f856d0b0e13a458084ef01f605e47258e3f1c9221343b186ed07d225fc03c40ed931203b41ba837d1b3d049e0128ca4820b17b4aec409b826a199c3de40898d72018e09380170cee19cc031809b0112041416b800108a60ea41958ca5083a4e7a082c2d700021a7c86191b3234a0bfc89f860d0b9a2c6c36b832a8137018c2324089811a0222031c2d7016e122c0314089802e60ba031c001020a005c03b86730002114c09380630111026666d8ccd09962dc2044c2750b55018e00b8077088a19cc0008453092a049c03181651462117c2b4954b0132100c044409990a6180203bc91d0bd66024245801700ee12fc420845f0f7501de48e80011706041424585eb054a623424a8077294e1264b8b980901320be4420409987322f5416186f70fc101de04c82a5092a17acc469809091601dc115958718a901de2f5848b054a5c5c24a8499011260243f0844502b212542f5848b002e01dc10d840480ef01dc3ab8bd28133005c26f4089802e02240d4804e8113049c00b804f121e1bfa036d1e52e12454a01cc09b062e057c0b180410236000402f806d089200e4231809907220e3c04d93df002e022412180b700a6078c0954089802e37ea036c11b0072058c22f84eb02b60104231809902be0e441c7809b27be00042d482bf0052110c24680d5011201b410b81e1026627bc1f9406d8082101c03640898002090c05b8053059a02240cd41638072026400b805f0236000422288a91685026604d819b00720e3c04d805907f20c5a01cc05f023602844f4816302ca2ac422f8149029e01042318757254a5a842628039016e02645c185f10732087409d8475205900e601c81650082017c08d800108660f3201cc1650082118c08d80011562117c95284c5079a026c246848b01520b2c0b289e9023600e410c85b48257)) (q (ReplayFast.packedGroup 6 0x18bc00d817b000a1564a0884f100324f2c2e085aa800b0ad419e8089004e027c2c484670c4e18bc29a84e5000a02740d280d304a5027ea5d802708ce0ad419e8089329e018c33a86350c5e006c05b817b093a147404c809f0a460b14bc8945902ea0afc1fc42c590be633406684390b36153204fc09f0ab2504427880191caa12042d542b5867a00d4044402781120cf401a848d0c4e18bc24b802704564e9c2a94027867a02240bd8635006a067422e866d266e006c05b861106d20ad458280270aea2c2c07d86f305890ad624b833d0112653c0bd863508ba19b499b801b016e18441b4835706aa03ec1b8835d056a392a1b8c089067a653c90b435d8dda1bdc2ef4357a59e1414bf2835131990cf63b586350b7e1daa04bcd210dda025a192c07918910a661fc821f1f6d03a6074848a822f46947da8325016e0a6404691af022e0fa42468463067a1cac074860713790cf6246845f08c64cdcad487a30f561ec42ca84bf06ad045e1f48117235e0cf40a7845f0a821c7c99b928508c612f423e835780a60b3219ec72b01d226f419ac45f2bd6118c02994b5156265ca08bc45f2d22045a074c0e90731045e8d784630dc2194c26d8117133e12ac15b976b06690a661928fb5067a46a414c801b08c6666cb5b812708be46bc24485df2b52160c37f89d71cda1bdc933429986ae0a6424483970aca0e6409d90408533118c0328e8b091211ec1cb829923610d5e24691a9067b0cf422f91af08c646cc1db91a6867b010403282a5067a2b5c22c85ea867b019442a433588c649a415b87f108be494a192c06523690c16286851a8603017c37f42478a625b743f18246808f011c024960c85ef3f1c86b85c322a50506237994f2769043e02480908173050449740918c8a0244015806f125e1fd43fc930911ea02e4087895e85d70b1c62484cb099e310c00d8c4a85c71e7400e42d780be0ee2160c15d007109ae28c85a0842b1f2c10a400580c600120f6c1ed09fd068613581a083bf653c7da40bf8b6202fa0ebc1d703bd0af603197168577018c453429780c66442120c0651c4908d638882f6829701942b04005896a0012017c251005d04d6b29955a817f17042f840958e920d72030cb4b006a02fc1c88089169602fc3ed82011696161ca5d8db1057a1e6457a814b029a0524325846f08861224222858f0a7e17b4030809521da08d41d5939a817f096c02f846e806b653c01a80bf01aa065448940bf806a02fc0ca80b7329e18d4100803929520e240228065026a0a5ca5d8240852f118414b41358c6a0e6201ad94f0336653c0328201006a0cf40a6838506a2198c9e7868704b601ec0418461295217844e48b091c5210fc2fc8051111a1f7c97f844b0f7212a41698134806b653c4898065072609c413682bb0c721f6c1268201058205b406a99c9059600d40c142c1837e653c0328201054a0fc4b7a8e7d319e0fd40d984050f4258bc3318b088577653c7e4921d22aa43642ed86f5244a188c54c81748547252c8be420d82ea02220d4c4cf0e0601320cec4ef0a660a8c2ce4189864a343a08cc4cf14a263f208bc7191df21cc2078c4cf016d024e0ce81cb128502062bc858880cb018c05b807700ca0e64a5480630351019605b8077123a018c00b809300ca0204078851d0ba6214c2f18ca703123b7cc46844f09d903c603195528103024c05b8077123a018c2479553031252a40784065812602dc03b891d00c6005c032848f2aa60624040846f011a31bc08b4081923a018c00b808081e324740319553002e174c4298081967a03c423087ba80cb660c04983a9016e01dc48e8063002e04642e9800b0b6a019442985e304860aec2b5808104190aee30880630016005c32e84ef2e420f6444098a510a21a14064959b28ae4fac13e8237057636bc1aa91ae84870dac2678df280cb018c0324093875202dc03b891d00c6197404982c10232002c00185b5099e0dac0ff82430dca17a420f9921073a158c1ed87930ec60dc2121c063002e090a160c91d00c6005c160409380c6005c04982c1891e329c19a8ab11081024e03180170126090e3ab818908c20592049c0630bd20ecc20f86d50c9a024c276420d80c619f4c048abc816b02d40b241a588ae156c4c2802880b3008c02c41a3abd60b32063c305060e0064b0040a18046028201ac4d505c60b02011c063018d006e1068089034a006c0d18063149a18e40b28369004a653ca5d971932d2117412d84bb0a3a008c23d822b0d9a0874893401b8486022434781a30036020c01a82d700c6118c71240358d1e056c0ae8035023e018c0c686b9241e413c231994f318e4744a548982834b018c526868f0036069404680830b320524121802505d6042c07b86b92f9e1184137842d2a950bae0d28243004a068c129c0630d720fe40ba424395625c642308088834b52ecb8c824300c629340d1811306aa52eccb4847102ca0094347846f0c72653ca5483c304b6039c4bb80b325d206941298eb72996528a129d71b1c8506964b68df2834702241298165041a094c175880700c65324526868f00360e4c0a681a508d20d5c62980f702ea0afc0d141a585d6094c0d285c10c5e201c03194c9149a1a3c1808ef70b91069631794bb0349094e4038063299229343478083011218bc12984612e32552c2d38ab1085b) (q (ReplayFast.packedGroup 6 0x1400140c1800a0302074c00501d101fe002807e86e3001451e4145800a05121b0c0050b7902ee00280ba86bf00142da435d800a2a821abc0050b250d560028f70869b00141af433f800a15b219ec005284d0c660028568861f00142b241e5800a0792185c00507310bde0028800859b001416642e5800a131a167c005251d0b1600289c2858700142fe42bb800a122a15ac00526c50a8e002863c853b00143ed429b800a101a14bc0051bc10a4e0028d6c852300146f54283800a35da137c00518e5094e0028d86848b00146eb420f800a36ca106c005069907c6002831883bb001416141b9800a312a0d5c0051b49069e0028e0c834b001470341a3800a36520bdc005053905d6002829a82b30014148414b800a0a0a0a1c0051b3905060028d5c8263001472e4127800a363a092c0051859048e0028d5281f700146de40ed800a37fa073c0051c1d03760028e5e819b001473540c7800a36fa05ac0051bc502ce0028d968153001473740a7800a362a044d94f08dd002e24b8005016e0ee4005803b15e101a619980068037214c3ab801b00d2069a03bc30b1fa101a6002801b0eae093419a82e48037006c03491b30652486a034c00509e609ec06080b7007701dc016c6a50001006e05b90d500ee000435290d1000a436480f85150015001e00380510656005c86c891303364764a54801b1f920d8436d94f32dde022200dd057000e476401d805124360cac00b80010036014c8aa8159016d006e195801b02ba415c00391d90076014490d94a9242212cc44988d703361c249bc802d00e9006e19590d91226066c003801b23b1014600391d90336244c19590d900a2006e126801700021134803801b2cc90146195801721b2244c0cd800723b252a40348fc900a25bbc45780898c46045454c4069a95247642e291551d1a22343ef84612422479c26e80a32411014600280072952484486c832b03364f3c8ec905700ce5864a7988930356235c30185b7093e1c2431e802da3ce050c90440078112118c82b819b0656436400b8051016e001c803848d092e01a4053802d22a9006e00b82a50c462a641d1801a805b118c7e4845d23ce054c908802d0aaa4822053c005016e0cac0cd826d0c0616dc32381a3048901a600280b708c609340d58c6f07720e62003d0d91226066c7e48103000e09340d58647018e0e541d182a2800f3d6c3598837000e1fec0344089a436066c19590d9002e000404488af200e02dc00b80a6810f17cc02480870c3d029e00286a5061601fc1268053013f622c0364089800a125c05b83b90d4a002a03ac6470336244c1c98419069501b61a880c680c725cc8584037800a002a00cc2cf016d004635280b680030064000921921ae00dc82a4001a0aa17d4000861122ca435c03191d720aa184400c9665054a293c36b801100ea1c241a88f35240e01b42c28507031a06da03ad0550002018c56491d73342225c3fe82f68023018c00c80011f8e39f4008973722a501b60928123240e06fc8cf4063a1ae4154199921d0f5e293a028d055003200deca785ee8003483c002808d00a2030401b91d720aa000423080b71116223427a81a30fbe09bc0364001a0aa00dc8eb851300a2486456490d7064e53cc1968a4f236a0a948e48001240e261c0c682a11cfa0fda000c13126fa00042d48e7c80a301ec046803720aa0064028805321ae475c01d920f0a264864259889311ae0c748cf93791e5e47942d78333243a1c2490393b30e565762028d94f0be900de002905521ae0c9c8da82c10dfe17ba012c005018211042678ce280370dfc1f84019a1ae415419391b480230124564830f23ad00160448037000a05d400880a7004a02d4031853d013d004601b801b000a018c2e0801908c601ec0ad808302ba128403a81f10022033200cc037003218bc3138051329e4e9c054845d0b8202f470240a9896a159c2448578803300dc2e0802506d218d43178611016a02dc00d800502f6018c253814b0762050419f85d50bbe00641e1978306aa03ec4418e39125a1c2c4c04051816a001403180510152170401b801b090e007cb7e8025329e0da431780b5000a018c2c4822b094e0eb422e8557017a06e2054c01b000a018c05496fd059502a605a800500c601462c484a2806f137c0128063000a128431a80b502f61a7c15d855f08b60594a5c846100f6020c06e95a9235e46d47fb91a7234a44fc1aa80e7320200dc057842900a20844059888d0c0a1f748b3811f015200a206ec635016e006c0bd8d27041e132c07640b582f602d40448025006903362e585c6813f009404cc03507f1020627c81168047037408640058046001404486270c5e118c0408127007e05ec031807b01320a5c15d855f08b652e404f84850a160a4c197409f82f60014040808908c602642af845b057652e4313880512220cba04cc081000a049c01283f90102001404482bb08c605ec2af845b29720094230806700c61a7c15282bf0d0e1e9c24881571b5e045c8da860522cd0206044800502f616a41068025006a000424a82bf052e2b843364027857e5cea002c025000900662ef80990baa0cfc29381dd0e1638f450e8e38800b0ad419e8089004e189c317801b016e05ec23393a7000a05047b280990032182411580cc803312440404005804e119c19e80890c6a) (ReplayFast.packedGroup 6 0x1a0c78a9369115906ce1de81c4836313642a388cd11b214bc7ce844708e212fa090c1b1198903f607e86c1024208f20d8c0c101e210ba00ac015006d065e09d86f304fe1cf20bfc1a301660504aa6812282c7133cb1a407d88f6113c05f93d932da12fc27284e709360e6c03e97b282af0de450341518e16151c84a413d8f9e1a1406f845102ee06a44088735123e008208fc68510b6247c4a286ad044e184413a40918c2e024206dc65f023e1f3c417882d0ffa1fbc09e95d31286036c7a0413da71623b448d92f511ce22c40fe80b12d563c5461c968f0a6104e634288e711da23cc9b992f5123622244a288e50d4e1aac0b1841482670f9ccbb411f8c261a04b74411d8c821d8c3b39338820f23ac46894e1088e130425f80d90f5a08ca06bc20100b200e4a548036813b2c140228eb4813300f47da409580b2080401c94a8810b4f740f394908103030c23f403da082430c1998007218602040328067022e003429b805320820cb48d18001063a46448d980990746459c322803d016d02068618067022e2ac48208081063a3a3444687df086e118405b809d01ae17948d391911cca44fcb9286d72bb212a48d480850c520ad404a40d780d2410204ec0812186019c08b800d0a6e093405b8461086e116caf5830a813359a41ad93310f820fca040c06701010226006802d00fd013e02780b680e3003403f404f805a475201fc00d2cc9007e14782ce801b0474152804f00ca0004044803f001a026400f8029013a109403880d708c6125cc61885d0a1e02dc352803681af0a9402780650002022401f811d001a026400f8029013a2ba42ec8687084a01c4289843f111e1be456b84c51562035c083808d054a003410b83f5064e59ac86a8461163d041e3e083f881af013c044803f054a047400680990512007e00f85030b09026602782a5023a022401f8499001a056c0ae829f01ae00a40d9809902ae04740278089054a00fc24c800d02b6057414f8029013204e43a98107218e4114034811d054a27f41a3835d0a022c7204cc15b0582026437e81050265041e08e82a5011205740ad813913fa013c3a9803f001a0a7c014811f01ae06cc0c684990b8e03640338065000210dc2ec8687087e225c449881d11c604f480f8107068e1bfa083d04f20a20da405683bd20ae00dc3be831f1d460e74182903f020e2a641c08df88273013c044803f054a0474006815b02ba0a7c014811f01ae06cc0c680650002109442e80710a1e04e429480990bae260c5744139854a013c0328425023a022401f815b02ba0a7c06b81b310ba0004038850f001a00a408f818d329e06dc574809b85821bfa044c1650136653c2378089054a013c03281650136653cc6184251356161400083010b9a05fc42e80b733561a940d884f7006d026e04482a5009e04744d580650136123424b885d116608aa04dc089054a013c032800102ca52ec4d58573084a633c2948ae92952026cc6185d70d0e10fc446858502720544b1783f50c0609b41244151800200dc33084270bae093410b82e707ea4dc406482112dde0c8411690c1102a23d209cc2a5009e04744d5934d07f1026e308809b1ca208fa044c04f023a0a94044819b13562a649a696f08113013c4d582a50b5a02240b2411d854a01944a398bd013a244c09c8165023a022209cc91300ca251cc5e809d054a125402c86fe823b010c2e6820109f50266231800a809f0a941538065032e08141958099009e08141c58381059e0bec0cd4099809e0814457800125ca0a9c1528151054e0a9404c404f809e2cdc6338205115e581428880012c161cbc259888f0df204e41268053044e04740f48115072507a60008205115e4b9415382a502a3215418a96f503dd04760009605009e2cdcb058205115e1cbc152851118ce12cc44786f90272014c3ad824d25ca08240a8885502ca0c5404181ef1cfa4b8408e814d0a75054610480012c0a013c59b960b040a22bc397851118ce12cc44786f90272014c1268074809f0814457960500020aac104804f2c16006c397838b050201d4029404f8556082410288af25ca581400082a7054a179c02787332c120e2c20c82c3059e0a8c0a883ab050d013e1558463269a11742f38209040a22bc97282a7009e0dfc1c58281043a07a2027c7bb0a7e013a155c20525ca0a9c15296f503350a9e0328946840b0a941028947054e17a415e4205854a065c37f41398b4a199c09c41efa1820adc7fa41e9a1523f5c05b92e500020a9432c90c903de432c24481e90efa0cfa0d8d0cf055645ca023c1b10595008e023802282d721fc438888710222394ba08091299d043e08782dc81ff01fc1e984cf1a05009605081e3004a332c0508c0d01fe33dc06082ef074a32545098a170f9e06742d0947b077a0d9c28c86010ede573465140ff804a33dc06084cf05dd009605080c1016e009466284cf085d00961fd819d01821f0c166856f004a046c1ee948f110e21fc9b98391062603fc211949b08f664f464f8cab0d0a037c16d81470e2a1b140e9827d0d1a32d40b5875d040903fe18983dd0182523c443887d104a22241fd87c3092633ac07f834129fa10d4c4b852d09710e4647780c10eda65742a2839e8237030460384cf08610016002811a858300141604039800a00e202dc00500b50dfe00289748007)))) (q (q (ReplayFast.packedGroup 6 0x594777803d004a0ddc001405186ee00f2017c4df016e179c22e80bd329e00bc021806508c6125c24680c300a2054c0cf82bf0f2101467028405061652ec260402f88c602f4ca785e7005e0dfc0e1806505960b44ca780bd054a019422e8463000201441988e29033627242eb8b170e1e4b54069402fb29e3fbcca7802f006e11740ec805103361454051904c805f117407095eb00ca18ec000994f017a118c10581530146014471485d7005e081c185402f86620a940e1988b00da272401781c9219e14941a940e180ca18ec000874f329e02f4152845d08c601441988e291226066c2eb815309e207844e4802f01a7433c181901e817b137cca780b7001a0d7c16b845d0bce02dc006844505ca02fc9ec84fd00fe137cca7806508c60dfc089920f1f82477c90890d1229a175c01740bbaa2a221c43e882507ba16043b183411586142446d40a183362c94489409dabd60b92042c2f7028a0d547044061839e089202fcd6b1b220d246c2405d85c6034202cc6ff236d013600686ff02da001a007c17d0007000c02681fd058a003c02e805901ce00dc2bd854501da13ac2b7844701760a442d080e130c223a44768797124a4bd49ed80671b6209e40dc4059800603c4026c00f0006013412c854506d5013602e8003009a08841628121001a0dac2b784eb01760e9c22381f10d0615ec10c84130892114c040819d058e608ca2f96e7211a239c332865f0c2a072c07188b1095e657c3f7882d0ebe30ea026c00f0006017402f804d058e08843b180030ae2003c02e805910f2011410083eb2aae29f416a405983e223bc43e982306d607042ae805903b1013605b805d000608840f880bb04860bd4026405f81760dac2a2804d8ade0962007c04d0006003c1d0858924150136001805d031a02dc042809506d5003e001800d013a003c050804d08260b1c2c380d500be4002026c00f013a000c162805d001a07f40308fff010a168c47692f5009a037c67f80d5184d021626780d705d501860428003001e02740338061037206a407080bc8143003c0428067189e01864d58060813b02140018065001a00ac000809d03e202dc05d84c908f63d148f5409d810a040c05b406180ba028402c8060810b000c16280850fd20274069949b0521034e001800f010a027406998fd099e23b497a8109015a2aa2069c2c50fd202f6a4d8c42813b000c042800f013a06e405e8c26813b027402e40bd81be046204ec0591fdd0216007800d08260b1c040c18101aa161c4dd405f8af60daa007c00300be08843b688ed1236003420981f109de0b140908081293602ec1d3868317a200841b581f10c2a088433282d30eda23ac4318453031a003c1f581610aea0bc437b813b0672097419b400fa6fe1ba400781b4810323b448d88e726e607c409083cd010202ec1d3935909c65152040c4ef00ba11ec042842304b2041cc9e82d480bf13bc001805d024202dc05d84cf2936108c23d80e7052600dc029808508aa5f1406f863101da12d4119993d0355003e373935a8007382c02f8325001a346c090809d0006368c1b6800e8007020419283e300be37a405d84ef04aa0174090871d0116053405e861104c209743ab93db0dca203443185770276000a05ec1a50d0613bc12a88ad123e20441b98530813b020419283e300be37a405d84ef034a095402e8121013a4cdc993844705e206dc78a945b0c22098412f88b50eae218cbbe409d810204846d1836d011700f40b24081834a017c6f480bb064a003468d825500ba04841b48389001e13ac22392eb001206da007cda307fe09540d287c31bd2038434180bb09de2b7456c8dfd0116051c0f582351b8a003c040886d10d621a445c81d312361b0c0b9816f327e1ab43b086652a3502060a383ff034a1f0c6f486830176271cacb81af1ad60bc436481610565003e0a383ff04aa37a407081a50d0602ec9ed933f101a20246b588690d821a34145800f2b2d017e705805d013a0c940068d1b034a1f0c2b784ef00ca000c20d86f70276371443b8e01292a11ec02f84a101ea071ca75808101a61c944f7802880bb02dc02e81a7034a00dc0f881fd0a96039cbe288eb125a02ec090837b119e05440d590a701d90176090800d00ba133c209824b0c3202f41b5854b0b2e1bcc163873d01aa24ac49282210b1a07ccce483eb0eca0f2c52440bd80ba133c125837b024101760908e0906f60c9470481210c3202ec02e99391bfa1c2c07b80bd0e7d03de05d99391bfa526c700869b125206c412140bd81760174c9c8e0927fe090a02ec255017a040403c819d064a3824c2b81210c322b7456c80bb00ca00346b5800108021a1407b822700ba108c4a290a71c02215c42d88591bfa05cc422892d0e16074c13286bb0e7e14ac2ed85fb023903de05e80670242382402980f7227e653c2ff86f3048503de0908d6b017a0c9412a8e0930ae18640068d1b0176019412882291b46429c6fe8df327fe0f044949373272e09f416483bd032d02f612a81211c12186404c80bd01ee35ac0e2822700a6118cca794a904850716342929d1086251207bc15d01060c94c2b80bb293664e4af5869b01ee14e47008dfd08be095c1219091038902f670481210c323f140ef82cf1c123f040f3844308ba37cc05e93fe83cf514c12141c58e16151c0d88736836f) (q (ReplayFast.packedGroup 6 0x3641dd829508f611042748106804303e401080c10d0a0a9406f84cf006615fca8897a7132e3d440c388e70cbe02c4024806f26e61fd4bda82da8067030426780df042207e43e786850802285c658870d046208bc01188e711da4dcc438868d25ea246c16d803308a204340489650804703040f1938a804307e4060868500fa037c267894510ae216c9b9886911de204448a98fd2a22114408680210e6a1cb450b8a13196202bc058834f004602e203ec0c10f9e1a1420082ef009610cc386805f11ce4dcc362868d05b20f843b1827d07ce5b0410d40738702018c00980c10d0a03e41048eef2c620d8c9af828107ce0bc43d187c92972089c039843118062514a3f86d880e7030434281f900e60bbc65d8ce901be05c41da86d880e707e406086850afe017c473937310e22514b1583e080c7004c060868501f210046038cf70f86018c1c08eef2c620d8c14083e705e232d454e87c92c56338c439870b0d5d018e6558cf701f225ac03183e707920a0415c807d0ec633ac7b0807308f61bfc166927c80fb1c340608cf70f860c4c3428401068a1a3442c8939272e4ef413e96c11489018e7778a9e80bf0304c11884b0631017606f868527165b6c0c388e70b9e184c9b98871004f043c9cb401381b602540098d6b0176009c09980928027035c00980b31b21004e009837901c2035c05380d1140d004e03183790816067407087d1001a0fec01383c714e229b4615818507aa220c443887f1102218c40889251b261bb450c8d8900be004c02e8d751c6a60cc12380af016203f419d405d88160f1c06b802700ba024a02fc40b078e035c0708027012613346ba805d80fa017a009c1cb0dda0de40c28881124a220c43183d50fa206ec02e81770cbe19943098191031e4ef419d875f0025018e06b80630166364a031c0d70816009c0498063078e02346d8805f80be0322070c0d70166049a06dc0b301af009c4f4809281773bbc00680b301ae340a059c0b30175035e013809301ae539c3df80f91b260f1c61581f501c5035e06b8d5f0166356a06bcd61028211d46ad84cf1dde355c1eb947b0af6032205dc0631b3102ce05d80a700c635c405980d102ad02ee03180bb01f230c40138093026635841c59631077a5eb406440bb80c6003468440a7879e018e03180a7001a0f4a053c06305fe035c1e680a714ce221c47780ba81af029c3e28027012603e41ef813301c611d2053c1f903fe0f7c07c83cc80c7018c05380db01f2035a06dc0a70346018c01380931ade035c1eb81f729b9035e0068d06814f036c03180d701c2133c0fe802701260da4376975b014e359c0468db0814f1bb426781fd0f8a0fec7618a07129e06ec02e887f0ef61cb405340e1804e024c1498411011a36c412940db804e024c1c580d7804e3b7404940bb94d20322031c06301e20492053c6a10d19018e06b80bb052620a405380628177035ccae8d6f099e296c2bf8a5703fa0f8c37693e502f202ec332875f01b606646b1847b0dfe4ada06bc0f10afe07f40d186ed004e024c252808d04a608541b7934d024502ee14981631ad1018e2678062804f09340134095801a340a031c4cb0505009e04980bb00ce009c7c28095012600bc1a1934d1f0d009e06b80951dde0824049838101c2039c013806300a602860f283810141018e1d481d7025e1aa2013c093012a3bbc1c080e101da024c04a8eef0702039c06b80bb00ce03d401383e701c203e41d48001001a00bc0f2930d060e17fc0b48a33081203ac18f86ed00c503d604980951dde0e04070820901da07949868f53063617fa076c05300163e1a073c5b9059e205a071c41b019102ee06b809501c60fb41f380bb0126082477780e701d60dec7da838101c205fc7e486190dda3f146aa8d6103ca0bcc7a98fb281d7068c17f8821185d039e04a8777012a3bbc049838101c2594c05081e500a5038e04a80931dde58c41c0891301c3653c08888168177038404a83e7012a024c05d8d9114660dec1c0809881c302547778095024e024c6c8861901f258c46158d9307c61bb48e3994f2395035e00680ff016d03462a580c881773bbc04ac0c9012a000c1e381fb01a202ec3e8809306ee1054441886901ae0e246a880e100a600bcca794a881c3089cbc8962309d6361206bc0a3007a13ca04ac0d10176000c04980d706ee02541ef8f2d32f21514264830d0ade0eba06bc0f10175034605d80030126032406880d701e20bfa06bc1ff0c320df42a5858d140e0f3a068c0c9000602ec3e88093078e36440fd861906fa3b0cb6e88831aea24b41e08d85017f113c05f93d92afa053c38380eb01a21b94a5440bb8006024c0a5812703f602ec0d19353110e23bc0648a69016502ee093814b000602dc26582830176035c09240bb8166029e064857f07ba4f340a581fb01761514053835904a5034e69e80528127327c6518093000610ec06084cf01c2034c4148bf9001e020464e894e8127032421d80c1099e07f43e780e317f215f42d088e926da23ac46580d30b3e04ec64b809307920f9c05680b1015e0a042a586f331fe148428f8617086e10f426b824119461bfc64c859107c607340d682e881c703e406940e1819210ec06084cf1dde000c0708bf9194615eca3d83c5008a325a070c43b0182133c4148ca281a7003463f40a38c76) (ReplayFast.packedGroup 6 0x1a403b80b6803f0034004966500ca00042ed800d00121a1c1128837112a008c00f994f011a013c060401f801a0024b32801e80471a1c58494a9087d007e0338117064e4112004c009049a00cc0288002801300ac011824d002e00e4101803d00a60024ca7801f016e52a4185959b1622066a01ec023007a00e4019815d02b60934c8580570c1601140cd804103da012e2108a2f2aae0444a5a4045802e027a020c01705a2066c1f9889f075604dc1a38110807b015c1268039040600ccae2804d05be171c1f780a5062d00e60ae8369049a00cc001800d0056008c033815500fe011430e96d511062114004822704ce18441fc8017000246e40958ff8801309340198003001a01fc1b4815d008a1874b6a8883108a00ac03380530012653c13380b7161201a407984611692411a019c209049a019c777803304ba002402d8098806700f42308eef049a00ac05b8039067a00ca01eceef00a600f41c08af102225cfa01eceef00ce026419486ff243500e602f87768057010410480390096093401580b700aa0e0420c834b2e7e120c2dd95310079015621b824d016e019c08b837b066a0aea020c24d000600bc0208053296a0934017805300ce0ddc04c815d05820162020c02f00a6008c0328041009602dc22f95eb00aa01ec165828d05be0a2c23c810b07e5015600682e4809701041268065004601540158057055a02dc025824d00060b4430e404b88be019402586f10269012e00682d1013900ae01780528047008c0338099049a00ac029804b054201360ae805d008b0134aab8045032a0cba025c24d0046019c04c802b00a6089c0ad804b250a0e2437f811480bf057402eceef00b70e04b9f8059822201d2025c0230056014c033809902ba005c02583bd0592202c02c83168097019c04c805b0016012c489405b8136057400b804b059237bc02cc1a10dae0b7c394404b857e3a0c2324049881a5b5402d402b849a008c033809902ba01ec0178461329e02dca54802a807b0d5ccc5402b805e653c015807500673fbc7148b09033627245a48153095203a2015d94f1fde1cac3149557033609240df89c91c5201a42c5904c804709341b483770eee000a002c021123a001400980c100060a043e88023001e00ac0198a07145a575c67b888104fa020449282c919b606cc6754033862653c4040838c8057003c100891d0502000c060825b02be019c041803d0962171c06c802b0626152c1cf402b8fa2575ca5e8322804701240028281002600ac2a5839f033a030400187d1099e04f409c8022805700140ce8049004224740008281000603040068013062633dc5008a05180e0f7401982cd00560d6423b40498042247400680c11c5a00bcc58403381be1f4448199250e6a173c30995d70bba64ec024816a805702dc18c800101821a9416682810006133c015834919c500ae00180c5333a02fa010c00500e20034009802b004202346d8820113d206240198d21083a351c6a68d3b0a92281a019cdb10066104c312840f08220be2019c0851b6200cc1eb804a806701e42678032809736c4c92888301ca24b46a28d3502a234b2019c0791a3e07f404b4021800a00ac0468071001a004c05585d10532087c1fc8033009628ac2098a270042346a025c01300e21a14006951510fe4dcc03280010cca0164025894480b3019431287f7105246e405e92dc80971bd48624033800a087c0028071001a10746908d4708d65372015c071001a004c00184d103f63254065964f01ca323a002c013000a4b44060800d191e27744f084d11dde0a0464a87ff0d0a265c02e8f50804315fc01583d1004100ae26787cf01be10042bf95110042061c4a188e702e202c405780fd1261009e2a585450261008634280df132e061c7a8938b0cbe00ac473937305ba0b6c02493b12ee201ba002c01301f200847778133094a02349a680050bee037c0138685006631dc72d8dbb1cda377c0fa805e80673bbc099808d269a17dca7387bf094a03e40198ddd1b7231d472c876502e207d456940339dde04cc046934d0bee539c3df838b01f21bb454981f50066366c1b780588067106caa68daa804f0dc40664005811a4d3425281331dde03e400281f9004e00cc06f804b015202d406e80c700bf05c4179836f0f11012e0fc804b052e04c407d81710326051c0ed8878809715fc0fc86ed009609140a1836f0429012e376954d0dd21524107403382f605d40ac954d0535009e07c8eef0266082400281f9011a4d34a7387bf32ee12941c58065004e088c019802d00960ff420d837480973bbc046934d32ee088c25281330dda12dc94c854e806707e4bd383fd07ca100c1b79894804f07e420080df099e047c4778811271611440c88167027e074a002c08d269a539c3df9977094a0e2c0028033099e009c08f8c7d18d623bc36c403384460aa4157954d0561009ea7387bf094a0e2c267811f11de4e2cc7e857b06c9008607c82a50026030403187cf00e60084218811b181a26944d08bfb03fa3bbc140802717fa0f9c0f1826a804f1c340fe868501be1f3c20087650d8a0d1436486d10d6e202442c86170c2621ec228802702190086039806300263bbc0fc80c10f9e1a1407c820908020a0401082ef009610cc386805f11ce4dcc362868d07c21d8c1f3821b2d82062c13e82db2dd6))) (q (ReplayFast.packedGroup 5 0x2c0468db1070a09dc14e8201123a0a94325815f0856033c31694bb011e01bca088069029200e437f84a9002267ec7d0806b01dd002e0458009040224740af825b0106056c085825b0402000402d80b70d4a030402980d50c160b2c022804b00e90026009808d04ee3164236806f016e0054005848d118e0174004830a802b24740384013833a0e4c001803d00562474164827d0002016c02180b700aa0d34352801907aa21fc009830f03ba09bc9b990a7004e0052015c91d054a0afc1f983950002016c05b803f0b9e1a9432296b50182242498493a3050a00ac2468072807b000c48e82a50c560ef4000805b007a012405b80550d4a220c060884500a6089c027806b020612a40bd820d0a960c2a009c129002500561698014800b0b4c002402185a60082039c2d301a5011e169804680e337ec009406f85a6145a034ce9d002500260048cd680c7566c0094061abd6004a02fc2ed00250176261801280b7002486a4059801209a202bc009218d015600490d0809f0024131404d8012407a021c009218901060048fa8807f0024858403d80123f5a01dc009215100ce00490c880570024865401f846e004a00dc009219d00661df83d506c1002603280088023084c7b586a51ee500260158011003e653c00d800900661ea412f812c802300640608001002200ca00cc009003209ec126802f007e006c8ca83112349006600c80338036066cca78a8a8033006430880328033006400b8089016d006600f88c70012184413b801b0032010c061803b047200a49d384728077002430885b28033007c004861104ee005c165801904760b840ea86fe8033002400f803b063a3e8c00b800100323f4201dc00900363ecc00680090c22006c37f872b070e07448cb401f8336006e01d801f005e00f47778105003500f600f87af007600f448984170832003400f802f00120cc4578933d106e0e043fd834b0b86272201ec03b003e00bc0048a3a8077007c3d7801f007a007c01d87af122500ee00f87af003e00bc00d803b001a007c017800906622bc4034830904be18344e48281008a065201ec02f001500ee00f87af1226007c01787af0016007c017800904f609dc1a88017049a00347cd806110624c2401d801f005e002413d827706a2005cc45818305960b7c01c403b87e200ec1ca800100d240f47988fd080770e8c4b8403987e6080426a401f803e00acca78033801211ba015c00902c9007e004832b001a2c24b32824d003e4de4233401f803e01a49b8401f8662002600f802b00121ebc0178a8b016e00ec019402b803e00bc005802a80670234060402b80ca00bc004800115e2) (q (ReplayFast.packedGroup 4 0x28c37f4009865600160028eef000200141c5994f01410016000994f00121184002838913b6066c02a804d000e00cc4e481bf0606006a002c001001200d4ca7802f295202dc0ce82710006118403383690c220014030830a800b00141a68883108a0162004c009006a0002004c91d000200bcca78009049a09b4005c67500ae01047a4803a80130004ca7891306d2002400183bd0092221448d888310d20004395994f005e247433a94a900aa001c02680570082066c0118321037a224cacb88d70aa21f4c1c486110dbe093c33f80370a860e0a004c001329e244c000994f005e52a448e8675072605340ce81e5059e000c1b4819b000e0454323834d00ae01040188009110e011c40880ad01865d041f98ef706ae0bf4256802880130da40018063329e00bc30894a92976017c33f803706160072000c0090eee0002004c0010716002400097ab1225002600083e7071e1bfc003819b2fca01b40294001801227a4001800102ca0144012400180120e241b489e900062474000872b00b6013402a85cf0016019c160868700ae144c21f8893111e235c37c8551269e220c422800f00a64bec01d400f844e4bac02793b70065002e004891d0002016c2e7804d071227a439580412ab2016c02980870075002600483692fda003a004c08b0012) (ReplayFast.packedGroup 3 0x24006800100063bbc0078005002a186400380128013000c0788001000600340028eef0016002430c8011000f1bb4003833d00b5001696880008007003401140018002003400e808b000a00d400180250036010a002c001001a008c00e808b002e006402d4001849a0004046800500ca016c0068023003300b405b4001801a093404684e1011609cc00c8001003d0016136800480030004010402580021872011c00100fd007600080ca803700041fc40198002343a00ac00109a1004e000841c802300046a3400f8002103a005c001191d00260008d44800b653c0178017001500060048001000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37529 : (runProg 6 (evenMask 217) (s37529,get4 s37529 0) p37529).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit033355.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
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
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z792 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z831 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z857 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z923 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1238 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1292 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1295 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1298 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1301 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1304 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1307 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1357 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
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
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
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
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2087 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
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
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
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
  have Z2374 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 45 1 [44, 37, 13] (by decide))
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
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.pinC 48 0 (by decide))
  have Z2508 := (m.pinC 48 1 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50] (by decide))
  have Z2510 := (m.upC 48 0 [49, 52] (by decide))
  have Z2514 := (m.upC 48 0 [50, 52] (by decide))
  have Z2515 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2608 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2609 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2705 := (m.upC 52 0 [53, 48, 60] (by decide))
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
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2917 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2926 := (m.upC 56 0 [58, 48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2979 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2980 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2983 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2986 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3014 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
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
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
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
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3261 := (m.upC 62 1 [54, 30] (by decide))
  have Z3262 := (m.upC 62 1 [46, 30] (by decide))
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
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [7] [16, 32] 1 0 (by decide))
  have Z3907 := (m.poolC true [19] [16, 32] 1 0 (by decide))
  have Z3911 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3927 := (m.poolC true [28] [16, 32] 1 0 (by decide))
  have Z3931 := (m.poolC true [31] [16, 32] 1 0 (by decide))
  have Z3943 := (m.poolC true [38] [16, 32] 1 0 (by decide))
  have Z3959 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3971 := (m.poolC true [61] [16, 32] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4005 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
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
  have Z4042 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 19] [16] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4123 := (m.poolC true [13, 19] [32] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4125 := (m.poolC true [13, 21] [16] 0 0 (by decide))
  have Z4126 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4127 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4128 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4189 := (m.poolC true [19, 21] [16] 0 0 (by decide))
  have Z4190 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4191 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4237 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4238 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4245 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4246 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4249 := (m.poolC true [19, 61] [16] 0 0 (by decide))
  have Z4250 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4252 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4269 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4270 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4292 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4298 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [22, 31] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [22, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4344 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [22, 47] [16] 0 0 (by decide))
  have Z4354 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [22, 47] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4360 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4482 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 44] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 44] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4624 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [41, 44] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [42, 47] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4682 := (m.poolC true [42, 55] [16] 1 0 (by decide))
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
  have Z4724 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 19, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 44, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 44, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 38, 42] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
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
  have Z5261 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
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
  have Z5316 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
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
  have Z5411 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [22, 31, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [22, 31, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [22, 42, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [22, 44, 47] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [31, 44, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 47] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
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
  have Z5850 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 47, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 47, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 23] [30] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [46] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [30] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 17] [30] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 23] [30] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 24] [30] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 40] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 43] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 17] [30] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 20] [30] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 23] [30] 1 0 (by decide))
  have Z6115 := (m.poolC false [9, 23] [46] 0 0 (by decide))
  have Z6116 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 24] [30] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 24] [46] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 27] [30] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 29] [30] 1 0 (by decide))
  have Z6127 := (m.poolC false [9, 29] [46] 0 0 (by decide))
  have Z6130 := (m.poolC false [9, 33] [30] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 34] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 36] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 40] [46] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 43] [30] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 45] [30] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 51] [30] 1 0 (by decide))
  have Z6163 := (m.poolC false [9, 53] [46] 0 0 (by decide))
  have Z6166 := (m.poolC false [9, 57] [30] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 57] [46] 0 1 (by decide))
  have Z6172 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [17, 20] [30] 1 0 (by decide))
  have Z6178 := (m.poolC false [17, 23] [30] 1 0 (by decide))
  have Z6179 := (m.poolC false [17, 23] [46] 0 0 (by decide))
  have Z6180 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6190 := (m.poolC false [17, 29] [30] 1 0 (by decide))
  have Z6192 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [17, 33] [30] 1 0 (by decide))
  have Z6196 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6200 := (m.poolC false [17, 34] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [17, 36] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6212 := (m.poolC false [17, 40] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [17, 43] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [17, 45] [30] 1 0 (by decide))
  have Z6220 := (m.poolC false [17, 45] [46] 0 1 (by decide))
  have Z6226 := (m.poolC false [17, 53] [30] 1 0 (by decide))
  have Z6228 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [17, 57] [30] 1 0 (by decide))
  have Z6232 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6238 := (m.poolC false [18, 23] [30] 1 0 (by decide))
  have Z6240 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [18, 34] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [18, 43] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [20, 23] [30] 1 0 (by decide))
  have Z6298 := (m.poolC false [20, 24] [30] 1 0 (by decide))
  have Z6300 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [20, 36] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [23, 24] [30] 1 0 (by decide))
  have Z6352 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [23, 27] [30] 1 0 (by decide))
  have Z6358 := (m.poolC false [23, 29] [30] 1 0 (by decide))
  have Z6359 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6360 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [23, 33] [30] 1 0 (by decide))
  have Z6364 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [23, 34] [30] 1 0 (by decide))
  have Z6368 := (m.poolC false [23, 34] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [23, 36] [30] 1 0 (by decide))
  have Z6374 := (m.poolC false [23, 39] [30] 1 0 (by decide))
  have Z6375 := (m.poolC false [23, 39] [46] 0 0 (by decide))
  have Z6376 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [23, 40] [30] 1 0 (by decide))
  have Z6382 := (m.poolC false [23, 43] [30] 1 0 (by decide))
  have Z6384 := (m.poolC false [23, 43] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [23, 45] [46] 0 1 (by decide))
  have Z6389 := (m.poolC false [23, 51] [30] 0 0 (by decide))
  have Z6390 := (m.poolC false [23, 51] [30] 1 0 (by decide))
  have Z6391 := (m.poolC false [23, 51] [46] 0 0 (by decide))
  have Z6392 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6395 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6398 := (m.poolC false [23, 57] [30] 1 0 (by decide))
  have Z6399 := (m.poolC false [23, 57] [46] 0 0 (by decide))
  have Z6400 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [24, 27] [30] 1 0 (by decide))
  have Z6406 := (m.poolC false [24, 29] [30] 1 0 (by decide))
  have Z6410 := (m.poolC false [24, 33] [30] 1 0 (by decide))
  have Z6412 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [24, 34] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [24, 36] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [24, 39] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [24, 40] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [24, 43] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [24, 45] [30] 1 0 (by decide))
  have Z6436 := (m.poolC false [24, 45] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [24, 51] [30] 1 0 (by decide))
  have Z6439 := (m.poolC false [24, 51] [46] 0 0 (by decide))
  have Z6442 := (m.poolC false [24, 53] [30] 1 0 (by decide))
  have Z6443 := (m.poolC false [24, 53] [46] 0 0 (by decide))
  have Z6444 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [24, 57] [30] 1 0 (by decide))
  have Z6448 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [27, 34] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [27, 40] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [27, 43] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [27, 57] [30] 1 0 (by decide))
  have Z6492 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6516 := (m.poolC false [29, 43] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 40] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 43] [46] 0 1 (by decide))
  have Z6563 := (m.poolC false [33, 53] [46] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 53] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 39] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [36, 40] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 43] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 45] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 53] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [39, 40] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [39, 43] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [39, 45] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [39, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [40, 43] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [40, 45] [46] 0 1 (by decide))
  have Z6667 := (m.poolC false [40, 53] [46] 0 0 (by decide))
  have Z6668 := (m.poolC false [40, 53] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [40, 57] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [43, 45] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [43, 53] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [43, 57] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [45, 53] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [45, 57] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 43, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 45, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 23, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 24, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 29, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 40, 43] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 40, 45] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 43, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 45, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [17, 23, 40] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [17, 24, 43] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [17, 24, 45] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [17, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [17, 40, 43] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [17, 40, 45] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [17, 43, 45] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [17, 43, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [17, 43, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [17, 45, 57] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [18, 23, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [18, 23, 45] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [18, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [20, 23, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [20, 43, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [20, 45, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [23, 24, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [23, 24, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [23, 24, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [23, 27, 40] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [23, 27, 45] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [23, 29, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [23, 29, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [23, 29, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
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
  have Z7541 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [23, 36, 45] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [23, 36, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [23, 36, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [23, 39, 40] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7567 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [24, 27, 43] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [24, 29, 43] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [24, 29, 45] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [24, 33, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [24, 43, 45] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [24, 43, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [24, 43, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [24, 45, 57] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [27, 29, 45] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [27, 34, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [27, 36, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [27, 40, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [27, 43, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [27, 43, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [27, 45, 57] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [29, 36, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 36, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 40, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 40, 45] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 40, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 43, 57] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 45, 57] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 40, 43] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 40, 45] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 43, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 45, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 45, 57] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 39, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 40, 43] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 43, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 45, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 39, 40] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 43, 57] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [39, 43, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [39, 45, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [40, 43, 45] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [40, 43, 53] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [40, 43, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [40, 45, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [40, 45, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [43, 45, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [45, 51, 57] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h24 h26 h74 h76 h82 h88 h90 h100 h102 h104 h106 h108 h112 h126
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u12 := (R u76 Z565 76)
  have u15 := Z724
  have u79 := Z725
  have u36 := (R u100 Z1818 100)
  have u38 := (R u102 Z1924 102)
  have u49 := Z2507
  have u113 := Z2508
  have u63 := Z3230
  have u127 := Z3231
  have good : Claims4 f s37529 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3373,(R (R Z6955 u24 24) u88 88),(R u1 Z3 1)⟩,⟨(R u79 (R u76 Z785 76) 79),(R Z4237 u112 112),(R (R (R Z7552 u24 24) u88 88) u108 108),(R u79 (R u76 Z785 76) 79)⟩,⟨(R u63 (R u15 Z1573 15) 63),(R Z5066 u106 106),(R u63 (R u15 Z1573 15) 63),(R u63 (R u15 Z1573 15) 63)⟩,⟨(R u113 Z2623 113),(R Z5743 u112 112),(R u113 Z2623 113),(R u113 Z2623 113)⟩⟩,⟨⟨(R u76 Z181 76),Z3615,(R (R Z7132 u74 74) u108 108),(R u76 Z181 76)⟩,⟨Z1037,Z4424,Z7719,Z1037⟩,⟨(R u102 Z1905 102),Z5195,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u63 Z2811 63),Z6050,(R u63 Z2811 63),(R u63 Z2811 63)⟩⟩,⟨⟨Z360,Z3793,(R (R Z7243 u82 82) u108 108),Z360⟩,⟨Z1277,(R Z4646 u126 126),Z1277,Z1277⟩,⟨Z2142,(R Z5320 u106 106),Z2142,Z2142⟩,⟨(R (R Z3015 u90 90) u106 106),(R (R Z6358 u24 24) u88 88),(R (R Z3015 u90 90) u106 106),(R (R Z3015 u90 90) u106 106)⟩⟩,⟨⟨(R u79 Z648 79),Z4018,Z7423,(R u79 Z648 79)⟩,⟨(R u76 Z1426 76),Z4788,(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2367,(R Z5492 u106 106),Z2367,Z2367⟩,⟨Z3198,(R Z6640 u104 104),Z3198,Z3198⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3452,(R (R Z7040 u74 74) u82 82),(R u65 Z29 65)⟩,⟨(R u26 Z881 26),Z4264,(R Z7571 u104 104),(R u26 Z881 26)⟩,⟨(R Z1656 u88 88),Z5085,(R Z1656 u88 88),(R Z1656 u88 88)⟩,⟨(R Z2672 u36 36),(R Z5824 u112 112),(R Z2672 u36 36),(R Z2672 u36 36)⟩⟩,⟨⟨(R u65 Z232 65),Z3649,(R Z7169 u74 74),(R u65 Z232 65)⟩,⟨Z1074,(R Z4466 u126 126),Z7763,Z1074⟩,⟨(R (R u102 Z1973 102) u104 104),Z5220,(R (R u102 Z1973 102) u104 104),(R (R u102 Z1973 102) u104 104)⟩,⟨Z2860,(R Z6127 u74 74),Z2860,Z2860⟩⟩,⟨⟨(R u1 Z408 1),Z3832,(R (R Z7278 u82 82) u108 108),(R u1 Z408 1)⟩,⟨(R u26 Z1298 26),Z4682,(R u26 Z1298 26),(R u26 Z1298 26)⟩,⟨Z2162,(R Z5372 u126 126),Z2162,Z2162⟩,⟨(R u127 Z3057 127),(R (R Z6390 u24 24) u88 88),(R u127 Z3057 127),(R u127 Z3057 127)⟩⟩,⟨⟨Z695,Z4121,(R (R Z7500 u24 24) u88 88),Z695⟩,⟨Z1471,(R Z4812 u126 126),Z1471,Z1471⟩,⟨Z2478,(R Z5601 u106 106),Z2478,Z2478⟩,⟨(R u127 Z3248 127),(R (R Z6731 u74 74) u82 82),(R u127 Z3248 127),(R u127 Z3248 127)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3506,(R (R (R Z7083 u24 24) u74 74) u88 88),(R u65 Z65 65)⟩,⟨Z961,(R Z4300 u112 112),(R Z7626 u108 108),Z961⟩,⟨(R Z1737 u38 38),(R Z5137 u126 126),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u49 Z2705 49),(R Z5844 u106 106),(R u49 Z2705 49),(R u49 Z2705 49)⟩⟩,⟨⟨(R u102 Z282 102),Z3691,(R (R (R Z7202 u24 24) u82 82) u88 88),(R u102 Z282 102)⟩,⟨Z1111,Z4506,(R Z7829 u104 104),Z1111⟩,⟨(R Z2025 u104 104),Z5262,(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z2912,(R Z6184 u82 82),Z2912,Z2912⟩⟩,⟨⟨(R u15 Z524 15),Z3878,(R (R Z7309 u24 24) u88 88),(R u15 Z524 15)⟩,⟨Z1355,(R (R Z4720 u112 112) u126 126),Z1355,Z1355⟩,⟨(R Z2240 u108 108),(R Z5411 u126 126),(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3097,Z6434,Z3097,Z3097⟩⟩,⟨⟨(R u15 Z726 15),Z4160,(R (R Z7516 u24 24) u88 88),(R u15 Z726 15)⟩,⟨Z1502,Z4851,Z1502,Z1502⟩,⟨(R u113 Z2534 113),(R Z5656 u106 106),(R u113 Z2534 113),(R u113 Z2534 113)⟩,⟨(R u63 Z3265 63),(R (R (R Z6801 u24 24) u88 88) u108 108),(R u63 Z3265 63),(R u63 Z3265 63)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3564,(R Z7101 u74 74),(R u65 Z129 65)⟩,⟨Z990,(R Z4342 u106 106),Z7677,Z990⟩,⟨(R u100 Z1854 100),(R Z5176 u106 106),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2757,(R Z5863 u112 112),Z2757,Z2757⟩⟩,⟨⟨(R u15 Z309 15),Z3742,(R Z7218 u82 82),(R u15 Z309 15)⟩,⟨Z1168,Z4542,Z1168,Z1168⟩,⟨Z2108,(R (R Z5297 u106 106) u126 126),Z2108,Z2108⟩,⟨(R u113 Z2958 113),(R (R Z6238 u24 24) u88 88),(R u113 Z2958 113),(R u113 Z2958 113)⟩⟩,⟨⟨(R (R u76 (R Z613 u74 74) 76) u108 108),(R Z3971 u126 126),Z7352,(R (R u76 (R Z613 u74 74) 76) u108 108)⟩,⟨Z1389,Z4766,Z1389,Z1389⟩,⟨Z2326,(R Z5453 u126 126),Z2326,Z2326⟩,⟨(R u63 Z3126 63),(R Z6516 u108 108),(R u63 Z3126 63),(R u63 Z3126 63)⟩⟩,⟨⟨(R u79 Z748 79),Z4191,(R (R Z7535 u24 24) u88 88),(R u79 Z748 79)⟩,⟨(R u26 Z1518 26),(R (R Z4888 u106 106) u126 126),(R u26 Z1518 26),(R u26 Z1518 26)⟩,⟨(R u49 Z2551 49),Z5705,(R u49 Z2551 49),(R u49 Z2551 49)⟩,⟨Z3319,(R Z6913 u82 82),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3392,Z6971,(R u1 Z12 1)⟩,⟨(R u79 (R u76 Z790 76) 79),Z4242,(R (R Z7556 u24 24) u88 88),(R u79 (R u76 Z790 76) 79)⟩,⟨(R u127 (R u79 Z1599 79) 127),Z5070,(R u127 (R u79 Z1599 79) 127),(R u127 (R u79 Z1599 79) 127)⟩,⟨(R u113 Z2634 113),(R Z5748 u112 112),(R u113 Z2634 113),(R u113 Z2634 113)⟩⟩,⟨⟨(R u100 (R u76 Z185 76) 100),Z3619,(R (R Z7140 u74 74) u108 108),(R u100 (R u76 Z185 76) 100)⟩,⟨Z1048,(R Z4442 u106 106),Z7727,Z1048⟩,⟨(R u102 Z1955 102),(R Z5201 u106 106),(R u102 Z1955 102),(R u102 Z1955 102)⟩,⟨(R u63 Z2826 63),(R Z6084 u108 108),(R u63 Z2826 63),(R u63 Z2826 63)⟩⟩,⟨⟨(R Z376 u24 24),Z3810,(R (R Z7252 u82 82) u108 108),(R Z376 u24 24)⟩,⟨(R Z1285 u90 90),(R Z4656 u106 106),(R Z1285 u90 90),(R Z1285 u90 90)⟩,⟨Z2146,(R Z5326 u126 126),Z2146,Z2146⟩,⟨(R u63 Z3019 63),(R (R Z6364 u24 24) u88 88),(R u63 Z3019 63),(R u63 Z3019 63)⟩⟩,⟨⟨(R u79 Z659 79),Z4026,Z7443,(R u79 Z659 79)⟩,⟨(R u76 Z1430 76),(R Z4795 u112 112),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R (R (R Z2397 u106 106) u112 112) u126 126),(R Z5499 u112 112),(R (R (R Z2397 u106 106) u112 112) u126 126),(R (R (R Z2397 u106 106) u112 112) u126 126)⟩,⟨Z3202,Z6667,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3460,(R (R (R Z7046 u74 74) u82 82) u104 104),(R u65 Z34 65)⟩,⟨Z922,Z4270,(R Z7581 u104 104),Z922⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z5095 u106 106),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u100 Z2681 100),Z5829,(R u100 Z2681 100),(R u100 Z2681 100)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R (R (R Z7174 u24 24) u82 82) u88 88),(R u65 Z239 65)⟩,⟨Z1082,Z4482,Z7768,Z1082⟩,⟨Z1977,(R Z5240 u106 106),Z1977,Z1977⟩,⟨(R Z2882 u24 24),(R Z6148 u74 74),(R Z2882 u24 24),(R Z2882 u24 24)⟩⟩,⟨⟨(R u65 Z446 65),Z3858,(R (R Z7284 u82 82) u108 108),(R u65 Z446 65)⟩,⟨(R u26 Z1303 26),(R Z4694 u112 112),(R u26 Z1303 26),(R u26 Z1303 26)⟩,⟨Z2197,(R Z5397 u106 106),Z2197,Z2197⟩,⟨Z3068,(R (R Z6398 u24 24) u88 88),Z3068,Z3068⟩⟩,⟨⟨Z706,Z4125,(R (R Z7504 u24 24) u88 88),Z706⟩,⟨Z1481,Z4832,Z1481,Z1481⟩,⟨(R u49 Z2514 49),Z5630,(R u49 Z2514 49),(R u49 Z2514 49)⟩,⟨(R u127 Z3252 127),(R (R (R Z6750 u24 24) u82 82) u88 88),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3517,(R (R (R Z7087 u24 24) u74 74) u88 88),(R u1 Z91 1)⟩,⟨Z967,Z4308,(R Z7636 u104 104),Z967⟩,⟨(R Z1786 u36 36),(R Z5144 u112 112),(R Z1786 u36 36),(R Z1786 u36 36)⟩,⟨(R u113 Z2727 113),(R (R Z5848 u106 106) u112 112),(R u113 Z2727 113),(R u113 Z2727 113)⟩⟩,⟨⟨Z287,Z3708,(R (R (R Z7206 u24 24) u82 82) u88 88),Z287⟩,⟨(R (R Z1124 u82 82) u88 88),Z4522,(R Z7836 u108 108),(R (R Z1124 u82 82) u88 88)⟩,⟨Z2038,Z5266,Z2038,Z2038⟩,⟨(R u49 Z2927 49),(R Z6196 u82 82),(R u49 Z2927 49),(R u49 Z2927 49)⟩⟩,⟨⟨(R u79 (R u76 Z539 76) 79),Z3882,(R (R (R Z7313 u24 24) u88 88) u104 104),(R u79 (R u76 Z539 76) 79)⟩,⟨Z1362,(R Z4730 u126 126),Z1362,Z1362⟩,⟨Z2248,Z5415,Z2248,Z2248⟩,⟨Z3108,Z6442,Z3108,Z3108⟩⟩,⟨⟨(R u15 Z731 15),Z4170,(R (R Z7520 u24 24) u88 88),(R u15 Z731 15)⟩,⟨(R u26 Z1506 26),(R Z4855 u112 112),(R u26 Z1506 26),(R u26 Z1506 26)⟩,⟨(R u113 Z2538 113),Z5661,(R u113 Z2538 113),(R u113 Z2538 113)⟩,⟨(R u63 Z3269 63),(R (R Z6805 u24 24) u88 88),(R u63 Z3269 63),(R u63 Z3269 63)⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3575,(R Z7106 u74 74),(R Z162 u12 12)⟩,⟨(R Z996 u24 24),Z4350,Z7686,(R Z996 u24 24)⟩,⟨(R (R u100 Z1867 100) u104 104),Z5181,(R (R u100 Z1867 100) u104 104),(R (R u100 Z1867 100) u104 104)⟩,⟨Z2771,(R Z5869 u112 112),Z2771,Z2771⟩⟩,⟨⟨(R u79 Z331 79),Z3759,(R Z7223 u82 82),(R u79 Z331 79)⟩,⟨(R Z1177 u88 88),(R Z4550 u126 126),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨Z2125,(R Z5302 u126 126),Z2125,Z2125⟩,⟨(R u26 Z2972 26),Z6256,(R u26 Z2972 26),(R u26 Z2972 26)⟩⟩,⟨⟨(R (R u76 (R Z617 u74 74) 76) u108 108),Z3984,(R (R Z7400 u24 24) u88 88),(R (R u76 (R Z617 u74 74) 76) u108 108)⟩,⟨Z1394,Z4771,Z1394,Z1394⟩,⟨Z2345,Z5459,Z2345,Z2345⟩,⟨(R u63 Z3137 63),Z6563,(R u63 Z3137 63),(R u63 Z3137 63)⟩⟩,⟨⟨(R u79 Z752 79),Z4204,(R (R (R Z7539 u24 24) u88 88) u104 104),(R u79 Z752 79)⟩,⟨Z1529,(R Z4897 u126 126),Z1529,Z1529⟩,⟨(R u113 Z2572 113),(R Z5728 u112 112),(R u113 Z2572 113),(R u113 Z2572 113)⟩,⟨Z3323,(R (R Z6932 u24 24) u88 88),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3397,Z6989,(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z827 1) 49),Z4247,(R (R (R Z7560 u24 24) u88 88) u108 108),(R u49 (R u1 Z827 1) 49)⟩,⟨Z1629,Z5075,Z1629,Z1629⟩,⟨Z2647,(R Z5752 u126 126),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z200 1),Z3635,(R (R Z7158 u74 74) u108 108),(R u1 Z200 1)⟩,⟨Z1057,Z4450,(R Z7741 u104 104),Z1057⟩,⟨(R u102 Z1959 102),Z5205,(R u102 Z1959 102),(R u102 Z1959 102)⟩,⟨(R u127 Z2841 127),(R Z6110 u74 74),(R u127 Z2841 127),(R u127 Z2841 127)⟩⟩,⟨⟨Z380,Z3817,(R Z7256 u82 82),Z380⟩,⟨(R u26 Z1290 26),(R Z4664 u106 106),(R u26 Z1290 26),(R u26 Z1290 26)⟩,⟨Z2150,Z5352,Z2150,Z2150⟩,⟨(R u63 Z3031 63),(R (R (R Z6374 u24 24) u88 88) u104 104),(R u63 Z3031 63),(R u63 Z3031 63)⟩⟩,⟨⟨Z680,(R Z4034 u112 112),(R (R Z7489 u24 24) u88 88),Z680⟩,⟨(R u76 Z1440 76),Z4801,(R u76 Z1440 76),(R u76 Z1440 76)⟩,⟨(R u63 (R u15 Z2420 15) 63),(R Z5504 u112 112),(R u63 (R u15 Z2420 15) 63),(R u63 (R u15 Z2420 15) 63)⟩,⟨(R u63 Z3234 63),(R Z6684 u108 108),(R u63 Z3234 63),(R u63 Z3234 63)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3488,(R (R Z7050 u74 74) u82 82),(R u1 Z39 1)⟩,⟨Z935,Z4284,Z7587,Z935⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5101 u126 126),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u100 Z2687 100),(R (R Z5834 u112 112) u126 126),(R u100 Z2687 100),(R u100 Z2687 100)⟩⟩,⟨⟨Z258,Z3680,(R (R (R Z7188 u24 24) u82 82) u88 88),Z258⟩,⟨Z1086,Z4490,(R Z7790 u108 108),Z1086⟩,⟨Z1999,(R Z5246 u126 126),Z1999,Z1999⟩,⟨Z2886,(R Z6163 u74 74),Z2886,Z2886⟩⟩,⟨⟨(R u65 Z452 65),Z3863,(R Z7289 u82 82),(R u65 Z452 65)⟩,⟨(R u26 Z1307 26),Z4704,(R u26 Z1307 26),(R u26 Z1307 26)⟩,⟨Z2212,(R Z5401 u106 106),Z2212,Z2212⟩,⟨Z3086,Z6406,Z3086,Z3086⟩⟩,⟨⟨Z713,Z4130,(R (R Z7508 u24 24) u88 88),Z713⟩,⟨Z1492,(R Z4837 u126 126),Z1492,Z1492⟩,⟨(R u113 Z2526 113),(R Z5639 u112 112),(R u113 Z2526 113),(R u113 Z2526 113)⟩,⟨(R u127 Z3257 127),(R (R Z6779 u24 24) u88 88),(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3528,(R (R (R Z7091 u24 24) u74 74) u88 88),(R u1 Z104 1)⟩,⟨Z973,Z4320,Z7657,Z973⟩,⟨(R u100 Z1797 100),(R Z5165 u106 106),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u113 Z2738 113),(R (R Z5852 u106 106) u126 126),(R u113 Z2738 113),(R u113 Z2738 113)⟩⟩,⟨⟨(R u102 Z291 102),Z3719,(R (R (R (R Z7210 u24 24) u82 82) u88 88) u108 108),(R u102 Z291 102)⟩,⟨(R (R Z1128 u82 82) u88 88),Z4530,Z7850,(R (R Z1128 u82 82) u88 88)⟩,⟨(R (R Z2051 u36 36) u38 38),Z5289,(R (R Z2051 u36 36) u38 38),(R (R Z2051 u36 36) u38 38)⟩,⟨(R u113 Z2940 113),(R Z6212 u82 82),(R u113 Z2940 113),(R u113 Z2940 113)⟩⟩,⟨⟨(R u79 Z550 79),Z3886,(R (R Z7317 u24 24) u88 88),(R u79 Z550 79)⟩,⟨Z1369,Z4753,Z1369,Z1369⟩,⟨(R (R Z2268 u12 12) u36 36),(R Z5439 u112 112),(R (R Z2268 u12 12) u36 36),(R (R Z2268 u12 12) u36 36)⟩,⟨(R Z3118 u108 108),Z6448,(R Z3118 u108 108),(R Z3118 u108 108)⟩⟩,⟨⟨(R u15 Z737 15),Z4178,(R (R (R Z7526 u24 24) u88 88) u108 108),(R u15 Z737 15)⟩,⟨Z1510,(R Z4876 u106 106),Z1510,Z1510⟩,⟨(R u49 Z2543 49),(R Z5690 u106 106),(R u49 Z2543 49),(R u49 Z2543 49)⟩,⟨(R u63 Z3273 63),(R (R (R Z6887 u24 24) u74 74) u88 88),(R u63 Z3273 63),(R u63 Z3273 63)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u36 36),Z3589,(R Z7118 u74 74),(R (R Z166 u12 12) u36 36)⟩,⟨Z1016,(R Z4355 u112 112),Z7693,Z1016⟩,⟨Z1871,(R Z5186 u126 126),Z1871,Z1871⟩,⟨(R Z2779 u38 38),(R Z5964 u82 82),(R Z2779 u38 38),(R Z2779 u38 38)⟩⟩,⟨⟨(R u79 Z341 79),Z3763,(R Z7227 u82 82),(R u79 Z341 79)⟩,⟨Z1235,Z4628,Z1235,Z1235⟩,⟨(R Z2133 u106 106),(R Z5306 u126 126),(R Z2133 u106 106),(R Z2133 u106 106)⟩,⟨(R u26 Z2980 26),(R (R Z6294 u24 24) u88 88),(R u26 Z2980 26),(R u26 Z2980 26)⟩⟩,⟨⟨(R u15 Z621 15),Z3998,(R (R (R Z7404 u24 24) u88 88) u104 104),(R u15 Z621 15)⟩,⟨Z1399,(R Z4777 u106 106),Z1399,Z1399⟩,⟨Z2351,(R Z5463 u126 126),Z2351,Z2351⟩,⟨(R u127 Z3164 127),(R Z6604 u104 104),(R u127 Z3164 127),(R u127 Z3164 127)⟩⟩,⟨⟨(R u79 Z757 79),Z4212,(R (R Z7544 u24 24) u88 88),(R u79 Z757 79)⟩,⟨(R (R Z1548 u90 90) u126 126),Z4901,(R (R Z1548 u90 90) u126 126),(R (R Z1548 u90 90) u126 126)⟩,⟨(R u49 Z2597 49),(R Z5733 u106 106),(R u49 Z2597 49),(R u49 Z2597 49)⟩,⟨Z3327,Z6942,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3415,Z7032,(R u65 Z25 65)⟩,⟨(R u113 (R u65 Z856 65) 113),(R Z4252 u126 126),(R (R Z7564 u24 24) u88 88),(R u113 (R u65 Z856 65) 113)⟩,⟨Z1645,(R Z5081 u106 106),Z1645,Z1645⟩,⟨Z2665,(R Z5820 u106 106),Z2665,Z2665⟩⟩,⟨⟨(R u65 Z221 65),Z3642,(R (R Z7163 u74 74) u108 108),(R u65 Z221 65)⟩,⟨Z1069,Z4458,Z7758,Z1069⟩,⟨(R u102 Z1969 102),Z5214,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u127 Z2850 127),(R Z6118 u74 74),(R u127 Z2850 127),(R u127 Z2850 127)⟩⟩,⟨⟨(R (R Z403 u88 88) u104 104),Z3828,(R Z7271 u82 82),(R (R Z403 u88 88) u104 104)⟩,⟨(R u26 Z1294 26),(R (R Z4672 u106 106) u126 126),(R u26 Z1294 26),(R u26 Z1294 26)⟩,⟨Z2154,Z5367,Z2154,Z2154⟩,⟨(R u127 Z3049 127),(R (R (R Z6382 u24 24) u88 88) u108 108),(R u127 Z3049 127),(R u127 Z3049 127)⟩⟩,⟨⟨Z691,Z4042,(R (R (R Z7494 u24 24) u88 88) u104 104),Z691⟩,⟨Z1464,Z4807,Z1464,Z1464⟩,⟨(R u127 (R u79 Z2447 79) 127),(R Z5508 u126 126),(R u127 (R u79 Z2447 79) 127),(R u127 (R u79 Z2447 79) 127)⟩,⟨(R u63 Z3239 63),Z6712,(R u63 Z3239 63),(R u63 Z3239 63)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3496,(R Z7057 u74 74),(R u1 Z43 1)⟩,⟨Z949,Z4292,(R Z7617 u104 104),Z949⟩,⟨(R (R Z1733 u36 36) u38 38),Z5127,(R (R Z1733 u36 36) u38 38),(R (R Z1733 u36 36) u38 38)⟩,⟨(R u100 Z2692 100),(R (R Z5839 u106 106) u112 112),(R u100 Z2692 100),(R u100 Z2692 100)⟩⟩,⟨⟨(R Z272 u38 38),Z3686,(R (R Z7195 u82 82) u104 104),(R Z272 u38 38)⟩,⟨Z1096,(R Z4498 u112 112),Z7807,Z1096⟩,⟨Z2016,Z5256,Z2016,Z2016⟩,⟨(R (R Z2908 u88 88) u104 104),(R Z6174 u82 82),(R (R Z2908 u88 88) u104 104),(R (R Z2908 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z476 26),Z3873,(R (R Z7293 u24 24) u88 88),(R u26 Z476 26)⟩,⟨(R u26 Z1313 26),(R Z4712 u112 112),(R u26 Z1313 26),(R u26 Z1313 26)⟩,⟨Z2235,Z5406,Z2235,Z2235⟩,⟨Z3093,Z6420,Z3093,Z3093⟩⟩,⟨⟨(R Z720 u74 74),Z4144,(R (R Z7512 u24 24) u88 88),(R Z720 u74 74)⟩,⟨Z1497,(R Z4845 u112 112),Z1497,Z1497⟩,⟨(R u113 Z2530 113),(R Z5648 u112 112),(R u113 Z2530 113),(R u113 Z2530 113)⟩,⟨(R u127 Z3261 127),(R (R Z6796 u24 24) u88 88),(R u127 Z3261 127),(R u127 Z3261 127)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3540,(R Z7096 u74 74),(R u65 Z118 65)⟩,⟨Z980,Z4326,Z7666,Z980⟩,⟨Z1808,(R Z5172 u106 106),Z1808,Z1808⟩,⟨(R u113 Z2745 113),(R Z5858 u112 112),(R u113 Z2745 113),(R u113 Z2745 113)⟩⟩,⟨⟨Z300,Z3733,(R (R (R Z7214 u24 24) u82 82) u88 88),Z300⟩,⟨(R Z1151 u24 24),(R Z4537 u112 112),(R Z1151 u24 24),(R Z1151 u24 24)⟩,⟨Z2084,(R Z5293 u106 106),Z2084,Z2084⟩,⟨(R u113 Z2952 113),(R Z6226 u82 82),(R u113 Z2952 113),(R u113 Z2952 113)⟩⟩,⟨⟨(R u79 Z557 79),Z3927,Z7331,(R u79 Z557 79)⟩,⟨Z1376,Z4760,Z1376,Z1376⟩,⟨Z2304,(R Z5447 u106 106),Z2304,Z2304⟩,⟨(R Z3122 u108 108),(R Z6476 u108 108),(R Z3122 u108 108),(R Z3122 u108 108)⟩⟩,⟨⟨(R u79 Z744 79),(R Z4186 u126 126),(R (R Z7530 u24 24) u88 88),(R u79 Z744 79)⟩,⟨Z1514,(R Z4884 u106 106),Z1514,Z1514⟩,⟨(R u49 Z2547 49),Z5700,(R u49 Z2547 49),(R u49 Z2547 49)⟩,⟨(R u127 Z3299 127),(R Z6904 u82 82),(R u127 Z3299 127),(R u127 Z3299 127)⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3595,(R (R Z7123 u74 74) u108 108),(R u76 Z175 76)⟩,⟨(R Z1021 u88 88),Z4362,(R Z7705 u104 104),(R Z1021 u88 88)⟩,⟨(R Z1896 u38 38),Z5190,(R Z1896 u38 38),(R Z1896 u38 38)⟩,⟨(R u102 Z2795 102),(R Z6030 u74 74),(R u102 Z2795 102),(R u102 Z2795 102)⟩⟩,⟨⟨Z349,Z3771,(R Z7236 u82 82),Z349⟩,⟨(R u26 Z1241 26),(R Z4636 u112 112),(R u26 Z1241 26),(R u26 Z1241 26)⟩,⟨Z2138,Z5310,Z2138,Z2138⟩,⟨Z2986,Z6348,Z2986,Z2986⟩⟩,⟨⟨(R u15 Z634 15),Z4005,(R (R Z7408 u24 24) u88 88),(R u15 Z634 15)⟩,⟨(R u26 Z1407 26),Z4781,(R u26 Z1407 26),(R u26 Z1407 26)⟩,⟨Z2358,(R Z5488 u106 106),Z2358,Z2358⟩,⟨Z3182,Z6624,Z3182,Z3182⟩⟩,⟨⟨(R u15 Z762 15),Z4230,(R (R (R Z7548 u24 24) u88 88) u104 104),(R u15 Z762 15)⟩,⟨(R (R Z1552 u90 90) u126 126),Z5058,(R (R Z1552 u90 90) u126 126),(R (R Z1552 u90 90) u126 126)⟩,⟨(R u49 Z2610 49),(R (R Z5737 u106 106) u126 126),(R u49 Z2610 49),(R u49 Z2610 49)⟩,⟨Z3353,(R (R Z6948 u24 24) u88 88),Z3353,Z3353⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3375,(R (R Z6956 u24 24) u88 88),(R u1 Z4 1)⟩,⟨(R u79 Z786 79),(R Z4238 u112 112),(R (R Z7553 u24 24) u88 88),(R u79 Z786 79)⟩,⟨(R u127 (R u79 Z1589 79) 127),Z5067,(R u127 (R u79 Z1589 79) 127),(R u127 (R u79 Z1589 79) 127)⟩,⟨(R u113 Z2624 113),Z5745,(R u113 Z2624 113),(R u113 Z2624 113)⟩⟩,⟨⟨(R u100 (R u76 Z182 76) 100),Z3616,(R Z7133 u74 74),(R u100 (R u76 Z182 76) 100)⟩,⟨Z1038,Z4426,Z7722,Z1038⟩,⟨(R u102 Z1906 102),Z5196,(R u102 Z1906 102),(R u102 Z1906 102)⟩,⟨(R u63 Z2814 63),Z6052,(R u63 Z2814 63),(R u63 Z2814 63)⟩⟩,⟨⟨Z366,Z3794,(R Z7244 u82 82),Z366⟩,⟨Z1280,(R Z4648 u126 126),Z1280,Z1280⟩,⟨Z2143,(R Z5323 u112 112),Z2143,Z2143⟩,⟨(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R Z6359 u24 24) u88 88),(R (R (R Z3016 u90 90) u106 106) u126 126),(R (R (R Z3016 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z656 79),Z4020,(R Z7429 u108 108),(R u79 Z656 79)⟩,⟨Z1427,Z4791,Z1427,Z1427⟩,⟨(R Z2373 u38 38),(R (R Z5493 u106 106) u126 126),(R Z2373 u38 38),(R Z2373 u38 38)⟩,⟨Z3199,(R Z6652 u104 104),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3455,(R (R Z7042 u74 74) u82 82),(R u65 Z30 65)⟩,⟨(R u26 Z882 26),Z4266,(R Z7573 u108 108),(R u26 Z882 26)⟩,⟨(R Z1657 u88 88),Z5086,(R Z1657 u88 88),(R Z1657 u88 88)⟩,⟨(R Z2673 u36 36),Z5825,(R Z2673 u36 36),(R Z2673 u36 36)⟩⟩,⟨⟨(R u65 Z233 65),Z3651,(R Z7171 u74 74),(R u65 Z233 65)⟩,⟨Z1075,(R Z4468 u126 126),Z7765,Z1075⟩,⟨(R (R u102 Z1974 102) u104 104),(R Z5221 u126 126),(R (R u102 Z1974 102) u104 104),(R (R u102 Z1974 102) u104 104)⟩,⟨Z2862,(R Z6130 u74 74),Z2862,Z2862⟩⟩,⟨⟨(R u1 Z414 1),Z3835,(R Z7279 u82 82),(R u1 Z414 1)⟩,⟨(R u26 Z1299 26),Z4684,(R u26 Z1299 26),(R u26 Z1299 26)⟩,⟨Z2189,(R Z5390 u106 106),Z2189,Z2189⟩,⟨(R u127 Z3061 127),(R (R Z6391 u24 24) u88 88),(R u127 Z3061 127),(R u127 Z3061 127)⟩⟩,⟨⟨Z696,Z4122,(R (R Z7501 u24 24) u88 88),Z696⟩,⟨Z1478,Z4826,Z1478,Z1478⟩,⟨Z2479,(R Z5604 u112 112),Z2479,Z2479⟩,⟨(R u127 Z3249 127),(R (R (R Z6734 u24 24) u74 74) u88 88),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3508,(R (R (R Z7084 u24 24) u74 74) u88 88),(R u65 Z68 65)⟩,⟨Z964,Z4302,Z7629,Z964⟩,⟨(R u102 (R u100 Z1750 100) 102),Z5140,(R u102 (R u100 Z1750 100) 102),(R u102 (R u100 Z1750 100) 102)⟩,⟨(R u49 Z2706 49),(R Z5845 u106 106),(R u49 Z2706 49),(R u49 Z2706 49)⟩⟩,⟨⟨(R u102 Z283 102),Z3696,(R (R (R Z7203 u24 24) u82 82) u88 88),(R u102 Z283 102)⟩,⟨Z1112,Z4508,(R Z7831 u104 104),Z1112⟩,⟨(R Z2027 u104 104),Z5263,(R Z2027 u104 104),(R Z2027 u104 104)⟩,⟨(R u49 Z2917 49),(R Z6190 u82 82),(R u49 Z2917 49),(R u49 Z2917 49)⟩⟩,⟨⟨(R u15 Z525 15),Z3879,(R (R Z7310 u24 24) u88 88),(R u15 Z525 15)⟩,⟨Z1356,Z4724,Z1356,Z1356⟩,⟨Z2241,(R Z5412 u112 112),Z2241,Z2241⟩,⟨Z3099,Z6436,Z3099,Z3099⟩⟩,⟨⟨(R u15 Z727 15),(R Z4162 u106 106),(R (R (R Z7517 u24 24) u88 88) u108 108),(R u15 Z727 15)⟩,⟨Z1503,(R Z4852 u106 106),Z1503,Z1503⟩,⟨(R u113 Z2535 113),Z5658,(R u113 Z2535 113),(R u113 Z2535 113)⟩,⟨(R u63 Z3266 63),(R (R Z6802 u24 24) u88 88),(R u63 Z3266 63),(R u63 Z3266 63)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3566,(R (R Z7102 u74 74) u108 108),(R u65 Z130 65)⟩,⟨(R Z991 u24 24),(R Z4344 u106 106),(R Z7680 u108 108),(R Z991 u24 24)⟩,⟨(R u100 Z1860 100),(R (R Z5177 u106 106) u126 126),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨Z2762,(R Z5864 u112 112),Z2762,Z2762⟩⟩,⟨⟨(R u15 Z315 15),Z3746,(R (R Z7220 u82 82) u104 104),(R u15 Z315 15)⟩,⟨Z1171,Z4544,Z1171,Z1171⟩,⟨Z2109,(R Z5299 u112 112),Z2109,Z2109⟩,⟨Z2961,(R (R Z6240 u24 24) u88 88),Z2961,Z2961⟩⟩,⟨⟨(R (R u76 (R Z614 u74 74) 76) u108 108),Z3978,(R (R Z7378 u104 104) u108 108),(R (R u76 (R Z614 u74 74) 76) u108 108)⟩,⟨Z1390,(R Z4767 u126 126),Z1390,Z1390⟩,⟨Z2342,Z5456,Z2342,Z2342⟩,⟨(R u63 Z3127 63),Z6532,(R u63 Z3127 63),(R u63 Z3127 63)⟩⟩,⟨⟨(R u79 Z749 79),Z4192,(R (R Z7536 u24 24) u88 88),(R u79 Z749 79)⟩,⟨(R u26 Z1519 26),(R Z4890 u112 112),(R u26 Z1519 26),(R u26 Z1519 26)⟩,⟨(R u113 Z2568 113),(R Z5706 u126 126),(R u113 Z2568 113),(R u113 Z2568 113)⟩,⟨Z3320,(R Z6916 u82 82),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3393,(R Z6977 u108 108),(R u1 Z18 1)⟩,⟨(R u79 Z792 79),Z4244,(R (R (R Z7557 u24 24) u88 88) u108 108),(R u79 Z792 79)⟩,⟨Z1606,Z5071,Z1606,Z1606⟩,⟨(R u113 Z2635 113),(R (R Z5749 u112 112) u126 126),(R u113 Z2635 113),(R u113 Z2635 113)⟩⟩,⟨⟨(R u100 Z186 100),Z3620,(R Z7144 u74 74),(R u100 Z186 100)⟩,⟨Z1051,(R Z4444 u106 106),Z7729,Z1051⟩,⟨(R u102 Z1956 102),Z5202,(R u102 Z1956 102),(R u102 Z1956 102)⟩,⟨(R u127 Z2834 127),Z6100,(R u127 Z2834 127),(R u127 Z2834 127)⟩⟩,⟨⟨(R Z377 u24 24),Z3811,(R Z7253 u82 82),(R Z377 u24 24)⟩,⟨(R Z1286 u90 90),(R (R Z4658 u106 106) u112 112),(R Z1286 u90 90),(R Z1286 u90 90)⟩,⟨Z2147,Z5341,Z2147,Z2147⟩,⟨(R u63 Z3024 63),(R (R Z6366 u24 24) u88 88),(R u63 Z3024 63),(R u63 Z3024 63)⟩⟩,⟨⟨(R u79 Z660 79),Z4028,(R Z7482 u108 108),(R u79 Z660 79)⟩,⟨(R u76 Z1437 76),Z4796,(R u76 Z1437 76),(R u76 Z1437 76)⟩,⟨Z2401,Z5500,Z2401,Z2401⟩,⟨Z3203,Z6668,Z3203,Z3203⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3464,(R (R Z7047 u74 74) u82 82),(R u1 Z36 1)⟩,⟨Z923,Z4271,(R Z7583 u108 108),Z923⟩,⟨(R u49 (R u1 Z1678 1) 49),(R Z5098 u112 112),(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u100 Z2683 100),(R Z5831 u126 126),(R u100 Z2683 100),(R u100 Z2683 100)⟩⟩,⟨⟨Z244,Z3666,(R Z7175 u82 82),Z244⟩,⟨Z1083,Z4484,(R Z7781 u104 104),Z1083⟩,⟨Z1978,(R Z5243 u112 112),Z1978,Z1978⟩,⟨(R Z2883 u24 24),(R (R Z6150 u74 74) u108 108),(R Z2883 u24 24),(R Z2883 u24 24)⟩⟩,⟨⟨(R u65 Z447 65),Z3859,(R (R Z7285 u82 82) u108 108),(R u65 Z447 65)⟩,⟨(R u26 Z1304 26),(R Z4696 u112 112),(R u26 Z1304 26),(R u26 Z1304 26)⟩,⟨Z2198,(R Z5398 u106 106),Z2198,Z2198⟩,⟨Z3071,(R (R Z6399 u24 24) u88 88),Z3071,Z3071⟩⟩,⟨⟨Z707,Z4126,(R (R (R Z7505 u24 24) u88 88) u104 104),Z707⟩,⟨Z1482,(R Z4834 u112 112),Z1482,Z1482⟩,⟨(R u49 Z2515 49),(R (R Z5634 u106 106) u112 112),(R u49 Z2515 49),(R u49 Z2515 49)⟩,⟨(R u127 Z3253 127),(R Z6751 u82 82),(R u127 Z3253 127),(R u127 Z3253 127)⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3521,(R (R (R (R Z7088 u24 24) u74 74) u88 88) u104 104),(R u1 Z92 1)⟩,⟨Z969,(R Z4310 u126 126),Z7639,Z969⟩,⟨(R Z1788 u36 36),Z5145,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u113 Z2731 113),(R (R (R Z5849 u106 106) u112 112) u126 126),(R u113 Z2731 113),(R u113 Z2731 113)⟩⟩,⟨⟨(R u102 Z288 102),Z3710,(R (R (R Z7207 u24 24) u82 82) u88 88),(R u102 Z288 102)⟩,⟨(R (R Z1125 u82 82) u88 88),Z4524,Z7837,(R (R Z1125 u82 82) u88 88)⟩,⟨Z2039,(R Z5267 u126 126),Z2039,Z2039⟩,⟨(R u49 Z2930 49),(R Z6200 u82 82),(R u49 Z2930 49),(R u49 Z2930 49)⟩⟩,⟨⟨(R u79 (R u76 Z543 76) 79),Z3883,(R (R Z7314 u24 24) u88 88),(R u79 (R u76 Z543 76) 79)⟩,⟨Z1363,(R Z4732 u126 126),Z1363,Z1363⟩,⟨Z2254,(R Z5416 u126 126),Z2254,Z2254⟩,⟨Z3110,Z6443,Z3110,Z3110⟩⟩,⟨⟨(R u15 Z732 15),Z4172,(R (R Z7521 u24 24) u88 88),(R u15 Z732 15)⟩,⟨(R u26 Z1507 26),Z4856,(R u26 Z1507 26),(R u26 Z1507 26)⟩,⟨(R u113 Z2539 113),(R Z5662 u126 126),(R u113 Z2539 113),(R u113 Z2539 113)⟩,⟨(R u63 Z3270 63),Z6817,(R u63 Z3270 63),(R u63 Z3270 63)⟩⟩⟩,⟨⟨⟨(R (R Z163 u12 12) u36 36),Z3577,(R Z7107 u74 74),(R (R Z163 u12 12) u36 36)⟩,⟨Z1004,Z4352,Z7688,Z1004⟩,⟨(R (R u100 Z1868 100) u108 108),(R Z5182 u126 126),(R (R u100 Z1868 100) u108 108),(R (R u100 Z1868 100) u108 108)⟩,⟨(R Z2776 u38 38),(R (R Z5870 u112 112) u126 126),(R Z2776 u38 38),(R Z2776 u38 38)⟩⟩,⟨⟨(R u79 Z334 79),Z3760,(R Z7224 u82 82),(R u79 Z334 79)⟩,⟨(R Z1179 u88 88),(R Z4552 u126 126),(R Z1179 u88 88),(R Z1179 u88 88)⟩,⟨Z2128,(R Z5303 u112 112),Z2128,Z2128⟩,⟨Z2977,Z6260,Z2977,Z2977⟩⟩,⟨⟨Z618,Z3986,(R (R Z7401 u24 24) u88 88),Z618⟩,⟨(R u26 Z1395 26),Z4772,(R u26 Z1395 26),(R u26 Z1395 26)⟩,⟨Z2347,(R Z5460 u112 112),Z2347,Z2347⟩,⟨(R u63 Z3140 63),Z6568,(R u63 Z3140 63),(R u63 Z3140 63)⟩⟩,⟨⟨(R u79 Z753 79),Z4206,(R (R (R Z7541 u24 24) u88 88) u108 108),(R u79 Z753 79)⟩,⟨Z1534,(R Z4898 u112 112),Z1534,Z1534⟩,⟨(R u113 Z2573 113),Z5729,(R u113 Z2573 113),(R u113 Z2573 113)⟩,⟨Z3324,Z6935,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3399,(R Z7028 u108 108),(R u65 Z22 65)⟩,⟨(R u49 (R u1 Z830 1) 49),(R Z4249 u126 126),(R (R Z7561 u24 24) u88 88),(R u49 (R u1 Z830 1) 49)⟩,⟨(R Z1630 u24 24),Z5076,(R Z1630 u24 24),(R Z1630 u24 24)⟩,⟨Z2652,(R Z5817 u106 106),Z2652,Z2652⟩⟩,⟨⟨(R u1 Z201 1),Z3637,(R Z7159 u74 74),(R u1 Z201 1)⟩,⟨Z1058,Z4452,(R Z7754 u108 108),Z1058⟩,⟨(R u102 Z1960 102),Z5206,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R u127 Z2846 127),(R (R (R Z6114 u24 24) u74 74) u88 88),(R u127 Z2846 127),(R u127 Z2846 127)⟩⟩,⟨⟨Z390,Z3823,(R (R Z7260 u82 82) u108 108),Z390⟩,⟨(R u26 Z1291 26),(R Z4666 u106 106),(R u26 Z1291 26),(R u26 Z1291 26)⟩,⟨Z2151,Z5360,Z2151,Z2151⟩,⟨(R u63 Z3036 63),(R (R (R Z6375 u24 24) u88 88) u104 104),(R u63 Z3036 63),(R u63 Z3036 63)⟩⟩,⟨⟨Z688,(R Z4036 u112 112),(R (R Z7490 u24 24) u88 88),Z688⟩,⟨(R Z1442 u90 90),Z4802,(R Z1442 u90 90),(R Z1442 u90 90)⟩,⟨(R u63 (R u15 Z2421 15) 63),(R (R Z5505 u112 112) u126 126),(R u63 (R u15 Z2421 15) 63),(R u63 (R u15 Z2421 15) 63)⟩,⟨(R u63 Z3235 63),(R Z6688 u108 108),(R u63 Z3235 63),(R u63 Z3235 63)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3489,(R (R Z7051 u74 74) u82 82),(R u1 Z40 1)⟩,⟨Z941,(R Z4286 u106 106),(R Z7592 u108 108),Z941⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z5120 u106 106),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u100 Z2689 100),Z5835,(R u100 Z2689 100),(R u100 Z2689 100)⟩⟩,⟨⟨Z261,Z3682,(R Z7191 u82 82),Z261⟩,⟨Z1093,Z4492,Z7793,Z1093⟩,⟨Z2001,Z5247,Z2001,Z2001⟩,⟨Z2896,(R Z6166 u74 74),Z2896,Z2896⟩⟩,⟨⟨(R Z455 u74 74),Z3864,(R Z7290 u82 82),(R Z455 u74 74)⟩,⟨(R u26 Z1308 26),(R Z4706 u126 126),(R u26 Z1308 26),(R u26 Z1308 26)⟩,⟨Z2214,(R (R Z5402 u106 106) u126 126),Z2214,Z2214⟩,⟨Z3087,Z6410,Z3087,Z3087⟩⟩,⟨⟨Z717,Z4138,(R (R Z7509 u24 24) u88 88),Z717⟩,⟨Z1494,Z4838,Z1494,Z1494⟩,⟨(R u113 Z2527 113),Z5640,(R u113 Z2527 113),(R u113 Z2527 113)⟩,⟨(R u127 Z3258 127),(R (R Z6793 u24 24) u88 88),(R u127 Z3258 127),(R u127 Z3258 127)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R (R (R Z7092 u24 24) u74 74) u88 88),(R u65 Z115 65)⟩,⟨Z974,Z4322,Z7659,Z974⟩,⟨(R u100 Z1798 100),Z5166,(R u100 Z1798 100),(R u100 Z1798 100)⟩,⟨(R u113 Z2739 113),(R Z5853 u112 112),(R u113 Z2739 113),(R u113 Z2739 113)⟩⟩,⟨⟨(R u102 Z292 102),Z3722,(R (R (R Z7211 u24 24) u82 82) u88 88),(R u102 Z292 102)⟩,⟨Z1129,Z4532,Z7852,Z1129⟩,⟨(R (R Z2053 u36 36) u38 38),Z5290,(R (R Z2053 u36 36) u38 38),(R (R Z2053 u36 36) u38 38)⟩,⟨(R u113 Z2943 113),(R (R Z6216 u82 82) u108 108),(R u113 Z2943 113),(R u113 Z2943 113)⟩⟩,⟨⟨(R u79 Z551 79),Z3895,(R (R Z7318 u24 24) u88 88),(R u79 Z551 79)⟩,⟨Z1370,Z4755,Z1370,Z1370⟩,⟨Z2295,Z5440,Z2295,Z2295⟩,⟨Z3119,Z6456,Z3119,Z3119⟩⟩,⟨⟨(R u15 Z741 15),Z4180,(R (R Z7527 u24 24) u88 88),(R u15 Z741 15)⟩,⟨(R u26 Z1511 26),Z4881,(R u26 Z1511 26),(R u26 Z1511 26)⟩,⟨(R u49 Z2544 49),(R (R Z5692 u106 106) u126 126),(R u49 Z2544 49),(R u49 Z2544 49)⟩,⟨(R u63 Z3274 63),(R Z6897 u74 74),(R u63 Z3274 63),(R u63 Z3274 63)⟩⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u36 36),Z3591,(R Z7119 u74 74),(R (R Z167 u12 12) u36 36)⟩,⟨(R (R Z1017 u82 82) u88 88),(R Z4356 u112 112),Z7695,(R (R Z1017 u82 82) u88 88)⟩,⟨Z1885,(R Z5187 u112 112),Z1885,Z1885⟩,⟨(R u102 Z2782 102),Z5968,(R u102 Z2782 102),(R u102 Z2782 102)⟩⟩,⟨⟨(R u79 Z343 79),Z3764,(R (R Z7231 u82 82) u104 104),(R u79 Z343 79)⟩,⟨(R u26 Z1236 26),Z4630,(R u26 Z1236 26),(R u26 Z1236 26)⟩,⟨(R Z2134 u106 106),(R Z5307 u112 112),(R Z2134 u106 106),(R Z2134 u106 106)⟩,⟨(R u26 Z2981 26),Z6298,(R u26 Z2981 26),(R u26 Z2981 26)⟩⟩,⟨⟨(R u15 Z622 15),Z4000,(R (R Z7405 u24 24) u88 88),(R u15 Z622 15)⟩,⟨Z1401,Z4778,Z1401,Z1401⟩,⟨Z2352,(R Z5481 u106 106),Z2352,Z2352⟩,⟨(R u127 Z3165 127),Z6608,(R u127 Z3165 127),(R u127 Z3165 127)⟩⟩,⟨⟨Z758,Z4222,(R (R Z7545 u24 24) u88 88),Z758⟩,⟨(R (R Z1549 u90 90) u126 126),(R Z4902 u126 126),(R (R Z1549 u90 90) u126 126),(R (R Z1549 u90 90) u126 126)⟩,⟨(R u49 Z2598 49),(R (R Z5734 u106 106) u112 112),(R u49 Z2598 49),(R u49 Z2598 49)⟩,⟨Z3328,Z6945,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3417,Z7033,(R u65 Z26 65)⟩,⟨(R u113 (R u65 Z857 65) 113),Z4254,(R (R Z7565 u24 24) u88 88),(R u113 (R u65 Z857 65) 113)⟩,⟨(R Z1653 u88 88),Z5082,(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R Z2668 u36 36),(R Z5821 u106 106),(R Z2668 u36 36),(R Z2668 u36 36)⟩⟩,⟨⟨(R u65 Z225 65),Z3644,(R (R Z7164 u74 74) u108 108),(R u65 Z225 65)⟩,⟨Z1070,Z4460,(R Z7759 u108 108),Z1070⟩,⟨(R u102 Z1970 102),(R Z5215 u106 106),(R u102 Z1970 102),(R u102 Z1970 102)⟩,⟨(R u127 Z2852 127),(R Z6120 u74 74),(R u127 Z2852 127),(R u127 Z2852 127)⟩⟩,⟨⟨(R (R Z404 u88 88) u104 104),Z3829,(R (R Z7274 u82 82) u104 104),(R (R Z404 u88 88) u104 104)⟩,⟨(R u26 Z1295 26),Z4676,(R u26 Z1295 26),(R u26 Z1295 26)⟩,⟨Z2155,(R Z5369 u112 112),Z2155,Z2155⟩,⟨(R u127 Z3050 127),(R (R (R Z6384 u24 24) u88 88) u108 108),(R u127 Z3050 127),(R u127 Z3050 127)⟩⟩,⟨⟨Z692,Z4044,(R (R (R Z7496 u24 24) u88 88) u108 108),Z692⟩,⟨Z1465,(R Z4809 u112 112),Z1465,Z1465⟩,⟨Z2465,(R Z5594 u112 112),Z2465,Z2465⟩,⟨(R u63 Z3240 63),(R Z6713 u74 74),(R u63 Z3240 63),(R u63 Z3240 63)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3498,(R (R Z7063 u74 74) u108 108),(R u1 Z44 1)⟩,⟨Z950,Z4294,Z7622,Z950⟩,⟨(R (R Z1734 u36 36) u38 38),(R Z5134 u112 112),(R (R Z1734 u36 36) u38 38),(R (R Z1734 u36 36) u38 38)⟩,⟨(R u100 Z2693 100),(R Z5840 u106 106),(R u100 Z2693 100),(R u100 Z2693 100)⟩⟩,⟨⟨(R Z273 u38 38),Z3688,(R Z7196 u82 82),(R Z273 u38 38)⟩,⟨(R Z1100 u24 24),(R Z4500 u112 112),(R Z7811 u108 108),(R Z1100 u24 24)⟩,⟨Z2019,(R Z5257 u126 126),Z2019,Z2019⟩,⟨(R (R Z2909 u88 88) u104 104),(R (R (R Z6178 u24 24) u82 82) u88 88),(R (R Z2909 u88 88) u104 104),(R (R Z2909 u88 88) u104 104)⟩⟩,⟨⟨(R u26 Z478 26),Z3874,Z7296,(R u26 Z478 26)⟩,⟨(R u26 Z1314 26),(R Z4714 u112 112),(R u26 Z1314 26),(R u26 Z1314 26)⟩,⟨(R Z2236 u108 108),(R Z5407 u126 126),(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3094,(R Z6424 u104 104),Z3094,Z3094⟩⟩,⟨⟨Z721,Z4146,(R (R Z7513 u24 24) u88 88),Z721⟩,⟨Z1499,Z4846,Z1499,Z1499⟩,⟨(R u113 Z2531 113),(R (R Z5649 u112 112) u126 126),(R u113 Z2531 113),(R u113 Z2531 113)⟩,⟨(R u127 Z3262 127),(R (R Z6797 u24 24) u88 88),(R u127 Z3262 127),(R u127 Z3262 127)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3542,(R Z7097 u74 74),(R u65 Z126 65)⟩,⟨Z984,Z4327,(R (R Z7668 u104 104) u108 108),Z984⟩,⟨Z1817,(R Z5173 u106 106),Z1817,Z1817⟩,⟨Z2750,(R (R Z5859 u112 112) u126 126),Z2750,Z2750⟩⟩,⟨⟨(R u15 Z302 15),Z3735,(R Z7215 u82 82),(R u15 Z302 15)⟩,⟨(R Z1153 u24 24),(R Z4538 u112 112),(R Z1153 u24 24),(R Z1153 u24 24)⟩,⟨Z2087,(R (R Z5294 u106 106) u112 112),Z2087,Z2087⟩,⟨(R u113 Z2953 113),(R Z6228 u82 82),(R u113 Z2953 113),(R u113 Z2953 113)⟩⟩,⟨⟨(R u76 Z599 76),Z3931,Z7332,(R u76 Z599 76)⟩,⟨Z1381,(R Z4761 u106 106),Z1381,Z1381⟩,⟨Z2317,(R Z5450 u112 112),Z2317,Z2317⟩,⟨(R Z3123 u108 108),Z6490,(R Z3123 u108 108),(R Z3123 u108 108)⟩⟩,⟨⟨(R u79 Z745 79),(R Z4188 u126 126),(R (R (R Z7532 u24 24) u88 88) u104 104),(R u79 Z745 79)⟩,⟨Z1515,(R (R Z4885 u106 106) u112 112),Z1515,Z1515⟩,⟨(R u49 Z2548 49),(R Z5702 u112 112),(R u49 Z2548 49),(R u49 Z2548 49)⟩,⟨(R (R Z3316 u112 112) u126 126),(R Z6906 u82 82),(R (R Z3316 u112 112) u126 126),(R (R Z3316 u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R u100 (R u76 Z176 76) 100),Z3596,(R Z7125 u74 74),(R u100 (R u76 Z176 76) 100)⟩,⟨(R (R Z1022 u82 82) u88 88),(R Z4366 u126 126),(R Z7707 u108 108),(R (R Z1022 u82 82) u88 88)⟩,⟨(R u102 Z1899 102),(R Z5191 u126 126),(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u102 Z2798 102),(R Z6034 u82 82),(R u102 Z2798 102),(R u102 Z2798 102)⟩⟩,⟨⟨Z353,Z3773,(R Z7237 u82 82),Z353⟩,⟨Z1254,Z4638,Z1254,Z1254⟩,⟨Z2139,(R Z5311 u126 126),Z2139,Z2139⟩,⟨(R (R Z3012 u106 106) u126 126),(R (R Z6350 u24 24) u88 88),(R (R Z3012 u106 106) u126 126),(R (R Z3012 u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z645 79),Z4006,(R (R Z7409 u24 24) u88 88),(R u79 Z645 79)⟩,⟨(R u26 Z1409 26),Z4782,(R u26 Z1409 26),(R u26 Z1409 26)⟩,⟨Z2360,(R Z5489 u106 106),Z2360,Z2360⟩,⟨Z3185,Z6628,Z3185,Z3185⟩⟩,⟨⟨(R u15 Z766 15),Z4232,(R (R (R Z7549 u24 24) u88 88) u104 104),(R u15 Z766 15)⟩,⟨(R u63 (R u15 Z1563 15) 63),Z5060,(R u63 (R u15 Z1563 15) 63),(R u63 (R u15 Z1563 15) 63)⟩,⟨Z2619,Z5738,Z2619,Z2619⟩,⟨Z3357,(R (R Z6949 u24 24) u88 88),Z3357,Z3357⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3378,(R (R Z6957 u24 24) u88 88),(R u1 Z7 1)⟩,⟨(R u79 Z787 79),(R Z4239 u112 112),(R (R Z7554 u24 24) u88 88),(R u79 Z787 79)⟩,⟨(R u127 (R u79 Z1595 79) 127),Z5068,(R u127 (R u79 Z1595 79) 127),(R u127 (R u79 Z1595 79) 127)⟩,⟨(R u113 Z2632 113),(R Z5746 u126 126),(R u113 Z2632 113),(R u113 Z2632 113)⟩⟩,⟨⟨(R u100 Z183 100),Z3617,(R Z7135 u74 74),(R u100 Z183 100)⟩,⟨Z1045,Z4428,(R Z7723 u108 108),Z1045⟩,⟨Z1911,Z5197,Z1911,Z1911⟩,⟨(R u63 Z2815 63),Z6068,(R u63 Z2815 63),(R u63 Z2815 63)⟩⟩,⟨⟨(R Z374 u24 24),Z3799,(R Z7247 u82 82),(R Z374 u24 24)⟩,⟨(R Z1282 u90 90),(R Z4650 u106 106),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2144,Z5324,Z2144,Z2144⟩,⟨(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R Z6360 u24 24) u88 88),(R (R (R Z3017 u90 90) u106 106) u126 126),(R (R (R Z3017 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z657 79),(R Z4022 u106 106),Z7440,(R u79 Z657 79)⟩,⟨(R u76 Z1428 76),(R Z4792 u106 106),(R u76 Z1428 76),(R u76 Z1428 76)⟩,⟨(R Z2374 u38 38),(R Z5495 u112 112),(R Z2374 u38 38),(R Z2374 u38 38)⟩,⟨Z3200,(R Z6656 u108 108),Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3456,(R (R Z7043 u74 74) u82 82),(R u65 Z31 65)⟩,⟨Z887,Z4268,Z7577,Z887⟩,⟨Z1659,(R Z5087 u126 126),Z1659,Z1659⟩,⟨Z2678,Z5826,Z2678,Z2678⟩⟩,⟨⟨(R u65 Z237 65),Z3661,(R Z7172 u74 74),(R u65 Z237 65)⟩,⟨Z1076,Z4470,Z7766,Z1076⟩,⟨(R u102 Z1975 102),Z5236,(R u102 Z1975 102),(R u102 Z1975 102)⟩,⟨Z2871,(R Z6136 u74 74),Z2871,Z2871⟩⟩,⟨⟨(R u1 Z415 1),Z3847,(R Z7282 u82 82),(R u1 Z415 1)⟩,⟨(R u26 Z1301 26),Z4688,(R u26 Z1301 26),(R u26 Z1301 26)⟩,⟨Z2191,(R Z5393 u112 112),Z2191,Z2191⟩,⟨(R u127 Z3062 127),(R (R Z6392 u24 24) u88 88),(R u127 Z3062 127),(R u127 Z3062 127)⟩⟩,⟨⟨Z697,Z4123,(R (R Z7502 u24 24) u88 88),Z697⟩,⟨Z1479,Z4827,Z1479,Z1479⟩,⟨(R u49 Z2509 49),Z5605,(R u49 Z2509 49),(R u49 Z2509 49)⟩,⟨(R u127 Z3250 127),(R Z6735 u74 74),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u82 82),Z3510,(R (R (R Z7085 u24 24) u74 74) u88 88),(R (R Z87 u74 74) u82 82)⟩,⟨Z965,Z4304,Z7631,Z965⟩,⟨(R u102 (R u100 Z1751 100) 102),(R Z5141 u106 106),(R u102 (R u100 Z1751 100) 102),(R u102 (R u100 Z1751 100) 102)⟩,⟨(R u49 Z2707 49),(R (R Z5846 u106 106) u126 126),(R u49 Z2707 49),(R u49 Z2707 49)⟩⟩,⟨⟨Z284,Z3703,(R (R (R Z7204 u24 24) u82 82) u88 88),Z284⟩,⟨Z1122,(R Z4510 u126 126),(R Z7833 u108 108),Z1122⟩,⟨(R Z2028 u104 104),(R Z5264 u112 112),(R Z2028 u104 104),(R Z2028 u104 104)⟩,⟨(R u49 Z2920 49),(R Z6192 u82 82),(R u49 Z2920 49),(R u49 Z2920 49)⟩⟩,⟨⟨(R u15 Z530 15),Z3880,(R (R Z7311 u24 24) u88 88),(R u15 Z530 15)⟩,⟨Z1357,(R Z4726 u126 126),Z1357,Z1357⟩,⟨Z2243,(R Z5413 u112 112),Z2243,Z2243⟩,⟨Z3101,Z6438,Z3101,Z3101⟩⟩,⟨⟨(R u15 Z728 15),(R Z4164 u106 106),(R (R Z7518 u24 24) u88 88),(R u15 Z728 15)⟩,⟨Z1504,Z4853,Z1504,Z1504⟩,⟨(R u113 Z2536 113),(R Z5659 u112 112),(R u113 Z2536 113),(R u113 Z2536 113)⟩,⟨(R u63 Z3267 63),(R (R Z6803 u24 24) u88 88),(R u63 Z3267 63),(R u63 Z3267 63)⟩⟩⟩,⟨⟨⟨Z139,Z3572,(R Z7104 u74 74),Z139⟩,⟨(R Z992 u24 24),Z4346,(R Z7681 u108 108),(R Z992 u24 24)⟩,⟨(R (R (R u100 Z1865 100) u104 104) u108 108),(R Z5179 u112 112),(R (R (R u100 Z1865 100) u104 104) u108 108),(R (R (R u100 Z1865 100) u104 104) u108 108)⟩,⟨Z2764,(R (R Z5865 u112 112) u126 126),Z2764,Z2764⟩⟩,⟨⟨(R u15 Z320 15),Z3756,(R Z7221 u82 82),(R u15 Z320 15)⟩,⟨Z1174,Z4546,Z1174,Z1174⟩,⟨Z2121,Z5300,Z2121,Z2121⟩,⟨Z2965,Z6244,Z2965,Z2965⟩⟩,⟨⟨(R (R u76 (R Z615 u74 74) 76) u108 108),Z3980,(R Z7381 u104 104),(R (R u76 (R Z615 u74 74) 76) u108 108)⟩,⟨Z1392,Z4768,Z1392,Z1392⟩,⟨Z2343,(R Z5457 u106 106),Z2343,Z2343⟩,⟨(R u63 Z3128 63),Z6548,(R u63 Z3128 63),(R u63 Z3128 63)⟩⟩,⟨⟨(R u79 Z750 79),Z4196,(R (R Z7537 u24 24) u88 88),(R u79 Z750 79)⟩,⟨Z1520,Z4892,Z1520,Z1520⟩,⟨(R u113 Z2569 113),(R Z5707 u126 126),(R u113 Z2569 113),(R u113 Z2569 113)⟩,⟨Z3321,Z6917,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3394,Z6979,(R u65 Z19 65)⟩,⟨Z811,Z4245,(R (R (R Z7558 u24 24) u88 88) u108 108),Z811⟩,⟨(R Z1627 u24 24),(R Z5072 u126 126),(R Z1627 u24 24),(R Z1627 u24 24)⟩,⟨(R u113 Z2636 113),Z5750,(R u113 Z2636 113),(R u113 Z2636 113)⟩⟩,⟨⟨(R u100 (R u76 Z187 76) 100),Z3632,(R (R Z7154 u74 74) u104 104),(R u100 (R u76 Z187 76) 100)⟩,⟨Z1052,Z4446,Z7731,Z1052⟩,⟨(R u102 Z1957 102),Z5203,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨(R u127 Z2837 127),(R (R Z6102 u74 74) u82 82),(R u127 Z2837 127),(R u127 Z2837 127)⟩⟩,⟨⟨(R Z378 u24 24),Z3813,(R Z7254 u82 82),(R Z378 u24 24)⟩,⟨Z1287,(R (R Z4660 u106 106) u112 112),Z1287,Z1287⟩,⟨Z2148,Z5349,Z2148,Z2148⟩,⟨(R u63 Z3025 63),(R (R Z6368 u24 24) u88 88),(R u63 Z3025 63),(R u63 Z3025 63)⟩⟩,⟨⟨Z671,Z4030,Z7484,Z671⟩,⟨Z1438,Z4797,Z1438,Z1438⟩,⟨(R u63 (R u15 Z2411 15) 63),(R Z5502 u126 126),(R u63 (R u15 Z2411 15) 63),(R u63 (R u15 Z2411 15) 63)⟩,⟨(R u63 Z3232 63),Z6672,(R u63 Z3232 63),(R u63 Z3232 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3465,(R (R (R Z7048 u74 74) u82 82) u108 108),(R u1 Z37 1)⟩,⟨Z924,Z4272,Z7584,Z924⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5099,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨Z2684,(R Z5832 u112 112),Z2684,Z2684⟩⟩,⟨⟨Z247,Z3668,(R Z7177 u82 82),Z247⟩,⟨Z1084,(R Z4486 u106 106),(R Z7782 u108 108),Z1084⟩,⟨Z1989,Z5244,Z1989,Z1989⟩,⟨(R Z2884 u24 24),(R Z6154 u74 74),(R Z2884 u24 24),(R Z2884 u24 24)⟩⟩,⟨⟨(R u65 Z449 65),Z3860,(R (R Z7286 u82 82) u108 108),(R u65 Z449 65)⟩,⟨(R u26 Z1305 26),Z4698,(R u26 Z1305 26),(R u26 Z1305 26)⟩,⟨Z2205,(R (R Z5399 u106 106) u112 112),Z2205,Z2205⟩,⟨Z3079,(R (R Z6400 u24 24) u88 88),Z3079,Z3079⟩⟩,⟨⟨Z711,Z4127,(R (R Z7506 u24 24) u88 88),Z711⟩,⟨Z1490,Z4835,Z1490,Z1490⟩,⟨(R u49 Z2524 49),(R Z5635 u106 106),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u127 Z3254 127),(R Z6763 u82 82),(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3524,(R (R (R Z7089 u24 24) u74 74) u88 88),(R u1 Z102 1)⟩,⟨Z970,(R Z4312 u126 126),Z7642,Z970⟩,⟨(R Z1789 u36 36),Z5146,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨(R u113 Z2732 113),(R Z5850 u106 106),(R u113 Z2732 113),(R u113 Z2732 113)⟩⟩,⟨⟨(R u102 Z289 102),Z3716,(R (R (R (R Z7208 u24 24) u82 82) u88 88) u104 104),(R u102 Z289 102)⟩,⟨(R Z1126 u88 88),(R Z4526 u106 106),Z7839,(R Z1126 u88 88)⟩,⟨Z2040,(R Z5285 u106 106),Z2040,Z2040⟩,⟨(R u49 Z2932 49),(R Z6204 u82 82),(R u49 Z2932 49),(R u49 Z2932 49)⟩⟩,⟨⟨(R u79 (R u76 Z544 76) 79),Z3884,(R (R (R Z7315 u24 24) u88 88) u108 108),(R u79 (R u76 Z544 76) 79)⟩,⟨Z1364,Z4751,Z1364,Z1364⟩,⟨(R (R Z2264 u12 12) u36 36),(R Z5417 u126 126),(R (R Z2264 u12 12) u36 36),(R (R Z2264 u12 12) u36 36)⟩,⟨Z3112,Z6444,Z3112,Z3112⟩⟩,⟨⟨(R u15 Z734 15),(R Z4174 u112 112),(R (R (R Z7524 u24 24) u88 88) u104 104),(R u15 Z734 15)⟩,⟨Z1508,Z4857,Z1508,Z1508⟩,⟨(R u113 Z2540 113),Z5684,(R u113 Z2540 113),(R u113 Z2540 113)⟩,⟨(R u63 Z3271 63),(R Z6867 u104 104),(R u63 Z3271 63),(R u63 Z3271 63)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3578,(R (R Z7111 u74 74) u104 104),(R Z164 u36 36)⟩,⟨Z1005,(R Z4353 u112 112),Z7691,Z1005⟩,⟨(R (R (R u100 Z1869 100) u104 104) u108 108),(R Z5183 u112 112),(R (R (R u100 Z1869 100) u104 104) u108 108),(R (R (R u100 Z1869 100) u104 104) u108 108)⟩,⟨(R Z2777 u38 38),(R (R Z5871 u112 112) u126 126),(R Z2777 u38 38),(R Z2777 u38 38)⟩⟩,⟨⟨(R u79 Z335 79),Z3761,(R Z7225 u82 82),(R u79 Z335 79)⟩,⟨(R Z1180 u88 88),(R Z4622 u106 106),(R Z1180 u88 88),(R Z1180 u88 88)⟩,⟨(R Z2130 u106 106),Z5304,(R Z2130 u106 106),(R Z2130 u106 106)⟩,⟨(R u26 Z2978 26),(R Z6276 u108 108),(R u26 Z2978 26),(R u26 Z2978 26)⟩⟩,⟨⟨(R u15 Z619 15),Z3988,(R (R Z7402 u24 24) u88 88),(R u15 Z619 15)⟩,⟨(R u26 Z1396 26),Z4773,(R u26 Z1396 26),(R u26 Z1396 26)⟩,⟨Z2348,Z5461,Z2348,Z2348⟩,⟨(R u127 Z3162 127),Z6596,(R u127 Z3162 127),(R u127 Z3162 127)⟩⟩,⟨⟨(R u79 Z754 79),Z4208,(R (R Z7542 u24 24) u88 88),(R u79 Z754 79)⟩,⟨Z1540,(R Z4899 u112 112),Z1540,Z1540⟩,⟨(R u113 Z2575 113),Z5730,(R u113 Z2575 113),(R u113 Z2575 113)⟩,⟨Z3325,Z6936,Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3412,(R Z7030 u108 108),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z831 1) 49),(R Z4250 u126 126),(R (R Z7562 u24 24) u88 88),(R u49 (R u1 Z831 1) 49)⟩,⟨(R Z1631 u24 24),Z5077,(R Z1631 u24 24),(R Z1631 u24 24)⟩,⟨Z2654,(R Z5818 u106 106),Z2654,Z2654⟩⟩,⟨⟨(R u1 Z211 1),Z3639,(R Z7161 u74 74),(R u1 Z211 1)⟩,⟨Z1063,(R Z4454 u112 112),Z7755,Z1063⟩,⟨(R u102 Z1967 102),(R Z5207 u126 126),(R u102 Z1967 102),(R u102 Z1967 102)⟩,⟨(R u127 Z2847 127),(R (R (R Z6115 u24 24) u74 74) u88 88),(R u127 Z2847 127),(R u127 Z2847 127)⟩⟩,⟨⟨(R Z400 u88 88),Z3826,(R Z7264 u82 82),(R Z400 u88 88)⟩,⟨(R u26 Z1292 26),(R Z4668 u106 106),(R u26 Z1292 26),(R u26 Z1292 26)⟩,⟨Z2152,(R Z5362 u126 126),Z2152,Z2152⟩,⟨(R u63 Z3037 63),(R (R (R Z6376 u24 24) u88 88) u104 104),(R u63 Z3037 63),(R u63 Z3037 63)⟩⟩,⟨⟨Z689,Z4038,(R (R Z7491 u24 24) u88 88),Z689⟩,⟨Z1447,Z4805,Z1447,Z1447⟩,⟨(R u127 (R u79 Z2443 79) 127),Z5506,(R u127 (R u79 Z2443 79) 127),(R u127 (R u79 Z2443 79) 127)⟩,⟨(R u63 Z3237 63),Z6696,(R u63 Z3237 63),(R u63 Z3237 63)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3491,(R (R Z7052 u74 74) u82 82),(R u1 Z41 1)⟩,⟨Z943,(R Z4288 u106 106),Z7596,Z943⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z5123 u112 112),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u100 Z2690 100),(R Z5836 u126 126),(R u100 Z2690 100),(R u100 Z2690 100)⟩⟩,⟨⟨(R Z270 u38 38),Z3683,(R Z7192 u82 82),(R Z270 u38 38)⟩,⟨Z1094,Z4494,(R Z7797 u104 104),Z1094⟩,⟨Z2002,(R Z5254 u112 112),Z2002,Z2002⟩,⟨(R Z2906 u104 104),(R Z6168 u74 74),(R Z2906 u104 104),(R Z2906 u104 104)⟩⟩,⟨⟨(R u26 Z465 26),Z3866,(R Z7291 u82 82),(R u26 Z465 26)⟩,⟨(R u26 Z1310 26),(R Z4708 u126 126),(R u26 Z1310 26),(R u26 Z1310 26)⟩,⟨Z2229,(R Z5404 u112 112),Z2229,Z2229⟩,⟨Z3091,Z6412,Z3091,Z3091⟩⟩,⟨⟨(R Z718 u74 74),Z4140,(R (R Z7510 u24 24) u88 88),(R Z718 u74 74)⟩,⟨Z1495,(R Z4842 u106 106),Z1495,Z1495⟩,⟨(R u113 Z2528 113),(R Z5646 u126 126),(R u113 Z2528 113),(R u113 Z2528 113)⟩,⟨(R u127 Z3259 127),(R (R Z6794 u24 24) u88 88),(R u127 Z3259 127),(R u127 Z3259 127)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3538,(R (R (R Z7093 u24 24) u74 74) u88 88),(R u65 Z116 65)⟩,⟨Z978,Z4324,(R Z7662 u108 108),Z978⟩,⟨(R u100 Z1799 100),(R Z5168 u112 112),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u113 Z2743 113),(R Z5856 u126 126),(R u113 Z2743 113),(R u113 Z2743 113)⟩⟩,⟨⟨(R u102 Z293 102),Z3726,(R (R (R Z7212 u24 24) u82 82) u88 88),(R u102 Z293 102)⟩,⟨Z1141,Z4534,Z1141,Z1141⟩,⟨(R (R Z2056 u36 36) u38 38),(R Z5291 u126 126),(R (R Z2056 u36 36) u38 38),(R (R Z2056 u36 36) u38 38)⟩,⟨(R u113 Z2946 113),(R Z6218 u82 82),(R u113 Z2946 113),(R u113 Z2946 113)⟩⟩,⟨⟨(R u79 Z555 79),Z3907,(R (R Z7319 u24 24) u88 88),(R u79 Z555 79)⟩,⟨Z1371,Z4756,Z1371,Z1371⟩,⟨Z2300,(R Z5442 u126 126),Z2300,Z2300⟩,⟨(R Z3120 u108 108),Z6460,(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨(R u79 Z742 79),Z4182,(R (R Z7528 u24 24) u88 88),(R u79 Z742 79)⟩,⟨(R u26 Z1512 26),(R Z4882 u126 126),(R u26 Z1512 26),(R u26 Z1512 26)⟩,⟨(R u49 Z2545 49),(R Z5694 u112 112),(R u49 Z2545 49),(R u49 Z2545 49)⟩,⟨(R u127 Z3295 127),(R Z6901 u82 82),(R u127 Z3295 127),(R u127 Z3295 127)⟩⟩⟩,⟨⟨⟨(R u76 Z172 76),Z3593,(R (R Z7121 u74 74) u104 104),(R u76 Z172 76)⟩,⟨(R (R Z1018 u82 82) u88 88),Z4358,Z7696,(R (R Z1018 u82 82) u88 88)⟩,⟨Z1886,(R Z5188 u112 112),Z1886,Z1886⟩,⟨(R u102 Z2789 102),(R (R Z5974 u24 24) u88 88),(R u102 Z2789 102),(R u102 Z2789 102)⟩⟩,⟨⟨(R u79 Z344 79),Z3765,(R (R Z7233 u82 82) u108 108),(R u79 Z344 79)⟩,⟨(R u26 Z1238 26),Z4632,(R u26 Z1238 26),(R u26 Z1238 26)⟩,⟨Z2135,(R Z5308 u112 112),Z2135,Z2135⟩,⟨(R u26 Z2983 26),Z6300,(R u26 Z2983 26),(R u26 Z2983 26)⟩⟩,⟨⟨(R u15 Z630 15),Z4002,(R (R (R Z7406 u24 24) u88 88) u108 108),(R u15 Z630 15)⟩,⟨Z1403,Z4779,Z1403,Z1403⟩,⟨Z2354,(R Z5484 u112 112),Z2354,Z2354⟩,⟨(R u127 Z3166 127),(R Z6612 u108 108),(R u127 Z3166 127),(R u127 Z3166 127)⟩⟩,⟨⟨(R u15 Z760 15),Z4224,(R (R (R Z7546 u24 24) u88 88) u104 104),(R u15 Z760 15)⟩,⟨(R Z1550 u126 126),(R Z4903 u126 126),(R Z1550 u126 126),(R Z1550 u126 126)⟩,⟨(R u49 Z2608 49),(R Z5735 u106 106),(R u49 Z2608 49),(R u49 Z2608 49)⟩,⟨Z3351,(R (R Z6946 u24 24) u88 88),Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3420,Z7035,(R u65 Z27 65)⟩,⟨(R u26 Z875 26),Z4256,(R (R Z7566 u24 24) u88 88),(R u26 Z875 26)⟩,⟨(R Z1654 u88 88),Z5083,(R Z1654 u88 88),(R Z1654 u88 88)⟩,⟨(R Z2670 u36 36),(R (R Z5822 u106 106) u126 126),(R Z2670 u36 36),(R Z2670 u36 36)⟩⟩,⟨⟨(R u65 Z226 65),Z3645,(R (R Z7165 u74 74) u108 108),(R u65 Z226 65)⟩,⟨Z1071,Z4462,(R Z7761 u108 108),Z1071⟩,⟨(R (R u102 Z1971 102) u104 104),Z5217,(R (R u102 Z1971 102) u104 104),(R (R u102 Z1971 102) u104 104)⟩,⟨Z2855,(R Z6122 u74 74),Z2855,Z2855⟩⟩,⟨⟨(R (R Z405 u88 88) u104 104),Z3830,(R (R Z7276 u82 82) u104 104),(R (R Z405 u88 88) u104 104)⟩,⟨(R u26 Z1296 26),(R Z4678 u112 112),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2156,Z5370,Z2156,Z2156⟩,⟨(R u127 Z3051 127),(R (R Z6388 u24 24) u88 88),(R u127 Z3051 127),(R u127 Z3051 127)⟩⟩,⟨⟨Z693,(R Z4046 u126 126),(R (R Z7498 u24 24) u88 88),Z693⟩,⟨Z1469,Z4810,Z1469,Z1469⟩,⟨Z2475,Z5595,Z2475,Z2475⟩,⟨(R u63 Z3241 63),(R Z6714 u82 82),(R u63 Z3241 63),(R u63 Z3241 63)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R (R (R Z7068 u24 24) u74 74) u88 88),(R u1 Z45 1)⟩,⟨Z951,Z4296,(R Z7623 u108 108),Z951⟩,⟨(R (R Z1735 u36 36) u38 38),Z5135,(R (R Z1735 u36 36) u38 38),(R (R Z1735 u36 36) u38 38)⟩,⟨Z2695,(R (R Z5842 u106 106) u126 126),Z2695,Z2695⟩⟩,⟨⟨(R u102 Z277 102),Z3689,(R Z7198 u82 82),(R u102 Z277 102)⟩,⟨(R Z1102 u24 24),Z4502,(R (R Z7824 u104 104) u108 108),(R Z1102 u24 24)⟩,⟨Z2022,Z5260,Z2022,Z2022⟩,⟨(R (R Z2910 u88 88) u104 104),(R (R (R Z6179 u24 24) u82 82) u88 88),(R (R Z2910 u88 88) u104 104),(R (R Z2910 u88 88) u104 104)⟩⟩,⟨⟨(R Z481 u12 12),Z3875,(R (R Z7307 u24 24) u88 88),(R Z481 u12 12)⟩,⟨Z1341,(R Z4716 u112 112),Z1341,Z1341⟩,⟨(R Z2237 u108 108),(R Z5408 u112 112),(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3095,Z6428,Z3095,Z3095⟩⟩,⟨⟨(R Z722 u74 74),Z4148,(R (R Z7514 u24 24) u88 88),(R Z722 u74 74)⟩,⟨Z1500,Z4847,Z1500,Z1500⟩,⟨(R u113 Z2532 113),Z5650,(R u113 Z2532 113),(R u113 Z2532 113)⟩,⟨(R u127 Z3263 127),(R (R Z6798 u24 24) u88 88),(R u127 Z3263 127),(R u127 Z3263 127)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3543,(R Z7098 u74 74),(R u65 Z127 65)⟩,⟨Z985,Z4328,(R Z7670 u104 104),Z985⟩,⟨(R u100 Z1847 100),(R (R Z5174 u106 106) u112 112),(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨Z2753,Z5860,Z2753,Z2753⟩⟩,⟨⟨(R u15 Z305 15),Z3739,(R Z7216 u82 82),(R u15 Z305 15)⟩,⟨(R Z1154 u24 24),(R Z4539 u112 112),(R Z1154 u24 24),(R Z1154 u24 24)⟩,⟨Z2099,(R Z5295 u106 106),Z2099,Z2099⟩,⟨(R u113 Z2955 113),(R Z6230 u82 82),(R u113 Z2955 113),(R u113 Z2955 113)⟩⟩,⟨⟨(R u76 Z608 76),Z3943,Z7349,(R u76 Z608 76)⟩,⟨Z1382,(R Z4764 u112 112),Z1382,Z1382⟩,⟨Z2318,Z5451,Z2318,Z2318⟩,⟨Z3124,Z6492,Z3124,Z3124⟩⟩,⟨⟨(R u79 Z746 79),Z4189,(R (R Z7533 u24 24) u88 88),(R u79 Z746 79)⟩,⟨Z1516,(R Z4886 u106 106),Z1516,Z1516⟩,⟨(R u49 Z2549 49),(R Z5703 u112 112),(R u49 Z2549 49),(R u49 Z2549 49)⟩,⟨Z3317,(R Z6907 u82 82),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u100 Z177 100),Z3613,(R Z7127 u74 74),(R u100 Z177 100)⟩,⟨Z1023,(R Z4368 u126 126),(R Z7717 u104 104),Z1023⟩,⟨(R u102 Z1900 102),(R Z5192 u126 126),(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R Z2801 u126 126),(R Z6036 u82 82),(R Z2801 u126 126),(R Z2801 u126 126)⟩⟩,⟨⟨Z354,Z3774,(R Z7238 u82 82),Z354⟩,⟨Z1273,Z4640,Z1273,Z1273⟩,⟨Z2140,(R Z5312 u126 126),Z2140,Z2140⟩,⟨(R (R Z3013 u90 90) u126 126),(R (R Z6352 u24 24) u88 88),(R (R Z3013 u90 90) u126 126),(R (R Z3013 u90 90) u126 126)⟩⟩,⟨⟨(R u79 Z646 79),Z4007,(R (R Z7410 u24 24) u88 88),(R u79 Z646 79)⟩,⟨Z1412,(R Z4783 u126 126),Z1412,Z1412⟩,⟨Z2361,(R (R Z5490 u106 106) u112 112),Z2361,Z2361⟩,⟨Z3194,(R Z6632 u104 104),Z3194,Z3194⟩⟩,⟨⟨(R u15 Z767 15),Z4234,(R (R (R Z7550 u24 24) u88 88) u104 104),(R u15 Z767 15)⟩,⟨(R u63 (R u15 Z1569 15) 63),Z5061,(R u63 (R u15 Z1569 15) 63),(R u63 (R u15 Z1569 15) 63)⟩,⟨(R u113 Z2621 113),(R Z5739 u112 112),(R u113 Z2621 113),(R u113 Z2621 113)⟩,⟨Z3359,(R (R (R Z6952 u24 24) u88 88) u104 104),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3380,(R (R Z6958 u24 24) u88 88),(R u1 Z8 1)⟩,⟨(R u79 (R u76 Z789 76) 79),(R Z4240 u112 112),(R (R Z7555 u24 24) u88 88),(R u79 (R u76 Z789 76) 79)⟩,⟨(R u127 (R u79 Z1598 79) 127),(R Z5069 u112 112),(R u127 (R u79 Z1598 79) 127),(R u127 (R u79 Z1598 79) 127)⟩,⟨(R u113 Z2633 113),(R Z5747 u112 112),(R u113 Z2633 113),(R u113 Z2633 113)⟩⟩,⟨⟨(R u76 Z184 76),Z3618,(R Z7136 u74 74),(R u76 Z184 76)⟩,⟨Z1046,Z4438,(R Z7726 u108 108),Z1046⟩,⟨Z1923,Z5200,Z1923,Z1923⟩,⟨(R u63 Z2823 63),Z6080,(R u63 Z2823 63),(R u63 Z2823 63)⟩⟩,⟨⟨Z375,Z3800,(R Z7251 u82 82),Z375⟩,⟨(R Z1283 u90 90),(R Z4652 u106 106),(R Z1283 u90 90),(R Z1283 u90 90)⟩,⟨Z2145,Z5325,Z2145,Z2145⟩,⟨Z3018,(R (R Z6362 u24 24) u88 88),Z3018,Z3018⟩⟩,⟨⟨(R u79 Z658 79),(R Z4024 u106 106),Z7442,(R u79 Z658 79)⟩,⟨Z1429,Z4793,Z1429,Z1429⟩,⟨(R u102 Z2383 102),Z5496,(R u102 Z2383 102),(R u102 Z2383 102)⟩,⟨Z3201,Z6660,Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3458,(R (R Z7044 u74 74) u82 82),(R u65 Z32 65)⟩,⟨Z917,Z4269,Z7578,Z917⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5091,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u100 Z2679 100),(R Z5828 u112 112),(R u100 Z2679 100),(R u100 Z2679 100)⟩⟩,⟨⟨(R u65 Z238 65),Z3663,(R Z7173 u82 82),(R u65 Z238 65)⟩,⟨Z1081,Z4472,Z7767,Z1081⟩,⟨(R (R u102 Z1976 102) u104 104),Z5239,(R (R u102 Z1976 102) u104 104),(R (R u102 Z1976 102) u104 104)⟩,⟨(R Z2881 u24 24),(R Z6140 u74 74),(R Z2881 u24 24),(R Z2881 u24 24)⟩⟩,⟨⟨(R u1 Z426 1),Z3854,(R (R Z7283 u82 82) u108 108),(R u1 Z426 1)⟩,⟨(R u26 Z1302 26),(R Z4692 u126 126),(R u26 Z1302 26),(R u26 Z1302 26)⟩,⟨Z2193,Z5394,Z2193,Z2193⟩,⟨(R u127 Z3063 127),(R (R Z6395 u24 24) u88 88),(R u127 Z3063 127),(R u127 Z3063 127)⟩⟩,⟨⟨Z705,Z4124,(R (R Z7503 u24 24) u88 88),Z705⟩,⟨Z1480,(R Z4831 u106 106),Z1480,Z1480⟩,⟨(R u49 Z2510 49),Z5606,(R u49 Z2510 49),(R u49 Z2510 49)⟩,⟨(R u127 Z3251 127),(R Z6747 u74 74),(R u127 Z3251 127),(R u127 Z3251 127)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3512,(R (R (R Z7086 u24 24) u74 74) u88 88),(R u1 Z90 1)⟩,⟨Z966,Z4306,Z7632,Z966⟩,⟨Z1765,Z5143,Z1765,Z1765⟩,⟨(R u49 Z2719 49),(R (R Z5847 u106 106) u112 112),(R u49 Z2719 49),(R u49 Z2719 49)⟩⟩,⟨⟨(R u102 Z286 102),Z3704,(R (R (R Z7205 u24 24) u82 82) u88 88),(R u102 Z286 102)⟩,⟨(R (R Z1123 u82 82) u88 88),(R Z4512 u126 126),(R Z7835 u108 108),(R (R Z1123 u82 82) u88 88)⟩,⟨Z2029,Z5265,Z2029,Z2029⟩,⟨(R u49 Z2926 49),(R Z6194 u82 82),(R u49 Z2926 49),(R u49 Z2926 49)⟩⟩,⟨⟨(R u15 Z531 15),Z3881,(R (R Z7312 u24 24) u88 88),(R u15 Z531 15)⟩,⟨Z1361,(R Z4728 u126 126),Z1361,Z1361⟩,⟨Z2245,(R (R Z5414 u112 112) u126 126),Z2245,Z2245⟩,⟨Z3106,Z6439,Z3106,Z3106⟩⟩,⟨⟨(R u15 Z730 15),Z4168,(R (R Z7519 u24 24) u88 88),(R u15 Z730 15)⟩,⟨(R u26 Z1505 26),Z4854,(R u26 Z1505 26),(R u26 Z1505 26)⟩,⟨(R u113 Z2537 113),Z5660,(R u113 Z2537 113),(R u113 Z2537 113)⟩,⟨(R u63 Z3268 63),(R (R Z6804 u24 24) u88 88),(R u63 Z3268 63),(R u63 Z3268 63)⟩⟩⟩,⟨⟨⟨Z141,Z3574,(R Z7105 u74 74),Z141⟩,⟨(R Z995 u24 24),Z4348,Z7684,(R Z995 u24 24)⟩,⟨(R (R (R u100 Z1866 100) u104 104) u108 108),Z5180,(R (R (R u100 Z1866 100) u104 104) u108 108),(R (R (R u100 Z1866 100) u104 104) u108 108)⟩,⟨Z2768,(R Z5867 u126 126),Z2768,Z2768⟩⟩,⟨⟨(R u79 Z328 79),Z3758,(R (R Z7222 u82 82) u108 108),(R u79 Z328 79)⟩,⟨(R Z1176 u88 88),Z4548,(R Z1176 u88 88),(R Z1176 u88 88)⟩,⟨Z2122,Z5301,Z2122,Z2122⟩,⟨Z2971,Z6248,Z2971,Z2971⟩⟩,⟨⟨(R (R u76 Z616 76) u108 108),Z3982,(R (R Z7399 u24 24) u88 88),(R (R u76 Z616 76) u108 108)⟩,⟨Z1393,Z4769,Z1393,Z1393⟩,⟨Z2344,Z5458,Z2344,Z2344⟩,⟨(R u63 Z3136 63),(R Z6552 u108 108),(R u63 Z3136 63),(R u63 Z3136 63)⟩⟩,⟨⟨(R u79 Z751 79),Z4202,(R (R Z7538 u24 24) u88 88),(R u79 Z751 79)⟩,⟨Z1528,(R Z4894 u112 112),Z1528,Z1528⟩,⟨(R u113 Z2570 113),(R Z5725 u106 106),(R u113 Z2570 113),(R u113 Z2570 113)⟩,⟨Z3322,(R (R Z6918 u24 24) u88 88),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3395,Z6981,(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z821 1) 49),Z4246,(R (R (R Z7559 u24 24) u88 88) u108 108),(R u49 (R u1 Z821 1) 49)⟩,⟨(R Z1628 u24 24),Z5073,(R Z1628 u24 24),(R Z1628 u24 24)⟩,⟨Z2645,(R Z5751 u126 126),Z2645,Z2645⟩⟩,⟨⟨Z194,Z3633,(R (R Z7157 u74 74) u104 104),Z194⟩,⟨Z1053,Z4448,(R Z7736 u108 108),Z1053⟩,⟨(R u102 Z1958 102),(R Z5204 u112 112),(R u102 Z1958 102),(R u102 Z1958 102)⟩,⟨(R u127 Z2840 127),(R (R Z6104 u74 74) u82 82),(R u127 Z2840 127),(R u127 Z2840 127)⟩⟩,⟨⟨(R Z379 u24 24),Z3816,(R Z7255 u82 82),(R Z379 u24 24)⟩,⟨(R u26 Z1289 26),(R Z4662 u106 106),(R u26 Z1289 26),(R u26 Z1289 26)⟩,⟨Z2149,Z5350,Z2149,Z2149⟩,⟨(R u63 Z3030 63),(R (R Z6370 u24 24) u88 88),(R u63 Z3030 63),(R u63 Z3030 63)⟩⟩,⟨⟨Z676,Z4032,Z7485,Z676⟩,⟨(R u76 Z1439 76),(R Z4798 u126 126),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R u63 (R u15 Z2417 15) 63),(R Z5503 u112 112),(R u63 (R u15 Z2417 15) 63),(R u63 (R u15 Z2417 15) 63)⟩,⟨(R u63 Z3233 63),(R Z6676 u108 108),(R u63 Z3233 63),(R u63 Z3233 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3467,(R (R Z7049 u74 74) u82 82),(R u1 Z38 1)⟩,⟨Z934,Z4282,Z7585,Z934⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5100,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u100 Z2685 100),(R Z5833 u112 112),(R u100 Z2685 100),(R u100 Z2685 100)⟩⟩,⟨⟨Z249,Z3670,(R Z7187 u82 82),Z249⟩,⟨Z1085,(R Z4488 u106 106),Z7786,Z1085⟩,⟨Z1998,Z5245,Z1998,Z1998⟩,⟨(R Z2885 u24 24),(R Z6158 u74 74),(R Z2885 u24 24),(R Z2885 u24 24)⟩⟩,⟨⟨(R u65 Z450 65),Z3861,(R Z7288 u82 82),(R u65 Z450 65)⟩,⟨(R u26 Z1306 26),Z4700,(R u26 Z1306 26),(R u26 Z1306 26)⟩,⟨Z2210,(R Z5400 u106 106),Z2210,Z2210⟩,⟨Z3085,Z6402,Z3085,Z3085⟩⟩,⟨⟨Z712,Z4128,(R (R (R Z7507 u24 24) u88 88) u108 108),Z712⟩,⟨Z1491,Z4836,Z1491,Z1491⟩,⟨(R u113 Z2525 113),(R Z5636 u106 106),(R u113 Z2525 113),(R u113 Z2525 113)⟩,⟨(R u127 Z3256 127),(R (R Z6765 u24 24) u88 88),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3525,(R (R (R (R Z7090 u24 24) u74 74) u88 88) u108 108),(R u1 Z103 1)⟩,⟨Z972,Z4318,(R Z7647 u108 108),Z972⟩,⟨(R u100 Z1796 100),(R Z5147 u126 126),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u113 Z2733 113),(R (R Z5851 u106 106) u126 126),(R u113 Z2733 113),(R u113 Z2733 113)⟩⟩,⟨⟨Z290,Z3718,(R (R (R Z7209 u24 24) u82 82) u88 88),Z290⟩,⟨(R Z1127 u82 82),(R Z4528 u106 106),(R Z7845 u108 108),(R Z1127 u82 82)⟩,⟨Z2050,(R Z5288 u112 112),Z2050,Z2050⟩,⟨Z2935,(R (R Z6208 u82 82) u104 104),Z2935,Z2935⟩⟩,⟨⟨(R u79 (R u76 Z545 76) 79),Z3885,(R (R Z7316 u24 24) u88 88),(R u79 (R u76 Z545 76) 79)⟩,⟨Z1366,Z4752,Z1366,Z1366⟩,⟨(R (R Z2266 u12 12) u36 36),(R Z5436 u106 106),(R (R Z2266 u12 12) u36 36),(R (R Z2266 u12 12) u36 36)⟩,⟨Z3115,Z6446,Z3115,Z3115⟩⟩,⟨⟨(R u15 Z735 15),(R Z4176 u112 112),(R (R Z7525 u24 24) u88 88),(R u15 Z735 15)⟩,⟨Z1509,(R Z4858 u126 126),Z1509,Z1509⟩,⟨(R u49 Z2542 49),(R (R Z5689 u106 106) u112 112),(R u49 Z2542 49),(R u49 Z2542 49)⟩,⟨(R u63 Z3272 63),(R (R Z6884 u74 74) u82 82),(R u63 Z3272 63),(R u63 Z3272 63)⟩⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u36 36),Z3579,(R (R Z7113 u74 74) u108 108),(R (R Z165 u12 12) u36 36)⟩,⟨Z1006,(R Z4354 u112 112),(R Z7692 u108 108),Z1006⟩,⟨(R (R (R u100 Z1870 100) u104 104) u108 108),Z5184,(R (R (R u100 Z1870 100) u104 104) u108 108),(R (R (R u100 Z1870 100) u104 104) u108 108)⟩,⟨(R Z2778 u38 38),(R Z5872 u126 126),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R u79 Z340 79),Z3762,(R Z7226 u82 82),(R u79 Z340 79)⟩,⟨Z1181,(R Z4624 u106 106),Z1181,Z1181⟩,⟨(R Z2131 u106 106),Z5305,(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨Z2979,Z6292,Z2979,Z2979⟩⟩,⟨⟨(R u15 Z620 15),Z3990,(R (R Z7403 u24 24) u88 88),(R u15 Z620 15)⟩,⟨(R u26 Z1398 26),Z4776,(R u26 Z1398 26),(R u26 Z1398 26)⟩,⟨Z2349,Z5462,Z2349,Z2349⟩,⟨(R u127 Z3163 127),Z6600,(R u127 Z3163 127),(R u127 Z3163 127)⟩⟩,⟨⟨(R u79 Z755 79),Z4210,(R (R Z7543 u24 24) u88 88),(R u79 Z755 79)⟩,⟨(R Z1547 u90 90),(R (R Z4900 u112 112) u126 126),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2594,(R Z5732 u106 106),Z2594,Z2594⟩,⟨Z3326,Z6940,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3413,Z7031,(R u65 Z24 65)⟩,⟨(R u113 (R u65 Z853 65) 113),(R Z4251 u126 126),(R (R Z7563 u24 24) u88 88),(R u113 (R u65 Z853 65) 113)⟩,⟨Z1644,Z5080,Z1644,Z1644⟩,⟨Z2658,(R (R Z5819 u106 106) u112 112),Z2658,Z2658⟩⟩,⟨⟨(R u1 Z213 1),Z3641,(R Z7162 u74 74),(R u1 Z213 1)⟩,⟨Z1064,(R Z4456 u112 112),Z7757,Z1064⟩,⟨(R u102 Z1968 102),Z5210,(R u102 Z1968 102),(R u102 Z1968 102)⟩,⟨(R u127 Z2849 127),(R (R (R Z6116 u24 24) u74 74) u88 88),(R u127 Z2849 127),(R u127 Z2849 127)⟩⟩,⟨⟨(R (R Z402 u88 88) u104 104),Z3827,(R (R Z7267 u82 82) u108 108),(R (R Z402 u88 88) u104 104)⟩,⟨(R u26 Z1293 26),(R (R Z4670 u106 106) u126 126),(R u26 Z1293 26),(R u26 Z1293 26)⟩,⟨Z2153,(R Z5366 u106 106),Z2153,Z2153⟩,⟨(R u127 Z3045 127),(R (R Z6378 u24 24) u88 88),(R u127 Z3045 127),(R u127 Z3045 127)⟩⟩,⟨⟨Z690,Z4040,(R (R Z7492 u24 24) u88 88),Z690⟩,⟨Z1452,(R Z4806 u106 106),Z1452,Z1452⟩,⟨(R u127 (R u79 Z2446 79) 127),(R Z5507 u126 126),(R u127 (R u79 Z2446 79) 127),(R u127 (R u79 Z2446 79) 127)⟩,⟨(R u63 Z3238 63),Z6700,(R u63 Z3238 63),(R u63 Z3238 63)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3495,(R (R (R Z7054 u24 24) u74 74) u88 88),(R u1 Z42 1)⟩,⟨Z948,Z4290,Z7604,Z948⟩,⟨Z1712,Z5124,Z1712,Z1712⟩,⟨Z2691,(R Z5838 u106 106),Z2691,Z2691⟩⟩,⟨⟨(R Z271 u38 38),Z3684,(R Z7194 u82 82),(R Z271 u38 38)⟩,⟨Z1095,Z4496,(R Z7802 u104 104),Z1095⟩,⟨Z2015,Z5255,Z2015,Z2015⟩,⟨(R Z2907 u88 88),(R Z6172 u82 82),(R Z2907 u88 88),(R Z2907 u88 88)⟩⟩,⟨⟨(R u26 Z469 26),Z3868,(R Z7292 u82 82),(R u26 Z469 26)⟩,⟨(R u26 Z1311 26),(R Z4710 u112 112),(R u26 Z1311 26),(R u26 Z1311 26)⟩,⟨Z2230,Z5405,Z2230,Z2230⟩,⟨Z3092,Z6416,Z3092,Z3092⟩⟩,⟨⟨(R Z719 u74 74),Z4142,(R (R Z7511 u24 24) u88 88),(R Z719 u74 74)⟩,⟨Z1496,Z4843,Z1496,Z1496⟩,⟨(R u113 Z2529 113),(R Z5647 u112 112),(R u113 Z2529 113),(R u113 Z2529 113)⟩,⟨(R u127 Z3260 127),(R (R Z6795 u24 24) u88 88),(R u127 Z3260 127),(R u127 Z3260 127)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3539,(R (R (R Z7094 u24 24) u74 74) u88 88),(R u65 Z117 65)⟩,⟨Z979,Z4325,Z7664,Z979⟩,⟨(R u100 Z1800 100),Z5169,(R u100 Z1800 100),(R u100 Z1800 100)⟩,⟨(R u113 Z2744 113),(R Z5857 u112 112),(R u113 Z2744 113),(R u113 Z2744 113)⟩⟩,⟨⟨Z294,Z3729,(R (R (R Z7213 u24 24) u82 82) u88 88),Z294⟩,⟨Z1142,Z4536,Z1142,Z1142⟩,⟨Z2083,(R Z5292 u106 106),Z2083,Z2083⟩,⟨(R u113 Z2947 113),(R Z6220 u82 82),(R u113 Z2947 113),(R u113 Z2947 113)⟩⟩,⟨⟨(R u79 Z556 79),Z3911,Z7321,(R u79 Z556 79)⟩,⟨Z1375,Z4757,Z1375,Z1375⟩,⟨Z2303,Z5443,Z2303,Z2303⟩,⟨(R Z3121 u108 108),Z6472,(R Z3121 u108 108),(R Z3121 u108 108)⟩⟩,⟨⟨(R u79 Z743 79),Z4184,(R (R Z7529 u24 24) u88 88),(R u79 Z743 79)⟩,⟨(R u26 Z1513 26),(R Z4883 u106 106),(R u26 Z1513 26),(R u26 Z1513 26)⟩,⟨(R u49 Z2546 49),Z5695,(R u49 Z2546 49),(R u49 Z2546 49)⟩,⟨(R u127 Z3297 127),(R (R (R Z6903 u24 24) u82 82) u88 88),(R u127 Z3297 127),(R u127 Z3297 127)⟩⟩⟩,⟨⟨⟨(R u100 Z174 100),Z3594,(R Z7122 u74 74),(R u100 Z174 100)⟩,⟨(R (R Z1019 u82 82) u88 88),Z4360,Z7704,(R (R Z1019 u82 82) u88 88)⟩,⟨(R Z1894 u38 38),(R (R Z5189 u112 112) u126 126),(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u102 Z2791 102),Z5996,(R u102 Z2791 102),(R u102 Z2791 102)⟩⟩,⟨⟨(R u79 Z346 79),Z3769,(R Z7235 u82 82),(R u79 Z346 79)⟩,⟨(R u26 Z1239 26),(R Z4634 u112 112),(R u26 Z1239 26),(R u26 Z1239 26)⟩,⟨Z2137,(R (R Z5309 u112 112) u126 126),Z2137,Z2137⟩,⟨(R u26 Z2984 26),Z6320,(R u26 Z2984 26),(R u26 Z2984 26)⟩⟩,⟨⟨(R u15 Z631 15),Z4004,(R (R Z7407 u24 24) u88 88),(R u15 Z631 15)⟩,⟨(R u26 Z1405 26),(R Z4780 u112 112),(R u26 Z1405 26),(R u26 Z1405 26)⟩,⟨Z2355,Z5485,Z2355,Z2355⟩,⟨(R Z3175 u126 126),Z6616,(R Z3175 u126 126),(R Z3175 u126 126)⟩⟩,⟨⟨(R u15 Z761 15),(R Z4228 u106 106),(R (R (R (R Z7547 u24 24) u88 88) u104 104) u108 108),(R u15 Z761 15)⟩,⟨(R (R Z1551 u90 90) u126 126),Z5057,(R (R Z1551 u90 90) u126 126),(R (R Z1551 u90 90) u126 126)⟩,⟨(R u49 Z2609 49),(R Z5736 u106 106),(R u49 Z2609 49),(R u49 Z2609 49)⟩,⟨Z3352,(R (R Z6947 u24 24) u88 88),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3451,(R (R (R (R Z7039 u24 24) u74 74) u82 82) u88 88),(R u65 Z28 65)⟩,⟨(R u26 Z878 26),Z4262,Z7567,(R u26 Z878 26)⟩,⟨Z1655,(R Z5084 u112 112),Z1655,Z1655⟩,⟨(R Z2671 u36 36),Z5823,(R Z2671 u36 36),(R Z2671 u36 36)⟩⟩,⟨⟨(R u65 Z227 65),Z3647,(R (R Z7166 u74 74) u108 108),(R u65 Z227 65)⟩,⟨Z1072,Z4464,(R Z7762 u108 108),Z1072⟩,⟨(R (R u102 Z1972 102) u104 104),(R Z5218 u112 112),(R (R u102 Z1972 102) u104 104),(R (R u102 Z1972 102) u104 104)⟩,⟨Z2859,(R Z6126 u74 74),Z2859,Z2859⟩⟩,⟨⟨Z406,Z3831,(R (R Z7277 u82 82) u104 104),Z406⟩,⟨(R u26 Z1297 26),(R Z4680 u112 112),(R u26 Z1297 26),(R u26 Z1297 26)⟩,⟨Z2159,Z5371,Z2159,Z2159⟩,⟨(R u127 Z3056 127),(R (R Z6389 u24 24) u88 88),(R u127 Z3056 127),(R u127 Z3056 127)⟩⟩,⟨⟨Z694,(R Z4048 u126 126),(R (R Z7499 u24 24) u88 88),Z694⟩,⟨Z1470,Z4811,Z1470,Z1470⟩,⟨Z2477,Z5600,Z2477,Z2477⟩,⟨(R u63 Z3247 63),(R (R Z6717 u24 24) u88 88),(R u63 Z3247 63),(R u63 Z3247 63)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R (R (R Z7082 u24 24) u74 74) u88 88),(R u65 Z62 65)⟩,⟨Z960,(R Z4298 u112 112),(R Z7625 u108 108),Z960⟩,⟨(R Z1736 u36 36),Z5136,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2700,(R (R Z5843 u106 106) u112 112),Z2700,Z2700⟩⟩,⟨⟨Z281,Z3690,(R Z7201 u82 82),Z281⟩,⟨Z1110,Z4504,(R (R Z7826 u104 104) u108 108),Z1110⟩,⟨(R Z2024 u104 104),(R Z5261 u106 106),(R Z2024 u104 104),(R Z2024 u104 104)⟩,⟨(R (R Z2911 u88 88) u104 104),(R (R (R Z6180 u24 24) u82 82) u88 88),(R (R Z2911 u88 88) u104 104),(R (R Z2911 u88 88) u104 104)⟩⟩,⟨⟨Z512,Z3876,(R (R Z7308 u24 24) u88 88),Z512⟩,⟨Z1343,(R (R Z4718 u112 112) u126 126),Z1343,Z1343⟩,⟨(R Z2238 u108 108),Z5409,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3096,(R Z6432 u108 108),Z3096,Z3096⟩⟩,⟨⟨(R Z723 u74 74),Z4158,(R (R (R Z7515 u24 24) u88 88) u104 104),(R Z723 u74 74)⟩,⟨(R u26 Z1501 26),(R Z4848 u126 126),(R u26 Z1501 26),(R u26 Z1501 26)⟩,⟨(R u113 Z2533 113),(R Z5651 u126 126),(R u113 Z2533 113),(R u113 Z2533 113)⟩,⟨Z3264,(R (R (R Z6799 u24 24) u88 88) u104 104),Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3563,(R (R Z7100 u74 74) u104 104),(R u65 Z128 65)⟩,⟨Z986,Z4338,(R Z7672 u104 104),Z986⟩,⟨(R u100 Z1848 100),(R Z5175 u106 106),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2755,(R Z5861 u126 126),Z2755,Z2755⟩⟩,⟨⟨(R u15 Z308 15),Z3741,(R Z7217 u82 82),(R u15 Z308 15)⟩,⟨Z1167,(R Z4540 u112 112),Z1167,Z1167⟩,⟨Z2107,(R Z5296 u106 106),Z2107,Z2107⟩,⟨(R u113 Z2956 113),(R Z6232 u82 82),(R u113 Z2956 113),(R u113 Z2956 113)⟩⟩,⟨⟨(R u76 (R Z612 u74 74) 76),(R Z3959 u112 112),Z7350,(R u76 (R Z612 u74 74) 76)⟩,⟨Z1388,Z4765,Z1388,Z1388⟩,⟨Z2319,Z5452,Z2319,Z2319⟩,⟨(R u63 Z3125 63),Z6496,(R u63 Z3125 63),(R u63 Z3125 63)⟩⟩,⟨⟨(R u79 Z747 79),Z4190,(R (R (R Z7534 u24 24) u88 88) u108 108),(R u79 Z747 79)⟩,⟨(R u26 Z1517 26),(R Z4887 u106 106),(R u26 Z1517 26),(R u26 Z1517 26)⟩,⟨(R u49 Z2550 49),(R (R Z5704 u112 112) u126 126),(R u49 Z2550 49),(R u49 Z2550 49)⟩,⟨Z3318,(R Z6911 u82 82),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u76 Z178 76),Z3614,(R Z7131 u74 74),(R u76 Z178 76)⟩,⟨Z1025,Z4422,(R Z7718 u108 108),Z1025⟩,⟨(R u102 Z1901 102),Z5193,(R u102 Z1901 102),(R u102 Z1901 102)⟩,⟨Z2806,(R (R Z6046 u24 24) u88 88),Z2806,Z2806⟩⟩,⟨⟨Z357,Z3787,(R (R Z7241 u82 82) u104 104),Z357⟩,⟨Z1274,Z4644,Z1274,Z1274⟩,⟨Z2141,Z5316,Z2141,Z2141⟩,⟨(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R Z6354 u24 24) u88 88),(R (R (R Z3014 u90 90) u106 106) u126 126),(R (R (R Z3014 u90 90) u106 106) u126 126)⟩⟩,⟨⟨(R u79 Z647 79),Z4008,Z7412,(R u79 Z647 79)⟩,⟨Z1425,Z4784,Z1425,Z1425⟩,⟨Z2364,(R Z5491 u106 106),Z2364,Z2364⟩,⟨Z3196,(R (R Z6636 u104 104) u108 108),Z3196,Z3196⟩⟩,⟨⟨(R u15 Z768 15),Z4236,(R (R (R Z7551 u24 24) u88 88) u104 104),(R u15 Z768 15)⟩,⟨(R u63 (R u15 Z1572 15) 63),Z5062,(R u63 (R u15 Z1572 15) 63),(R u63 (R u15 Z1572 15) 63)⟩,⟨(R u113 Z2622 113),Z5740,(R u113 Z2622 113),(R u113 Z2622 113)⟩,⟨Z3372,(R (R (R Z6954 u24 24) u88 88) u108 108),Z3372,Z3372⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37529 ok37529)
